import Mathlib

/-
--------------------------------------------------------------------------------
 Holographic Denotation Lattice (HDL)

 A Mathlib model of:
   * prime-indexed coordinates for positive Gödel codes;
   * a continuous closed coordinate loop with Ground Zero as its base point;
   * universe-polymorphic, conditional encodings and the Cantor obstruction.

 Important scope note:
   The coordinate loop is a topological construction.  It does not by itself
   formalize syntactic substitution or prove the Diagonal Lemma.  Those require
   a specified language, syntax, coding, substitution operation, and
   representability/evaluation hypotheses.
--------------------------------------------------------------------------------
-/

noncomputable section

namespace HolographicDenotationLattice

/-! ## 1. Prime coordinate space -/

/-- The index type consists precisely of natural prime numbers. -/
abbrev PrimeIndex := Nat.Primes

/-- The full real-valued coordinate space indexed by prime numbers. -/
abbrev PrimeCoordinateSpace := PrimeIndex → ℝ

/-- The prime index type is infinite (Euclid's theorem, from Mathlib). -/
theorem primeIndex_infinite : Infinite PrimeIndex := by
  infer_instance

/-- The coordinate axis associated with a prime. -/
def primeAxis (p : PrimeIndex) : PrimeCoordinateSpace :=
  Pi.single p (1 : ℝ)

/-- Distinct prime coordinates give linearly independent coordinate axes. -/
theorem primeAxes_linearIndependent :
    LinearIndependent ℝ primeAxis := by
  classical
  have hunit : LinearIndependent ℝ (fun _ : Unit => (1 : ℝ)) := by
    rw [linearIndependent_unique_iff]
    norm_num
  have hSigma :
      LinearIndependent ℝ
        (fun x : Σ p : PrimeIndex, Unit =>
          (Pi.single x.1 (1 : ℝ) : PrimeCoordinateSpace)) := by
    exact Pi.linearIndependent_single
      (R := ℝ)
      (η := PrimeIndex)
      (ιs := fun _ => Unit)
      (Ms := fun _ => ℝ)
      (v := fun _ _ => (1 : ℝ))
      (fun _ => hunit)
  have hinj : Function.Injective
      (fun p : PrimeIndex => (⟨p, ()⟩ : Σ q : PrimeIndex, Unit)) := by
    intro a b h
    exact congrArg (fun z : Σ q : PrimeIndex, Unit => z.1) h
  exact hSigma.comp (fun p : PrimeIndex => (⟨p, ()⟩ : Σ q : PrimeIndex, Unit)) hinj

/-- A Gödel code is represented by a nonzero natural number. -/
abbrev GodelCode := {n : ℕ // n ≠ 0}

/--
The denotation of a Gödel code is its prime-exponent profile.  The coordinate
at `p` is the exponent of `p` in the prime factorization of the code.

No scalar multiplication or vector-space structure is defined on `GodelCode`;
linear structure lives only on `PrimeCoordinateSpace`.
-/
def godelDenotation (g : GodelCode) : PrimeCoordinateSpace :=
  fun p => (g.1.factorization p.1 : ℝ)

/-- Unique prime factorization makes the positive-code denotation injective. -/
theorem godelDenotation_injective : Function.Injective godelDenotation := by
  intro a b h
  apply Subtype.ext
  apply Nat.eq_of_factorization_eq a.2 b.2
  intro p
  by_cases hp : Nat.Prime p
  · have hcoord : (a.1.factorization p : ℝ) = (b.1.factorization p : ℝ) :=
      congrFun h ⟨p, hp⟩
    exact Nat.cast_injective hcoord
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

/-! ## 2. A continuous 360-degree loop based at Ground Zero -/

def primeTwo : PrimeIndex := ⟨2, Nat.prime_two⟩

def primeThree : PrimeIndex := ⟨3, Nat.prime_three⟩

/-- The zero vector, used as the Ground Zero coordinate. -/
def groundZero : PrimeCoordinateSpace := 0

/-- The distinguished prime coordinate assigned to the substitution axis. -/
def substitutionCoordinate : PrimeIndex := primeTwo

/--
A circle in the plane spanned by the prime-2 and prime-3 axes, translated so
that its base point is the zero vector.
-/
def substitutionLoop (θ : ℝ) : PrimeCoordinateSpace :=
  Pi.single primeTwo (Real.cos θ - 1) +
    Pi.single primeThree (Real.sin θ)

/-- The substitution loop is continuous as a map into the prime-coordinate space. -/
theorem continuous_substitutionLoop : Continuous substitutionLoop := by
  classical
  have h23 : primeTwo ≠ primeThree := by
    intro h
    have hv : (2 : ℕ) = 3 := congrArg Subtype.val h
    norm_num at hv
  have h32 : primeThree ≠ primeTwo := Ne.symm h23
  refine continuous_pi fun p => ?_
  by_cases h₂ : p = primeTwo
  · subst p
    have hfn : (fun θ => substitutionLoop θ primeTwo) = (fun θ => Real.cos θ - 1) := by
      ext θ
      simp [substitutionLoop, h23]
    rw [hfn]
    fun_prop
  · by_cases h₃ : p = primeThree
    · subst p
      have hfn : (fun θ => substitutionLoop θ primeThree) = Real.sin := by
        ext θ
        simp [substitutionLoop, h32]
      rw [hfn]
      fun_prop
    · have hfn : (fun θ => substitutionLoop θ p) = (fun _ => (0 : ℝ)) := by
        ext θ
        simp [substitutionLoop, h₂, h₃]
      rw [hfn]
      fun_prop

/--
The loop starts and ends at Ground Zero after one complete revolution
(the parameter interval from `0` to `2 * π`).
-/
theorem substitution_point_loop :
    substitutionLoop 0 = groundZero ∧
    substitutionLoop (2 * Real.pi) = groundZero := by
  constructor <;> ext p <;>
    simp [substitutionLoop, groundZero, Real.cos_zero, Real.sin_zero,
      Real.cos_two_pi, Real.sin_two_pi]

/-- The loop is not the constant Ground Zero path. -/
theorem substitution_loop_nontrivial :
    substitutionLoop Real.pi ≠ groundZero := by
  intro h
  have hcoord := congrFun h primeTwo
  have h23 : primeTwo ≠ primeThree := by
    intro h'
    have hv : (2 : ℕ) = 3 := congrArg Subtype.val h'
    norm_num at hv
  simp [substitutionLoop, groundZero, Real.cos_pi, Real.sin_pi,
    Pi.single_eq_same, Pi.single_eq_of_ne h23] at hcoord
  norm_num at hcoord

/-! ## 3. Universe-polymorphic encodings and the power-set obstruction -/

universe v

/-- A power-set lift of an arbitrary type. -/
abbrev PowerSetLift (α : Type v) : Type v := Set α

/--
A conditional embedding of a type from any Lean universe into the coordinate
space.  The injectivity hypothesis is explicit: universe polymorphism alone
cannot manufacture such an encoding.
-/
structure UniverseCoordinateEncoding (α : Type v) where
  encode : α → PrimeCoordinateSpace
  encode_injective : Function.Injective encode

/-- A conditional encoding of the full power set of a type. -/
structure PowerSetCoordinateEncoding (α : Type v) where
  encode : PowerSetLift α → PrimeCoordinateSpace
  encode_injective : Function.Injective encode

/-- Turn a universe-coordinate encoding into a Lean embedding. -/
def UniverseCoordinateEncoding.toEmbedding {α : Type v}
    (e : UniverseCoordinateEncoding α) : α ↪ PrimeCoordinateSpace :=
  ⟨e.encode, e.encode_injective⟩

/-- Turn a power-set encoding into a Lean embedding. -/
def PowerSetCoordinateEncoding.toEmbedding {α : Type v}
    (e : PowerSetCoordinateEncoding α) : PowerSetLift α ↪ PrimeCoordinateSpace :=
  ⟨e.encode, e.encode_injective⟩

/--
Cantor's theorem: the power set of the coordinate space cannot inject back
into that same coordinate space.  Thus a universal power-set lift into this
fixed target is impossible.
-/
theorem no_powerSet_injection_into_coordinates :
    ∀ f : PowerSetLift PrimeCoordinateSpace → PrimeCoordinateSpace,
      ¬ Function.Injective f := by
  intro f
  exact Function.cantor_injective f

end HolographicDenotationLattice

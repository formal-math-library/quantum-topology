/-
Lemmas only: the relations of deformed circles are the equations of their points.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Maps

/-!
# The points of deformed circles

Over a field of characteristic two let `T` be the variable `none` of `K[X_a : a ∈ Option C]`.  A
point sends `T` to the variable of `K[T]` and every other variable to `T` or `0`.  The
polynomials that vanish at all points are the ideal spanned by the `X_c ^ 2 + T * X_c`
(`FarFloer.KhovanovRank.circlePoint_eq_zero_iff`).

## Main declarations

* `FarFloer.KhovanovRank.deformedIdeal`, `FarFloer.KhovanovRank.circlePoint`.
* `FarFloer.KhovanovRank.circlePoint_eq_zero_iff`.
-/

open MvPolynomial

namespace FarFloer.KhovanovRank

variable (K : Type*) [Field K] (C : Type*)

/-- The relations `X_c ^ 2 + T * X_c` of the deformed circles. -/
noncomputable def deformedIdeal : Ideal (MvPolynomial (Option C) K) :=
  Ideal.span (Set.range fun c => X (some c) ^ 2 + X none * X (some c))

variable {C}

/-- The point of a set of circles: `T` at them and `0` at the others. -/
noncomputable def circlePoint (ν : C → Bool) :
    MvPolynomial (Option C) K →ₐ[K] Polynomial K :=
  aeval fun a => a.elim Polynomial.X fun c => if ν c then Polynomial.X else 0

/-- The point at the parameter. -/
@[simp]
theorem circlePoint_X_none (ν : C → Bool) :
    circlePoint K ν (X none) = Polynomial.X :=
  aeval_X _ _

/-- The point at a circle. -/
@[simp]
theorem circlePoint_X_some (ν : C → Bool) (c : C) :
    circlePoint K ν (X (some c)) = if ν c then Polynomial.X else 0 :=
  aeval_X _ _

variable {K}

/-- The value at a point only depends on the variables of a polynomial. -/
theorem circlePoint_eq_of_supported {S : Finset C} {f : MvPolynomial (Option C) K}
    (hf : f ∈ supported K (insert none (some '' (S : Set C)))) {ν ν' : C → Bool}
    (h : ∀ c ∈ S, ν c = ν' c) : circlePoint K ν f = circlePoint K ν' f := by
  rw [supported_eq_adjoin_X] at hf
  refine AlgHom.eqOn_adjoin_iff.2 ?_ hf
  rintro _ ⟨a, rfl | ⟨c, hc, rfl⟩, rfl⟩
  · simp
  · simp [h c hc]

variable [CharP K 2]

/-- The relations vanish at every point. -/
theorem circlePoint_eq_zero_of_mem (ν : C → Bool) {f : MvPolynomial (Option C) K}
    (hf : f ∈ deformedIdeal K C) : circlePoint K ν f = 0 := by
  have h : deformedIdeal K C ≤ RingHom.ker (circlePoint K ν) := by
    rw [deformedIdeal, Ideal.span_le]
    rintro _ ⟨c, rfl⟩
    cases hν : ν c <;> simp [hν, sq, CharTwo.add_self_eq_zero]
  exact h hf

omit [CharP K 2] in
/-- Modulo the relations a polynomial is linear in each circle. -/
theorem exists_sub_mem_deformedIdeal [DecidableEq C] {S : Finset C} {c : C}
    {f : MvPolynomial (Option C) K}
    (hf : f ∈ supported K (insert none (some '' (↑(insert c S) : Set C)))) :
    ∃ a ∈ supported K (insert none (some '' (S : Set C))),
      ∃ b ∈ supported K (insert none (some '' (S : Set C))),
        f - (a + X (some c) * b) ∈ deformedIdeal K C := by
  have hT : X none ∈ supported K (insert none (some '' (S : Set C))) :=
    X_mem_supported.2 (Set.mem_insert _ _)
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    by_cases hdc : d = some c
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp [hdc]⟩
    · refine ⟨X d, X_mem_supported.2 ?_, 0, zero_mem _, by simp⟩
      rcases hd with rfl | ⟨e, he, rfl⟩
      · exact Set.mem_insert _ _
      · rcases Finset.mem_insert.1 he with rfl | he
        · exact absurd rfl hdc
        · exact Set.mem_insert_of_mem _ ⟨e, he, rfl⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    obtain ⟨a', ha', b', hb', hab'⟩ := hy
    refine ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', ?_⟩
    rw [show x + y - (a + a' + X (some c) * (b + b')) =
      x - (a + X (some c) * b) + (y - (a' + X (some c) * b')) by ring]
    exact add_mem hab hab'
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    obtain ⟨a', ha', b', hb', hab'⟩ := hy
    refine ⟨a * a', mul_mem ha ha', a * b' + b * a' - X none * (b * b'),
      sub_mem (add_mem (mul_mem ha hb') (mul_mem hb ha')) (mul_mem hT (mul_mem hb hb')), ?_⟩
    rw [show x * y - (a * a' + X (some c) * (a * b' + b * a' - X none * (b * b'))) =
      (x - (a + X (some c) * b)) * y + (a + X (some c) * b) * (y - (a' + X (some c) * b')) +
        b * b' * (X (some c) ^ 2 + X none * X (some c)) by ring]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ hab) (Ideal.mul_mem_left _ _ hab'))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, rfl⟩))

variable [Finite C]

/-- **A polynomial that vanishes at all points is in the relations.** -/
theorem circlePoint_eq_zero_iff {f : MvPolynomial (Option C) K} :
    (∀ ν, circlePoint K ν f = 0) ↔ f ∈ deformedIdeal K C := by
  classical
  have := Fintype.ofFinite C
  refine ⟨fun h => ?_, fun h ν => circlePoint_eq_zero_of_mem ν h⟩
  suffices key : ∀ S : Finset C, ∀ g ∈ supported K (insert none (some '' (S : Set C))),
      (∀ ν, circlePoint K ν g = 0) → g ∈ deformedIdeal K C by
    refine key Finset.univ f ?_ h
    rw [show insert none (some '' ((Finset.univ : Finset C) : Set C)) = Set.univ by
      ext (_ | c) <;> simp, supported_univ]
    trivial
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g hg hν
    have hid : ∀ p ∈ supported K ({none} : Set (Option C)),
        Polynomial.aeval (X none) (circlePoint K (fun _ => false) p) = p := by
      intro p hp
      rw [supported_eq_adjoin_X] at hp
      refine (AlgHom.eqOn_adjoin_iff (φ := (Polynomial.aeval (X none)).comp (circlePoint K _))
        (ψ := AlgHom.id K _)).2 ?_ hp
      rintro _ ⟨a, rfl, rfl⟩
      simp
    simp only [Finset.coe_empty, Set.image_empty, insert_empty_eq] at hg
    rw [← hid g hg, hν, map_zero]
    exact zero_mem _
  | insert c S hc ih =>
    intro g hg hν
    obtain ⟨a, ha, b, hb, hab⟩ := exists_sub_mem_deformedIdeal hg
    have h₀ : ∀ ν, circlePoint K ν a = 0 ∧ circlePoint K ν b = 0 := by
      intro ν
      have hoff : ∀ v, circlePoint K (Function.update ν c v) a +
          (if v then Polynomial.X else 0) * circlePoint K (Function.update ν c v) b = 0 := by
        intro v
        have := circlePoint_eq_zero_of_mem (Function.update ν c v) hab
        rw [map_sub, hν, zero_sub, neg_eq_zero, map_add, map_mul, circlePoint_X_some,
          Function.update_self] at this
        exact this
      have hagree : ∀ v, ∀ d ∈ S, ν d = Function.update ν c v d := fun v d hd => by
        exact (Function.update_of_ne (fun e : d = c => hc (e ▸ hd)) _ _).symm
      have h1 := hoff false
      have h2 := hoff true
      rw [← circlePoint_eq_of_supported ha (hagree _), ← circlePoint_eq_of_supported hb (hagree _)]
        at h1 h2
      simp only [Bool.false_eq_true, if_false, zero_mul, add_zero, if_true] at h1 h2
      rw [h1, zero_add] at h2
      exact ⟨h1, (mul_eq_zero.1 h2).resolve_left Polynomial.X_ne_zero⟩
    have := add_mem hab (add_mem (ih a ha fun ν => (h₀ ν).1)
      (Ideal.mul_mem_left _ (X (some c)) (ih b hb fun ν => (h₀ ν).2)))
    rwa [sub_add_cancel] at this

end FarFloer.KhovanovRank

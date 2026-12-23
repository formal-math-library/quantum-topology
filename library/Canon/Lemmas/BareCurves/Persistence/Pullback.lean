/-
Linear algebra of Cauchy-Riemann equations in a larger space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cauchy-Riemann equations in a larger space

A vector space `E` is a summand of `ℂ ^ n`, by the maps `a` and `b`.  An equation in `E` becomes one
in `ℂ ^ n`, with the standard equation in the complement.

## Main definitions

* `BareCurves.pullbackStructure`, `BareCurves.pullbackForm`: the complex structure of `ℂ ^ n` and
  the term of order zero.

## Main results

* `BareCurves.pullbackStructure_pullbackStructure`: it is a complex structure.
* `BareCurves.pullbackForm_apply`: the term of order zero is antilinear.
* `BareCurves.equation_of_pullback`: solutions of the new equation solve the old one.

The definitions are for lemmas only.
-/

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {a : E →L[ℝ] (Fin n → ℂ)} {b B : (Fin n → ℂ) →L[ℝ] E} {A A₀ : E →L[ℝ] E}

/-- The solutions `ζ` of `B ζ = ξ` in the image of `a`. -/
def liftAlong (a : E →L[ℝ] (Fin n → ℂ)) (B : (Fin n → ℂ) →L[ℝ] E) : E →L[ℝ] (Fin n → ℂ) :=
  a.comp (B.comp a).inverse

/-- The complex structure of `ℂ ^ n` that is given by `A`, along `B`, and standard in the kernel
of `b`. -/
def pullbackStructure (a : E →L[ℝ] (Fin n → ℂ)) (b B : (Fin n → ℂ) →L[ℝ] E) (A : E →L[ℝ] E) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (liftAlong a B).comp (A.comp B) + Complex.I • (.id ℝ (Fin n → ℂ) - a.comp b)

/-- The form that is given by the form `G` with values in `E`, along `B`, and by `τ` in the kernel
of `b`. -/
def pullbackForm (a : E →L[ℝ] (Fin n → ℂ)) (b B : (Fin n → ℂ) →L[ℝ] E) (A : E →L[ℝ] E)
    (j : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (G : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (τ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
  (liftAlong a B).comp (G + A.comp (G.comp j)) +
    (.id ℝ (Fin n → ℂ) - a.comp b).comp (τ + Complex.I • τ.comp j)

variable (hb : ∀ e, b (a e) = e)

include hb in
/-- The solutions lie in the image of `a`. -/
theorem proj_liftAlong (ξ : E) : a (b (liftAlong a B ξ)) = liftAlong a B ξ :=
  congrArg a (hb _)

section

variable [FiniteDimensional ℝ E] (hB : ∀ e, B (a e) = 0 → e = 0)
include hB

/-- They are solutions. -/
theorem apply_liftAlong (ξ : E) : B (liftAlong a B ξ) = ξ := by
  have := FiniteDimensional.complete ℝ E
  have h1 : (B.comp a).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (B.comp a).toLinearMap
      ((injective_iff_map_eq_zero _).2 hB)).toContinuousLinearEquiv, by
        ext e
        rfl⟩
  exact h1.self_apply_inverse ξ

omit [FiniteDimensional ℝ E] in
/-- A vector in the image of `a` that `B` kills is zero. -/
theorem eq_zero_of_apply {ζ : Fin n → ℂ} (h : B ζ = 0) (h' : a (b ζ) = ζ) : ζ = 0 := by
  rw [← h', hB (b ζ) (by rw [h', h]), map_zero]

end

variable (haI : ∀ e, a (A₀ e) = Complex.I • a e) (hbI : ∀ z, b (Complex.I • z) = A₀ (b z))
  (hBp : ∀ z, B (a (b z)) = B z)

include haI hbI in
/-- The projection of `ℂ ^ n` is complex linear. -/
theorem apply_apply_smul_I (z : Fin n → ℂ) : a (b (Complex.I • z)) = Complex.I • a (b z) := by
  rw [hbI, haI]

include hb in
/-- The complementary part of the new structure. -/
theorem sub_pullbackStructure (haI : ∀ e, a (A₀ e) = Complex.I • a e)
    (hbI : ∀ z, b (Complex.I • z) = A₀ (b z)) (z : Fin n → ℂ) :
    pullbackStructure a b B A z - a (b (pullbackStructure a b B A z)) =
      Complex.I • (z - a (b z)) := by
  have h1 : pullbackStructure a b B A z =
      liftAlong a B (A (B z)) + Complex.I • (z - a (b z)) := rfl
  rw [h1, map_add, map_add, proj_liftAlong hb, apply_apply_smul_I haI hbI, map_sub, map_sub, hb,
    sub_self, smul_zero, add_zero, add_sub_cancel_left]

variable [FiniteDimensional ℝ E] (hB : ∀ e, B (a e) = 0 → e = 0)
include hB hBp haI hbI

/-- The part of the new structure along `B`. -/
theorem apply_pullbackStructure (z : Fin n → ℂ) : B (pullbackStructure a b B A z) = A (B z) := by
  have h1 : pullbackStructure a b B A z =
      liftAlong a B (A (B z)) + Complex.I • (z - a (b z)) := rfl
  rw [h1, map_add, apply_liftAlong hB, smul_sub, map_sub, ← apply_apply_smul_I haI hbI, hBp,
    sub_self, add_zero]

include hb in
/-- The new structure is complex. -/
theorem pullbackStructure_pullbackStructure (hA : ∀ e, A (A e) = -e) (z : Fin n → ℂ) :
    pullbackStructure a b B A (pullbackStructure a b B A z) = -z := by
  have h1 := sub_pullbackStructure (B := B) (A := A) hb haI hbI
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_apply (b := b) hB ?_ ?_)
  · rw [map_add, apply_pullbackStructure haI hbI hBp hB, apply_pullbackStructure haI hbI hBp hB, hA,
      neg_add_cancel]
  · have h2 := h1 (pullbackStructure a b B A z)
    rw [h1 z, smul_smul, Complex.I_mul_I] at h2
    rw [map_add, map_add]
    linear_combination (norm := module) -h2

variable {j : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {G : EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {τ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

omit haI hbI in
/-- The part of the form along `B`. -/
theorem apply_pullbackForm (v : EuclideanSpace ℝ (Fin 2)) :
    B (pullbackForm a b B A j G τ v) = G v + A (G (j v)) := by
  have h1 : pullbackForm a b B A j G τ v = liftAlong a B (G v + A (G (j v))) +
      ((τ v + Complex.I • τ (j v)) - a (b (τ v + Complex.I • τ (j v)))) := rfl
  rw [h1, map_add, apply_liftAlong hB, map_sub, hBp, sub_self, add_zero]

omit [FiniteDimensional ℝ E] hBp hB haI hbI in
include hb in
/-- The complementary part of the form. -/
theorem sub_pullbackForm (v : EuclideanSpace ℝ (Fin 2)) :
    pullbackForm a b B A j G τ v - a (b (pullbackForm a b B A j G τ v)) =
      (τ v + Complex.I • τ (j v)) - a (b (τ v + Complex.I • τ (j v))) := by
  have h1 : pullbackForm a b B A j G τ v = liftAlong a B (G v + A (G (j v))) +
      ((τ v + Complex.I • τ (j v)) - a (b (τ v + Complex.I • τ (j v)))) := rfl
  rw [h1]
  generalize τ v + Complex.I • τ (j v) = η
  generalize G v + A (G (j v)) = ξ
  rw [map_add, map_add, proj_liftAlong hb, map_sub b, map_sub a, hb, sub_self, add_zero,
    add_sub_cancel_left]

include hb in
/-- The form is antilinear. -/
theorem pullbackForm_apply (hA : ∀ e, A (A e) = -e) (hj : ∀ v, j (j v) = -v)
    (v : EuclideanSpace ℝ (Fin 2)) : pullbackForm a b B A j G τ (j v) =
      -pullbackStructure a b B A (pullbackForm a b B A j G τ v) := by
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_apply (b := b) hB ?_ ?_)
  · rw [map_add, apply_pullbackStructure haI hbI hBp hB, apply_pullbackForm hBp hB,
      apply_pullbackForm hBp hB, map_add, hA, hj, map_neg, map_neg]
    abel
  · have h1 := sub_pullbackForm (B := B) (A := A) (j := j) (G := G) (τ := τ) hb
    have h2 := sub_pullbackStructure (B := B) (A := A) hb haI hbI (pullbackForm a b B A j G τ v)
    have h3 := h1 (j v)
    rw [h1 v] at h2
    have h4 : τ (j v) + Complex.I • τ (j (j v)) = -Complex.I • (τ v + Complex.I • τ (j v)) := by
      rw [hj, map_neg, smul_add, smul_smul, neg_mul, Complex.I_mul_I]
      module
    rw [h4, neg_smul, map_neg b, map_neg a, apply_apply_smul_I haI hbI] at h3
    rw [map_add, map_add]
    linear_combination (norm := module) -h3 - h2

omit haI hbI in
/-- The equation of the functions is the equation of the maps. -/
theorem equation_of_pullback {d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    {v : EuclideanSpace ℝ (Fin 2)} (haI : ∀ e, a (A₀ e) = Complex.I • a e)
    (hbI : ∀ z, b (Complex.I • z) = A₀ (b z))
    (h : d v + pullbackStructure a b B A (d (j v)) + pullbackForm a b B A j G τ v = 0) :
    (G v + B (d v)) + A (G (j v) + B (d (j v))) = 0 := by
  have h1 := congrArg B h
  rw [map_add, map_add, apply_pullbackStructure haI hbI hBp hB, apply_pullbackForm hBp hB,
    map_zero] at h1
  rw [map_add]
  linear_combination (norm := module) h1

end BareCurves

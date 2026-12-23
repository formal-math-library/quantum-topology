/-
The normal form of a slice pretzel knot with three odd parameters.
-/
import Canon.Bridge.Proofs.Knot.PretzelDeterminant
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry

/-!
# Normal form of slice pretzel knots

A slice pretzel knot with three odd parameters has determinant `-(p q + q r + r p) = m²`, so its
parameters are not of one sign.  After a rotation, and perhaps a mirror image, it is `P(a, b, -c)`
with `a`, `b`, `c` positive and `c (a + b) = a b + m²`.

## Main results

* `Knot.IsPretzel.exists_normalForm`
-/

open scoped Manifold

namespace Knot

variable {p q r : ℤ} {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A slice pretzel knot with three odd parameters, or its mirror image, is `P(a, b, -c)` with
positive odd `a`, `b`, `c` and `c (a + b) = a b + m²` for an odd `m`, and it is ribbon exactly
when the given knot is. -/
theorem IsPretzel.exists_normalForm (h : IsPretzel [p, q, r] K) (hp : Odd p) (hq : Odd q)
    (hr : Odd r) (hK : IsSlice K) :
    ∃ (a b c m : ℤ) (K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      0 < a ∧ 0 < b ∧ 0 < c ∧ Odd a ∧ Odd b ∧ Odd c ∧ Odd m ∧ c * (a + b) = a * b + m ^ 2 ∧
        IsPretzel [a, b, -c] K' ∧ IsSlice K' ∧ (IsRibbonKnot K' ↔ IsRibbonKnot K) := by
  obtain ⟨m, hm, hD⟩ := h.exists_eq_neg_sq_of_isSlice hp hq hr hK
  have keep : ∀ {a b x : ℤ}, 0 < a → 0 < b → x < 0 → Odd a → Odd b → Odd x →
      a * b + b * x + x * a = -m ^ 2 → IsPretzel [a, b, x] K →
      ∃ (a b c m : ℤ) (K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        0 < a ∧ 0 < b ∧ 0 < c ∧ Odd a ∧ Odd b ∧ Odd c ∧ Odd m ∧ c * (a + b) = a * b + m ^ 2 ∧
          IsPretzel [a, b, -c] K' ∧ IsSlice K' ∧ (IsRibbonKnot K' ↔ IsRibbonKnot K) :=
    fun {a b x} ha hb hx ha' hb' hx' he hpr => ⟨a, b, -x, m, K, ha, hb, neg_pos.2 hx, ha', hb',
      hx'.neg, hm, by linear_combination -he, (neg_neg x).symm ▸ hpr, hK, Iff.rfl⟩
  have flip : ∀ {a b x : ℤ}, a < 0 → b < 0 → 0 < x → Odd a → Odd b → Odd x →
      a * b + b * x + x * a = -m ^ 2 → IsPretzel [a, b, x] K →
      ∃ (a b c m : ℤ) (K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        0 < a ∧ 0 < b ∧ 0 < c ∧ Odd a ∧ Odd b ∧ Odd c ∧ Odd m ∧ c * (a + b) = a * b + m ^ 2 ∧
          IsPretzel [a, b, -c] K' ∧ IsSlice K' ∧ (IsRibbonKnot K' ↔ IsRibbonKnot K) :=
    fun {a b x} ha hb hx ha' hb' hx' he hpr => ⟨-a, -b, x, m, K.sphereMirror, neg_pos.2 ha,
      neg_pos.2 hb, hx, ha'.neg, hb'.neg, hx', hm, by linear_combination -he,
      by simpa using hpr.sphereMirror, isSlice_sphereMirror_iff.2 hK,
      isRibbonKnot_sphereMirror_iff⟩
  have hne : ∀ {x : ℤ}, Odd x → 0 < x ∨ x < 0 := fun {x} hx => by
    obtain ⟨k, rfl⟩ := hx
    omega
  have h₁ : IsPretzel [q, r, p] K := h.of_isRotated ⟨1, rfl⟩
  have h₂ : IsPretzel [r, p, q] K := h.of_isRotated ⟨2, rfl⟩
  rcases hne hp with p0 | p0 <;> rcases hne hq with q0 | q0 <;> rcases hne hr with r0 | r0
  · exact absurd hD (by nlinarith [mul_pos p0 q0, mul_pos q0 r0, mul_pos r0 p0, sq_nonneg m])
  · exact keep p0 q0 r0 hp hq hr hD h
  · exact keep r0 p0 q0 hr hp hq (by linear_combination hD) h₂
  · exact flip q0 r0 p0 hq hr hp (by linear_combination hD) h₁
  · exact keep q0 r0 p0 hq hr hp (by linear_combination hD) h₁
  · exact flip r0 p0 q0 hr hp hq (by linear_combination hD) h₂
  · exact flip p0 q0 r0 hp hq hr hD h
  · exact absurd hD (by nlinarith [mul_pos_of_neg_of_neg p0 q0, mul_pos_of_neg_of_neg q0 r0,
      mul_pos_of_neg_of_neg r0 p0, sq_nonneg m])

end Knot

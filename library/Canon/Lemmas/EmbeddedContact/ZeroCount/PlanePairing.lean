/-
Areas in the plane of a contact pair and in the complex plane.
-/
import Canon.Lemmas.GaugeAnalysis.PlaneStructure

/-!
# A comparison of planes

Let `a` and `η` be a covector and a skew pairing as those of a contact form at a point.  A non-zero
vector `e` of the plane `ker a` gives a map from this plane to the complex plane, with a metric as
its real part and `η` as its imaginary part, which keeps orientations.

## Main results

* `GaugeAnalysis.Plane.IsContactPair.re_mul_im_sub`: the map multiplies areas by a positive number.
-/

open Module Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis.Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : E →L[ℝ] ℝ} {η : E →L[ℝ] E →L[ℝ] ℝ}

/-- A non-zero vector of the plane of a contact pair belongs to a symplectic basis of the plane. -/
theorem IsContactPair.exists_dual (h : IsContactPair a η) (hE : finrank ℝ E = 3) {e : E}
    (he : a e = 0) (he0 : e ≠ 0) :
    ∃ e', a e' = 0 ∧ η e e' = 1 ∧ ∀ u, a u = 0 → u = η u e' • e + η e u • e' := by
  obtain ⟨R, hR, hη⟩ := h.exists_reeb
  obtain ⟨w, hw⟩ : ∃ w, η e w ≠ 0 := by
    by_contra! hall
    exact he0 (h.nondeg e he hall)
  have heR : η e R = 0 := by rw [h.skew, hη, neg_zero]
  obtain ⟨e', he', hee⟩ : ∃ e', a e' = 0 ∧ η e e' = 1 :=
    ⟨(η e w)⁻¹ • (w - a w • R), by simp [hR], by simp [heR, hw]⟩
  have hee' : η e' e = -1 := by rw [h.skew, hee]
  have hli : LinearIndependent ℝ ![R, e, e'] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have h0 : g 0 = 0 := by simpa [hR, he, he'] using congrArg a hg
    have h2 : g 2 = 0 := by simpa [h0, hee, h.self] using congrArg (η e) hg
    have h1 : g 1 = 0 := by simpa [h0, h2, hee', h.self] using congrArg (η e') hg
    intro i
    fin_cases i <;> assumption
  refine ⟨e', he', hee, fun u hu => ?_⟩
  have hu' : u ∈ Submodule.span ℝ (range ![R, e, e']) := by
    rw [hli.span_eq_top_of_card_eq_finrank (by simp [hE])]
    exact Submodule.mem_top
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu'
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu ⊢
  have h0 : g 0 = 0 := by simpa [hR, he, he'] using hu
  simp [h0, hee, h.self]

/-- The map `v ↦ ⟨D v, D e⟩ + η(e, v) i` from the plane of a contact pair to the complex plane
multiplies areas by the positive number `|D e|²`. -/
theorem IsContactPair.re_mul_im_sub (h : IsContactPair a η) (hE : finrank ℝ E = 3) (D : E →L[ℝ] V)
    {e v w : E} (he : a e = 0) (hv : a v = 0) (hw : a w = 0) :
    ⟪D v, D e⟫ * η e w - η e v * ⟪D w, D e⟫ = ⟪D e, D e⟫ * η v w := by
  by_cases he0 : e = 0
  · simp [he0]
  obtain ⟨e', he', hee, hdec⟩ := h.exists_dual hE he he0
  have hee' : η e' e = -1 := by rw [h.skew, hee]
  rw [hdec v hv, hdec w hw]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, inner_add_left, 
    inner_smul_left, hee, hee', h.self]
  simp
  ring

end GaugeAnalysis.Plane

end

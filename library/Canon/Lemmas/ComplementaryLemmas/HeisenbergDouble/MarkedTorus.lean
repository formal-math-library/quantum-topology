/-
The one-holed torus with marked edges.
-/
import Canon.Lemmas.ComplementaryLemmas.HeisenbergDouble.Interior
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Piece
import Canon.Lemmas.Surface.StandardSum
import Canon.Lemmas.Topology.ManifoldGraph.OrientationAgreement
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Skein.Stated.Groupoid

/-!
# Marked edges on the one-holed torus

The boundary of the surface `13 Re u + 38 Re w ≤ 39` in the torus is a circle, and `k` disjoint
arcs of this circle make it a marked surface with `k` edges.

## Main definitions

* `ComplementaryLemmas.OneHoledTorus.marked`: the one-holed torus with `k` edges.

## Main results

* `ComplementaryLemmas.OneHoledTorus.nonempty_orientation`: the thickened surface is orientable.
* `ComplementaryLemmas.OneHoledTorus.isOfType`: it has genus one and one boundary circle.
-/

open Set Metric BordismPresentation.OneHoledTorus Published5.HoledTorus unitInterval
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.OneHoledTorus

/-- The angle of the point `t` of the edge `j`, when there are `k` edges. -/
def angle (k : ℕ) (j : Fin k) (t : I) : ℝ :=
  Real.pi * (2 * j + t) / k

/-- The angles lie in one turn and determine the edge and the point. -/
theorem angle_spec {k : ℕ} (j : Fin k) (t : I) :
    angle k j t ∈ Ico 0 (2 * Real.pi) ∧
      ∀ i s, angle k i s = angle k j t → i = j ∧ s = t := by
  have hk : (0 : ℝ) < k := by exact_mod_cast j.pos
  refine ⟨⟨?_, ?_⟩, fun i s h => ?_⟩
  · have := t.2.1
    unfold angle
    positivity
  · have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.2
    rw [angle, div_lt_iff₀ hk]
    nlinarith [Real.pi_pos, t.2.2]
  · rw [angle, angle, div_left_inj' hk.ne', mul_right_inj' Real.pi_ne_zero] at h
    have h1 : (i : ℝ) < j + 1 := by linarith [s.2.1, t.2.2]
    have h2 : (j : ℝ) < i + 1 := by linarith [t.2.1, s.2.2]
    have hij : i = j := Fin.ext (by
      have h1 : (i : ℕ) < j + 1 := by exact_mod_cast h1
      have h2 : (j : ℕ) < i + 1 := by exact_mod_cast h2
      omega)
    subst hij
    exact ⟨rfl, Subtype.ext (by linarith)⟩

/-- The point of the outer circle at an angle. -/
theorem two_mul_exp_mem (θ : ℝ) : (2 * Circle.exp θ : ℂ) ∈ sphere (0 : ℂ) 2 := by
  simp

/-- The one-holed torus with `k` edges, disjoint arcs of its boundary circle. -/
def marked (k : ℕ) : ArcMarkedSurface (𝓡∂ 2) Body where
  Edge := Fin k
  edge j := ⟨fun t => chart (2 * Circle.exp (angle k j t)),
    continuousOn_chart.comp_continuous (by unfold angle; fun_prop)
      fun t => outer_subset (two_mul_exp_mem _)⟩
  injective := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have h := injOn_chart_outer (two_mul_exp_mem _) (two_mul_exp_mem _) h
    have h : Circle.exp (angle k i s) = Circle.exp (angle k j t) :=
      Subtype.ext (mul_left_cancel₀ two_ne_zero h)
    obtain ⟨h1, h2⟩ := (angle_spec j t).2 i s
      (Circle.exp_injOn_Ico (by simp) (angle_spec i s).1 (angle_spec j t).1 h)
    exact Prod.ext h1 h2
  edge_mem j t := image_chart_outer ▸ mem_image_of_mem _ (two_mul_exp_mem _)
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The boundary of the one-holed torus is connected. -/
theorem isConnected_boundary : IsConnected ((𝓡∂ 2).boundary Body) := by
  rw [← image_chart_outer]
  exact (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_two).image _
    (continuousOn_chart.mono outer_subset)

/-- The thickened one-holed torus has an orientation. -/
theorem nonempty_orientation :
    Nonempty (ManifoldOrientation ((𝓡∂ 2).prod (𝓡∂ 1)) (Body × Icc (-1 : ℝ) 1)) :=
  ((ManifoldOrientation.exists_toFun_eq_iff _).2
    ⟨orientation.prod (Manifold.Orientation.icc (-1) 1), rfl⟩).nonempty

/-- The open unit disc is carried onto the open hole. -/
theorem image_disc_ball : disc '' ball 0 1 = {p | defect p < 12} := by
  have key : ∀ v, defect (disc v) < 12 ↔ ‖v‖ < 1 := fun v => by
    rw [defect_disc, ← Surface.norm_radialShrinkTo_lt_one_iff one_lt_sqrt_two v,
      ← sq_lt_one_iff₀ (norm_nonneg (Surface.radialShrinkTo √2 v))]
    constructor <;> intro h <;> linarith
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (key v).2 (mem_ball_zero_iff.1 hv)
  · intro hp
    have hp : defect p < 12 := hp
    obtain ⟨v, rfl⟩ := isOpenEmbedding_disc_and.2 p (by linarith)
    exact ⟨v, mem_ball_zero_iff.2 ((key v).1 hp), rfl⟩

/-- The one-holed torus is a compact surface of genus one with one boundary circle. -/
theorem isOfType : Surface.IsOfType Body 1 1 0 := by
  have hr : range toTorus = (disc '' ball 0 1)ᶜ := by
    rw [image_disc_ball]
    ext p
    constructor
    · rintro ⟨x, rfl⟩ h
      have h : defect (toTorus x) < 12 := h
      have h0 : 0 ≤ level x := x.2.2
      rw [defect, coe_toTorus_fst, coe_toTorus_snd] at h
      unfold level at h0
      linarith
    · intro h
      have h : ¬ defect p < 12 := h
      rw [defect, not_lt] at h
      refine ⟨ofTorus p, toTorus_ofTorus ?_⟩
      unfold level coords
      linarith
  exact (Surface.isOfType_compl_image_ball Surface.torusHomeomorphStandard
    isOpenEmbedding_disc_and.1).of_homeomorph
      (isEmbedding_toTorus.toHomeomorph.trans (Homeomorph.setCongr hr)).symm

end ComplementaryLemmas.OneHoledTorus

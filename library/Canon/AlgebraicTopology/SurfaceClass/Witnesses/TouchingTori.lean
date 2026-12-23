/-
Two tori that touch at a point.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Two tori that touch at a point

In the square of the torus the pairs with a coordinate `1` are two tori that meet only in the point
`(1, 1)`. Their union is pinched there: a chart would make a disc of the first torus a neighbourhood
of the point in the union, which the second torus leaves.
-/

open Set Metric

namespace AlgebraicTopology

/-- The union of two tori that touch at a point has no chart at that point. -/
theorem not_exists_chart_touching_tori :
    ¬ ∃ e : OpenPartialHomeomorph {p : (Circle × Circle) × (Circle × Circle) | p.1 = 1 ∨ p.2 = 1}
      (EuclideanSpace ℝ (Fin 2)), ⟨1, Or.inl rfl⟩ ∈ e.source := by
  rintro ⟨e, he⟩
  let L := Complex.orthonormalBasisOneI.repr.toHomeomorph
  -- the coordinates of the first torus and a curve in the second one
  let g : ℂ → {p : (Circle × Circle) × (Circle × Circle) | p.1 = 1 ∨ p.2 = 1} := fun z =>
    ⟨((Circle.exp z.re, Circle.exp z.im), 1), Or.inr rfl⟩
  let c : ℝ → {p : (Circle × Circle) × (Circle × Circle) | p.1 = 1 ∨ p.2 = 1} := fun t =>
    ⟨(1, (Circle.exp t, 1)), Or.inl rfl⟩
  have hg : Continuous g :=
    (((Circle.exp.continuous.comp Complex.continuous_re).prodMk
      (Circle.exp.continuous.comp Complex.continuous_im)).prodMk continuous_const).subtype_mk _
  have hc : Continuous c :=
    (continuous_const.prodMk (Circle.exp.continuous.prodMk continuous_const)).subtype_mk _
  have hg0 : g 0 = ⟨1, Or.inl rfl⟩ := Subtype.ext (by simp [g, Prod.ext_iff])
  have hc0 : c 0 = ⟨1, Or.inl rfl⟩ := Subtype.ext (by simp [c, Prod.ext_iff])
  have harg : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → Circle.exp x = Circle.exp y → x = y := by
    intro x y hx hy h
    have hpi := Real.pi_gt_three
    rw [abs_le] at hx hy
    rw [← Circle.arg_exp (x := x) (by linarith) (by linarith), h,
      Circle.arg_exp (by linarith) (by linarith)]
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((e.open_source.preimage hg).mem_nhds (show g 0 ∈ e.source from hg0 ▸ he))
  have hs : closedBall (0 : ℂ) (min r 1) ⊆ g ⁻¹' e.source :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hball
  have hn : ∀ z ∈ closedBall (0 : ℂ) (min r 1), ‖z‖ ≤ 1 := fun z hz =>
    (mem_closedBall_zero_iff.1 hz).trans (min_le_right _ _)
  have hO := Complex.mem_interior_image_closedBall_of_injOn (f := fun z => L.symm (e (g z)))
    (c := 0) (lt_min hr one_pos)
    (L.symm.continuous.comp_continuousOn (e.continuousOn.comp hg.continuousOn hs)) (by
      intro z hz w hw h
      have h2 := congrArg Prod.fst
        (congrArg Subtype.val (e.injOn (hs hz) (hs hw) (L.symm.injective h)))
      exact Complex.ext
        (harg ((Complex.abs_re_le_norm z).trans (hn z hz))
          ((Complex.abs_re_le_norm w).trans (hn w hw)) (congrArg Prod.fst h2))
        (harg ((Complex.abs_im_le_norm z).trans (hn z hz))
          ((Complex.abs_im_le_norm w).trans (hn w hw)) (congrArg Prod.snd h2)))
  -- the disc is a neighbourhood of the common point, which the curve leaves
  have hW : e.source ∩ e ⁻¹' (L.symm ⁻¹' interior
      ((fun z => L.symm (e (g z))) '' closedBall 0 (min r 1))) ∈ nhds (c 0) :=
    (e.isOpen_inter_preimage (isOpen_interior.preimage L.symm.continuous)).mem_nhds
      (by rw [hc0, ← hg0]; exact ⟨hg0 ▸ he, hO⟩)
  obtain ⟨d, hd, hball'⟩ := nhds_basis_closedBall.mem_iff.1 (hc.continuousAt hW)
  have ht : min d 1 ∈ closedBall (0 : ℝ) d := by
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (le_min hd.le one_pos.le)]
    exact min_le_left _ _
  obtain ⟨hts, htO⟩ := hball' ht
  obtain ⟨z, hz, hzt⟩ := interior_subset htO
  have h2 := congrArg Prod.snd
    (congrArg Subtype.val (e.injOn (hs hz) hts (L.symm.injective hzt))).symm
  have h3 := harg (x := min d 1) (y := 0)
    (by rw [abs_of_nonneg (le_min hd.le one_pos.le)]; exact min_le_right _ _) (by simp)
    ((congrArg Prod.fst h2).trans Circle.exp_zero.symm)
  exact (lt_min hd one_pos).ne' h3

end AlgebraicTopology

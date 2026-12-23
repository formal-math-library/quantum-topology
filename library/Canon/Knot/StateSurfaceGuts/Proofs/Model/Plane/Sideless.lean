/-
The discs of a plane system over faces without collars.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LowerEdges

/-!
# Faces without collars

A face without a collar has all of its frontier on one state circle, so it is one of the two sides
of that circle.  In a plane system no other side lies in the lower ball under the disc of such a
face: the disc is a bump.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsFace.exists_circle_of_sideSet_eq_empty`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.isBump_of_sideSet_eq_empty`
-/

open Set Topology Metric Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {P : Diagram.PD} {o : P.Orientation}

/-- The frontier of a face without collars is on the state curves. -/
theorem IsFace.frontier_subset_stateCurves (hK : X.IsFace K) (he : X.sideSet K = ∅) :
    frontier K ⊆ X.stateCurves := by
  intro y hy
  rcases hK.frontier_subset hy with hc | hs
  · exact hc
  obtain ⟨x, ⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := mem_iUnion.1 hs
  have hW : (p, t) ∈ StripFigure.window :=
    ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  obtain ⟨-, ⟨c, e⟩, hk, hcl⟩ := (hK.stripPlane_mem_frontier_iff hW).1 hy
  cases c
  · have h1 : 1 ≤ StripFigure.sign e * p := by
      refine closure_minimal (s := StripFigure.region (false, e))
        (t := {Q | 1 ≤ StripFigure.sign e * Q.1}) ?_
        (isClosed_le continuous_const (by fun_prop)) hcl
      intro Q hQ
      simp only [StripFigure.region, Bool.false_eq_true, if_false, mem_inter_iff, mem_ofPred_eq]
        at hQ
      exact hQ.2.le
    refine (X.stripPlane_mem_stateCurves_iff_of_mem x ((abs_le.2 hp).trans (by norm_num))
      ((abs_le.2 ht).trans (by norm_num))).2 ?_
    cases e <;> simp only [StripFigure.sign, if_true, Bool.false_eq_true, if_false] at h1
    · rw [abs_of_neg (by linarith)]; linarith [hp.1]
    · rw [abs_of_pos (by linarith)]; linarith [hp.2]
  · exact absurd (show (x, e) ∈ X.sideSet K from hk) (by simp [he])

/-- **A face without collars is one side of one state circle.** -/
theorem IsFace.exists_circle_of_sideSet_eq_empty (hK : X.IsFace K) (S : X.StateDiscs)
    (h : P.Presents o D) (hc : P.IsConnected) (he : X.sideSet K = ∅) :
    ∃ j, ∀ K', X.IsFace K' → (K ⊆ S.openDisc j ↔ K' ⊆ S.openDisc j) → K' = K := by
  obtain ⟨H, b, -, hfr⟩ := hK.exists_homeomorph h hc
  have hcur := hK.frontier_subset_stateCurves he
  obtain ⟨q, hq⟩ : (frontier K).Nonempty :=
    hfr ▸ (NormedSpace.sphere_nonempty.2 zero_le_one).image H
  obtain ⟨j, hqj⟩ := mem_iUnion.1 (show q ∈ ⋃ l, S.circle l from S.iUnion_eq ▸ hcur hq)
  have hcirc : frontier K ⊆ S.circle j := S.subset_circle_of_isPreconnected
    (hfr ▸ (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).image H
      H.continuous.continuousOn) hcur hq hqj
  refine ⟨j, fun K' hK' hside => ?_⟩
  have hKoff : K ⊆ X.stateCurvesᶜ := fun y hy hy' => hK.subset_compl hy (Or.inl hy')
  have hK'off : K' ⊆ X.stateCurvesᶜ := fun y hy hy' => hK'.subset_compl hy (Or.inl hy')
  obtain ⟨a, ha⟩ := hK.isConnected.nonempty
  obtain ⟨a', ha'⟩ := hK'.isConnected.nonempty
  rw [S.subset_openDisc_iff j hK.isConnected.isPreconnected hKoff ha,
    S.subset_openDisc_iff j hK'.isConnected.isPreconnected hK'off ha'] at hside
  -- the side of the circle
  obtain ⟨c, hca⟩ : ∃ c : Bool, a ∈ S.openDisc j ↔ c = true := by
    classical exact ⟨decide (a ∈ S.openDisc j), decide_eq_true_iff.symm⟩
  set B : Set (EuclideanSpace ℝ (Fin 2)) := S.param j '' circleSide c with hB
  have hmem : ∀ y, y ∉ X.stateCurves → (y ∈ S.openDisc j ↔ a ∈ S.openDisc j) → y ∈ B := by
    intro y hy hiff
    obtain ⟨v, rfl⟩ := (S.param j).surjective y
    refine mem_image_of_mem _ ?_
    have hv : ‖v‖ ≠ 1 := fun e =>
      hy (S.circle_subset j ⟨v, mem_sphere_zero_iff_norm.2 e, rfl⟩)
    have hiff' : ‖v‖ < 1 ↔ c = true := by
      rw [← hca, ← hiff]
      exact ⟨fun hl => ⟨v, mem_ball_zero_iff.2 hl, rfl⟩,
        fun ⟨w, hw, e⟩ => mem_ball_zero_iff.1 ((S.param j).injective e ▸ hw)⟩
    cases c
    · simp only [circleSide, Bool.false_eq_true, if_false, mem_compl_iff, mem_closedBall_zero_iff,
        not_le]
      exact lt_of_le_of_ne (not_lt.1 fun hl => Bool.false_ne_true (hiff'.1 hl)) hv.symm
    · exact mem_ball_zero_iff.2 (hiff'.2 rfl)
  have hBoff : B ⊆ (frontier K)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hv'
    obtain ⟨w, hw, e⟩ := hcirc hv'
    rw [← (S.param j).injective e] at hv
    rw [mem_sphere_zero_iff_norm] at hw
    cases c <;> simp [circleSide, hw] at hv
  have hside' : IsPreconnected (circleSide c) := by
    cases c
    · exact Jordan.isPreconnected_compl_closedBall 0 1
    · exact (convex_ball (0 : ℂ) 1).isPreconnected
  have hBK : B ⊆ K := by
    refine (hside'.image _ (S.param j).continuous.continuousOn
      ).subset_left_of_subset_union hK.isOpen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_)
      ⟨a, hmem a (hKoff ha) Iff.rfl, ha⟩
    by_cases hy' : y ∈ closure K
    · refine Or.inl (by_contra fun hyK => hBoff hy ?_)
      rw [hK.isOpen.frontier_eq]
      exact ⟨hy', hyK⟩
    · exact Or.inr hy'
  exact hK'.eq_of_mem hK ha' (hBK (hmem a' (hK'off ha') hside.symm))

variable {r R : ℝ} {S : X.StateDiscs}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {m : ℕ}
  {Ds : SkeinStructure.Guts.DiscSystem
    (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
  (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
    (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
  (hfr : frontier (X.underBody r R 0) ⊆
    S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)

include hPS hE hround hπ hr hR hfr in
/-- **A disc over a face without collars is a bump on its lower side.** -/
theorem IsPlaneSystem.isBump_of_sideSet_eq_empty (h : P.Presents o D) (hc : P.IsConnected)
    {i : Fin m} (he : X.sideSet (face i) = ∅) : Ds.IsBump i true := by
  intro l b z hz
  have hball : Ds.sideBall i true = Ds.sideBall l b := (connectedComponentIn_eq hz).trans
    (DiscSystem.connectedComponentIn_side (D := Ds) l b z)
  cases b
  · exact absurd hball (hPS.sideBall_ne hE hround hπ hr hR hfr i l)
  obtain ⟨j, hj⟩ := (hPS.isFace i).exists_circle_of_sideSet_eq_empty S h hc he
  rw [hPS.injective (hj _ (hPS.isFace l)
    (hPS.openDisc_iff_of_sideBall_eq hE hround hπ hr hR hfr hball j))]

end SkeinStructure.StateSurface.BoxSystem

end

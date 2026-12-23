/-
A connected side with a sphere in its edge is a smooth ball in the three-sphere.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ConnectedEdges
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LevelShift
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.NearbyLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# Sides that are balls

A connected side in which spheres bound balls and whose edge has a sphere component is a ball: the
edge is that sphere, and pushed into the side it bounds a chart ball containing the smaller side.
So the side embeds in the three-sphere.

## Main results

* `FarFloer.Sutured.TautFlow.embedsInSphereThree_of_sphere`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [PreconnectedSpace N]
  {h : N → ℝ}

/-- A connected side in which spheres bound balls, with a sphere component of its edge, embeds in
the three-sphere and has connected edge. -/
theorem embedsInSphereThree_of_sphere (o : ManifoldOrientation (𝓡 3) N) (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hc : IsConnected {x | 0 ≤ h x}) {x₀ : N}
    (hx₀ : h x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {x | h x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    EmbedsInSphereThree o {x | 0 ≤ h x} ∧ HasConnectedEdges h := by
  have hcomp : ∀ x, 0 ≤ h x → connectedComponentIn {y | 0 ≤ h y} x = {y | 0 ≤ h y} := fun x hx =>
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hc.isPreconnected.subset_connectedComponentIn hx subset_rfl)
  obtain ⟨e₀⟩ := hh.nonempty_homeomorph_closedBall hb hx₀ hsph
  let e : {x // 0 ≤ h x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.setCongr (hcomp x₀ hx₀.ge).symm).trans e₀
  have hedge := hh.isPreconnected_zeros_of_homeomorph e
  refine ⟨?_, fun x hx => by
    rw [hcomp x hx, inter_eq_right.2 (show {y | h y = 0} ⊆ {y | 0 ≤ h y} from fun y hy => hy.ge)]
    exact hedge⟩
  obtain ⟨f₀⟩ := hsph
  have hzero : connectedComponentIn {x | h x = 0} x₀ = {x | h x = 0} :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hedge.subset_connectedComponentIn hx₀ subset_rfl)
  obtain ⟨δ₁, hδ₁, hlev⟩ := hh.exists_nearby_levels
  obtain ⟨δ₂, hδ₂, hshift⟩ := hh.exists_diffeomorph_sub
  set ε := min δ₁ δ₂
  have hε : 0 < ε := lt_min hδ₁ hδ₂
  obtain ⟨hhε, ⟨θ⟩, -⟩ := hlev ε hε.le (min_le_left _ _)
  obtain ⟨Ψ, hΨ⟩ := hshift ε hε.le (min_le_right _ _)
  -- the moved edge bounds a ball in the open side
  obtain ⟨Φ, hΦ, hΦ', htg, hrim, hball⟩ := hb univ (fun x => h x - ε) isOpen_univ
    hhε.contMDiff.contMDiffOn (fun x _ hx => hhε.regular x hx)
    (fun x hx => show 0 < h x by linarith [show h x - ε = 0 from hx.2])
    ⟨(Homeomorph.setCongr (show {x | x ∈ univ ∧ h x - ε = 0} = {x | h x - ε = 0} by simp)).trans
      (θ.symm.trans ((Homeomorph.setCongr hzero.symm).trans f₀))⟩
  have hsrc : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), s ⊆ Φ.target := fun s => htg ▸ subset_univ s
  set B := Φ.symm '' closedBall 0 1
  set B₀ := Φ.symm '' ball 0 1
  have hB : IsClosed B :=
    ((isCompact_closedBall _ _).image_of_continuousOn (Φ.continuousOn_symm.mono (hsrc _))).isClosed
  have hB₀ : IsOpen B₀ := Φ.symm.isOpen_image_of_subset_source isOpen_ball (hsrc _)
  have hB₀B : B₀ ⊆ B := image_mono ball_subset_closedBall
  have hlevel : ∀ x, h x = ε → x ∈ Φ.symm '' sphere 0 1 := fun x hx =>
    hrim.le ⟨mem_univ x, sub_eq_zero.2 hx⟩
  have hoff : ∀ x, h x ≠ ε → x ∈ B → x ∈ B₀ := fun x hx ⟨v, hv, hvx⟩ => by
    refine ⟨v, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun he => hx ?_), hvx⟩
    exact sub_eq_zero.1 (hrim.ge ⟨v, mem_sphere_zero_iff_norm.2 he, hvx⟩).2
  -- the centre lies above the moved edge
  set p := Φ.symm 0
  have hpB₀ : p ∈ B₀ := mem_image_of_mem _ (mem_ball_self one_pos)
  have hp : ε < h p := by
    have hpε : h p ≠ ε := fun he => by
      obtain ⟨v, hv, hvp⟩ := hlevel p he
      have := Φ.symm.injOn (hsrc univ (mem_univ v)) (hsrc univ (mem_univ (0 : EuclideanSpace ℝ _)))
        hvp
      simp [this] at hv
    refine (lt_or_gt_of_ne hpε).resolve_left fun hlt => ?_
    have hp0 : 0 < h p := hball (hB₀B hpB₀)
    obtain ⟨C, hC, hpC, hCle, z, hzC, hz⟩ :=
      (hlev (h p) hp0.le (hlt.le.trans (min_le_left _ _))).2.2 p hp0.le le_rfl
    have hsub : C ⊆ B₀ := hC.subset_left_of_subset_union hB₀ hB.isOpen_compl
      (disjoint_compl_right.mono_left hB₀B)
      (fun y hy => or_iff_not_imp_right.2 fun hyB =>
        hoff y ((hCle y hy).trans_lt hlt).ne (not_not.1 hyB)) ⟨p, hpC, hpB₀⟩
    exact (show 0 < h z from hball (hB₀B (hsub hzC))).ne' hz
  -- so the moved side lies in the closed ball
  have hW : IsPreconnected {x | 0 < h x - ε} := by
    have heq : {x | 0 < h x - ε} = Ψ.symm '' {x | 0 < h x} := by
      ext x
      exact ⟨fun hx => ⟨Ψ x, (hΨ x).1.2 hx, Ψ.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ =>
        (hΨ x).1.1 (by rw [← hyx, Ψ.apply_symm_apply]; exact hy)⟩
    rw [heq]
    exact (hh.isSimplyConnected_pos_of_homeomorph e).isPathConnected.isConnected.isPreconnected
      |>.image _ Ψ.symm.continuous.continuousOn
  have hWB : {x | 0 < h x - ε} ⊆ B₀ := hW.subset_left_of_subset_union hB₀ hB.isOpen_compl
    (disjoint_compl_right.mono_left hB₀B)
    (fun y (hy : 0 < h y - ε) => or_iff_not_imp_right.2 fun hyB =>
      hoff y (sub_pos.1 hy).ne' (not_not.1 hyB)) ⟨p, sub_pos.2 hp, hpB₀⟩
  have hsubB : {x | 0 ≤ h x - ε} ⊆ B := fun x hx => by
    rcases (show 0 ≤ h x - ε from hx).lt_or_eq with hlt | heq
    · exact hB₀B (hWB hlt)
    · exact image_mono sphere_subset_closedBall (hlevel x (sub_eq_zero.1 heq.symm))
  -- the chart, seen in the sphere
  set F := toSphereThree ∘ Φ
  have hBsrc : B ⊆ Φ.source := by
    rintro _ ⟨v, -, rfl⟩
    exact Φ.map_target (hsrc univ (mem_univ v))
  have hFd : ∀ x ∈ Φ.source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x := fun x hx =>
    (show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x from
      ⟨{ toPartialEquiv := Φ.toPartialEquiv
         open_source := Φ.open_source
         open_target := Φ.open_target
         contMDiffOn_toFun := hΦ
         contMDiffOn_invFun := hΦ' }, hx, fun _ _ => rfl⟩).comp (g := toSphereThree)
      (hg := isLocalDiffeomorphAt_toSphereThree _)
  have hBc : IsPreconnected B :=
    (convex_closedBall _ _).isPreconnected.image _ (Φ.continuousOn_symm.mono (hsrc _))
  obtain ⟨o', ho'⟩ : ∃ o' : ManifoldOrientation (𝓡 3) SphereThree,
      ∀ x ∈ B, PreservesOrientationAt o o' F x := by
    have hpB : p ∈ B := hB₀B hpB₀
    rcases preservesOrientationAt_or_neg (o := o) (o' := ManifoldOrientation.sphere 3)
        (bijective_differential (hFd p (hBsrc hpB)) (by simp)) with h' | h'
    all_goals
      exact ⟨_, fun x hx => PreservesOrientationAt.of_isPreconnected (f := F) hBc
        (fun y hy => (hFd y (hBsrc hy)).contMDiffAt.of_le (by simp))
        (fun y hy => bijective_differential (hFd y (hBsrc hy)) (by simp)) hpB h' hx⟩
  have hBemb : EmbedsInSphereThree o B := embedsInSphereThree_of_forall
    ((isCompact_closedBall _ _).image_of_continuousOn (Φ.continuousOn_symm.mono (hsrc _)))
    (fun u hu v hv he => Φ.injOn (hBsrc hu) (hBsrc hv) (toSphereThree_injective he))
    (fun x hx => hFd x (hBsrc hx)) ho'
  refine hBemb.comap Ψ.symm fun x (hx : 0 ≤ h x) => hsubB ?_
  show 0 ≤ h (Ψ.symm x) - ε
  rcases hx.lt_or_eq with hlt | heq
  · exact ((hΨ (Ψ.symm x)).1.1 (by rwa [Ψ.apply_symm_apply])).le
  · exact ((hΨ (Ψ.symm x)).2.1 (by rw [Ψ.apply_symm_apply]; exact heq.symm)).ge

end FarFloer.Sutured.TautFlow

end

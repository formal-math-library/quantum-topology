/-
An isotopy of the sphere made to fix the pole.
-/
import Canon.Lemmas.Diagram.SphereKit
import Canon.Lemmas.LowDimensionalTopology.Drawing.OuterSide
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# Following the pole

An isotopy of the sphere that carries one compact set of the plane to another and fixes a point
of the unbounded region of both carries the pole into the region of the pole, so it can be
corrected off the second set to fix the pole: its end is then a diffeomorphism of the plane that
keeps the orientation.

## Main results

* `LowDimensionalTopology.exists_planeDiffeo_of_sphereFamily`: the diffeomorphism of the plane.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Diagram

noncomputable section

namespace LowDimensionalTopology

/-- The unit sphere in three-space. -/
private abbrev UnitSphereTwo : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The pole of the stereographic projection. -/
private def pole : UnitSphereTwo := ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The pole has third coordinate one. -/
private theorem pole_apply_two : (pole : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp [pole]

/-- A point of the sphere of third coordinate one is the pole. -/
private theorem eq_pole {p : UnitSphereTwo} (h : (p : EuclideanSpace ℝ (Fin 3)) 2 = 1) :
    p = pole := by
  have hn := EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
  rw [Fin.sum_univ_three, mem_sphere_zero_iff_norm.1 p.2, h] at hn
  have h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
  have h1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
  ext i
  fin_cases i <;> simp [pole, h, h0, h1]

/-- An unbounded component of a complement reaches the pole on the sphere. -/
private theorem pole_mem_connectedComponentIn {K : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (h : UnboundedOff K x) :
    pole ∈ connectedComponentIn (toTwoSphere '' K)ᶜ (toTwoSphere x) := by
  set C := connectedComponentIn Kᶜ x
  have hx : x ∈ C := by
    refine mem_connectedComponentIn fun hx => h ?_
    rw [connectedComponentIn_eq_empty (by simpa using hx)]
    exact Bornology.isBounded_empty
  have hcl : pole ∈ closure (toTwoSphere '' C) := by
    by_contra hp
    refine h (((isClosed_closure (s := toTwoSphere '' C)).isCompact.image_of_continuousOn
      (f := fun p : UnitSphereTwo => twoSphereProj p) fun p hp' => ?_).isBounded.subset fun y hy =>
        ⟨toTwoSphere y, subset_closure ⟨y, hy, rfl⟩, twoSphereProj_toTwoSphere y⟩)
    have hp2 : (p : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun h2 => hp (eq_pole h2 ▸ hp')
    exact ((contDiffAt_twoSphereProj hp2).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  have hcon : IsPreconnected (insert pole (toTwoSphere '' C)) :=
    (isPreconnected_connectedComponentIn.image _
      contMDiff_toTwoSphere.continuous.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)
  refine hcon.subset_connectedComponentIn (mem_insert_of_mem _ ⟨x, hx, rfl⟩) ?_ (mem_insert _ _)
  rintro p (rfl | ⟨y, hy, rfl⟩) ⟨z, hz, he⟩
  · exact toTwoSphere_two_ne_one z (he ▸ pole_apply_two)
  · exact connectedComponentIn_subset _ _ hy (toTwoSphere_injective' he ▸ hz)

/-- **An isotopy of the sphere corrected to fix the pole.**  Let an isotopy of the sphere carry
`K` to the compact set `K'` and fix a point over a point `x` of the unbounded regions of both.
Then a diffeomorphism of the plane with positive Jacobian determinant at the origin agrees with
the end of the isotopy on `K`. -/
theorem exists_planeDiffeo_of_sphereFamily (Ψ : ℝ → UnitSphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphereTwo)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × UnitSphereTwo => Ψ p.1 p.2)
    (hΨ0 : Ψ 0 = Diffeomorph.refl _ _ _) {K K' : Set (EuclideanSpace ℝ (Fin 2))}
    (hK' : IsCompact K') (himg : Ψ 1 '' (toTwoSphere '' K) = toTwoSphere '' K')
    {x : EuclideanSpace ℝ (Fin 2)} (hfix : Ψ 1 (toTwoSphere x) = toTwoSphere x)
    (hx : UnboundedOff K x) (hx' : UnboundedOff K' x) :
    ∃ g h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ (∀ y, g (h y) = y) ∧ (∀ y, h (g y) = y) ∧
      0 < planeDet (fderiv ℝ g 0 (EuclideanSpace.single 0 1))
        (fderiv ℝ g 0 (EuclideanSpace.single 1 1)) ∧
      ∀ z ∈ K, toTwoSphere (g z) = Ψ 1 (toTwoSphere z) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have : LocallyConnectedSpace UnitSphereTwo :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  set L := toTwoSphere '' K'
  have hL : IsClosed L := (hK'.image contMDiff_toTwoSphere.continuous).isClosed
  set W := connectedComponentIn Lᶜ (toTwoSphere x)
  have hN : pole ∈ W := pole_mem_connectedComponentIn hx'
  -- the image of the pole
  have hΨN : Ψ 1 pole ∈ W := by
    have hxK : toTwoSphere x ∈ (toTwoSphere '' K)ᶜ :=
      connectedComponentIn_nonempty_iff.1 ⟨_, pole_mem_connectedComponentIn hx⟩
    have hsub : Ψ 1 '' connectedComponentIn (toTwoSphere '' K)ᶜ (toTwoSphere x) ⊆ W := by
      refine (isPreconnected_connectedComponentIn.image _
        (Ψ 1).continuous.continuousOn).subset_connectedComponentIn
          ⟨_, mem_connectedComponentIn hxK, hfix⟩ ?_
      rintro _ ⟨p, hp, rfl⟩ hpL
      rw [← himg] at hpL
      obtain ⟨q, hq, he⟩ := hpL
      exact connectedComponentIn_subset _ _ hp ((Ψ 1).injective he ▸ hq)
    exact hsub ⟨_, pole_mem_connectedComponentIn hx, rfl⟩
  obtain ⟨φ, hφ, hφW, -, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 2) (W := W) hL.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hΨN hN
  obtain ⟨Ω, hΩ, hΩ0, hΩ1⟩ := hφi.exists_family
  let Ξ : ℝ → UnitSphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphereTwo := fun s => (Ψ s).trans (Ω s)
  have hΞ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × UnitSphereTwo => Ξ p.1 p.2 :=
    hΩ.comp (contMDiff_fst.prodMk hΨ)
  have hΞ0 : Ξ 0 = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun p => by
    show Ω 0 (Ψ 0 p) = p
    rw [hΩ0, hΨ0]
    rfl
  have hΞN : Ξ 1 pole = pole := (hΩ1 _).trans hφ
  have hne : ∀ y, (Ξ 1 (toTwoSphere y) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun y h => by
    have h' := (Ξ 1).injective ((eq_pole h).trans hΞN.symm)
    exact toTwoSphere_two_ne_one y (h' ▸ pole_apply_two)
  have hne' : ∀ y, ((Ξ 1).symm (toTwoSphere y) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun y h => by
    have h' := congrArg (Ξ 1) (eq_pole h)
    rw [(Ξ 1).apply_symm_apply, hΞN] at h'
    exact toTwoSphere_two_ne_one y (h' ▸ pole_apply_two)
  refine ⟨fun y => twoSphereProj (Ξ 1 (toTwoSphere y)),
    fun y => twoSphereProj ((Ξ 1).symm (toTwoSphere y)), ?_, ?_, fun y => ?_, fun y => ?_,
    planeDet_fderiv_sphereFamily_pos hΞ hΞ0 1 0 (hne 0), fun z hz => ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun y => (contDiffAt_twoSphereProj (hne y)).comp
      (f := fun y => (Ξ 1 (toTwoSphere y) : EuclideanSpace ℝ (Fin 3))) y
      ((contDiff_coe_family_toTwoSphere hΞ).comp
        (contDiff_const.prodMk contDiff_id)).contDiffAt
  · exact contDiff_iff_contDiffAt.2 fun y => (contDiffAt_twoSphereProj (hne' y)).comp
      (f := fun y => ((Ξ 1).symm (toTwoSphere y) : EuclideanSpace ℝ (Fin 3))) y
      ((contMDiff_coe_sphere.comp
        ((Ξ 1).symm.contMDiff.comp contMDiff_toTwoSphere)).contDiff).contDiffAt
  · simp only [toTwoSphere_twoSphereProj _ (hne' y), (Ξ 1).apply_symm_apply,
      twoSphereProj_toTwoSphere]
  · simp only [toTwoSphere_twoSphereProj _ (hne y), (Ξ 1).symm_apply_apply,
      twoSphereProj_toTwoSphere]
  · rw [toTwoSphere_twoSphereProj _ (hne z)]
    show Ω 1 (Ψ 1 (toTwoSphere z)) = _
    rw [hΩ1, hφW]
    exact fun hW => connectedComponentIn_subset _ _ hW (himg ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩)

end LowDimensionalTopology

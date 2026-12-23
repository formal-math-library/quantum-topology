/-
Regular domains of the ball matched outside give surfaces that are topologically isotopic.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CorkExtension
import Canon.Lemmas.FloerApplications.HaydenSundberg.TopologicalIsotopy
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Manifold.Orientation.Euclidean

/-!
# Surfaces outside regular domains of the ball

Let `0 ≤ f` and `0 ≤ g` be regular domains in the open ball, simply connected, without second
homology and bounded by homology spheres.  If maps of the ball outside them are inverse to each
other, fixed on the sphere and smooth along the zero sets, then a set outside the first domain is
topologically isotopic rel boundary to its image.

## Main results

* `FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_of_domains`.
-/

open AlgebraicTopology Set Metric Function
open scoped Manifold ContDiff
open Manifold.BoundaryStatement (ChartsRestrict)

noncomputable section

namespace FarFloer.HaydenSundberg

open SimplyConnectedFour.Forms (H₂)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **Surfaces outside two domains matched by a map are topologically isotopic rel boundary.**
The domains are regular superlevel sets in the open ball, simply connected, without second
homology and bounded by homology spheres, and the map `Φ` with inverse `Ψ` matches the rest of the
ball, fixed on the sphere; the theorem of Freedman and Boyer extends it over the domains. -/
theorem topologicallyIsotopicRelBoundary_of_domains {f g : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0) (hg' : ∀ x, g x = 0 → fderiv ℝ g x ≠ 0)
    (hfB : {x | 0 ≤ f x} ⊆ ball 0 1) (hgB : {x | 0 ≤ g x} ⊆ ball 0 1)
    [SimplyConnectedSpace {x | 0 ≤ f x}] [Subsingleton (H₂ {x | 0 ≤ f x})]
    [SimplyConnectedSpace {x | 0 ≤ g x}] [Subsingleton (H₂ {x | 0 ≤ g x})]
    [ConnectedSpace {x | f x = 0}] [ConnectedSpace {x | g x = 0}]
    (hfM : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {x | f x = 0})))
    (hgM : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {x | g x = 0})))
    {Φ Ψ : E4 → E4}
    (hΦ : ContinuousOn Φ (closedBall 0 1 ∩ {x | f x ≤ 0}))
    (hΨ : ContinuousOn Ψ (closedBall 0 1 ∩ {x | g x ≤ 0}))
    (hΦA : MapsTo Φ (closedBall 0 1 ∩ {x | f x ≤ 0}) (closedBall 0 1 ∩ {x | g x ≤ 0}))
    (hΨB : MapsTo Ψ (closedBall 0 1 ∩ {x | g x ≤ 0}) (closedBall 0 1 ∩ {x | f x ≤ 0}))
    (hΨΦ : ∀ x ∈ closedBall 0 1 ∩ {x | f x ≤ 0}, Ψ (Φ x) = x)
    (hΦΨ : ∀ x ∈ closedBall 0 1 ∩ {x | g x ≤ 0}, Φ (Ψ x) = x)
    (hΦ0 : ∀ x, f x = 0 → g (Φ x) = 0 ∧ ContDiffAt ℝ ∞ Φ x)
    (hΨ0 : ∀ x, g x = 0 → f (Ψ x) = 0 ∧ ContDiffAt ℝ ∞ Ψ x)
    (hfix : ∀ x ∈ sphere (0 : E4) 1, Φ x = x)
    {S : Set E4} (hS : S ⊆ closedBall 0 1 ∩ {x | f x ≤ 0}) :
    Knot.TopologicallyIsotopicRelBoundary S (Φ '' S) := by
  -- the two manifolds with boundary
  have hreg : ∀ u : E4 → ℝ, (∀ x, u x = 0 → fderiv ℝ u x ≠ 0) → ∀ x, u x = 0 →
      Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x) := fun u hu x hx => by
    rw [mfderiv_eq_fderiv]
    exact LinearMap.surjective_of_ne_zero
      (f := (fderiv ℝ u x).toLinearMap) fun h => hu x hx (ContinuousLinearMap.coe_injective h)
  obtain ⟨_, _, hvX, hbX, hdX, hcX⟩ := Manifold.exists_manifold_superlevel (m := 3) (H := f)
    (K := {x | 0 ≤ f x}) hf.contMDiff (fun _ => Iff.rfl) (hreg f hf')
  obtain ⟨_, _, hvY, hbY, hdY, hcY⟩ := Manifold.exists_manifold_superlevel (m := 3) (H := g)
    (K := {x | 0 ≤ g x}) hg.contMDiff (fun _ => Iff.rfl) (hreg g hg')
  obtain ⟨cX, hrX, _⟩ := Manifold.BoundaryChart.boundaryManifold 4 ↥{x | 0 ≤ f x}
  obtain ⟨cY, hrY, _⟩ := Manifold.BoundaryChart.boundaryManifold 4 ↥{x | 0 ≤ g x}
  have : IsManifold (𝓡∂ 4) 1 ↥{x | 0 ≤ f x} := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 4) 1 ↥{x | 0 ≤ g x} := IsManifold.of_le (n := ∞) (by simp)
  have hcpt : ∀ u : E4 → ℝ, Continuous u → {x | 0 ≤ u x} ⊆ ball 0 1 →
      CompactSpace {x | 0 ≤ u x} := fun u hu hb =>
    isCompact_iff_compactSpace.1 ((isCompact_closedBall 0 1).of_isClosed_subset
      (isClosed_le continuous_const hu) (hb.trans ball_subset_closedBall))
  have := hcpt f hf.continuous hfB
  have := hcpt g hg.continuous hgB
  let oX : Manifold.Orientation (𝓡∂ 4) {x | 0 ≤ f x} :=
    (Manifold.Orientation.euclidean 4).comap Subtype.val (hvX.of_le (by simp)) hbX
  let oY : Manifold.Orientation (𝓡∂ 4) {x | 0 ≤ g x} :=
    (Manifold.Orientation.euclidean 4).comap Subtype.val (hvY.of_le (by simp)) hbY
  obtain ⟨oM, hoM⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 3) hrX oX
  obtain ⟨oN, hoN⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 3) hrY oY
  -- their boundaries are the zero sets
  have hmX : ∀ z : (𝓡∂ 4).boundary ↥{x | 0 ≤ f x}, f z.1.1 = 0 := fun z => hdX.subset z.2
  have hmY : ∀ z : (𝓡∂ 4).boundary ↥{x | 0 ≤ g x}, g z.1.1 = 0 := fun z => hdY.subset z.2
  let eM : {x | f x = 0} ≃ₜ (𝓡∂ 4).boundary ↥{x | 0 ≤ f x} :=
    { toFun := fun x => ⟨⟨x, x.2.ge⟩, hdX.symm.subset x.2⟩
      invFun := fun z => ⟨z.1.1, hmX z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eN : {x | g x = 0} ≃ₜ (𝓡∂ 4).boundary ↥{x | 0 ≤ g x} :=
    { toFun := fun x => ⟨⟨x, x.2.ge⟩, hdY.symm.subset x.2⟩
      invFun := fun z => ⟨z.1.1, hmY z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := eM.surjective.connectedSpace eM.continuous
  have := eN.surjective.connectedSpace eN.continuous
  have hM : Manifold3.IsIntegralHomologySphere (𝓡 3) ((𝓡∂ 4).boundary ↥{x | 0 ≤ f x}) :=
    ⟨finrank_euclideanSpace_fin, inferInstance, isCompact_iff_compactSpace.1
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := ↥{x | 0 ≤ f x}) (n := ∞)
        (by simp)).isCompact, inferInstance, inferInstance,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj _).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _)
          (Y := TopCat.of _) eM)).toLinearEquiv.symm.injective.subsingleton⟩
  have hN : Manifold3.IsIntegralHomologySphere (𝓡 3) ((𝓡∂ 4).boundary ↥{x | 0 ≤ g x}) :=
    ⟨finrank_euclideanSpace_fin, inferInstance, isCompact_iff_compactSpace.1
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := ↥{x | 0 ≤ g x}) (n := ∞)
        (by simp)).isCompact, inferInstance, inferInstance,
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj _).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _)
          (Y := TopCat.of _) eN)).toLinearEquiv.symm.injective.subsingleton⟩
  -- the matching of the boundaries is smooth
  let h₁ : (𝓡∂ 4).boundary ↥{x | 0 ≤ f x} → (𝓡∂ 4).boundary ↥{x | 0 ≤ g x} :=
    fun z => eN ⟨Φ z.1.1, (hΦ0 _ (hmX z)).1⟩
  let h₂ : (𝓡∂ 4).boundary ↥{x | 0 ≤ g x} → (𝓡∂ 4).boundary ↥{x | 0 ≤ f x} :=
    fun z => eM ⟨Ψ z.1.1, (hΨ0 _ (hmY z)).1⟩
  have hzX : ∀ x, f x = 0 → x ∈ closedBall 0 1 ∩ {x | f x ≤ 0} := fun x hx =>
    ⟨ball_subset_closedBall (hfB hx.ge), hx.le⟩
  have hzY : ∀ x, g x = 0 → x ∈ closedBall 0 1 ∩ {x | g x ≤ 0} := fun x hx =>
    ⟨ball_subset_closedBall (hgB hx.ge), hx.le⟩
  have hiX : ContMDiff (𝓡 3) (𝓡 4) ∞
      fun z : (𝓡∂ 4).boundary ↥{x | 0 ≤ f x} => z.1.1 :=
    hvX.comp (Manifold.BoundaryChart.contMDiff_subtypeVal (n := 4) cX hrX)
  have hiY : ContMDiff (𝓡 3) (𝓡 4) ∞
      fun z : (𝓡∂ 4).boundary ↥{x | 0 ≤ g x} => z.1.1 :=
    hvY.comp (Manifold.BoundaryChart.contMDiff_subtypeVal (n := 4) cY hrY)
  have hsm₁ : ContMDiff (𝓡 3) (𝓡 3) ∞ h₁ := fun z =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 3) hrY).2
      ((hcY 3 _ (fun w => (h₁ w).1) fun w =>
        show ContMDiffAt (𝓡 3) (𝓡 4) ∞ (Φ ∘ fun v => v.1.1) w from
          (hΦ0 _ (hmX w)).2.contMDiffAt.comp w (hiX w)) z)
  have hsm₂ : ContMDiff (𝓡 3) (𝓡 3) ∞ h₂ := fun z =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 3) hrX).2
      ((hcX 3 _ (fun w => (h₂ w).1) fun w =>
        show ContMDiffAt (𝓡 3) (𝓡 4) ∞ (Ψ ∘ fun v => v.1.1) w from
          (hΨ0 _ (hmY w)).2.contMDiffAt.comp w (hiY w)) z)
  let h : (𝓡∂ 4).boundary ↥{x | 0 ≤ f x} ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (𝓡∂ 4).boundary ↥{x | 0 ≤ g x} :=
    { toFun := h₁
      invFun := h₂
      left_inv := fun z => Subtype.ext (Subtype.ext (hΨΦ _ (hzX _ (hmX z))))
      right_inv := fun z => Subtype.ext (Subtype.ext (hΦΨ _ (hzY _ (hmY z))))
      contMDiff_toFun := hsm₁
      contMDiff_invFun := hsm₂ }
  -- the ball less the interiors
  let A : Set (closedBall (0 : E4) 1) := {x | f x ≤ 0}
  let B : Set (closedBall (0 : E4) 1) := {x | g x ≤ 0}
  let φ : A ≃ₜ B :=
    { toFun := fun x => ⟨⟨Φ x.1.1, (hΦA ⟨x.1.2, x.2⟩).1⟩, (hΦA ⟨x.1.2, x.2⟩).2⟩
      invFun := fun x => ⟨⟨Ψ x.1.1, (hΨB ⟨x.1.2, x.2⟩).1⟩, (hΨB ⟨x.1.2, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (hΨΦ _ ⟨x.1.2, x.2⟩))
      right_inv := fun x => Subtype.ext (Subtype.ext (hΦΨ _ ⟨x.1.2, x.2⟩))
      continuous_toFun := ((hΦ.comp_continuous (by fun_prop) fun x : A =>
        ⟨x.1.2, x.2⟩).subtype_mk _).subtype_mk _
      continuous_invFun := ((hΨ.comp_continuous (by fun_prop) fun x : B =>
        ⟨x.1.2, x.2⟩).subtype_mk _).subtype_mk _ }
  have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hB : IsClosed B := isClosed_le (by fun_prop) continuous_const
  let eX : {x | 0 ≤ f x} → closedBall (0 : E4) 1 := inclusion (hfB.trans ball_subset_closedBall)
  let eY : {x | 0 ≤ g x} → closedBall (0 : E4) 1 := inclusion (hgB.trans ball_subset_closedBall)
  obtain ⟨F, hF, -⟩ := exists_homeomorph_extending_of_diffeomorph (h := h) hoM hoN hM hN
    (eX := eX) (eY := eY) (continuous_inclusion _) (inclusion_injective _)
    (continuous_inclusion _) (inclusion_injective _) hA hB
    (eq_univ_of_forall fun x => (le_total 0 (f x.1)).imp (fun hx => ⟨⟨x.1, hx⟩, rfl⟩) id)
    (eq_univ_of_forall fun x => (le_total 0 (g x.1)).imp (fun hx => ⟨⟨x.1, hx⟩, rfl⟩) id)
    (fun x => by
      rw [Subtype.range_coe]
      exact ⟨fun hx => hdX.symm.subset (le_antisymm hx x.2), fun hx => (hdX.subset hx).le⟩)
    (fun y => by
      rw [Subtype.range_coe]
      exact ⟨fun hy => hdY.symm.subset (le_antisymm hy y.2), fun hy => (hdY.subset hy).le⟩)
    φ fun _ _ => rfl
  refine topologicallyIsotopicRelBoundary_iff_exists_homeomorph.2
    ⟨fun x hx => (hS hx).1, image_subset_iff.2 fun x hx => (hΦA (hS hx)).1, F, fun x hx => ?_, ?_⟩
  · have hfx : f x.1 ≤ 0 := le_of_not_gt fun h0 => (mem_ball_zero_iff.1 (hfB h0.le)).ne hx
    exact Subtype.ext ((congrArg Subtype.val (hF ⟨x, hfx⟩)).trans
      (hfix _ (mem_sphere_zero_iff_norm.2 hx)))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, (congrArg Subtype.val (hF ⟨x, (hS hx).2⟩)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, (hS hx).1⟩, hx, congrArg Subtype.val (hF ⟨⟨x, (hS hx).1⟩, (hS hx).2⟩)⟩

end FarFloer.HaydenSundberg

end

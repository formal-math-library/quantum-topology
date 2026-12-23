/-
Diffeomorphisms of space acting on a bordism through a chart.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.DGGPR.Proofs.Spanning.Finger.Move
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.Surface.MotionStep

/-!
# Diffeomorphisms of space acting through a chart

A diffeomorphism of space that preserves orientation and is the identity outside a compact subset
of the domain of a positive chart of a bordism acts on the bordism as an equivalence; the images
of figures in the chart move with it and what avoids the compact set stays.

## Main results

* `DGGPR.exists_chartDiffeo`, `DGGPR.Spanning.map_sup_figureImage`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR

variable {M N : ClosedOrientedManifold 2} {B : BordismB M N} {χ : ℝ × ℝ × ℝ → B.carrier}
  {U : Set (ℝ × ℝ × ℝ)}

/-- A positive chart has inner points as values and is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_chart (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ p ∧
      χ p ∈ (𝓡∂ (2 + 1)).interior B.carrier := by
  obtain ⟨A, hA, -⟩ := hpos p hp
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p : ℝ × ℝ × ℝ → _) = A :=
    funext fun v => (hA v).symm
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (e ▸ A.bijective), ?_⟩
  · filter_upwards [hU.mem_nhds hp] with q hq using hχ.contMDiffAt (hU.mem_nhds hq)
  · exact MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      ((hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) (e ▸ A.surjective)
      BoundarylessManifold.isInteriorPoint

/-- **A diffeomorphism of space through a chart.** -/
theorem exists_chartDiffeo (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    (φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (hdet : ∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
      (fderiv ℝ φ x (0, 0, 1)))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hfix : ∀ x ∉ K, φ x = x) :
    ∃ H : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv B B H ∧ (∀ p ∈ U, H (χ p) = χ (φ p)) ∧
        (∀ p ∈ U, φ p ∈ U) ∧ ∀ x ∉ χ '' K, H x = x := by
  have hfix' : ∀ x ∉ K, φ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx, φ.symm_apply_apply]
  have hmaps : ∀ (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), Function.Injective g → (∀ x ∉ K, g x = x) →
      ∀ p ∈ U, g p ∈ U := fun g hg hgfix p hp => by
    by_cases h : p ∈ K
    · exact hKU (by by_contra hn; exact hn (by rwa [hg (hgfix _ hn)]))
    · rwa [hgfix p h]
  have hcl : IsClosed (χ '' K) :=
    (hK.image_of_continuousOn (hχ.continuousOn.mono hKU)).isClosed
  have hsmooth : ∀ (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ g → Function.Injective g →
      (∀ x ∉ K, g x = x) →
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (relativeMap χ (fun p => χ (g p)) U) := by
    intro g hgs hgi hgfix y
    by_cases hy : y ∈ χ '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      have hl := (isLocalDiffeomorphAt_chart hU hχ hpos (hKU hx)).1
      have hlx : hl.localInverse (χ x) = x :=
        hl.localInverse_left_inv hl.localInverse_mem_target
      have h1 : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
          (fun y => χ (g (hl.localInverse y))) (χ x) := by
        refine ContMDiffAt.comp (χ x) (g := χ) ?_ (hgs.contMDiff.contMDiffAt.comp _
          hl.localInverse_contMDiffAt)
        show ContMDiffAt _ _ _ χ (g (hl.localInverse (χ x)))
        rw [hlx]
        exact hχ.contMDiffAt (hU.mem_nhds (hmaps g hgi hgfix x (hKU hx)))
      refine h1.congr_of_eventuallyEq ?_
      have hmem : ∀ᶠ y in 𝓝 (χ x), hl.localInverse y ∈ U := by
        have hc : Tendsto hl.localInverse (𝓝 (χ x)) (𝓝 (hl.localInverse (χ x))) :=
          hl.localInverse_contMDiffAt.continuousAt
        rw [hlx] at hc
        exact hc (hU.mem_nhds (hKU hx))
      filter_upwards [hmem, hl.localInverse_eventuallyEq_right] with y hy1 hy2
      conv_lhs => rw [← show χ (hl.localInverse y) = y from hy2]
      exact relativeMap_apply hinj hy1
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
      exact relativeMap_eq_self (fun p _ hp => by rw [hgfix p hp]) hz
  have hinv : ∀ (g g' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), Function.Injective g → (∀ x ∉ K, g x = x) →
      (∀ x ∉ K, g' x = x) → (∀ x, g' (g x) = x) → ∀ y,
        relativeMap χ (fun p => χ (g' p)) U (relativeMap χ (fun p => χ (g p)) U y) = y := by
    intro g g' hgi hg hg' hgg y
    by_cases hy : y ∈ χ '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [relativeMap_apply hinj hx, relativeMap_apply hinj (hmaps g hgi hg x hx), hgg]
    · have hy' : y ∉ χ '' K := fun h => hy (image_mono hKU h)
      rw [relativeMap_eq_self (fun p _ hp => by rw [hg p hp]) hy',
        relativeMap_eq_self (fun p _ hp => by rw [hg' p hp]) hy']
  let H : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier :=
    { toFun := relativeMap χ (fun p => χ (φ p)) U
      invFun := relativeMap χ (fun p => χ (φ.symm p)) U
      left_inv := hinv φ φ.symm φ.injective hfix hfix' φ.symm_apply_apply
      right_inv := hinv φ.symm φ φ.symm.injective hfix' hfix φ.apply_symm_apply
      contMDiff_toFun := hsmooth φ φ.contMDiff.contDiff φ.injective hfix
      contMDiff_invFun := hsmooth φ.symm φ.symm.contMDiff.contDiff φ.symm.injective hfix' }
  have hout : ∀ x ∉ χ '' K, H x = x := fun x hx =>
    relativeMap_eq_self (Θ := fun p => χ (φ p)) (fun p _ hp => by rw [hfix p hp]) hx
  have happ : ∀ p ∈ U, H (χ p) = χ (φ p) := fun p hp =>
    relativeMap_apply (Θ := fun p => χ (φ p)) hinj hp
  have hmd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p := fun p hp =>
    (hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hor : B.orientation.Preserves B.orientation H := by
    intro y
    by_cases hy : y ∈ χ '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      have hxU := hKU hx
      have e : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          B.orientation (H ∘ χ) x :=
        (Manifold.Orientation.PreservesAt.comp (hpos _ (hmaps φ φ.injective hfix x hxU))
          (preservesAt_space_of_det3_pos (hdet x)) (hmd _ (hmaps φ φ.injective hfix x hxU))
          (φ.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (eventually_of_mem (hU.mem_nhds hxU) fun p hp => (happ p hp).symm)
      exact Manifold.Orientation.PreservesAt.of_comp_right (hpos x hxU) e
        (H.contMDiff.mdifferentiableAt (by simp)) (hmd x hxU)
    · exact (B.orientation.preservesAt_id y).congr_of_eventuallyEq
        (eventually_of_mem (hcl.isOpen_compl.mem_nhds hy) fun z hz => (hout z hz).symm)
  refine ⟨H, isBordismEquiv_of_eq_off H hor (hK.image_of_continuousOn (hχ.continuousOn.mono hKU))
    ?_ hout, happ, hmaps φ φ.injective hfix, hout⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (isLocalDiffeomorphAt_chart hU hχ hpos (hKU hp)).2

namespace Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- An equivalence acting through a chart moves the images of figures and fixes what is away. -/
theorem map_sup_figureImage (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : Differentiable ℝ φ) (hφU : ∀ p ∈ U, φ p ∈ U)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (H : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier) (hH : ∀ p ∈ U, H (χ p) = χ (φ p))
    (hout : ∀ x ∉ χ '' K, H x = x) (rest : BordismFigure C B.carrier)
    (h₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' K) (h₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' K) (T : Figure C)
    (hT₁ : ∀ z ∈ T.1, z.1 ∈ U) (hT₂ : ∀ w ∈ T.2, ∀ q, w.1 q ∈ U) :
    (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ T).map H =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (T.map φ) := by
  have hcl : IsClosed (χ '' K) :=
    (hK.image_of_continuousOn (hχ.continuousOn.mono hKU)).isClosed
  have hmd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p := fun p hp =>
    (hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [BordismFigure.map_sup]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · refine (BordismFigure.map_congr (g := id)
      (fun z hz => eventually_of_mem (hcl.isOpen_compl.mem_nhds (h₁ z hz)) fun x hx => hout x hx)
      fun w hw q => hout _ (h₂ w hw q)).trans ?_
    refine Prod.ext ?_ (image_id' _)
    conv_rhs => rw [← image_id' rest.1]
    exact image_congr fun z _ => by simp only [mfderiv_id]; rfl
  · refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
    · show (fun z => _) '' (pushPoint χ '' T.1) = pushPoint χ '' ((fun z => _) '' T.1)
      rw [image_image, image_image]
      refine image_congr fun z hz => ?_
      have hz' := hT₁ z hz
      refine (map_pushPoint z (H.contMDiff.mdifferentiableAt (by simp)) (hmd _ hz')).trans ?_
      have e : (H ∘ χ) =ᶠ[𝓝 z.1] (χ ∘ φ) :=
        eventually_of_mem (hU.mem_nhds hz') fun p hp => hH p hp
      unfold pushPoint
      have e' : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (χ ∘ φ) z.1 =
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (φ z.1)).comp (fderiv ℝ φ z.1) := by
        rw [mfderiv_comp z.1 (hmd _ (hφU _ hz')) (hφ z.1).mdifferentiableAt, mfderiv_eq_fderiv]
        rfl
      exact figurePoint_ext e.self_of_nhds
        (congrArg (fun L => L z.2.1) (e.mfderiv_eq.trans e'))
        (congrArg (fun L => L z.2.2.1) (e.mfderiv_eq.trans e')) _
    · rintro ⟨w', ⟨w₀, hw₀, he, hs⟩, rfl⟩
      refine ⟨_, mem_image_of_mem _ hw₀, he, ?_⟩
      have := hs.comp_left H
      rwa [show (H ∘ χ ∘ w₀.1 : unitSquare → B.carrier) = χ ∘ φ ∘ w₀.1 from
        funext fun q => hH _ (hT₂ _ hw₀ q)] at this
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, he, ρ, hρ, hb⟩
      refine ⟨(χ ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, he, ρ, fun _ => rfl, hb⟩,
        Prod.ext (funext fun q => ?_) rfl⟩
      exact (hH _ (hT₂ _ hw₀ _)).trans (hρ q).symm

end Spanning

end DGGPR

end

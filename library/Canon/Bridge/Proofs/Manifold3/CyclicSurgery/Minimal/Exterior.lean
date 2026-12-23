/-
The exterior of a smooth tube in a closed 3-manifold, and surfaces that meet the tube in discs.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular

/-!
# Exteriors of smooth tubes and capped surfaces

For the minimality of a slope with cyclic filling the filling is a closed manifold with a smooth
tube, and the manifold itself is the outside of the open tube. A surface of the filling that meets
the tube in meridian discs only leaves a smooth two-sided surface in the manifold, and a smooth
function on the inside of the manifold moves to the filling.

## Main definitions

* `Manifold3.CyclicSurgery.IsTubeExterior`: a manifold with boundary smoothly included as the
  outside of the open tube.
* `Manifold3.CyclicSurgery.IsCapped`: a set meets the tube up to a radius in the discs over given
  points of the core.

## Main results

* `Manifold3.CyclicSurgery.isSmoothTwoSidedSurface_spaceHalfCharts_iff`
* `Manifold3.CyclicSurgery.IsTubeExterior.exists_push`: functions move from the inside out.
* `Manifold3.CyclicSurgery.IsTubeExterior.isSmoothTwoSidedSurface_preimage`: a capped surface
  leaves a surface.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

open Canon

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]

/-- Smooth two-sided surfaces in the charts over half-space, read in the charts in space. -/
theorem isSmoothTwoSidedSurface_spaceHalfCharts_iff [IsManifold (𝓡 3) ∞ W] {S : Set W} :
    letI := spaceHalfCharts W
    haveI := isManifold_spaceHalfCharts W
    IsSmoothTwoSidedSurface S ↔ IsClosed S ∧ ∃ (U : Set W) (f : W → ℝ), IsOpen U ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧ S = {x ∈ U | f x = 0} ∧
      ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
  let := spaceHalfCharts W
  have := isManifold_spaceHalfCharts W
  refine and_congr_right fun _ => exists_congr fun U => exists_congr fun f =>
    and_congr_right fun hU => ?_
  constructor
  · rintro ⟨hf, hS, hreg⟩
    have hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U :=
      hf.comp (contMDiff_id_to_halfSpace _ _).contMDiffOn fun _ h => h
    refine ⟨hf', hS, fun x hx => ?_⟩
    obtain ⟨v, -, hv⟩ := hreg x hx
    obtain ⟨u, rfl⟩ := ((isLocalDiffeomorph_id_spaceHalfCharts W).mfderivToContinuousLinearEquiv
      (by simp) x).surjective v
    refine ⟨u, fun h => hv ?_⟩
    rw [← h]
    exact (mfderiv_spaceHalfCharts_apply hU hf' (hS ▸ hx : x ∈ {y ∈ U | f y = 0}).1 u).symm
  · rintro ⟨hf, hS, hreg⟩
    refine ⟨contMDiffOn_spaceHalfCharts hf, hS, fun x hx => ?_⟩
    obtain ⟨v, hv⟩ := hreg x hx
    exact ⟨_, fun hb => absurd hb (by simp [boundary_halfSpaceChartedSpace (𝓡 3)
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]),
      fun h0 => hv ((mfderiv_spaceHalfCharts_apply hU hf (hS ▸ hx : x ∈ {y ∈ U | f y = 0}).1
        v).trans h0)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- `j` includes a manifold with boundary smoothly as the outside of the open unit tube of `ν`,
with its boundary on the torus. -/
structure IsTubeExterior (j : C(M, W)) (ν : Circle × ℂ → W) : Prop where
  isEmbedding : IsEmbedding j
  isOpenEmbedding : IsOpenEmbedding ν
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν
  range_eq : range j = (ν '' (univ ×ˢ ball 0 1))ᶜ
  contMDiff_incl : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j
  contMDiffOn_inverse : ∀ r : W → M, (∀ x, r (j x) = x) →
    ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r (range j)
  boundary_eq : (𝓡∂ 3).boundary M = j ⁻¹' (ν '' (univ ×ˢ sphere 0 1))

/-- Up to the radius `ρ` the set meets the tube in the discs over the points of `Z`. -/
def IsCapped (ν : Circle × ℂ → W) (A : Set W) (Z : Set Circle) (ρ : ℝ) : Prop :=
  ∀ z w, ‖w‖ < ρ → (ν (z, w) ∈ A ↔ z ∈ Z)

variable {j : C(M, W)} {ν : Circle × ℂ → W}

namespace IsTubeExterior

variable (h : IsTubeExterior j ν)
include h

/-- A point of the tube is outside the open tube when its radius is at least one. -/
theorem tube_mem_range_iff (z : Circle) (w : ℂ) : ν (z, w) ∈ range j ↔ 1 ≤ ‖w‖ := by
  rw [h.range_eq, mem_compl_iff, h.isOpenEmbedding.injective.mem_set_image]
  simp

/-- A point of the manifold is on the boundary exactly when it lies in the closed tube. -/
theorem mem_boundary_iff (x : M) :
    x ∈ (𝓡∂ 3).boundary M ↔ j x ∈ ν '' (univ ×ˢ closedBall 0 1) := by
  rw [h.boundary_eq, mem_preimage]
  refine ⟨fun hx => image_mono (Set.prod_mono Subset.rfl sphere_subset_closedBall) hx, ?_⟩
  rintro ⟨⟨z, w⟩, ⟨-, hw⟩, hx⟩
  refine ⟨(z, w), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (le_antisymm ?_ ?_)⟩, hx⟩
  · exact mem_closedBall_zero_iff.1 hw
  · exact (h.tube_mem_range_iff z w).1 (hx ▸ mem_range_self x)

/-- The inside goes onto the outside of the closed tube. -/
theorem image_interior :
    j '' (𝓡∂ 3).interior M = (ν '' (univ ×ˢ closedBall 0 1))ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ hy
    exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary hx ((h.mem_boundary_iff x).2 hy)
  · intro hy
    obtain ⟨x, rfl⟩ : y ∈ range j := by
      rw [h.range_eq]
      exact fun hy' => hy (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hy')
    refine ⟨x, ?_, rfl⟩
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => hy ((h.mem_boundary_iff x).1 hb)

/-- Open sets of the inside go to open sets. -/
theorem isOpen_image [T2Space W] {O : Set M} (hO : IsOpen O) (hOi : O ⊆ (𝓡∂ 3).interior M) :
    IsOpen (j '' O) := by
  obtain ⟨V, hV, rfl⟩ := h.isEmbedding.isInducing.isOpen_iff.1 hO
  have hT : IsClosed (ν '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image h.isOpenEmbedding.continuous).isClosed
  suffices j '' (j ⁻¹' V) = V ∩ (ν '' (univ ×ˢ closedBall (0 : ℂ) 1))ᶜ by
    rw [this]
    exact hV.inter hT.isOpen_compl
  rw [← h.image_interior]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, hOi hx, rfl⟩
  · rintro ⟨hy, x, -, rfl⟩
    exact ⟨x, hy, rfl⟩

/-- A function on the inside moves out with its differential. -/
theorem exists_push [T2Space W] [Nonempty M] {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M) {F : M → ℝ} (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F O) :
    ∃ G : W → ℝ, (∀ x, G (j x) = F x) ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G (j '' O) ∧
      ∀ x ∈ O, ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x v ≠ (0 : ℝ) →
        ∃ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (j x) u ≠ (0 : ℝ) := by
  set r := invFun j
  have hr : ∀ x, r (j x) = x := leftInverse_invFun h.isEmbedding.injective
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F ∘ r) (j '' O) :=
    hF.comp ((h.contMDiffOn_inverse r hr).mono (image_subset_range _ _)) (by
      rintro _ ⟨x, hx, rfl⟩
      rwa [mem_preimage, hr])
  refine ⟨F ∘ r, fun x => congrArg F (hr x), hG, fun x hx v hv => ?_⟩
  refine ⟨mfderiv (𝓡∂ 3) (𝓡 3) j x v, ?_⟩
  have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F ∘ r) (j x) :=
    (hG.contMDiffAt ((h.isOpen_image hO hOi).mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp x hGd ((h.contMDiff_incl x).mdifferentiableAt (by simp))
  rw [show (F ∘ r) ∘ j = F from funext fun y => congrArg F (hr y)] at hc
  rw [hc] at hv
  exact hv

/-- A capped surface of the filling leaves a smooth two-sided surface in the manifold. -/
theorem isSmoothTwoSidedSurface_preimage [IsManifold (𝓡 3) ∞ W] [IsManifold (𝓡∂ 3) ∞ M]
    [T2Space W] {A : Set W} {Z : Set Circle} {ρ : ℝ}
    (hA : letI := spaceHalfCharts W; haveI := isManifold_spaceHalfCharts W
      IsSmoothTwoSidedSurface A)
    (hc : IsCapped ν A Z ρ) (hρ : 1 < ρ) : IsSmoothTwoSidedSurface (j ⁻¹' A) := by
  obtain ⟨hAc, U, f, hU, hf, hAU, hreg⟩ := isSmoothTwoSidedSurface_spaceHalfCharts_iff.1 hA
  refine ⟨hAc.preimage j.continuous, j ⁻¹' U, f ∘ j, hU.preimage j.continuous,
    hf.comp h.contMDiff_incl.contMDiffOn fun _ hx => hx, ?_, fun x hx => ?_⟩
  · rw [hAU]
    rfl
  have hxU : j x ∈ U := (hAU ▸ hx : j x ∈ {y ∈ U | f y = 0}).1
  have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (j x) :=
    (hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt (𝓡∂ 3) (𝓡 3) j x :=
    (h.contMDiff_incl x).mdifferentiableAt (by simp)
  have hne : Nonempty M := ⟨x⟩
  set r := invFun j
  have hr : ∀ y, r (j y) = y := leftInverse_invFun h.isEmbedding.injective
  have hrs := h.contMDiffOn_inverse r hr
  by_cases hb : x ∈ (𝓡∂ 3).boundary M
  · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hzw⟩ := (h.mem_boundary_iff x).1 hb
    have hw1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw)
      ((h.tube_mem_range_iff z w).1 (hzw ▸ mem_range_self x))
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have hz : Circle.exp θ ∈ Z := (hc _ w (by rw [hw1]; exact hρ)).1 (by rw [hzw]; exact hx)
    -- the tube in coordinates on the core
    set N : ℝ × ℂ → W := fun q => ν (Circle.exp q.1, q.2)
    have hN : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ N (θ, w) :=
      IsLocalDiffeomorphAt.comp (𝓡 3) W
        ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) θ).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph w))
        (h.isLocalDiffeomorph _)
    have hNx : N (θ, w) = j x := hzw
    obtain ⟨u₀, hu₀⟩ := hreg (j x) hx
    set g : ℝ × ℂ → ℝ := f ∘ N
    have hgd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) g (θ, w) :=
      (hNx ▸ hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (N (θ, w))).comp (θ, w)
        (hN.contMDiffAt.mdifferentiableAt (by simp))
    obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ × ℂ, (hN.mfderivToContinuousLinearEquiv (by simp)) u₁ = u₀ :=
      (hN.mfderivToContinuousLinearEquiv (by simp)).surjective u₀
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      mdifferentiableAt_iff_differentiableAt] at hgd
    have hdg : fderiv ℝ g (θ, w) u₁ ≠ 0 := by
      intro h0
      apply hu₀
      have hcomp := mfderiv_comp (θ, w) (hNx ▸ hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (N (θ, w)))
        (hN.contMDiffAt.mdifferentiableAt (by simp))
      have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) g (θ, w) u₁ = (0 : ℝ) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
        exact h0
      rw [show g = f ∘ N from rfl, hcomp] at h1
      rw [← hu₁, ← hNx]
      exact h1
    -- the discs of the caps are zeros
    have hvert : ∀ v : ℂ, fderiv ℝ g (θ, w) (0, v) = 0 := by
      intro v
      have hline : HasDerivAt (fun s : ℝ => (θ, w + s • v)) ((0 : ℝ), v) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) θ).prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w)
      have hd := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hgd.hasFDerivAt hline (by simp)
      refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖w + s • v‖ < ρ :=
        ((by fun_prop : Continuous fun s : ℝ => ‖w + s • v‖).tendsto 0).eventually_lt_const
          (by simp [hw1, hρ])
      filter_upwards [hev] with s hs
      exact (hAU ▸ (hc _ _ hs).2 hz : ν (Circle.exp θ, w + s • v) ∈ {y ∈ U | f y = 0}).2
    have hcore : fderiv ℝ g (θ, w) (1, 0) ≠ 0 := by
      intro h0
      refine hdg ?_
      rw [show u₁ = u₁.1 • ((1 : ℝ), (0 : ℂ)) + (0, u₁.2) by ext <;> simp, map_add, map_smul, h0,
        hvert]
      simp
    -- the curve along the core stays in the boundary
    set γ : EuclideanSpace ℝ (Fin 2) → ℝ × ℂ := fun q => (θ + q 0, w)
    have hγ : ∀ q, N (γ q) ∈ range j := fun q =>
      (h.tube_mem_range_iff _ _).2 hw1.ge
    have hγs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ fun q => N (γ q) := by
      have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
          fun q : EuclideanSpace ℝ (Fin 2) => (Circle.exp (θ + q 0), w) :=
        (contMDiff_circleExp.comp ((contDiff_const.add
          (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).contDiff).contMDiff)).prodMk contMDiff_const
      exact h.isLocalDiffeomorph.contMDiff.comp h1
    set φ : EuclideanSpace ℝ (Fin 2) → M := fun q => r (N (γ q))
    have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) ∞ φ :=
      hrs.comp_contMDiff hγs hγ
    have hjφ : ∀ q, j (φ q) = N (γ q) := fun q => by
      obtain ⟨y, hy⟩ := hγ q
      simp only [φ, ← hy, hr]
    have hφ0 : φ 0 = x := h.isEmbedding.injective (by rw [hjφ]; simpa [γ] using hNx)
    have hφb : ∀ q, φ q ∈ (𝓡∂ 3).boundary M := fun q => (h.mem_boundary_iff _).2
      (by rw [hjφ]; exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 hw1.le⟩, rfl⟩)
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    refine ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) φ 0 e₀, fun _ =>
      mfderiv_apply_zero_of_eventually_mem_boundary ((hφ 0).mdifferentiableAt (by simp))
        (Eventually.of_forall hφb) e₀, fun h0 => hcore ?_⟩
    have hc1 := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2))
      (g := f ∘ j) (f := φ)
      ((hφ0.symm ▸ hfd.comp x hjd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (f ∘ j) (φ 0)))
      ((hφ 0).mdifferentiableAt (by simp))
    rw [show (f ∘ j) ∘ φ = g ∘ γ from funext fun q => congrArg f (hjφ q), mfderiv_eq_fderiv] at hc1
    have hγd : HasFDerivAt γ
        ((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).prod (0 : _ →L[ℝ] ℂ)) 0 :=
      ((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt.const_add θ).prodMk
        (hasFDerivAt_const w 0)
    have hγ0 : γ 0 = (θ, w) := by simp [γ]
    have hgd' : HasFDerivAt g (fderiv ℝ g (θ, w)) (γ 0) := hγ0 ▸ hgd.hasFDerivAt
    rw [(hgd'.comp 0 hγd).fderiv] at hc1
    have := DFunLike.congr_fun hc1 e₀
    rw [hφ0] at this
    simp [e₀] at this
    exact this.trans h0
  · have hxi : x ∈ (𝓡∂ 3).interior M := by
      rwa [← ModelWithCorners.compl_boundary]
    obtain ⟨u, hu⟩ := hreg (j x) hx
    have hO : j '' (𝓡∂ 3).interior M ∈ 𝓝 (j x) :=
      (h.isOpen_image ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)) subset_rfl).mem_nhds ⟨x, hxi, rfl⟩
    have hrd : MDifferentiableAt (𝓡 3) (𝓡∂ 3) r (j x) :=
      ((hrs.mono (image_subset_range _ _)).contMDiffAt hO).mdifferentiableAt (by simp)
    refine ⟨mfderiv (𝓡 3) (𝓡∂ 3) r (j x) u, fun hb' => absurd hb' hb, fun h0 => hu ?_⟩
    have hev : f =ᶠ[𝓝 (j x)] (f ∘ j) ∘ r := by
      filter_upwards [hO] with y hy
      obtain ⟨y, -, rfl⟩ := hy
      simp [hr]
    rw [hev.mfderiv_eq, mfderiv_comp (j x)
      ((hr x).symm ▸ hfd.comp x hjd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (f ∘ j) (r (j x))) hrd,
      hr x]
    exact h0

end IsTubeExterior

end Manifold3.CyclicSurgery

end

/-
Thickened discs read on the plane, and the pairs of points near their rims.
-/
import Canon.Lemmas.DiscEmbedding.Dual.GenericFamily
import Canon.Lemmas.Manifold.TubeIntersection.Generic

/-!
# Thickened discs read on the plane

The open disc is the plane, so a thickening gives a tube of `f ∘ univUnitBall` whose map is a
local diffeomorphism, also after a rescaling of the fibres.  A coincidence which cannot happen
over the rim happens only over a smaller disc once the fibre parameters are small.

## Main results

* `DiscEmbedding.isLocalDiffeomorph_discTube`, `DiscEmbedding.isLocalDiffeomorph_sphereTube`:
  the tubes.
* `DiscEmbedding.surjective_sumDeriv_univUnitBall_iff`: transversality in the coordinate of the
  open disc.
* `DiscEmbedding.exists_lt_forall_coincidence`: coincidences stay off the rims.
* `DiscEmbedding.exists_injOn_rim`: the thickening is injective near a rim point,
  also after a rescaling of the fibres.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The open disc has its own coordinate with bijective differentials. -/
theorem isLocalDiffeomorphAt_univUnitBall (x : Plane) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (OpenPartialHomeomorph.univUnitBall : Plane → Plane) x :=
  Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn _
    OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn (mem_univ x)

/-- The coordinate takes its values in the open disc. -/
theorem univUnitBall_mem_ball (x : Plane) :
    (OpenPartialHomeomorph.univUnitBall : Plane → Plane) x ∈ ball (0 : Plane) 1 :=
  OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x)

/-- A compact part of the open disc is a compact set of the coordinate. -/
theorem isCompact_preimage_univUnitBall {K : Set Plane} (hK : IsCompact K)
    (hKb : K ⊆ ball (0 : Plane) 1) :
    IsCompact ((OpenPartialHomeomorph.univUnitBall : Plane → Plane) ⁻¹' K) := by
  set U := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph Plane Plane)
  have htgt : K ⊆ U.target := hKb
  have h : U ⁻¹' K = U.symm '' K := by
    refine Subset.antisymm (fun x hx => ⟨U x, hx, U.left_inv (mem_univ x)⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, U.right_inv (htgt hy)]
    exact hy
  rw [h]
  exact hK.image_of_continuousOn (U.symm.continuousOn.mono htgt)

/-- A smaller open disc is inside the set of a closed one in the coordinate. -/
theorem preimage_ball_subset_interior {r : ℝ} :
    (OpenPartialHomeomorph.univUnitBall : Plane → Plane) ⁻¹' ball 0 r ⊆
      interior ((OpenPartialHomeomorph.univUnitBall : Plane → Plane) ⁻¹' closedBall 0 r) :=
  (isOpen_ball.preimage ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous)
    ).subset_interior_iff.2 (preimage_mono ball_subset_closedBall)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : Plane → M} {F : Plane × Plane → M}

/-- A thickening read on the plane, with rescaled fibres, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_discTube (hF : Manifold.IsNormalThickening f F) {σ : Plane → Plane}
    (hσ : ContDiff ℝ ∞ σ) (hσi : ∀ v, Injective (fderiv ℝ σ v)) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, Plane)) (𝓡∂ 4) ∞
      fun p : Plane × Plane => F (OpenPartialHomeomorph.univUnitBall p.1, σ p.2) := by
  intro p
  set y : Plane := OpenPartialHomeomorph.univUnitBall p.1
  have h2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ p.2 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun v => hσ.contMDiff v) (by
      rw [mfderiv_eq_fderiv]
      exact ⟨hσi _, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ σ p.2 : Plane →ₗ[ℝ] Plane))).1 (hσi _)⟩)
  have h3 := (isLocalDiffeomorphAt_univUnitBall p.1).prodMap h2
  have hint : ball (0 : Plane) 1 ×ˢ (univ : Set Plane) ∈ 𝓝 (y, σ p.2) :=
    (isOpen_ball.prod isOpen_univ).mem_nhds ⟨univUnitBall_mem_ball p.1, mem_univ _⟩
  have hsub : ball (0 : Plane) 1 ×ˢ (univ : Set Plane) ⊆ closedBall 0 1 ×ˢ univ :=
    prod_mono ball_subset_closedBall Subset.rfl
  have h4 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F (y, σ p.2) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hint] with z hz
      exact hF.contMDiffOn.contMDiffAt
        (mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds hz) hsub)
    · rw [← mfderivWithin_of_mem_nhds (mem_of_superset hint hsub)]
      exact hF.bijective_mfderivWithin y (ball_subset_closedBall (univUnitBall_mem_ball p.1)) _
  exact IsLocalDiffeomorphAt.comp _ M h3 h4

/-- A sphere tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sphereTube {G : TwoSphere × Plane → M} (hG : IsSphereTube G) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, Plane)) (𝓡∂ 4) ∞ G := fun p =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hG.contMDiff y)
    (hG.bijective_mfderiv p)

/-- Inside, a thickened disc is smooth. -/
theorem contMDiffAt_of_mem_ball (hF : Manifold.IsNormalThickening f F) {x : Plane}
    (hx : x ∈ ball (0 : Plane) 1) : ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ f x :=
  (isTubeOn_of_isNormalThickening hF).contMDiffOn_core.contMDiffAt
    (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)

/-- Transversality at a pair may be read in the coordinate of the open disc. -/
theorem surjective_sumDeriv_univUnitBall_iff {B : Type*} [TopologicalSpace B]
    [ChartedSpace Plane B] (hF : Manifold.IsNormalThickening f F) {g : B → M} {x : Plane} {b : B} :
    Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4)
        (f ∘ OpenPartialHomeomorph.univUnitBall) g x b) ↔
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f g
        (OpenPartialHomeomorph.univUnitBall x) b) := by
  refine Manifold.surjective_sumDeriv_comp_iff
    ((contMDiffAt_of_mem_ball hF (univUnitBall_mem_ball x)).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_univUnitBall x).mdifferentiableAt (by simp)) ?_
  rw [← (isLocalDiffeomorphAt_univUnitBall x).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ContinuousLinearEquiv.bijective _

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- Transversality at a pair does not depend on the order. -/
theorem surjective_sumDeriv_swap {A B : Type*} [TopologicalSpace A] [ChartedSpace Plane A]
    [TopologicalSpace B] [ChartedSpace Plane B] {p : A → M} {q : B → M} {a : A} {b : B}
    (h : Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) p q a b)) :
    Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) q p b a) := fun y => by
  obtain ⟨z, hz⟩ := h y
  refine ⟨z.swap, ?_⟩
  rw [← hz]
  exact add_comm _ _

/-- Transversality of two discs at a pair may be read in the coordinates of the open discs. -/
theorem surjective_sumDeriv_discMap {f' : Plane → M} {F' : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) (hF' : Manifold.IsNormalThickening f' F') {x y : Plane}
    (h : Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f f'
      (OpenPartialHomeomorph.univUnitBall x) (OpenPartialHomeomorph.univUnitBall y))) :
    Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ OpenPartialHomeomorph.univUnitBall)
      (f' ∘ OpenPartialHomeomorph.univUnitBall) x y) :=
  surjective_sumDeriv_swap ((surjective_sumDeriv_univUnitBall_iff hF').2
    (surjective_sumDeriv_swap ((surjective_sumDeriv_univUnitBall_iff hF).2 h)))

omit [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Two maps which differ at a point differ near it on their domain. -/
theorem eventually_ne_of_continuousWithinAt [T2Space M] {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] {K : Set Z} {φ ψ : W × Z → M} {p : W × Z}
    (hφ : ContinuousWithinAt φ (univ ×ˢ K) p) (hψ : ContinuousWithinAt ψ (univ ×ˢ K) p)
    (hne : φ p ≠ ψ p) : ∀ᶠ q in 𝓝 p, q.2 ∈ K → φ q ≠ ψ q := by
  have h := (hφ.prodMk hψ).preimage_mem_nhdsWithin (isClosed_diagonal.isOpen_compl.mem_nhds
    (show (φ p, ψ p) ∈ (diagonal M)ᶜ from hne))
  filter_upwards [eventually_nhdsWithin_iff.1 h] with q hq hqK
  exact hq ⟨mem_univ _, hqK⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- A map continuous on a set, seen through a continuous map into it. -/
theorem continuousWithinAt_comp_mapsTo {Y Z N : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace N] {φ : Y → N} {S : Set Y} (hφ : ContinuousOn φ S) {u : Z → Y}
    (hu : Continuous u) {T : Set Z} (hmem : MapsTo u T S) {p : Z} (hp : u p ∈ S) :
    ContinuousWithinAt (fun q => φ (u q)) T p :=
  ContinuousWithinAt.comp (g := φ) (f := u) (hφ _ hp) hu.continuousWithinAt hmem

/-- **Coincidences stay off the rims**: a relation on a compact set which, for small allowed
parameters, fails near every point of level one holds only below some level less than one. -/
theorem exists_lt_forall_coincidence {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [Zero W] {K : Set Z} (hK : IsCompact K) {ρ : Z → ℝ} (hρ : Continuous ρ)
    (hρ1 : ∀ z ∈ K, ρ z ≤ 1) {E : W → Z → Prop} {V : Set W}
    (hbad : ∀ z ∈ K, ρ z = 1 →
      ∀ᶠ p in 𝓝 ((0 : W), z), p.2 ∈ K → p.1 ∈ V → ¬E p.1 p.2) :
    ∃ r < 1, ∀ᶠ w in 𝓝 (0 : W), w ∈ V → ∀ z ∈ K, E w z → ρ z < r := by
  have hev : ∀ᶠ q in 𝓝 ((0 : W), (1 : ℝ)), ∀ z ∈ K, z ∈ K → q.1 ∈ V → E q.1 z → ρ z < q.2 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    rcases (hρ1 z hz).lt_or_eq with h | h
    · have hc : ∀ᶠ p in 𝓝 (((0 : W), (1 : ℝ)), z), ρ p.2 < p.1.2 :=
        (hρ.comp continuous_snd).continuousAt.eventually_lt
          (continuous_snd.comp continuous_fst).continuousAt h
      exact hc.mono fun p hp _ _ _ => hp
    · have hc : Tendsto (fun p : (W × ℝ) × Z => (p.1.1, p.2)) (𝓝 (((0 : W), (1 : ℝ)), z))
          (𝓝 ((0 : W), z)) :=
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto' _ _ rfl
      exact (hc.eventually (hbad z hz h)).mono fun p hp h1 h2 h3 => absurd h3 (hp h1 h2)
  obtain ⟨O, hO, T, hT, hOT⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hT
  obtain ⟨r, hr, hr1⟩ := exists_between hab.1
  exact ⟨r, hr1, mem_of_superset hO fun w hw hwV z hz hE =>
    hOT (show (w, r) ∈ O ×ˢ T from ⟨hw, hsub ⟨hr, hr1.trans hab.2⟩⟩) z hz hz hwV hE⟩

/-- Near a rim point the thickening is injective, also after a rescaling of the fibres along
rays. -/
theorem exists_injOn_rim (hF : Manifold.IsNormalThickening f F) {σ : Plane → Plane}
    (hσ : ContDiff ℝ ∞ σ) (hσi : ∀ v, Injective (fderiv ℝ σ v)) (hσ0 : σ 0 = 0) {x : Plane}
    (hx : x ∈ closedBall (0 : Plane) 1) :
    ∃ r > (0 : ℝ), InjOn (fun p : Plane × Plane => F (p.1, σ p.2))
      (closedBall 0 1 ×ˢ univ ∩ ball (x, 0) r) := by
  obtain ⟨r₀, hr₀, hinj⟩ := exists_injOn_nhdsWithin hF (p := (x, 0)) ⟨hx, mem_univ _⟩
  obtain ⟨Φ, h0, hΦ⟩ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun v => hσ.contMDiff v) (by
      rw [mfderiv_eq_fderiv]
      exact ⟨hσi _, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ σ 0 : Plane →ₗ[ℝ] Plane))).1 (hσi _)⟩)
  have hcont : Continuous fun p : Plane × Plane => (p.1, σ p.2) :=
    continuous_fst.prodMk (hσ.continuous.comp continuous_snd)
  have hev : ∀ᶠ p in 𝓝 (x, (0 : Plane)), (p.1, σ p.2) ∈ ball (x, (0 : Plane)) r₀ ∧
      p.2 ∈ Φ.source :=
    Eventually.and (hcont.continuousAt.preimage_mem_nhds
        (show ball (x, (0 : Plane)) r₀ ∈ 𝓝 (x, σ 0) by rw [hσ0]; exact ball_mem_nhds _ hr₀))
      (continuous_snd.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds h0))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hr, fun p hp q hq he => ?_⟩
  have h := hinj (show (p.1, σ p.2) ∈ _ from ⟨⟨hp.1.1, mem_univ _⟩, (hball p hp.2).1⟩)
    (show (q.1, σ q.2) ∈ _ from ⟨⟨hq.1.1, mem_univ _⟩, (hball q hq.2).1⟩) he
  obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
  exact Prod.ext h1 (Φ.toPartialEquiv.injOn (hball p hp.2).2 (hball q hq.2).2
    (by rw [← hΦ (hball p hp.2).2, ← hΦ (hball q hq.2).2]; exact h2))

end DiscEmbedding

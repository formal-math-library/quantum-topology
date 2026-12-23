/-
Smooth oriented models of closed topological 3-manifolds with open tubes.
-/
import Canon.Bridge.Proofs.TQFT.CapTubes
import Canon.Bridge.Proofs.TuraevViro.CoreOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth tubes in topological 3-manifolds

A compact topological 3-manifold without boundary with finitely many disjoint open tubes, the
complement of whose cores is orientable, is homeomorphic to a closed oriented smooth manifold in
which framed smooth tubes fill the same open unit tubes.

## Main results

* `Canon.exists_smoothTubes`
* `Canon.exists_closedOrientedModel_of_openTubes`
-/

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Canon

/-- The plane squeezed into the disc of radius two, the unit circle staying in place. -/
def shrinkPlane (w : ℂ) : ℂ :=
  (2 : ℝ) • OpenPartialHomeomorph.univUnitBall ((√3)⁻¹ • w : ℂ)

private theorem norm_shrinkPlane (w : ℂ) :
    ‖shrinkPlane w‖ = 2 * ‖w‖ / √(3 + ‖w‖ ^ 2) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : (√3 : ℝ) * √(1 + ((√3)⁻¹ * ‖w‖) ^ 2) = √(3 + ‖w‖ ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    field_simp
    rw [h3]
  rw [shrinkPlane, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← e]
  field_simp

/-- The squeeze keeps the open unit disc. -/
theorem norm_shrinkPlane_lt_one_iff (w : ℂ) : ‖shrinkPlane w‖ < 1 ↔ ‖w‖ < 1 := by
  rw [norm_shrinkPlane, div_lt_one (by positivity), Real.lt_sqrt (by positivity)]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

/-- The squeeze covers the open unit disc. -/
theorem exists_shrinkPlane_eq {v : ℂ} (hv : ‖v‖ < 1) : ∃ w, shrinkPlane w = v := by
  have h : ((2 : ℝ)⁻¹ • v) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg v]
  refine ⟨(√3 : ℝ) • OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ)⁻¹ • v), ?_⟩
  rw [shrinkPlane, inv_smul_smul₀ (by positivity : (√3 : ℝ) ≠ 0),
    OpenPartialHomeomorph.univUnitBall.right_inv h, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The squeeze of the plane is injective. -/
theorem injective_shrinkPlane : Injective shrinkPlane := fun _ _ h =>
  smul_right_injective ℂ (by positivity : ((√3 : ℝ))⁻¹ ≠ 0)
    (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      (smul_right_injective ℂ (by norm_num : (2 : ℝ) ≠ 0) h))

/-- The squeeze of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shrinkPlane :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ shrinkPlane := fun w => by
  have hball : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z := fun z =>
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_ball
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn },
      mem_univ _, fun _ _ ↦ rfl⟩
  have hs : ∀ (c : ℝ) (hc : c ≠ 0) z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun x : ℂ => c • x) z := fun c hc z =>
    ((LinearEquiv.smulOfUnit (Units.mk0 c hc) : ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv
      |>.toDiffeomorph.isLocalDiffeomorph z)
  exact ((hs _ (by positivity) w).comp _ _ (hball _)).comp _ _ (hs 2 (by norm_num) _)

/-- The squeeze stays inside the disc of radius two. -/
theorem norm_shrinkPlane_lt_two (w : ℂ) : ‖shrinkPlane w‖ < 2 := by
  rw [norm_shrinkPlane, div_lt_iff₀ (by positivity)]
  refine mul_lt_mul_of_pos_left ?_ two_pos
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The derivative of the squeeze at the origin. -/
theorem hasFDerivAt_shrinkPlane_zero :
    HasFDerivAt shrinkPlane ((2 / √3) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have he : shrinkPlane = fun w : ℂ => (√(1 + ‖(√3)⁻¹ • w‖ ^ 2))⁻¹ • ((2 / √3 : ℝ) • w) := by
    funext w
    rw [shrinkPlane, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [he]
  have h1 : DifferentiableAt ℝ (fun w : ℂ => (√(1 + ‖(√3)⁻¹ • w‖ ^ 2))⁻¹) 0 :=
    ((contDiff_const.add ((contDiff_id.const_smul ((√3)⁻¹ : ℝ)).norm_sq ℝ (n := ∞))).sqrt
      fun w => by positivity).inv (fun w => by positivity) |>.differentiable (by simp) 0
  exact (h1.hasFDerivAt.smul ((hasFDerivAt_id (0 : ℂ)).fun_const_smul (2 / √3 : ℝ))).congr_fderiv
    (by simp)

/-- The open solid torus squeezed into its tube of radius two, the unit torus staying in place. -/
def shrinkTorus (p : Circle × ℂ) : Circle × ℂ := (p.1, shrinkPlane p.2)

/-- The squeeze is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shrinkTorus :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ shrinkTorus := fun p =>
  ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorph_shrinkPlane p.2)

/-- The squeeze keeps the open unit tube. -/
theorem image_shrinkTorus :
    shrinkTorus '' {p | ‖p.2‖ < 1} = {p | ‖p.2‖ < 1} := by
  ext q
  refine ⟨?_, fun hq => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact (norm_shrinkPlane_lt_one_iff _).2 hp
  · obtain ⟨w, hw⟩ := exists_shrinkPlane_eq (show ‖q.2‖ < 1 from hq)
    exact ⟨(q.1, w), (norm_shrinkPlane_lt_one_iff w).1 (hw ▸ hq), Prod.ext rfl hw⟩

open TubeExterior in
/-- **A smooth model with smooth tubes.**  A compact Hausdorff space locally homeomorphic to space,
with disjoint open tubes the complement of whose cores is orientable, is homeomorphic to a closed
oriented smooth manifold in which the squeezed tubes are smooth. -/
theorem exists_smoothTubes {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y]
    (hY : ∀ y, ∃ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source)
    {k : ℕ} {σ : Fin k → Circle × ℂ → Y} (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hμ : Nonempty (TopManifold.ROrientation ℤ 3 ↥(⋃ i, σ i '' {p | p.2 = 0})ᶜ)) :
    ∃ (X : ClosedOrientedManifold 3) (h : X.carrier ≃ₜ Y) (τ : Fin k → Circle × ℂ → X.carrier),
      (∀ i, IsOpenEmbedding (τ i)) ∧
      (∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i)) ∧
      (Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) ∧
      ∀ i p, h (τ i p) = σ i (shrinkTorus p) := by
  classical
  -- a manifold of open solid tori
  have hfar := isFramedLinkTubes_farTubes k
  have hfe := fun i => (hfar.tube i).isOpenEmbedding
  let P : Opens (capUnion k).carrier :=
    ⟨⋃ i, range (farTubes k i), isOpen_iUnion fun i => (hfe i).isOpen_range⟩
  let φ : Fin k × (Circle × ℂ) → P := fun q => ⟨farTubes k q.1 q.2, mem_iUnion.2 ⟨_, q.2, rfl⟩⟩
  have hφo : IsOpenEmbedding φ := by
    refine IsOpenEmbedding.of_comp _ P.isOpen.isOpenEmbedding_subtypeVal ?_
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hfe i).continuous) ?_ ?_
    · rintro ⟨i, p⟩ ⟨j, q⟩ e
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hfar.disjoint hne) ⟨p, rfl⟩ ⟨q, e.symm⟩
      exact Prod.ext rfl ((hfe i).injective e)
    · exact isOpenMap_prod_of_discrete_left.2 fun i => (hfe i).isOpenMap
  let e : Fin k × (Circle × ℂ) ≃ₜ P := hφo.isEmbedding.toHomeomorphOfSurjective (by
    rintro ⟨x, hx⟩
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(i, p), rfl⟩)
  let jY : P → Y := (fun q : Fin k × (Circle × ℂ) => σ q.1 q.2) ∘ e.symm
  have hjY : IsOpenEmbedding jY := by
    refine IsOpenEmbedding.comp ?_ e.symm.isOpenEmbedding
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hσ i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (hσ i).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ e
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨p, rfl⟩ ⟨q, e.symm⟩
    exact Prod.ext rfl ((hσ i).injective e)
  let K : Set P := e '' (univ ×ˢ (univ ×ˢ closedBall (0 : ℂ) 2))
  have hK : IsCompact K :=
    (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))).image e.continuous
  obtain ⟨W, cs, hmfd, hW, V, g, hKV, hg, hgl⟩ :=
    Smoothing.exists_smoothNeighbourhood Smoothing.handleStraightens hjY hK isCompact_univ
      fun y _ => hY y
  let h : W ≃ₜ Y := (Homeomorph.setCongr (show (W : Set Y) = univ from univ_subset_iff.1 hW)).trans
    (Homeomorph.Set.univ Y)
  have hWc : CompactSpace W := h.symm.compactSpace
  have hmem : ∀ i p, (⟨farTubes k i (shrinkTorus p), mem_iUnion.2 ⟨i, _, rfl⟩⟩ : P) ∈ V :=
    fun i p => hKV ⟨(i, shrinkTorus p), ⟨mem_univ _, mem_univ _,
      mem_closedBall_zero_iff.2 (norm_shrinkPlane_lt_two _).le⟩, rfl⟩
  let τ : Fin k → Circle × ℂ → W := fun i p => g ⟨_, hmem i p⟩
  have hτY : ∀ i p, h (τ i p) = σ i (shrinkTorus p) := fun i p => by
    show (g ⟨_, hmem i p⟩ : Y) = _
    rw [hg]
    show (fun q : Fin k × (Circle × ℂ) => σ q.1 q.2) (e.symm _) = _
    exact congrArg (fun q : Fin k × (Circle × ℂ) => σ q.1 q.2)
      (e.symm_apply_apply (i, shrinkTorus p))
  have hτl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i) := fun i p => by
    have hc : Continuous fun q => farTubes k i (shrinkTorus q) :=
      (hfe i).continuous.comp isLocalDiffeomorph_shrinkTorus.contMDiff.continuous
    have h₁ : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun q => (⟨farTubes k i (shrinkTorus q), mem_iUnion.2 ⟨i, _, rfl⟩⟩ : P)) p :=
      (P.isLocalDiffeomorph_val _).of_comp (hc.subtype_mk _).continuousAt
        ((isLocalDiffeomorph_shrinkTorus p).comp _ _ ((hfar.tube i).isLocalDiffeomorph _))
    have h₂ : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun q => (⟨_, hmem i q⟩ : V)) p :=
      (V.isLocalDiffeomorph_val _).of_comp ((hc.subtype_mk _).subtype_mk _).continuousAt h₁
    exact h₂.comp _ _ (hgl _)
  have hτe : ∀ i, IsOpenEmbedding (τ i) := fun i =>
    .of_continuous_injective_isOpenMap (hτl i).contMDiff.continuous (fun p q hpq => by
      have he := (hσ i).injective ((hτY i p).symm.trans ((congrArg h hpq).trans (hτY i q)))
      exact Prod.ext (congrArg Prod.fst he :) (injective_shrinkPlane (congrArg Prod.snd he :)))
      (hτl i).isOpenMap
  have hτd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j)) := fun i j hij =>
    disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hd hij)
      ⟨shrinkTorus p, ((hτY i p).symm.trans (congrArg h hp))⟩
      ⟨shrinkTorus q, ((hτY j q).symm.trans (congrArg h hq))⟩
  have hcl : ∀ i, IsClosed (τ i '' {p | p.2 = 0}) := fun i => by
    refine (IsCompact.image ?_ (hτe i).continuous).isClosed
    rw [show {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
    exact isCompact_univ.prod isCompact_singleton
  let U : Opens W :=
    ⟨(⋃ i, τ i '' {p | p.2 = 0})ᶜ, (isClosed_iUnion_of_finite hcl).isOpen_compl⟩
  have hcores : h '' (⋃ i, τ i '' {p | p.2 = 0}) = ⋃ i, σ i '' {p | p.2 = 0} := by
    simp only [image_iUnion, image_image, hτY]
    refine iUnion_congr fun i => ?_
    rw [← image_image (σ i) shrinkTorus]
    refine congrArg _ (Set.ext fun q => ⟨?_, fun hq => ?_⟩)
    · rintro ⟨p, hp, rfl⟩
      simp [shrinkTorus, shrinkPlane, show p.2 = 0 from hp]
    · exact ⟨q, hq, Prod.ext rfl (by simp [shrinkTorus, shrinkPlane, show q.2 = 0 from hq])⟩
  let eU : U ≃ₜ ↥(⋃ i, σ i '' {p | p.2 = 0})ᶜ :=
    h.subtype fun x => by
      rw [mem_compl_iff, ← hcores, h.injective.mem_set_image]
      rfl
  obtain ⟨o⟩ : Nonempty (ManifoldOrientation (𝓡 3) U) := by
    have hμ' := InstantonFloer.nonempty_rOrientation_of_homeomorph eU hμ
    rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)] at hμ'
    exact (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)).2 hμ' |>.map
      Manifold.Orientation.toOther
  obtain ⟨oW⟩ := ManifoldOrientation.nonempty_of_compl_cores hτe hτl hτd U rfl o
  exact ⟨⟨W, oW⟩, h, τ, hτe, hτl, hτd, hτY⟩

/-- **A smooth oriented model.**  A compact Hausdorff space locally homeomorphic to space, with
disjoint open tubes the complement of whose cores is orientable, is homeomorphic to a closed
oriented smooth manifold with framed tubes filling the same open unit tubes. -/
theorem exists_closedOrientedModel_of_openTubes {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y]
    (hY : ∀ y, ∃ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source)
    {k : ℕ} {σ : Fin k → Circle × ℂ → Y} (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hμ : Nonempty (TopManifold.ROrientation ℤ 3 ↥(⋃ i, σ i '' {p | p.2 = 0})ᶜ)) :
    ∃ (X : ClosedOrientedManifold 3) (h : X.carrier ≃ₜ Y) (t : Fin k → Circle × ℂ → X.carrier),
      IsFramedLinkTubes X.orientation t ∧
      ∀ i, h '' (t i '' {p | ‖p.2‖ < 1}) = σ i '' {p | ‖p.2‖ < 1} := by
  obtain ⟨X, h, τ, hτe, hτl, hτd, hτY⟩ := exists_smoothTubes hY hσ hd hμ
  obtain ⟨t, ht, himg⟩ :=
    exists_isFramedLinkTubes_of_isLocalDiffeomorph X.orientation hτe hτl hτd
  refine ⟨X, h, t, ht, fun i => ?_⟩
  rw [himg i fun x => x < 1, image_image]
  simp only [hτY]
  rw [← image_image (σ i) shrinkTorus, image_shrinkTorus]

end Canon

end

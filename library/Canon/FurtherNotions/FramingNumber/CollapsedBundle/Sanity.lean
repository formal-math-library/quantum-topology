import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleMap
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Manifold.Models.SphereFramingNumber
import Canon.FurtherNotions.FramingNumber.CollapsedBundle

/-!
# Tests for the collapsed tangent bundle

Let `W` be a compact oriented four-manifold with boundary `M`, and `τ` a framing of `M`.

* The bundle over `W/M` exists for a smooth positive framing and is unique: `nonempty_of_isFraming`,
  `isomorphic`.
* The frame of the outward normal and `τ` is a positive basis of the fibre over the base point:
  `exists_common_basis`, `exists_positive_basis`.
* Its sections are the vector fields of `W` with constant coordinates in the frame along `M`:
  `exists_section_iff`.
* The tangent bundle of the four-ball descends to `D⁴/S³` by the quaternion framing, and by every
  framing the bundle to which it descends is not trivial: `nonempty_quatFrame`,
  `not_isNowhereDependent_fourBall`.
* The tangent bundle does not descend by a framing that is not continuous: `continuous_framing`,
  `isEmpty_brokenFrame`.
* For closed manifolds the base point is isolated: `closed_manifold`.
-/

noncomputable section

namespace ComparisonTheorems.FramingNumber.CollapsedBundleTest

open Bundle Module Manifold KTheory BordismB.Bounding
open scoped Manifold ContDiff Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The differential of the collar, as a map of the tangent bundles. -/
def collarMap (W : BordismB.Bounding (𝓡 3) M o) :
    BundleMap ℝ BoundingModel (TangentSpace boundingCorners : EuclideanHalfSpace 1 × M → Type)
      BoundingModel (TangentSpace boundingCorners : W.carrier → Type) where
  baseMap := W.collar
  fiberEquiv p :=
    ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  continuous_toFun := by
    refine (W.isLocalDiffeomorph_collar.contMDiff.continuous_tangentMap (by simp)).congr
      fun v => congrArg (TotalSpace.mk' BoundingModel (W.collar v.proj)) ?_
    exact (DFunLike.congr_fun
      ((W.isLocalDiffeomorph_collar v.proj).mfderivToContinuousLinearEquiv_coe (by simp)) v.2).symm

/-- **Only continuous framings.**  If the tangent bundle descends, the framing is continuous. -/
theorem continuous_framing (X : CollapsedTangentBundle W τ) (i : Fin 3) :
    Continuous fun p : M => (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) p
      (τ p (EuclideanSpace.single i 1)) : TangentBundle (𝓡 3) M) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p₀⟩⟩
  · exact continuous_of_const fun p => hM.elim p
  have h₁ : Continuous fun p : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (E := X.E) _
      (X.fiberEquiv _ (boundaryFrame W τ p i.succ)) :=
    (continuous_const (y := TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (E := X.E) _
      (X.fiberEquiv _ (boundaryFrame W τ p₀ i.succ)))).congr
        fun p => X.fiberEquiv_boundaryFrame p₀ p i.succ
  have hb : Continuous fun p : M => ((halfLineMk 0, p) : EuclideanHalfSpace 1 × M) := by fun_prop
  have h₂ : Continuous fun p : M => (TotalSpace.mk' BoundingModel (halfLineMk 0, p)
      (collarFrame τ (halfLineMk 0, p) i.succ) :
        TangentBundle boundingCorners (EuclideanHalfSpace 1 × M)) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h₃ := BundleMap.continuousAt_fiberEquiv_symm (z₀ := p) X.bundleMap
      (W.isLocalDiffeomorph_collar.contMDiff.continuous.comp hb).continuousAt h₁.continuousAt
    have h₄ := BundleMap.continuousAt_fiberEquiv_symm (z₀ := p) (collarMap W) hb.continuousAt h₃
    refine h₄.congr (Filter.Eventually.of_forall fun q => congrArg (TotalSpace.mk _) ?_)
    refine (LinearEquiv.symm_apply_eq _).2 (((LinearEquiv.symm_apply_eq _).2 rfl).trans ?_)
    exact (DFunLike.congr_fun
      ((W.isLocalDiffeomorph_collar _).mfderivToContinuousLinearEquiv_coe (by simp)) _).symm
  refine (((contMDiff_snd (n := ∞) (I := 𝓡∂ 1) (J := 𝓡 3) (M := EuclideanHalfSpace 1)
    (N := M)).continuous_tangentMap (by simp)).comp h₂).congr fun p => ?_
  refine congrArg (TotalSpace.mk' _ p) ?_
  rw [mfderiv_snd]
  rfl

/-- **Sections.**  The sections of the bundle over `W/M` are the vector fields of `W` with constant
coordinates in the frame along `M`. -/
theorem exists_section_iff (X : CollapsedTangentBundle W τ)
    (s : ∀ x : W.carrier, TangentSpace boundingCorners x) :
    (∃ σ : ∀ b, X.E b, (Continuous fun b => TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) b (σ b)) ∧
        ∀ x, σ (collapse W x) = X.fiberEquiv x (s x)) ↔
      (Continuous fun x => (TotalSpace.mk' BoundingModel x (s x) :
        TangentBundle boundingCorners W.carrier)) ∧
      ∃ a : Fin 4 → ℝ, ∀ p : M, s (W.collar (halfLineMk 0, p)) =
        ∑ i, a i • boundaryFrame W τ p i := by
  refine ⟨fun ⟨σ, hσ, hσs⟩ => ⟨?_, ?_⟩, fun ⟨hs, a, ha⟩ => X.exists_section hs a ha⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    have h := BundleMap.continuousAt_fiberEquiv_symm (z₀ := x) (b := fun x => x) X.bundleMap
      continuousAt_id (hσ.comp (collapse W).continuous).continuousAt
    refine h.congr (Filter.Eventually.of_forall fun y => congrArg (TotalSpace.mk _) ?_)
    exact (LinearEquiv.symm_apply_eq _).2 (hσs y)
  · rcases isEmpty_or_nonempty M with hM | ⟨⟨p₀⟩⟩
    · exact ⟨0, fun p => hM.elim p⟩
    have h : ∀ p : M, collapse W (W.collar (halfLineMk 0, p)) = collapsePoint _ := fun p =>
      collapseIncl_of_mem (collar_zero_mem_boundary W p)
    obtain ⟨a, ha⟩ := (collarFrameEquiv W τ (W.collar (halfLineMk 0, p₀))).surjective
      (s (W.collar (halfLineMk 0, p₀)))
    have hs : ∀ p : M, X.fiberAt (h p) (s (W.collar (halfLineMk 0, p))) = σ (collapsePoint _) := by
      refine fun p => TotalSpace.mk_inj.1 ((X.mk_fiberAt (h p) _).trans ?_)
      rw [← hσs]
      exact congrArg (fun b => TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) b (σ b)) (h p)
    refine ⟨a, fun p => ?_⟩
    rw [← collarFrameEquiv_zero]
    apply (X.fiberAt (h p)).injective
    rw [hs, ← hs p₀, ← ha, X.fiberAt_collarFrameEquiv (h p₀) (h p)]

/-- **The four-ball.**  Whatever the framing of the three-sphere, the bundle over `D⁴/S³` to which
the tangent bundle of the four-ball descends is not trivial: a trivialisation would give a vector
field without zeros that is the outward normal along the sphere. -/
theorem not_isNowhereDependent_fourBall
    {τ : (p : Sphere3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (X : CollapsedTangentBundle fourBall τ) (σ : Fin 4 → ∀ b, X.E b) :
    ¬ IsNowhereDependent ℝ (EuclideanSpace ℝ (Fin 4)) σ := by
  rintro ⟨hc, hli⟩
  have h : ∀ p : Sphere3, collapse fourBall (fourBall.collar (halfLineMk 0, p)) = collapsePoint _ :=
    fun p => collapseIncl_of_mem (collar_zero_mem_boundary fourBall p)
  -- the outward normal at the base point, in the trivialisation
  obtain ⟨c, hc0, hcν⟩ : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ ∀ p : Sphere3,
      ∑ i, c i • σ i (collapsePoint _) = X.fiberAt (h p) (boundaryFrame fourBall τ p 0) := by
    let p₀ : Sphere3 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hfin : finrank ℝ (X.E (collapsePoint _)) = Fintype.card (Fin 4) := by
      rw [← (X.fiberAt (h p₀)).finrank_eq, Fintype.card_fin]
      exact finrank_boundingModel
    let β := basisOfLinearIndependentOfCardEqFinrank (hli (collapsePoint _)) hfin.symm
    have hβ : ∀ i, β i = σ i (collapsePoint _) := fun i =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (hli (collapsePoint _)) hfin.symm) i
    have hw := β.sum_repr (X.fiberAt (h p₀) (boundaryFrame fourBall τ p₀ 0))
    simp only [hβ] at hw
    refine ⟨_, fun h0 => ?_, fun p => hw.trans (X.fiberAt_boundaryFrame (h p₀) (h p) 0)⟩
    rw [h0, boundaryFrame_eq] at hw
    have h1 := (collarFrameEquiv fourBall τ _).map_eq_zero_iff.1
      ((X.fiberAt (h p₀)).map_eq_zero_iff.1 (hw.symm.trans (by simp)))
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h1
  -- the vector field without zeros
  let s : ∀ x : fourBall.carrier, TangentSpace boundingCorners x := fun x =>
    (X.fiberEquiv x).symm (∑ i, c i • σ i (collapse fourBall x))
  let D : ∀ x : fourBall.carrier, TangentSpace boundingCorners x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun x => (fourBallDeriv x).toLinearEquiv
  let V : fourBall.carrier → EuclideanSpace ℝ (Fin 4) := fun x => D x (s x)
  have hVc : Continuous V := by
    have hi : ∀ i, Continuous fun x : fourBall.carrier =>
        D x ((X.fiberEquiv x).symm (σ i (collapse fourBall x))) := fun i => by
      have h₁ := ((exists_section_iff X _).1 ⟨σ i, hc i, fun x =>
        ((X.fiberEquiv x).apply_symm_apply _).symm⟩).1
      exact (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous).comp
          ((contMDiff_fourBallVal.continuous_tangentMap (by simp)).comp h₁)
    refine (continuous_finsetSum Finset.univ fun i _ => (hi i).const_smul (c i)).congr fun x => ?_
    simp only [V, s, map_sum, map_smul]
    rfl
  have hV0 : ∀ x, V x ≠ 0 := fun x hx => by
    have h₂ := (X.fiberEquiv x).symm.map_eq_zero_iff.1 ((D x).map_eq_zero_iff.1 hx)
    exact hc0 (funext (Fintype.linearIndependent_iff.1 (hli _) c h₂))
  have hVν : ∀ p : Sphere3, V (fourBall.collar (halfLineMk 0, p)) = p := fun p => by
    have hs : ∀ (x : fourBall.carrier) (v : TangentSpace boundingCorners x) (b) (hb : _ = b),
        ∑ i, c i • σ i b = X.fiberAt hb v → s x = v := by
      rintro x v _ rfl hv
      exact (LinearEquiv.symm_apply_eq _).2 hv
    refine (congrArg (D _) (hs _ _ _ (h p) (hcν p))).trans
      ((mvfderiv_fourBallVal_collarFrame _ 0).trans ?_)
    have hb : boundingBasis (0 : Fin 4) = (EuclideanSpace.single 0 1, 0) := by
      rw [boundingBasis, Basis.reindex_apply,
        show (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm 0 = Sum.inl 0 from
          (Equiv.symm_apply_eq _).2 rfl]
      simp
    have hp : fourBallVal (fourCollar (halfLineMk 0, p)) = p := by
      rw [fourBallVal_fourCollar, fourCollarVec_eq]
      simp [halfLineMk]
    rw [radialFrame_apply, hb, hp]
    simp
  -- the retraction
  have hn : ∀ y : EuclideanSpace ℝ (Fin 4), ‖(max 1 ‖y‖)⁻¹ • y‖ ≤ 1 := fun y => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
      inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  let g : EuclideanSpace ℝ (Fin 4) → fourBall.carrier := fun y =>
    fourDiffeomorph (ClosedBall.mk _ (hn y))
  have hg : Continuous g := fourDiffeomorph.continuous.comp
    (ClosedBall.isEmbedding_val.continuous_iff.2 (((continuous_const.max continuous_norm).inv₀
      fun x => (lt_max_of_lt_left one_pos).ne').smul continuous_id))
  refine Brouwer.not_exists_retraction (r := fun y => ‖V (g y)‖⁻¹ • V (g y))
    (((hVc.comp hg).norm.inv₀ fun y => norm_ne_zero_iff.2 (hV0 _)).smul
      (hVc.comp hg)).continuousOn (fun y _ => ?_) fun y hy => ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hV0 _))]
  · have hgy : g y = fourBall.collar (halfLineMk 0, ⟨y, mem_sphere_zero_iff_norm.2 hy⟩) := by
      refine congrArg fourDiffeomorph (ClosedBall.ext ?_)
      change (max 1 ‖y‖)⁻¹ • y = fourCollarVec _
      rw [fourCollarVec_eq]
      simp [halfLineMk, hy]
    have hVy := (congrArg V hgy).trans (hVν _)
    change ‖V (g y)‖⁻¹ • V (g y) = y
    rw [hVy]
    simp [hy]

open Classical in
/-- The quaternion framing of the three-sphere, doubled at one point. -/
def brokenFrame (p₀ p : Sphere3) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  if p = p₀ then (LinearEquiv.smulOfNeZero ℝ _ (2 : ℝ) two_ne_zero).trans (quatFrame p)
  else quatFrame p

/-- The quaternion framing of the three-sphere doubled at one point is not continuous, and the
tangent bundle of the four-ball does not descend. -/
theorem isEmpty_brokenFrame (p₀ : Sphere3) :
    IsEmpty (CollapsedTangentBundle fourBall (brokenFrame p₀)) := by
  refine ⟨fun X => ?_⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace Sphere3 := Subtype.connectedSpace (isConnected_sphere
    (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]; simp) _ zero_le_one)
  have : Nontrivial Sphere3 := ⟨p₀, -p₀, ne_neg_of_mem_unit_sphere ℝ p₀⟩
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let f : Sphere3 → EuclideanSpace ℝ (Fin 4) := fun p =>
    mvfderiv (𝓡 3) (Subtype.val : Sphere3 → EuclideanSpace ℝ (Fin 4)) p (brokenFrame p₀ p e)
  have hf : Continuous f :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous).comp
        (((contMDiff_coe_sphere (m := ∞) (n := 3)).continuous_tangentMap (by simp)).comp
          (continuous_framing X 0))
  have hg : Continuous fun p : Sphere3 => quatMul p e :=
    continuous_quatMul.comp (continuous_subtype_val.prodMk continuous_const)
  have h₁ : f p₀ = (2 : ℝ) • quatMul p₀ e := by
    have h : brokenFrame p₀ p₀ e = quatFrame p₀ ((2 : ℝ) • e) := by
      rw [brokenFrame, if_pos rfl]
      rfl
    change mvfderiv (𝓡 3) _ p₀ (brokenFrame p₀ p₀ e) = _
    rw [h, map_smul, map_smul]
    exact congrArg _ (mvfderiv_coe_quatFrame p₀ e)
  have h₂ : f p₀ = quatMul p₀ e := by
    refine tendsto_nhds_unique (f := f) (l := 𝓝[≠] p₀)
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp
    change _ = mvfderiv (𝓡 3) _ p (brokenFrame p₀ p e)
    rw [brokenFrame, if_neg (show ¬p = p₀ from hp)]
    exact (mvfderiv_coe_quatFrame p e).symm
  have h₃ : quatMul p₀ e = 0 := by
    have h := h₁.symm.trans h₂
    rwa [two_smul, add_eq_left] at h
  have h₄ := inner_quatMul_quatMul (p₀ : EuclideanSpace ℝ (Fin 4)) e e
  rw [h₃, norm_eq_of_mem_sphere] at h₄
  simp [e] at h₄

/-- **Existence.**  The tangent bundle descends by every smooth positive framing of the boundary. -/
theorem nonempty_of_isFraming (W : BordismB.Bounding (𝓡 3) M o) (hτ : IsFraming o τ)
    (hτ' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) :
    Nonempty (CollapsedTangentBundle W τ) :=
  nonempty_collapsedTangentBundle W hτ hτ'

/-- The tangent bundle of the four-ball descends to `D⁴/S³` by the quaternion framing. -/
theorem nonempty_quatFrame : Nonempty (CollapsedTangentBundle fourBall quatFrame) :=
  nonempty_of_isFraming fourBall isFraming_quatFrame isLocalFrameOn_quatFrame

/-- **Uniqueness.**  Two bundles to which the tangent bundle descends are isomorphic by an
isomorphism over `W/M` that respects the orientations and the maps from the tangent bundle. -/
theorem isomorphic (X Y : CollapsedTangentBundle W τ) :
    ∃ h : ∀ b, X.E b ≃ₗ[ℝ] Y.E b,
      (Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 4)) X.E =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) p.proj (h p.proj p.2)) ∧
      (Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 4)) Y.E =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) p.proj ((h p.proj).symm p.2)) ∧
      (∀ b, _root_.Orientation.map _ (h b) (X.orientation.orientation b) =
        Y.orientation.orientation b) ∧
      ∀ (x : W.carrier) (v : TangentSpace boundingCorners x),
        h _ (X.fiberEquiv x v) = Y.fiberEquiv x v :=
  X.exists_iso Y

/-- **The frame at the base point.**  The outward normal and the framing at the points of `M` have a
common image, which is a basis of the fibre over the base point. -/
theorem exists_common_basis (X : CollapsedTangentBundle W τ) :
    ∃ β : Basis (Fin 4) ℝ (X.E (collapsePoint _)), ∀ (p : M) (i : Fin 4),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (X.fiberEquiv _ (boundaryFrame W τ p i)) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapsePoint _) (β i) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p₀⟩⟩
  · exact ⟨(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      ((trivializationAt (EuclideanSpace ℝ (Fin 4)) X.E (collapsePoint _)).linearEquivAt ℝ _
        (mem_baseSet_trivializationAt _ _ _)).symm, fun p => hM.elim p⟩
  · have h : ∀ p : M, collapse W (W.collar (halfLineMk 0, p)) = collapsePoint _ := fun p =>
      collapseIncl_of_mem (collar_zero_mem_boundary W p)
    refine ⟨(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      ((collarFrameEquiv W τ _).trans (X.fiberAt (h p₀))), fun p i => ?_⟩
    rw [← X.mk_fiberAt (h p), X.fiberAt_boundaryFrame (h p) (h p₀), boundaryFrame_eq]
    simp

/-- For a positive framing this basis is positive. -/
theorem exists_positive_basis (X : CollapsedTangentBundle W τ) (hτ : IsFraming o τ) :
    ∃ β : Basis (Fin 4) ℝ (X.E (collapsePoint _)),
      (β.reindex (finCongr (by simp))).orientation = X.orientation.orientation (collapsePoint _) ∧
      ∀ (p : M) (i : Fin 4),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (X.fiberEquiv _ (boundaryFrame W τ p i)) =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapsePoint _) (β i) :=
  X.exists_basis_collapsePoint hτ

/-- **Closed manifolds.**  If `M` is empty, then `W/M` is `W` with an isolated base point, and the
tangent bundle descends. -/
theorem closed_manifold [IsEmpty M] (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    Topology.IsOpenEmbedding (collapse W) ∧
      IsOpen {(collapsePoint _ : CollapsedSpace W)} ∧
      Set.range (collapse W) = {collapsePoint _}ᶜ ∧ Nonempty (CollapsedTangentBundle W τ) := by
  have hA : ∀ x, x ∉ boundingCorners.boundary W.carrier := fun x hx =>
    isEmptyElim (exists_collar_zero hx).choose
  have hr : Set.range (collapse W) = {collapsePoint _}ᶜ := by
    refine Set.Subset.antisymm ?_ fun b => ?_
    · rintro _ ⟨x, rfl⟩ h
      exact hA x (collapseIncl_eq_point_iff.1 h)
    · exact collapse_cases (motive := fun b => b ∈ {collapsePoint _}ᶜ → b ∈ Set.range (collapse W))
        (fun x _ => Set.mem_range_self x) (fun h => absurd rfl h) b
  refine ⟨.of_continuous_injective_isOpenMap (collapse W).continuous (fun x y h =>
    (collapseIncl_eq_iff.1 h).resolve_right fun h => hA x h.1) fun O hO => ?_, ?_, hr,
    nonempty_of_isFraming W ⟨continuous_of_const fun q => isEmptyElim q.1, fun p => isEmptyElim p⟩
      ⟨fun {p} => isEmptyElim p, fun {p} => isEmptyElim p, fun _ p => isEmptyElim p⟩⟩
  · rw [isOpen_collapse_iff, Set.preimage_image_eq _ fun x y h =>
      (collapseIncl_eq_iff.1 h).resolve_right fun h => hA x h.1]
    exact hO
  · rw [isOpen_collapse_iff]
    convert isOpen_empty
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun h => hA x (collapseIncl_eq_point_iff.1 h)

end ComparisonTheorems.FramingNumber.CollapsedBundleTest

end

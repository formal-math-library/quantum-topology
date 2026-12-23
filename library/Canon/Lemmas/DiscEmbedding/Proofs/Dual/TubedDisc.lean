/-
A thickened disc tubed into a sphere along an arc in a third surface.
-/
import Canon.Lemmas.DiscEmbedding.Dual.GenericFamily
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.TubeCap
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.TubeSum
import Canon.Lemmas.Manifold.CircleExp

/-!
# A disc tubed into a sphere

A thickened disc and a sphere with a tube meet an immersed plane at the ends of an arc of it.  A
small disc round the end in the disc is replaced by a tube along the arc and the sphere less a
small disc.  The result is again a thickened disc, its framing rescaled along rays near the rim.

## Main results

* `DiscEmbedding.exists_tubedDisc`: the new disc, with the three parts of its points.
-/

open Set Function Filter Metric Manifold HandleCalculus.Wall Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- The sum of differentials stays bijective through a chart of the second source. -/
private theorem bijective_sumDeriv_comp {B : Type*} [TopologicalSpace B] [ChartedSpace Plane B]
    {h : ℂ → M} {φ : B → M} {β : ℂ → B} {a : ℂ}
    (hφ : MDifferentiableAt (𝓡 2) (𝓡∂ 4) φ (β 0)) (hβ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) β 0)
    (hβb : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) β 0))
    (hb : Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) h φ a (β 0))) :
    Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (φ ∘ β) a 0) := by
  have he : ⇑(sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (φ ∘ β) a 0) =
      sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) h φ a (β 0) ∘
        Prod.map id (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) β 0) := funext fun p => by
    simp only [sumDeriv, mfderiv_comp 0 hφ hβ]
    rfl
  rw [he]
  exact hb.comp (bijective_id.prodMap hβb)

variable {H : TwoSphere × Plane → M}

/-- A sphere tube in the stereographic coordinates about a point. -/
private theorem isLocalDiffeomorph_tubeChart (hH : IsSphereTube H) (o : TwoSphere) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞
      fun p : ℂ × ℂ => H (planeChart o p.1, toPlane p.2) := fun z => by
  have h := ((isLocalDiffeomorph_planeChart o) z.1).prodMap
    (toPlane.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z.2)
  have h' := IsLocalDiffeomorphAt.comp _ _ h
    (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hH.contMDiff y) (hH.bijective_mfderiv _))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
  exact h'


/-- A coordinate disc about a point: a squeeze of the plane onto a small open disc. -/
private theorem exists_coordDisc {x : Plane} {D : Set Plane} (hD : D ∈ 𝓝 x) :
    ∃ (V : Set Plane) (β : ℂ → Plane) (βi : Plane → ℂ), IsOpen V ∧ V ⊆ D ∧ β 0 = x ∧
      (∀ y, β y ∈ V) ∧ (∀ y, βi (β y) = y) ∧ (∀ z ∈ V, β (βi z) = z) ∧ ContDiff ℝ ∞ β ∧
      (∀ z ∈ V, ContDiffAt ℝ ∞ βi z) ∧
      (∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ β y) ∧
      ∀ z ∈ V, Bijective (fderiv ℝ βi z) := by
  set U := (OpenPartialHomeomorph.univUnitBall (E := Plane)) with hUdef
  obtain ⟨ρ, hρ, hρD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hD
  set β : ℂ → Plane := fun y => x + ρ • U (toPlane y) with hβ
  set βi : Plane → ℂ := fun z => toPlane.symm (U.symm (ρ⁻¹ • (z - x))) with hβi
  have hβball : ∀ y, β y ∈ ball x ρ := fun y => by
    rw [hβ, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 (U.map_source (mem_univ _)))
  have hscale : ∀ z ∈ ball x ρ, ρ⁻¹ • (z - x) ∈ ball (0 : Plane) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ,
      mul_one, ← dist_eq_norm]
    exact mem_ball.1 hz
  have hβiβ : ∀ y, βi (β y) = y := fun y => by
    rw [hβi, hβ]
    simp only [add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
    rw [U.left_inv (mem_univ _), LinearIsometryEquiv.symm_apply_apply]
  have hββi : ∀ z ∈ ball x ρ, β (βi z) = z := fun z hz => by
    have ht : ρ⁻¹ • (z - x) ∈ U.target := by
      rw [hUdef, OpenPartialHomeomorph.univUnitBall_target]
      exact hscale z hz
    rw [hβ, hβi]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    rw [U.right_inv ht, smul_inv_smul₀ hρ.ne', add_sub_cancel]
  have hβ0 : β 0 = x := by simp [hβ, hUdef, OpenPartialHomeomorph.univUnitBall_apply_zero]
  have hβs : ContDiff ℝ ∞ β := contDiff_const.add
    ((OpenPartialHomeomorph.contDiff_univUnitBall.comp
      toPlane.toContinuousLinearEquiv.contDiff).const_smul ρ)
  have hβis : ∀ z ∈ ball x ρ, ContDiffAt ℝ ∞ βi z := fun z hz =>
    toPlane.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (hscale z hz))).comp z
          ((contDiffAt_id.sub contDiffAt_const).const_smul ρ⁻¹))
  have hβl : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ β y := fun y =>
    ⟨{ toFun := β
       invFun := βi
       source := univ
       target := ball x ρ
       map_source' := fun y _ => hβball y
       map_target' := fun _ _ => mem_univ _
       left_inv' := fun y _ => hβiβ y
       right_inv' := fun z hz => hββi z hz
       open_source := isOpen_univ
       open_target := isOpen_ball
       contMDiffOn_toFun := hβs.contMDiff.contMDiffOn
       contMDiffOn_invFun := fun z hz => (hβis z hz).contMDiffAt.contMDiffWithinAt },
      mem_univ _, eqOn_refl _ _⟩
  refine ⟨ball x ρ, β, βi, isOpen_ball, ball_subset_closedBall.trans hρD, hβ0, hβball, hβiβ,
    hββi, hβs, hβis, hβl, fun z hzb => ?_⟩
  have hd1 := ((hβis z hzb).differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasFDerivAt β (fderiv ℝ β (βi z)) (βi z) :=
    (hβs.differentiable (by simp) _).hasFDerivAt
  have hid := (hd2.comp z hd1).unique ((hasFDerivAt_id z).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hzb).mono hββi))
  have hinj : Injective (fderiv ℝ βi z) := fun a b hab => by
    have ha := congrArg (fun T => T a) hid
    have hb := congrArg (fun T => T b) hid
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
    (f := (fderiv ℝ βi z : Plane →ₗ[ℝ] ℂ))).1 hinj⟩

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A local diffeomorphism after a regular change of coordinates is regular. -/
private theorem regular_comp {T : Plane × Plane → ℂ × ℂ} {P : ℂ × ℂ → M} {p : Plane × Plane}
    (hT : ContDiffAt ℝ ∞ T p) (hTb : Bijective (fderiv ℝ T p))
    (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ P (T p)) :
    ContMDiffAt 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ (P ∘ T) p ∧
      Bijective (mfderiv 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) (P ∘ T) p) := by
  refine ⟨hP.contMDiffAt.comp _ hT.contMDiffAt, ?_⟩
  rw [mfderiv_comp _ (hP.contMDiffAt.mdifferentiableAt (by simp))
    (hT.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact (hP.mfderivToContinuousLinearEquiv (by simp)).bijective.comp hTb

/-- An immersion of the plane which moves along rays up to an isometry, undone by that isometry,
moves along rays. -/
private theorem rescale_props {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (hσi : ∀ v, Injective (fderiv ℝ σ v)) {L : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hσL : ∀ v, ∃ a : ℝ, 0 < a ∧ σ v = L (a • v)) :
    ContDiff ℝ ∞ (fun v => toPlane (σ (L.symm (toPlane.symm v)))) ∧
      (∀ v, Bijective (fderiv ℝ (fun v => toPlane (σ (L.symm (toPlane.symm v)))) v)) ∧
      (∀ v, ∃ a : ℝ, 0 < a ∧ toPlane (σ (L.symm (toPlane.symm v))) = a • v) := by
  set l : Plane ≃L[ℝ] ℂ := (toPlane.symm.trans L.symm).toContinuousLinearEquiv
  refine ⟨toPlane.toContinuousLinearEquiv.contDiff.comp (hσ.comp l.contDiff), fun v => ?_,
    fun v => ?_⟩
  · have hd : HasFDerivAt (fun v => toPlane (σ (l v)))
        ((toPlane.toContinuousLinearEquiv : ℂ →L[ℝ] Plane).comp
          ((fderiv ℝ σ (l v)).comp (l : Plane →L[ℝ] ℂ))) v :=
      toPlane.toContinuousLinearEquiv.hasFDerivAt.comp v
        ((hσ.differentiable (by simp) _).hasFDerivAt.comp v l.hasFDerivAt)
    rw [show (fun v => toPlane (σ (L.symm (toPlane.symm v)))) = fun v => toPlane (σ (l v)) from rfl,
      hd.fderiv]
    have hb : Bijective (fderiv ℝ σ (l v)) := ⟨hσi _, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ σ (l v) : ℂ →ₗ[ℝ] ℂ))).1 (hσi _)⟩
    exact toPlane.bijective.comp (hb.comp l.bijective)
  · obtain ⟨a, ha, he⟩ := hσL (L.symm (toPlane.symm v))
    exact ⟨a, ha, by
      rw [he, map_smul, map_smul, L.apply_symm_apply, toPlane.apply_symm_apply]⟩

variable [T2Space M]

omit [T2Space M] in
/-- The new disc glued from the sum, the disc and the cap. -/
private theorem exists_glued {f : Plane → M} {F : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) {k : TwoSphere → M} (hH : IsSphereTube H)
    (hk : ∀ y, H (y, 0) = k y) {V : Set Plane} {β : ℂ → Plane} {βi : Plane → ℂ} (hV : IsOpen V)
    (hVball : V ⊆ ball (0 : Plane) 1) (hβV : ∀ y, β y ∈ V) (hβiβ : ∀ y, βi (β y) = y)
    (hββi : ∀ z ∈ V, β (βi z) = z) (hβs : ContDiff ℝ ∞ β)
    (hβis : ∀ z ∈ V, ContDiffAt ℝ ∞ βi z)
    (hβl : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ β y)
    (hβib : ∀ z ∈ V, Bijective (fderiv ℝ βi z)) {o : TwoSphere} {Φ : ℂ × ℂ → M} {r R c : ℝ}
    {κ σ θ : ℂ → ℂ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hκ : (∀ x : ℂ, κ x = (c : ℂ) / x) ∨ ∀ x : ℂ, κ x = (c : ℂ) / conj x)
    (hσ : ContDiff ℝ ∞ σ) (hσi : ∀ v, Injective (fderiv ℝ σ v)) {L : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hσL : ∀ v, ∃ a : ℝ, 0 < a ∧ σ v = L (a • v))
    (hθ : ContDiff ℝ ∞ θ) (hθi : ∀ v, Injective (fderiv ℝ θ v)) (hθ0 : θ 0 = 0)
    (hΦl : ∀ x v, x ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Φ (x, v) ∧
      (𝓡∂ 4).IsInteriorPoint (Φ (x, v)))
    (hΦA : ∀ x v, R ≤ ‖x‖ → Φ (x, v) = F (β x, toPlane (σ v)))
    (hΦK : ∀ x v, x ≠ 0 → ‖x‖ ≤ r → Φ (x, v) = H (planeChart o (κ x), toPlane (θ v))) :
    ∃ (f' : Plane → M) (F' : Plane × Plane → M) (j : Plane → TwoSphere),
      Manifold.IsNormalThickening f' F' ∧ IsRescaledNearRim F F' ∧
      (∀ z ∉ β '' closedBall 0 R, f' =ᶠ[𝓝 z] f) ∧
      (∀ z ∈ β '' ball 0 r, f' =ᶠ[𝓝 z] k ∘ j ∧ IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j z) ∧
      BijOn j (β '' ball 0 r) (planeChart o '' closedBall 0 (c / r))ᶜ ∧
      ∀ z ∈ β '' closedBall 0 R, z ∉ β '' ball 0 r → f' z = Φ (βi z, 0) := by
  classical
  obtain ⟨μ, hμ, hμr⟩ := exists_capMap o hc hκ
  obtain ⟨hσ's, hσ'b, hσ'r⟩ := rescale_props hσ hσi hσL
  set σ' : Plane → Plane := fun v => toPlane (σ (L.symm (toPlane.symm v))) with hσ'
  have hσ'0 : σ' 0 = 0 := by
    obtain ⟨a, -, he⟩ := hσ'r 0
    exact he.trans (smul_zero a)
  set l : Plane ≃L[ℝ] ℂ := (toPlane.symm.trans L.symm).toContinuousLinearEquiv with hl
  have hF₀ := isNormalThickening_comp_fibre hF hσ's hσ'b hσ'0
  -- the regions
  set Cx : Set Plane := β '' closedBall 0 R with hCx
  set inner : Set Plane := β '' ball 0 r with hinner
  have hCxc : IsCompact Cx := (isCompact_closedBall 0 R).image hβs.continuous
  have hCxball : Cx ⊆ V := image_subset_iff.2 fun y _ => hβV y
  have hinCx : inner ⊆ Cx :=
    image_mono ((ball_subset_ball hrR.le).trans ball_subset_closedBall)
  have hinopen : IsOpen inner :=
    (show IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ β from hβl).isOpenMap _ isOpen_ball
  set j : Plane → TwoSphere := fun z => planeChart (-o) (μ (βi z)) with hj
  have hjl : ∀ z ∈ V, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j z := fun z hz => by
    have hβil : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun z => μ (βi z)) z :=
      ⟨{ toFun := fun z => μ (βi z)
         invFun := fun w => β (μ.symm w)
         source := V
         target := univ
         map_source' := fun _ _ => mem_univ _
         map_target' := fun w _ => hβV _
         left_inv' := fun z hz => by rw [μ.symm_apply_apply, hββi z hz]
         right_inv' := fun w _ => by rw [hβiβ, μ.apply_symm_apply]
         open_source := hV
         open_target := isOpen_univ
         contMDiffOn_toFun := fun z hz =>
           (μ.contDiff.contDiffAt.comp z (hβis z hz)).contMDiffAt.contMDiffWithinAt
         contMDiffOn_invFun := (hβs.comp μ.symm.contDiff).contMDiff.contMDiffOn },
        hz, eqOn_refl _ _⟩
    exact IsLocalDiffeomorphAt.comp _ _ hβil (isLocalDiffeomorph_planeChart _ _)
  set K₂ : ℂ × ℂ → M := fun p => H (planeChart (-o) p.1, toPlane p.2) with hK₂
  have hK₂l := isLocalDiffeomorph_tubeChart hH (-o)
  set G₁ : Plane × Plane → M := fun p => Φ (βi p.1, l p.2) with hG₁
  set G₂ : Plane × Plane → M := fun p => K₂ (μ (βi p.1), θ (l p.2)) with hG₂
  set F₀ : Plane × Plane → M := F ∘ Prod.map id σ' with hF₀def
  set F' : Plane × Plane → M :=
    fun p => if p.1 ∈ inner then G₂ p else if p.1 ∈ Cx then G₁ p else F₀ p with hF'
  -- the pieces agree where they overlap
  have hG₁F : ∀ z ∈ V, R ≤ ‖βi z‖ → ∀ v, G₁ (z, v) = F₀ (z, v) := fun z hz hzR v => by
    rw [hG₁, hF₀def]
    simp only [hΦA _ _ hzR, comp_apply, Prod.map_apply, id_eq, hββi z hz, hσ']
    rfl
  have hG₂Φ : ∀ z, βi z ≠ 0 → ‖βi z‖ ≤ r → ∀ v, G₂ (z, v) = G₁ (z, v) := fun z hz hzr v => by
    rw [hG₂, hG₁, hK₂]
    simp only [hΦK _ _ hz hzr, hμ _ hz]
  have hin : ∀ z, z ∈ inner ↔ z ∈ V ∧ ‖βi z‖ < r := fun z =>
    ⟨fun ⟨y, hy, he⟩ => he ▸ ⟨hβV y, (hβiβ y).symm ▸ mem_ball_zero_iff.1 hy⟩,
      fun hz => ⟨βi z, mem_ball_zero_iff.2 hz.2, hββi z hz.1⟩⟩
  have hC : ∀ z, z ∈ Cx ↔ z ∈ V ∧ ‖βi z‖ ≤ R := fun z =>
    ⟨fun ⟨y, hy, he⟩ => he ▸ ⟨hβV y, (hβiβ y).symm ▸ mem_closedBall_zero_iff.1 hy⟩,
      fun hz => ⟨βi z, mem_closedBall_zero_iff.2 hz.2, hββi z hz.1⟩⟩
  have hF'out : ∀ z ∉ Cx, ∀ v, F' =ᶠ[𝓝 (z, v)] F₀ := fun z hz v =>
    ((continuous_fst.continuousAt (x := (z, v))).eventually
      (hCxc.isClosed.isOpen_compl.mem_nhds hz)).mono fun p hp => by
      simp only [hF', if_neg (fun hh => hp (hinCx hh)), if_neg hp]
  have hF'in : ∀ z ∈ inner, ∀ v, F' =ᶠ[𝓝 (z, v)] G₂ := fun z hz v =>
    ((continuous_fst.continuousAt (x := (z, v))).eventually (hinopen.mem_nhds hz)).mono
      fun p hp => by simp only [hF', if_pos (show p.1 ∈ inner from hp)]
  have hF'mid : ∀ z ∈ Cx, z ∉ inner → ∀ v, F' =ᶠ[𝓝 (z, v)] G₁ := fun z hz hzi v => by
    have hzb := hCxball hz
    have hr0 : 0 < ‖βi z‖ := hr.trans_le (not_lt.1 fun hh => hzi ((hin z).2 ⟨hzb, hh⟩))
    have hev : ∀ᶠ w in 𝓝 z, w ∈ V ∧ βi w ≠ 0 :=
      (hV.eventually_mem hzb).and
        ((hβis z hzb).continuousAt.eventually_ne (norm_pos_iff.1 hr0))
    refine ((continuous_fst.continuousAt (x := (z, v))).eventually hev).mono fun p hp => ?_
    simp only [hF']
    split_ifs with h1 h2
    · exact hG₂Φ p.1 hp.2 ((hin _).1 h1).2.le p.2
    · rfl
    · exact (hG₁F p.1 hp.1 (le_of_not_ge fun hh => h2 ((hC _).2 ⟨hp.1, hh⟩)) p.2).symm
  -- regularity
  have hreg : ∀ z ∈ Cx, ∀ v, ContMDiffAt 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ F' (z, v) ∧
      Bijective (mfderiv 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F' (z, v)) ∧
      F' (z, v) ∈ (𝓡∂ 4).interior M := by
    intro z hz v
    have hzb := hCxball hz
    by_cases hzi : z ∈ inner
    · have he := hF'in z hzi v
      have hT : HasFDerivAt (fun p : Plane × Plane => ((μ (βi p.1), θ (l p.2)) : ℂ × ℂ))
          (((μ : ℂ →L[ℝ] ℂ).comp (fderiv ℝ βi z)).prodMap
            ((fderiv ℝ θ (l v)).comp (l : Plane →L[ℝ] ℂ))) (z, v) :=
        (μ.hasFDerivAt.comp z ((hβis z hzb).differentiableAt (by simp)).hasFDerivAt).prodMap
          (p := (z, v)) ((hθ.differentiable (by simp) _).hasFDerivAt.comp v
            l.hasFDerivAt)
      have hθb : Bijective (fderiv ℝ θ (l v)) := ⟨hθi _,
        (LinearMap.injective_iff_surjective (f := (fderiv ℝ θ (l v) : ℂ →ₗ[ℝ] ℂ))).1 (hθi _)⟩
      have hT1 : ContDiffAt ℝ ∞ (fun w : Plane => μ (βi w)) z :=
        μ.contDiff.contDiffAt.comp z (hβis z hzb)
      obtain ⟨h1, h2⟩ := regular_comp (T := fun p : Plane × Plane => (μ (βi p.1), θ (l p.2)))
        (p := (z, v)) (P := K₂)
        ((hT1.comp (f := Prod.fst) ((z, v) : Plane × Plane) contDiffAt_fst).prodMk
          ((hθ.comp l.contDiff).comp contDiff_snd).contDiffAt)
        (by
          rw [hT.fderiv]
          exact (μ.bijective.comp (hβib z hzb)).prodMap (hθb.comp l.bijective))
        (hK₂l _)
      exact ⟨h1.congr_of_eventuallyEq he, by rw [he.mfderiv_eq]; exact h2,
        by rw [he.eq_of_nhds]; exact hH.mem_interior _⟩
    · have he := hF'mid z hz hzi v
      have hne : βi z ≠ 0 := fun h0 => hzi ((hin z).2 ⟨hzb, by simpa [h0] using hr⟩)
      have hT : HasFDerivAt (fun p : Plane × Plane => ((βi p.1, l p.2) : ℂ × ℂ))
          ((fderiv ℝ βi z).prodMap (l : Plane →L[ℝ] ℂ)) (z, v) :=
        ((hβis z hzb).differentiableAt (by simp)).hasFDerivAt.prodMap (p := (z, v))
          l.hasFDerivAt
      obtain ⟨h1, h2⟩ := regular_comp (T := fun p : Plane × Plane => (βi p.1, l p.2)) (P := Φ)
        (((hβis z hzb).comp (z, v) contDiffAt_fst).prodMk (l.contDiff.comp contDiff_snd).contDiffAt)
        (by rw [hT.fderiv]; exact (hβib z hzb).prodMap l.bijective) (hΦl _ _ hne).1
      exact ⟨h1.congr_of_eventuallyEq he, by rw [he.mfderiv_eq]; exact h2,
        he.eq_of_nhds ▸ (hΦl _ _ hne).2⟩
  set f' : Plane → M := fun z => if z ∈ Cx then F' (z, 0) else f z with hf'
  have hf'mid : ∀ z ∈ Cx, z ∉ inner → f' z = Φ (βi z, 0) := fun z hz hzi => by
    simp only [hf', if_pos hz, (hF'mid z hz hzi 0).eq_of_nhds, hG₁, hl, map_zero]
  have hjbij : BijOn j inner (planeChart o '' closedBall 0 (c / r))ᶜ := by
    refine (hμr r hr).comp (⟨fun z hz => mem_ball_zero_iff.2 ((hin z).1 hz).2, ?_, ?_⟩ :
      BijOn βi inner (ball 0 r))
    · exact fun z hz w hw he => by rw [← hββi z ((hin z).1 hz).1, he, hββi w ((hin w).1 hw).1]
    · exact fun y hy => ⟨β y, ⟨y, hy, rfl⟩, hβiβ y⟩
  refine ⟨f', F', j, ⟨?_, ?_, ?_, ?_⟩, ?_, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩, hjbij, hf'mid⟩
  · -- smooth
    have hs : ContMDiffOn 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ F' (unitDisc ×ˢ univ) := by
      rintro ⟨z, v⟩ hp
      by_cases hz : z ∈ Cx
      · exact (hreg z hz v).1.contMDiffWithinAt
      · exact ((contMDiffOn_of_isNormalThickening hF₀) (z, v) hp).congr_of_eventuallyEq
          ((hF'out z hz v).filter_mono nhdsWithin_le_nhds) (hF'out z hz v).eq_of_nhds
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hs
    exact hs
  · intro z hz v
    suffices hb : Bijective (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) F' (unitDisc ×ˢ univ)
        (z, v)) by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hb
      exact hb
    by_cases hzC : z ∈ Cx
    · rw [mfderivWithin_of_mem_nhds (mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds
        (show ((z, v) : Plane × Plane) ∈ ball (0 : Plane) 1 ×ˢ univ from
          ⟨(hVball (hCxball hzC)), mem_univ v⟩))
        (prod_mono ball_subset_closedBall subset_rfl))]
      exact (hreg z hzC v).2.1
    · rw [Filter.EventuallyEq.mfderivWithin_eq
        ((hF'out z hzC v).filter_mono nhdsWithin_le_nhds : F' =ᶠ[𝓝[unitDisc ×ˢ univ] (z, v)] F₀)
        (hF'out z hzC v).eq_of_nhds]
      exact bijective_of_isNormalThickening hF₀ ⟨hz, mem_univ _⟩
  · intro z hz
    by_cases hzC : z ∈ Cx
    · simp only [hf', if_pos hzC]
    · simp only [hf', if_neg hzC, (hF'out z hzC 0).eq_of_nhds]
      exact hF₀.apply_zero z hz
  · intro z hz v
    by_cases hzC : z ∈ Cx
    · refine iff_of_false (fun hb => disjoint_left.1
        (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4)) (hreg z hzC v).2.2 hb) ?_
      exact fun hs => (mem_sphere_zero_iff_norm.1 hs).not_lt
        (mem_ball_zero_iff.1 (hVball (hCxball hzC)))
    · rw [(hF'out z hzC v).eq_of_nhds]
      exact hF₀.mem_boundary_iff z hz v
  · -- the rim
    obtain ⟨m, hm, hm1, hmax⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ z ∈ Cx, ‖z‖ ≤ m := by
      obtain ⟨z₀, hz₀, hmax⟩ := hCxc.exists_isMaxOn
        ⟨β 0, 0, mem_closedBall_self (hr.trans hrR).le, rfl⟩ continuous_norm.continuousOn
      exact ⟨‖z₀‖, norm_nonneg _, mem_ball_zero_iff.1 (hVball (hCxball hz₀)),
        fun z hz => hmax hz⟩
    refine ⟨(1 - m) / 2, σ', by linarith, hσ's, fun v => (hσ'b v).1, hσ'r, fun z hz _ v => ?_⟩
    have hzC : z ∉ Cx := fun hh => by linarith [hmax z hh]
    rw [(hF'out z hzC v).eq_of_nhds]
    rfl
  · exact (hCxc.isClosed.isOpen_compl.eventually_mem hz).mono fun w hw => by
      simp only [hf', if_neg (show w ∉ Cx from hw)]
  · exact (hinopen.eventually_mem hz).mono fun w hw => by
      simp only [hf', if_pos (hinCx hw), (hF'in w hw 0).eq_of_nhds, hG₂, hK₂, hj, comp_apply]
      rw [map_zero, hθ0, map_zero]
      exact hk _
  · exact hjl z ((hin z).1 hz).1

omit [T2Space M] in
/-- The thickening of the disc over a coordinate disc about the meeting with `h`. -/
private theorem exists_discPlane {f : Plane → M} {F : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) {h : ℂ → M} {x : Plane} (hx : x ∈ ball (0 : Plane) 1)
    {β : ℂ → Plane} (hβ0 : β 0 = x) {V : Set Plane} (hVball : V ⊆ ball (0 : Plane) 1)
    (hβV : ∀ y, β y ∈ V) (hβs : ContDiff ℝ ∞ β)
    (hβl : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ β y)
    (hAt : Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) h f (-1) x)) :
    ∃ A : ℂ × ℂ → M, (A = fun p => F (β p.1, toPlane p.2)) ∧
      (∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ A p) ∧
      (∀ p, (𝓡∂ 4).IsInteriorPoint (A p)) ∧ (∀ y, A (y, 0) = f (β y)) ∧
      Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (fun y => A (y, 0)) (-1) 0) := by
  obtain ⟨A, hA⟩ : ∃ A : ℂ × ℂ → M, A = fun p => F (β p.1, toPlane p.2) := ⟨_, rfl⟩
  have hAm : ∀ p : ℂ × ℂ, ((β p.1, toPlane p.2) : Plane × Plane) ∈ unitDisc ×ˢ univ := fun p =>
    ⟨ball_subset_closedBall (hVball (hβV _)), mem_univ _⟩
  have hAl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ A p := fun p => by
    have hs : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((β p.1, toPlane p.2) : Plane × Plane) :=
      (hβs.comp contDiff_fst).prodMk (toPlane.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
    have hd : HasFDerivAt (Prod.map β toPlane) ((fderiv ℝ β p.1).prodMap
        (toPlane.toContinuousLinearEquiv : ℂ →L[ℝ] Plane)) p :=
      ((hβs.differentiable (by simp) p.1).hasFDerivAt).prodMap (p := p)
        toPlane.toContinuousLinearEquiv.hasFDerivAt
    rw [hA]
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q =>
        ((contMDiffOn_of_isNormalThickening hF).comp_contMDiff hs.contMDiff hAm) q) ?_
    rw [← mfderivWithin_univ]
    refine bijective_mfderivWithin_comp (contMDiffOn_of_isNormalThickening hF)
      (fun q _ => hAm q) (mem_univ p) uniqueDiffWithinAt_univ hd.hasFDerivWithinAt
      (Bijective.prodMap ?_ toPlane.bijective) (bijective_of_isNormalThickening hF (hAm p))
    have hb := ((hβl p.1).mfderivToContinuousLinearEquiv (by simp)).bijective
    change Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) β p.1) at hb
    rwa [mfderiv_eq_fderiv] at hb
  have hAint : ∀ p, (𝓡∂ 4).IsInteriorPoint (A p) := fun p => by
    show A p ∈ (𝓡∂ 4).interior M
    rw [hA]
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
    exact fun hb => (mem_sphere_zero_iff_norm.1 ((hF.mem_boundary_iff _ (hAm p).1 _).1 hb)).not_lt
      (mem_ball_zero_iff.1 (hVball (hβV _)))
  have hA0 : ∀ y, A (y, 0) = f (β y) := fun y => by
    rw [hA]
    simp only [map_zero]
    exact hF.apply_zero _ (hAm (y, 0)).1
  have hfx : MDifferentiableAt (𝓡 2) (𝓡∂ 4) f x :=
    ((isTubeOn_of_isNormalThickening hF).contMDiffOn_core.contMDiffAt
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)).mdifferentiableAt
      (by simp)
  have hAt' : Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (fun y => A (y, 0)) (-1) 0) := by
    rw [show (fun y => A (y, 0)) = f ∘ β from funext hA0]
    rw [← hβ0] at hfx hAt
    exact bijective_sumDeriv_comp hfx (hβs.contMDiff.mdifferentiableAt (by simp))
      ((hβl 0).mfderivToContinuousLinearEquiv (by simp)).bijective hAt
  exact ⟨A, hA, hAl, hAint, hA0, hAt'⟩

omit [T2Space M] in
/-- The tube of the sphere over the plane about the meeting with `h`. -/
private theorem exists_spherePlane (hH : IsSphereTube H) {k : TwoSphere → M}
    (hk : ∀ y, H (y, 0) = k y) {h : ℂ → M} {y₀ : TwoSphere}
    (hKt : Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) h k 1 y₀)) :
    ∃ K : ℂ × ℂ → M, (K = fun p => H (planeChart y₀ p.1, toPlane p.2)) ∧
      (∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K p) ∧
      (∀ p, (𝓡∂ 4).IsInteriorPoint (K p)) ∧ (∀ y, K (y, 0) = k (planeChart y₀ y)) ∧
      Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (fun y => K (y, 0)) 1 0) := by
  obtain ⟨K, hK⟩ : ∃ K : ℂ × ℂ → M, K = fun p => H (planeChart y₀ p.1, toPlane p.2) :=
    ⟨_, rfl⟩
  have hKl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K p := fun p => by
    rw [hK]
    exact isLocalDiffeomorph_tubeChart hH y₀ p
  have hKint : ∀ p, (𝓡∂ 4).IsInteriorPoint (K p) := fun p => by
    rw [hK]
    exact hH.mem_interior _
  have hK0 : ∀ y, K (y, 0) = k (planeChart y₀ y) := fun y => by
    rw [hK]
    simp only [map_zero]
    exact hk _
  have hkd : MDifferentiableAt (𝓡 2) (𝓡∂ 4) k y₀ := by
    rw [← funext hk]
    exact ((hH.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) y₀).mdifferentiableAt (by simp)
  have hKt' : Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (fun y => K (y, 0)) 1 0) := by
    rw [show (fun y => K (y, 0)) = k ∘ planeChart y₀ from funext hK0]
    have hl := isLocalDiffeomorph_planeChart y₀
    exact bijective_sumDeriv_comp (by rw [planeChart_zero]; exact hkd)
      (hl.contMDiff.mdifferentiableAt (by simp))
      ((hl 0).mfderivToContinuousLinearEquiv (by simp)).bijective
      (by rw [planeChart_zero]; exact hKt)
  exact ⟨K, hK, hKl, hKint, hK0, hKt'⟩

/-- **The disc tubed into the sphere.**  Off `Cx` it is the disc, on `inner` it is the sphere less
`Ck` through `j`, and in between it is embedded near the arc, off everything else there. -/
theorem exists_tubedDisc {f : Plane → M} {F : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) {k : TwoSphere → M} (hH : IsSphereTube H)
    (hk : ∀ y, H (y, 0) = k y) {h : ℂ → M} (hh : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ h)
    (hhi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) h z))
    (hhint : ∀ z, (𝓡∂ 4).IsInteriorPoint (h z))
    {Z₀ : Set ℂ} (hZ₀ : IsCompact Z₀) (hsegZ : ∀ t : ℝ, t ∈ Icc (-1) 1 → (t : ℂ) ∈ Z₀)
    (hhinj : InjOn h Z₀) {x : Plane} (hx : x ∈ ball (0 : Plane) 1) {y₀ : TwoSphere}
    (hx0 : f x = h (-1)) (hy0 : k y₀ = h 1)
    (hAt : Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) h f (-1) x))
    (hKt : Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) h k 1 y₀))
    {O : Set M} (hO : IsOpen O) (hhO : ∀ t : ℝ, t ∈ Icc (-1) 1 → h t ∈ O)
    {D : Set Plane} (hD : D ∈ 𝓝 x) (hDc : IsCompact D) (hDball : D ⊆ closedBall 0 1)
    (hDinj : InjOn f D)
    (hDh : ∀ z ∈ D, ∀ w ∈ Z₀, f z = h w → z = x)
    {Dk : Set TwoSphere} (hDk : Dk ∈ 𝓝 y₀) (hDkc : IsCompact Dk) (hDkinj : InjOn k Dk)
    (hDkh : ∀ y ∈ Dk, ∀ w ∈ Z₀, k y = h w → y = y₀) :
    ∃ (f' : Plane → M) (F' : Plane × Plane → M) (Cx inner : Set Plane) (Ck : Set TwoSphere)
      (j : Plane → TwoSphere),
      Manifold.IsNormalThickening f' F' ∧ IsRescaledNearRim F F' ∧
      IsClosed Cx ∧ Cx ⊆ D ∩ ball 0 1 ∧ x ∈ Cx ∧ (∀ z ∉ Cx, f' =ᶠ[𝓝 z] f) ∧
      IsOpen inner ∧ IsPreconnected inner ∧ inner ⊆ Cx ∧ Ck ⊆ Dk ∧ y₀ ∈ Ck ∧
      (∀ z ∈ inner, f' =ᶠ[𝓝 z] k ∘ j ∧ IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j z) ∧
      BijOn j inner Ckᶜ ∧ InjOn f' (Cx \ inner) ∧
      ∀ z ∈ Cx \ inner, f' z ∈ O ∧ (∀ w ∈ D \ Cx, f' z ≠ f w) ∧
        (∀ y ∈ Dk \ Ck, f' z ≠ k y) ∧ ∀ w ∈ Z₀, f' z ≠ h w := by
  classical
  obtain ⟨V, β, βi, hV, hVD, hβ0, hβV, hβiβ, hββi, hβs, hβis, hβl, hβib⟩ :=
    exists_coordDisc (inter_mem hD (isOpen_ball.mem_nhds hx))
  have hsub : ∀ y, β y ∈ D ∧ β y ∈ ball (0 : Plane) 1 := fun y => hVD (hβV y)
  obtain ⟨A, hA, hAl, hAint, hA0, hAt'⟩ :=
    exists_discPlane hF hx hβ0 (hVD.trans inter_subset_right) hβV hβs hβl hAt
  obtain ⟨K, hK, hKl, hKint, hK0, hKt'⟩ := exists_spherePlane hH hk hKt
  have hkc : Continuous k := by
    rw [← funext hk]
    exact hH.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  -- a radius on which the planes stay among the given discs
  obtain ⟨ε, hε, hεk⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isLocalDiffeomorph_planeChart y₀ 0).contMDiffAt.continuousAt.preimage_mem_nhds
      (by rw [planeChart_zero]; exact hDk))
  -- the room of the tube
  set C₁ : Set M := f '' (D \ β '' ball 0 ε)
  set C₂ : Set M := k '' (Dk \ planeChart y₀ '' ball 0 ε)
  have hC₁ : IsClosed C₁ := ((hDc.diff
    ((show IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ β from hβl).isOpenMap _
      isOpen_ball)).image_of_continuousOn
      ((isTubeOn_of_isNormalThickening hF).contMDiffOn_core.continuousOn.mono
        (sdiff_subset.trans hDball))).isClosed
  have hC₂ : IsClosed C₂ := ((hDkc.diff
    ((isLocalDiffeomorph_planeChart y₀).isOpenMap _ isOpen_ball)).image hkc).isClosed
  have hAh0 : A (0, 0) = h (-1) := by rw [hA0, hβ0, hx0]
  have hKh0 : K (0, 0) = h 1 := by rw [hK0, planeChart_zero, hy0]
  have hroom : ∀ t : ℝ, t ∈ Icc (-1) 1 → h t ∈ O ∩ (C₁ ∪ C₂)ᶜ := fun t ht => ⟨hhO t ht, by
    rintro (⟨z, ⟨hz, hzb⟩, he⟩ | ⟨y, ⟨hy, hyb⟩, he⟩)
    · exact hzb ⟨0, mem_ball_self hε, hβ0.trans (hDh z hz t (hsegZ t ht) he).symm⟩
    · exact hyb ⟨0, mem_ball_self hε,
        (planeChart_zero y₀).trans (hDkh y hy t (hsegZ t ht) he).symm⟩⟩
  obtain ⟨Φ, r, R, c, κ, σ, θ, hr, hrR, hRε, hc, hcr, hκ, ⟨hσ, hσi, L, hσL⟩, ⟨hθ, hθi, L', hθL⟩,
      hΦl, hΦA, hΦK, hΦinj, hΦmid⟩ :=
    exists_tubeSum hAl hAint hKl hKint hh hhi hhint hZ₀ hsegZ hhinj
      hAh0 hKh0
      hAt' hKt'
      (hO.inter (hC₁.union hC₂).isOpen_compl) hroom hε
      (fun y _ y' _ he => by
        simp only [hA0] at he
        rw [← hβiβ y, hDinj (hsub y).1 (hsub y').1 he, hβiβ])
      (fun y hy y' hy' he => injective_planeChart y₀ (hDkinj (hεk hy) (hεk hy')
        (by simpa only [← hK0] using he)))
      (fun y _ w hw he => by
        have := hDh _ (hsub y).1 w hw ((hA0 y).symm.trans he)
        rw [← hβiβ y, this, ← hβ0, hβiβ])
      (fun y hy w hw he => injective_planeChart y₀ ((hDkh _ (hεk (mem_closedBall_zero_iff.2 hy)) w
        hw ((hK0 y).symm.trans he)).trans (planeChart_zero y₀).symm))
  obtain ⟨a₀, -, ha₀⟩ := hθL 0
  obtain ⟨f', F', j, hF', hresc, hout, hinn, hbij, hmid⟩ :=
    exists_glued hF hH hk hV (hVD.trans inter_subset_right) hβV hβiβ hββi hβs hβis hβl hβib hr
      hrR hc hκ hσ hσi hσL hθ hθi (by rw [ha₀, smul_zero, map_zero]) hΦl
      (fun x v hxR => (hΦA x v hxR).trans (congrFun hA _))
      (fun x v hx hxr => (hΦK x v hx hxr).trans (congrFun hK _))
  refine ⟨f', F', β '' closedBall 0 R, β '' ball 0 r, planeChart y₀ '' closedBall 0 (c / r), j,
    hF', hresc, ((isCompact_closedBall 0 R).image hβs.continuous).isClosed,
    image_subset_iff.2 fun y _ => hsub y, ⟨0, mem_closedBall_self (hr.trans hrR).le, hβ0⟩, hout,
    (show IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ β from hβl).isOpenMap _ isOpen_ball,
    (convex_ball (0 : ℂ) r).isPreconnected.image _ hβs.continuous.continuousOn,
    image_mono ((ball_subset_ball hrR.le).trans ball_subset_closedBall),
    image_subset_iff.2 fun y hy => hεk (closedBall_subset_closedBall hcr.le hy),
    ⟨0, mem_closedBall_self (by positivity), planeChart_zero y₀⟩, hinn, hbij, ?_, ?_⟩
  · rintro z ⟨⟨y, hy, rfl⟩, hzi⟩ w ⟨⟨y', hy', rfl⟩, hwi⟩ he
    rw [hmid _ ⟨y, hy, rfl⟩ hzi, hmid _ ⟨y', hy', rfl⟩ hwi, hβiβ, hβiβ] at he
    rw [hΦinj ⟨not_lt.1 fun hh => hzi ⟨y, mem_ball_zero_iff.2 hh, rfl⟩,
        mem_closedBall_zero_iff.1 hy⟩
      ⟨not_lt.1 fun hh => hwi ⟨y', mem_ball_zero_iff.2 hh, rfl⟩,
        mem_closedBall_zero_iff.1 hy'⟩ he]
  · rintro z ⟨⟨y, hy, rfl⟩, hzi⟩
    obtain ⟨⟨hzO, hzC⟩, hzA, hzK, hzh⟩ := hΦmid y
      (not_lt.1 fun hh => hzi ⟨y, mem_ball_zero_iff.2 hh, rfl⟩) (mem_closedBall_zero_iff.1 hy)
    rw [hmid _ ⟨y, hy, rfl⟩ hzi, hβiβ]
    refine ⟨hzO, fun w hw he => ?_, fun q hq he => ?_, hzh⟩
    · by_cases hwb : w ∈ β '' ball 0 ε
      · obtain ⟨u, hu, rfl⟩ := hwb
        exact hzA u (not_le.1 fun hh => hw.2 ⟨u, mem_closedBall_zero_iff.2 hh, rfl⟩)
          (mem_ball_zero_iff.1 hu).le (he.trans (hA0 u).symm)
      · exact hzC (Or.inl ⟨w, ⟨hw.1, hwb⟩, he.symm⟩)
    · by_cases hqb : q ∈ planeChart y₀ '' ball 0 ε
      · obtain ⟨u, hu, rfl⟩ := hqb
        exact hzK u (not_le.1 fun hh => hq.2 ⟨u, mem_closedBall_zero_iff.2 hh, rfl⟩)
          (mem_ball_zero_iff.1 hu).le (he.trans (hK0 u).symm)
      · exact hzC (Or.inr ⟨q, ⟨hq.1, hqb⟩, he.symm⟩)

end DiscEmbedding

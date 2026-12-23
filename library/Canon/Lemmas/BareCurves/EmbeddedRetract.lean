/-
Embedded manifolds are smooth retracts of open sets.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Embedded manifolds are smooth retracts

The map to the nearest point of an embedded manifold, which need be neither compact nor closed, is
smooth near the manifold.

## Main results

* `BareCurves.exists_retraction_of_isEmbeddedSubmanifold`: the retraction, near the manifold.
* `BareCurves.isSmoothRetract_of_isEmbeddedSubmanifold`
-/

open BordismConstruction Filter Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Near a point of an embedded locally compact space there are nearest points, and they are close
to this point. -/
theorem exists_forall_nearest {X V : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [NormedAddCommGroup V] {e : X → V} (he : IsEmbedding e) {y₀ : X} {O : Set X} (hO : O ∈ 𝓝 y₀) :
    ∀ᶠ x in 𝓝 (e y₀), (∃ y, ∀ y', ‖x - e y‖ ≤ ‖x - e y'‖) ∧
      ∀ y, (∀ y', ‖x - e y‖ ≤ ‖x - e y'‖) → y ∈ O := by
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds hO
  obtain ⟨ε, hε, h⟩ := (Metric.nhds_basis_ball.comap e).mem_iff.1
    (he.isInducing.nhds_eq_comap y₀ ▸ hK)
  filter_upwards [Metric.ball_mem_nhds (e y₀) (half_pos hε)] with x hx
  rw [mem_ball_iff_norm] at hx
  have h1 (y : X) (hy : ‖x - e y‖ < ε / 2) : y ∈ K := h <| by
    rw [mem_preimage, mem_ball_iff_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (e y) x (e y₀)
    rw [norm_sub_rev (e y) x] at this
    linarith
  refine ⟨?_, fun y hy => hKO (h1 y ((hy y₀).trans_lt hx))⟩
  obtain ⟨y, -, hy⟩ := hKc.exists_isMinOn ⟨y₀, mem_of_mem_nhds hK⟩
    (f := fun y => ‖x - e y‖) (continuous_const.sub he.continuous).norm.continuousOn
  refine ⟨y, fun y' => ?_⟩
  by_cases hy' : y' ∈ K
  · exact hy hy'
  · exact (hy (mem_of_mem_nhds hK)).trans (hx.le.trans (not_lt.1 fun h' => hy' (h1 y' h')))

/-- The inverse function theorem, with an inverse that is smooth near the point. -/
private theorem exists_smooth_localInverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {H : F → F} {a : F} (hH : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ H z)
    (hi : Function.Injective (fderiv ℝ H a)) :
    ∃ L : F → F, (∀ᶠ y in 𝓝 (H a), ContDiffAt ℝ ∞ L y) ∧ ∀ᶠ z in 𝓝 a, L (H z) = z := by
  have := FiniteDimensional.complete ℝ F
  have hinf : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
    first | exact le_rfl | exact mod_cast le_top | simp
  have key (z : F) (hz : ContDiffAt ℝ ∞ H z) (e : F ≃L[ℝ] F)
      (he : (e : F →L[ℝ] F) = fderiv ℝ H z) :
      ∃ L : F → F, ContDiffAt ℝ ∞ L (H z) ∧ (∀ᶠ w in 𝓝 z, L (H w) = w) ∧
        ∀ᶠ y in 𝓝 (H z), H (L y) = y := by
    have hd : HasFDerivAt H (e : F →L[ℝ] F) z := by
      rw [he]
      exact (hz.differentiableAt (by simp)).hasFDerivAt
    have hs := hz.hasStrictFDerivAt' hd (by simp)
    have hL := hz.to_localInverse hd (by simp)
    exact ⟨_, hL, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have ha := hH.self_of_nhds
  obtain ⟨e, he⟩ : ∃ e : F ≃L[ℝ] F, (e : F →L[ℝ] F) = fderiv ℝ H a :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ H a : F →ₗ[ℝ] F) hi).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨L, hL, hl, hr⟩ := key a ha e he
  refine ⟨L, ?_, hl⟩
  have hLa : L (H a) = a := hl.self_of_nhds
  have hc : ∀ᶠ y in 𝓝 (H a), ContDiffAt ℝ 1 L y :=
    (hL.of_le (m := 1) (by first | exact mod_cast le_top | simp)).eventually
      (by first | simp | exact mod_cast ENat.coe_ne_top 1)
  have hn : Set.range ((↑) : (F ≃L[ℝ] F) → F →L[ℝ] F) ∈ 𝓝 (fderiv ℝ H a) := by
    rw [← he]
    exact e.nhds
  have hfc : ContinuousAt (fderiv ℝ H) a := (ha.fderiv_right (m := ∞) hinf).continuousAt
  have hq : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ H z ∧
      ∃ e' : F ≃L[ℝ] F, (e' : F →L[ℝ] F) = fderiv ℝ H z := by
    filter_upwards [hH, hfc.preimage_mem_nhds hn] with z h1 h2
    exact ⟨h1, h2⟩
  have ht : Tendsto L (𝓝 (H a)) (𝓝 a) := by
    have h := hL.continuousAt.tendsto
    rwa [hLa] at h
  filter_upwards [hr.eventually_nhds, hc, ht.eventually hq] with y h1 h2 h34
  obtain ⟨h3, e', h4⟩ := h34
  obtain ⟨M, hM, hMl, -⟩ := key (L y) h3 e' h4
  have hy : H (L y) = y := h1.self_of_nhds
  rw [hy] at hM
  refine hM.congr_of_eventuallyEq ?_
  filter_upwards [h1, h2.continuousAt.tendsto.eventually hMl] with y' h5 h6
  rw [h5] at h6
  exact h6.symm

/-- Near a point where a smooth map is immersive, the parameter of the nearest point is smooth. -/
private theorem exists_smooth_nearest {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {φ : P → W} {p : P} (hφ : ∀ᶠ u in 𝓝 p, ContDiffAt ℝ ∞ φ u)
    (hA : Function.Injective (fderiv ℝ φ p)) :
    ∃ (B : Set P) (s : W → P), IsOpen B ∧ p ∈ B ∧ ∀ᶠ x in 𝓝 (φ p), ContDiffAt ℝ ∞ s x ∧
      ∀ u ∈ B, (∀ v, ‖x - φ u‖ ≤ ‖x - φ v‖) → s x = u := by
  have hinf : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
    first | exact le_rfl | exact mod_cast le_top | simp
  -- the gradient, as a bilinear map
  obtain ⟨K, hK⟩ : ∃ K : W →L[ℝ] (P →L[ℝ] W) →L[ℝ] P,
      ∀ x T, K x T = 0 ↔ ∀ v, inner ℝ x (T v) = 0 := by
    obtain ⟨B, hB⟩ : ∃ B : W →L[ℝ] W →L[ℝ] ℝ, ∀ x y, B x y = inner ℝ x y :=
      ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun x y : W => inner ℝ x y) inner_add_left
        (fun c x y => real_inner_smul_left x y c) inner_add_right
        (fun c x y => real_inner_smul_right x y c)) 1
        (fun x y => by rw [one_mul]; exact norm_inner_le_norm x y), fun _ _ => rfl⟩
    let l : (P →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (P →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    have : FiniteDimensional ℝ (P →L[ℝ] ℝ) := Module.Finite.equiv l
    have hdim : Module.finrank ℝ (P →L[ℝ] ℝ) = Module.finrank ℝ P :=
      l.finrank_eq.symm.trans (by first | exact Subspace.dual_finrank_eq | simp)
    let J : (P →L[ℝ] ℝ) ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq hdim
    refine ⟨((ContinuousLinearMap.compL ℝ (P →L[ℝ] W) (P →L[ℝ] ℝ) P
      (J : (P →L[ℝ] ℝ) →L[ℝ] P)).comp (ContinuousLinearMap.compL ℝ P W ℝ)).comp B, fun x T => ?_⟩
    change J ((B x).comp T) = 0 ↔ _
    rw [J.map_eq_zero_iff, ContinuousLinearMap.ext_iff]
    exact forall_congr' fun v =>
      ⟨fun h => (hB x (T v)).symm.trans h, fun h => (hB x (T v)).trans h⟩
  have hKb : IsBoundedBilinearMap ℝ fun q : W × (P →L[ℝ] W) => K q.1 q.2 :=
    K.isBoundedBilinearMap
  let H : W × P → W × P := fun z => (z.1, K (φ z.2 - z.1) (fderiv ℝ φ z.2))
  have hH : ∀ᶠ z in 𝓝 (φ p, p), ContDiffAt ℝ ∞ H z := by
    filter_upwards [(continuous_snd.tendsto (φ p, p)).eventually hφ] with z hz
    have h1 : ContDiffAt ℝ ∞ (fun z : W × P => φ z.2) z := hz.comp z contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun z : W × P => fderiv ℝ φ z.2) z :=
      (hz.fderiv_right (m := ∞) hinf).comp z contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (fun z : W × P => (φ z.2 - z.1, fderiv ℝ φ z.2)) z :=
      (h1.sub contDiffAt_fst).prodMk h2
    have h4 := hKb.contDiff.contDiffAt.comp z h3
    exact contDiffAt_fst.prodMk h4
  have hinj (a : W × P) (ha : ContDiffAt ℝ ∞ φ a.2) (ha' : φ a.2 - a.1 = 0)
      (hA : Function.Injective (fderiv ℝ φ a.2)) : Function.Injective (fderiv ℝ H a) := by
    have h0 : HasFDerivAt (fun z : W × P => φ z.2)
        ((fderiv ℝ φ a.2).comp (ContinuousLinearMap.snd ℝ W P)) a :=
      (ha.differentiableAt (by simp)).hasFDerivAt.comp a hasFDerivAt_snd
    have h1 : HasFDerivAt (fun z : W × P => φ z.2 - z.1)
        ((fderiv ℝ φ a.2).comp (ContinuousLinearMap.snd ℝ W P) -
          ContinuousLinearMap.fst ℝ W P) a :=
      h0.sub hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : W × P => fderiv ℝ φ z.2)
        ((fderiv ℝ (fderiv ℝ φ) a.2).comp (ContinuousLinearMap.snd ℝ W P)) a :=
      ((ha.fderiv_right (m := ∞) hinf).differentiableAt (by simp)).hasFDerivAt.comp a
        hasFDerivAt_snd
    have h3 := (hKb.hasFDerivAt (φ a.2 - a.1, fderiv ℝ φ a.2)).comp a (h1.prodMk h2)
    have h4 : HasFDerivAt H _ a := HasFDerivAt.prodMk hasFDerivAt_fst h3
    rw [h4.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : K (φ a.2 - a.1) (fderiv ℝ (fderiv ℝ φ) a.2 v.2) +
        K (fderiv ℝ φ a.2 v.2 - v.1) (fderiv ℝ φ a.2) = 0 := congrArg Prod.snd hv
    have hz : K (φ a.2 - a.1) (fderiv ℝ (fderiv ℝ φ) a.2 v.2) = 0 := by simp [ha']
    rw [hz, zero_add, hv1, sub_zero] at hv2
    have h5 : fderiv ℝ φ a.2 v.2 = 0 := inner_self_eq_zero.1 ((hK _ _).1 hv2 v.2)
    exact Prod.ext hv1 (hA (h5.trans (_root_.map_zero (fderiv ℝ φ a.2)).symm))
  obtain ⟨L, hL, hl⟩ := exists_smooth_localInverse (H := H) hH
    (hinj (φ p, p) hφ.self_of_nhds (sub_self (φ p)) hA)
  have hHa : H (φ p, p) = (φ p, 0) := by simp [H]
  rw [hHa] at hL
  have hmin : ∀ᶠ z : W × P in 𝓝 (φ p, p),
      (∀ v, ‖z.1 - φ z.2‖ ≤ ‖z.1 - φ v‖) → (L (z.1, 0)).2 = z.2 := by
    filter_upwards [hl, (continuous_snd.tendsto (φ p, p)).eventually hφ] with z hz hz' hm
    have h1 := (hz'.differentiableAt (by simp)).hasFDerivAt.sub_const z.1
    have h2 : IsLocalMin (fun u => ‖φ u - z.1‖ ^ 2) z.2 := Eventually.of_forall fun u =>
      pow_le_pow_left₀ (norm_nonneg _)
        (by rw [norm_sub_rev (φ z.2), norm_sub_rev (φ u)]; exact hm u) 2
    have h3 := h2.hasFDerivAt_eq_zero h1.norm_sq
    have h4 : K (φ z.2 - z.1) (fderiv ℝ φ z.2) = 0 := (hK _ _).2 fun v => by
      have h5 := DFunLike.congr_fun h3 v
      simpa [inner_sub_left] using h5
    have h6 : H z = (z.1, 0) := congrArg (Prod.mk z.1) h4
    rw [h6] at hz
    exact congrArg Prod.snd hz
  obtain ⟨U, B, hU, hpU, hB, hpB, hUB⟩ := mem_nhds_prod_iff'.1 hmin
  refine ⟨B, fun x => (L (x, 0)).2, hB, hpB, ?_⟩
  have ht : Tendsto (fun x : W => (x, (0 : P))) (𝓝 (φ p)) (𝓝 (φ p, 0)) :=
    (by fun_prop : Continuous fun x : W => (x, (0 : P))).tendsto (φ p)
  filter_upwards [ht.eventually hL, hU.mem_nhds hpU] with x hx hxU
  have h5 : ContDiffAt ℝ ∞ (fun x : W => (x, (0 : P))) x := contDiffAt_id.prodMk contDiffAt_const
  exact ⟨(hx.comp x h5).snd, fun u hu hm => hUB (Set.mk_mem_prod hxU hu) hm⟩

/-- The manifold `M` is a **smooth retract** of an open subset of a vector space. -/
private def IsSmoothRetract {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (κ : M → W) (O : Set W) (ρ : W → M),
    ContMDiff I 𝓘(ℝ, W) ∞ κ ∧ IsOpen O ∧ ContMDiffOn 𝓘(ℝ, W) I ∞ ρ O ∧ (∀ x, κ x ∈ O) ∧
      ∀ x, ρ (κ x) = x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [Nonempty X] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An open set around an embedded manifold has a smooth retraction onto it. -/
theorem exists_retraction_of_isEmbeddedSubmanifold {w : X → V}
    (hw : IsEmbeddedSubmanifold 𝓘(ℝ, E) 𝓘(ℝ, V) w) : ∃ (O : Set V) (ρ : V → X), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ O ∧ (∀ x, w x ∈ O) ∧ ∀ x, ρ (w x) = x := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E) (M := X)
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : X → W := toEuclidean ∘ w
  have he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e := toEuclidean.contDiff.contMDiff.comp hw.contMDiff
  have hei : IsEmbedding e := toEuclidean.toHomeomorph.isEmbedding.comp hw.isEmbedding
  let r : W → X := fun x =>
    if h : ∃ y, ∀ y', ‖x - e y‖ ≤ ‖x - e y'‖ then h.choose else Classical.arbitrary X
  have hr (x : W) (h : ∃ y, ∀ y', ‖x - e y‖ ≤ ‖x - e y'‖) (y' : X) :
      ‖x - e (r x)‖ ≤ ‖x - e y'‖ := by
    simp only [r, dif_pos h]
    exact h.choose_spec y'
  have hloc (y₀ : X) : ∀ᶠ x in 𝓝 (e y₀), ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E) ∞ r x := by
    set c := extChartAt 𝓘(ℝ, E) y₀
    let φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → W := e ∘ c.symm ∘ toEuclidean.symm
    have hT : IsOpen (toEuclidean.symm ⁻¹' c.target) :=
      (isOpen_extChartAt_target y₀).preimage toEuclidean.symm.continuous
    have hφ : ContDiffOn ℝ ∞ φ (toEuclidean.symm ⁻¹' c.target) :=
      (contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀))).comp
        toEuclidean.symm.contDiff.contDiffOn fun u hu => hu
    have hA : Function.Injective (fderiv ℝ φ (toEuclidean (c y₀))) := by
      have h : Function.Injective (fderiv ℝ (w ∘ c.symm) (c y₀)) := by
        have h := hw.injective_mfderiv y₀
        rw [(hw.contMDiff.mdifferentiableAt (by simp)).mfderiv] at h
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.id_comp, modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h
        exact h
      have h1 : HasFDerivAt (w ∘ c.symm) (fderiv ℝ (w ∘ c.symm) (c y₀))
          (toEuclidean.symm (toEuclidean (c y₀))) := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (((contMDiffOn_iff_contDiffOn.1 (hw.contMDiff.comp_contMDiffOn
          (contMDiffOn_extChartAt_symm y₀))).contDiffAt
            (extChartAt_target_mem_nhds y₀)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt φ _ (toEuclidean (c y₀)) :=
        toEuclidean.hasFDerivAt.comp _ (h1.comp _ toEuclidean.symm.hasFDerivAt)
      rw [h2.fderiv]
      exact toEuclidean.injective.comp (h.comp (toEuclidean (E := E)).symm.injective)
    have hy₀T : toEuclidean (c y₀) ∈ toEuclidean.symm ⁻¹' c.target := by simp [c]
    obtain ⟨B, s, hB, hy₀B, hs⟩ := exists_smooth_nearest (φ := φ) (p := toEuclidean (c y₀))
      (by filter_upwards [hT.mem_nhds hy₀T] with u hu using hφ.contDiffAt (hT.mem_nhds hu)) hA
    have hφy₀ : φ (toEuclidean (c y₀)) = e y₀ := by simp [φ, c]
    rw [hφy₀] at hs
    have hO : c.source ∩ c ⁻¹' (toEuclidean ⁻¹' B) ∈ 𝓝 y₀ :=
      ((continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀)
        (hB.preimage toEuclidean.continuous)).mem_nhds ⟨mem_extChartAt_source y₀, hy₀B⟩
    have hev : ∀ᶠ x in 𝓝 (e y₀), r x = c.symm (toEuclidean.symm (s x)) ∧ ContDiffAt ℝ ∞ s x ∧
        toEuclidean.symm (s x) ∈ c.target := by
      filter_upwards [exists_forall_nearest hei hO, hs] with x ⟨hx, hx'⟩ ⟨h4, hxB⟩
      obtain ⟨h1, h2⟩ := hx' (r x) (hr x hx)
      have h3 : s x = toEuclidean (c (r x)) := hxB _ h2 fun v => by
        simp only [φ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, c.left_inv h1]
        exact hr x hx _
      rw [h3, ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨(c.left_inv h1).symm, h4, c.map_source h1⟩
    filter_upwards [hev.eventually_nhds] with x hx
    obtain ⟨-, h1, h2⟩ := hx.self_of_nhds
    refine (((contMDiffOn_extChartAt_symm y₀).contMDiffAt
      ((isOpen_extChartAt_target y₀).mem_nhds h2)).comp x
        (toEuclidean.symm.contDiff.contDiffAt.comp x h1).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hx] with z hz using hz.1
  refine ⟨toEuclidean ⁻¹' interior {x | ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E) ∞ r x}, r ∘ toEuclidean,
    isOpen_interior.preimage toEuclidean.continuous, fun x hx =>
      (ContMDiffAt.comp x (interior_subset hx)
        toEuclidean.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt,
    fun y => mem_interior_iff_mem_nhds.2 (hloc y), fun y => hei.injective ?_⟩
  have h := hr (e y) ⟨y, fun y' => by simp⟩ y
  rwa [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, eq_comm] at h

/-- **Embedded manifolds are smooth retracts** of open sets. -/
theorem isSmoothRetract_of_isEmbeddedSubmanifold {w : X → V}
    (hw : IsEmbeddedSubmanifold 𝓘(ℝ, E) 𝓘(ℝ, V) w) : IsSmoothRetract 𝓘(ℝ, E) X := by
  obtain ⟨O, ρ, h⟩ := exists_retraction_of_isEmbeddedSubmanifold hw
  exact ⟨V, inferInstance, inferInstance, w, O, ρ, hw.contMDiff, h⟩

end BareCurves

/-
The quotient of a compact connected Lie group by its centre is locally Euclidean.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CoveringGroup
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.SingularElements
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Goldman.Ergodicity.MassBound.AdjointBall
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus

/-!
# The quotient by the centre and its universal cover

In a faithful unitary representation a small neighbourhood of the identity is the injective image
of the product of small exponentials of the centre of the Lie algebra and of a complement `W`.
So `W` is a chart of the quotient by the centre at the identity, the quotient has a universal
cover, and this is a topological group mapping onto it with central discrete kernel.

## Main results

* `Goldman.CompactErgodicity.exists_nhds_injOn_expMap_mul`: products of two exponentials near `1`.
* `Goldman.CompactErgodicity.exists_chart_quotient_center`: the chart.
* `Goldman.CompactErgodicity.exists_universalCover_quotient_center`: the covering group.
-/

open Filter Function LieGroup LieGroup.ChartCalculus NormedSpace Set
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity

/-- The centre of a Hausdorff topological group is closed. -/
theorem isClosed_center (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] : IsClosed (Subgroup.center G : Set G) := by
  rw [show (Subgroup.center G : Set G) = ⋂ k, {z | k * z = z * k} by
    ext; simp [Subgroup.mem_center_iff]]
  exact isClosed_iInter fun k => isClosed_eq (continuous_const_mul k) (continuous_mul_const k)

/-- Composed with a left inverse of `A + B`, a product of exponentials `exp (A x) * exp (B x)` is
injective near `0` and carries neighbourhoods of `0` to neighbourhoods of its value at `0`. -/
theorem exists_nhds_injOn_exp_mul_exp {V 𝔸 : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : V →L[ℝ] 𝔸)
    (L : 𝔸 →L[ℝ] V) (hL : ∀ v, L (A v + B v) = v) :
    ∃ S ∈ 𝓝 (0 : V), InjOn (fun v => L (exp (A v) * exp (B v))) S ∧
      ∀ T ∈ 𝓝 (0 : V), (fun v => L (exp (A v) * exp (B v))) '' T ∈ 𝓝 (L 1) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have he : HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
  have hA : HasStrictFDerivAt (fun v => exp (A v)) A 0 := by
    exact ((show HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (A 0) by
      rwa [map_zero]).comp (0 : V) A.hasStrictFDerivAt).congr_fderiv (by ext v; simp)
  have hB : HasStrictFDerivAt (fun v => exp (B v)) B 0 := by
    exact ((show HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (B 0) by
      rwa [map_zero]).comp (0 : V) B.hasStrictFDerivAt).congr_fderiv (by ext v; simp)
  have hd : HasStrictFDerivAt (fun v => L (exp (A v) * exp (B v)))
      ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 :=
    (L.hasStrictFDerivAt.comp (0 : V) (hA.mul' hB)).congr_fderiv <| by
      ext v
      simpa [add_comm] using hL v
  set e := hd.toOpenPartialHomeomorph (fun v => L (exp (A v) * exp (B v)))
  refine ⟨e.source, e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source, e.injOn,
    fun T hT => ?_⟩
  have := hd.map_nhds_eq_of_equiv
  simp only [map_zero, exp_zero, mul_one] at this
  rw [← this]
  exact image_mem_map hT

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : Type u) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- A continuous map, injective on a closed ball of a finite-dimensional space and carrying the
open ball to a neighbourhood of `y`, is the inverse of a chart at `y`. -/
theorem exists_openPartialHomeomorph_of_injOn_closedBall {W Q : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace Q] [T2Space Q] {f : W → Q}
    (hf : Continuous f) {r : ℝ} (hinj : InjOn f (Metric.closedBall 0 r)) {y : Q}
    (himg : f '' Metric.ball 0 r ∈ 𝓝 y) : ∃ e : OpenPartialHomeomorph Q W, y ∈ e.source := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.1 himg
  set U : Set W := Metric.ball 0 r ∩ f ⁻¹' V
  have hUo : IsOpen U := Metric.isOpen_ball.inter (hVo.preimage hf)
  have hbij : BijOn f U V :=
    ⟨fun w hw => hw.2, hinj.mono fun w hw => Metric.ball_subset_closedBall hw.1, fun z hz => by
      obtain ⟨w, hw, rfl⟩ := hV hz
      exact ⟨w, ⟨hw, hz⟩, rfl⟩⟩
  let pe := hbij.toPartialEquiv
  have hsymm : ContinuousOn pe.symm V := by
    have : CompactSpace (Metric.closedBall (0 : W) r) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 r)
    let F : Metric.closedBall (0 : W) r → Q := fun w => f w
    have hF := (hf.comp continuous_subtype_val).isClosedEmbedding (f := F)
      fun a b h => Subtype.ext (hinj a.2 b.2 h)
    let σ : V → Metric.closedBall (0 : W) r := fun z =>
      ⟨pe.symm z, Metric.ball_subset_closedBall (pe.map_target z.2).1⟩
    have hσ : Continuous σ := by
      rw [hF.isEmbedding.isInducing.continuous_iff,
        show F ∘ σ = Subtype.val from funext fun z => pe.right_inv z.2]
      exact continuous_subtype_val
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hσ)
  exact ⟨{ toPartialEquiv := pe.symm, continuousOn_toFun := hsymm,
           continuousOn_invFun := hf.continuousOn, open_source := hVo, open_target := hUo }, hyV⟩

variable {E G} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ) (hinj : Injective φ) {ex : E → G}
  (hex : ∀ v, φ (ex v) = exp (repDeriv φ v)) (hexc : Continuous ex)

omit [ConnectedSpace G] in
include hφ hinj hex hexc in
/-- **Products of two exponentials near the identity.**  If `P + Q` is the identity then
`v ↦ ex (P v) * ex (Q v)` is injective near `0` and carries neighbourhoods of `0` to
neighbourhoods of `1`. -/
theorem exists_nhds_injOn_expMap_mul (P Q : E →L[ℝ] E) (h : ∀ v, P v + Q v = v) :
    ∃ S ∈ 𝓝 (0 : E), InjOn (fun v => ex (P v) * ex (Q v)) S ∧
      ∀ T ∈ 𝓝 (0 : E), (fun v => ex (P v) * ex (Q v)) '' T ∈ 𝓝 (1 : G) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨L₀, hL₀⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let L : A →L[ℝ] E := LinearMap.toContinuousLinearMap L₀
  have hL : ∀ u, L (repDeriv φ u) = u := fun u => LinearMap.congr_fun hL₀ u
  obtain ⟨S, hS, hSinj, himg⟩ := exists_nhds_injOn_exp_mul_exp ((repDeriv φ).comp P)
    ((repDeriv φ).comp Q) L fun v => by simp [hL, h]
  obtain ⟨U, hU, hUinj⟩ := exists_nhds_one_injOn hφ hL
  have hLΦ : ∀ v, L (φ (ex (P v) * ex (Q v))) =
      L (exp ((repDeriv φ).comp P v) * exp ((repDeriv φ).comp Q v)) := fun v => by simp [hex]
  have hΦ0 : ex (P 0) * ex (Q 0) = 1 := hinj (by simp [hex])
  refine ⟨S, hS, fun v hv w hw h => hSinj hv hw
    ((hLΦ v).symm.trans ((congrArg (fun k => L (φ k)) h).trans (hLΦ w))), fun T hT => ?_⟩
  have h1 : T ∩ (fun v => ex (P v) * ex (Q v)) ⁻¹' U ∈ 𝓝 (0 : E) := inter_mem hT
    (((hexc.comp P.continuous).mul (hexc.comp Q.continuous)).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (ex (P 0) * ex (Q 0)) by rwa [hΦ0]))
  have h2 := (L.continuous.comp hφ).continuousAt.preimage_mem_nhds (x := (1 : G))
    (by simpa using himg _ h1)
  filter_upwards [hU, h2] with k hk hk'
  obtain ⟨v, hv, hvk⟩ := hk'
  exact ⟨v, hv.1, hUinj hv.2 hk ((hLΦ v).trans hvk)⟩

omit [ConnectedSpace G] in
include hφ hinj hex hexc in
/-- Central elements near the identity are exponentials of small central vectors. -/
theorem eventually_exists_expMap_eq_of_mem_center
    (heq : ∀ k v, ex (chartAd 𝓘(ℝ, E) k v) = k * ex v * k⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in 𝓝 (1 : G), k ∈ Subgroup.center G →
      ∃ a ∈ centerSubmodule 𝓘(ℝ, E) G, ex a = k ∧ ‖a‖ < δ := by
  have hex0 : ex 0 = 1 := hinj (by simp [hex])
  obtain ⟨S, hS, hSinj, himg⟩ := exists_nhds_injOn_expMap_mul hφ hinj hex hexc
    (ContinuousLinearMap.id ℝ E) 0 fun v => by simp
  obtain ⟨M, hM1, hM⟩ := exists_norm_chartAd_le (E := E) (G := G)
  obtain ⟨η, hη, hηS⟩ := Metric.mem_nhds_iff.1 hS
  have hM0 : 0 < M := by linarith
  filter_upwards [himg _ (Metric.ball_mem_nhds (0 : E)
    (show 0 < min δ η / M from div_pos (lt_min hδ hη) hM0))] with k hk hkc
  obtain ⟨a, ha, hak⟩ := hk
  simp only [ContinuousLinearMap.id_apply, zero_apply, hex0, mul_one] at hak
  rw [mem_ball_zero_iff] at ha
  have haδ : ‖a‖ < min δ η := ha.trans_le (div_le_self (le_min hδ.le hη.le) hM1)
  refine ⟨a, invariants_chartAdRep_le_center 𝓘(ℝ, E) fun h => hSinj (hηS ?_)
    (hηS (mem_ball_zero_iff.2 (haδ.trans_le (min_le_right _ _)))) ?_, hak,
    haδ.trans_le (min_le_left _ _)⟩
  · refine mem_ball_zero_iff.2 (((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM h) (norm_nonneg _))).trans_lt ?_)
    rw [lt_div_iff₀ hM0] at ha
    linarith [min_le_right δ η]
  · simp only [chartAdRep_apply, ContinuousLinearMap.id_apply, zero_apply, hex0, mul_one, heq, hak,
      Subgroup.mem_center_iff.1 hkc h, mul_inv_cancel_right]

variable (E G)

/-- **The chart of the quotient by the centre at the identity.** -/
theorem exists_chart_quotient_center [IsTopologicalGroup G] :
    ∃ (W : Submodule ℝ E) (e : OpenPartialHomeomorph (G ⧸ Subgroup.center G) W),
      1 ∈ e.source := by
  obtain ⟨N, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, heq, -, hcomm, -⟩ := exists_smooth_exponential (E := E) hι hinj
  set z := centerSubmodule 𝓘(ℝ, E) G
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (z : Submodule ℝ E)
  have hzc : ∀ a ∈ z, ex a ∈ Subgroup.center G := fun a ha => Subgroup.mem_center_iff.2 fun k =>
    (hcomm k a (chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) ha k)).eq
  let pz : E →L[ℝ] E := LinearMap.toContinuousLinearMap (z.subtype ∘ₗ z.projectionOnto W hW)
  let pw : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - pz
  have hpzW : ∀ v ∈ W, pz v = 0 := fun v hv => by
    simp [pz, Submodule.projectionOnto_apply_eq_zero_iff hW |>.2 hv]
  have hpzz : ∀ v ∈ z, pz v = v := fun v hv => by
    simp [pz, Submodule.projectionOnto_apply_left hW ⟨v, hv⟩]
  have hpw : ∀ v, pw v ∈ W := fun v => by
    have h : z.projectionOnto W hW (v - pz v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (Submodule.projectionOnto_apply_left hW (z.projectionOnto W hW v)).symm
    exact (Submodule.projectionOnto_apply_eq_zero_iff hW).1 h
  obtain ⟨S, hS, hSinj, himg⟩ := exists_nhds_injOn_expMap_mul hι hinj hex hexs.continuous pz pw
    fun v => by simp [pw]
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
  -- a ball of `W` injecting into the quotient
  have hc : Tendsto (fun p : W × W => (ex (p.1 : E))⁻¹ * ex p.2) (𝓝 (0, 0)) (𝓝 1) :=
    ((hexs.continuous.comp (continuous_subtype_val.comp continuous_fst)).inv.mul
      (hexs.continuous.comp (continuous_subtype_val.comp continuous_snd))).tendsto' _ _
      (by simp [hex0])
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (hc.eventually
    (eventually_exists_expMap_eq_of_mem_center hι hinj hex hexs.continuous heq (half_pos hδ)))
  set r := min (r₀ / 2) (δ / 3)
  have hr : 0 < r := lt_min (half_pos hr₀) (by linarith)
  let f : W → G ⧸ Subgroup.center G := fun w => ((ex (w : E) : G) : G ⧸ Subgroup.center G)
  have hfinj : InjOn f (Metric.closedBall 0 r) := by
    intro w hw w' hw' h
    rw [mem_closedBall_zero_iff] at hw hw'
    obtain ⟨a, ha, hak, haδ⟩ := hball (show ((w, w') : W × W) ∈ Metric.ball (0, 0) r₀ from
      mem_ball_zero_iff.2 (max_lt (hw.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀)))
        (hw'.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))))) (QuotientGroup.eq.1 h)
    have hwn : ‖(w : E)‖ ≤ δ / 3 := hw.trans (min_le_right _ _)
    have hwn' : ‖(w' : E)‖ ≤ δ / 3 := hw'.trans (min_le_right _ _)
    have hsum : pz (a + w) = a := by rw [map_add, hpzz a ha, hpzW w w.2, add_zero]
    have key : a + (w : E) = w' := by
      refine hSinj (hδS (mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by linarith))))
        (hδS (mem_ball_zero_iff.2 (by linarith))) ?_
      simp only [pw, sub_apply, ContinuousLinearMap.id_apply, hsum, hpzW w' w'.2, add_sub_cancel_left,
        sub_zero, hex0, one_mul]
      rw [← (hcomm (ex w) a (chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) ha _)).eq, hak,
        mul_inv_cancel_left]
    have ha0 : a = 0 := by
      have := congrArg pz key
      rwa [hsum, hpzW w' w'.2] at this
    exact Subtype.ext (by simpa [ha0] using key)
  have hfimg : f '' Metric.ball 0 r ∈ 𝓝 (1 : G ⧸ Subgroup.center G) := by
    have h := (QuotientGroup.isOpenMap_coe (N := Subgroup.center G)).image_mem_nhds (x := (1 : G))
      (himg _ (((pw.continuous.subtype_mk hpw).tendsto' 0 0 (Subtype.ext (map_zero pw))).eventually
        (Metric.ball_mem_nhds _ hr)))
    refine mem_of_superset h ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, hv, QuotientGroup.eq.2 ?_⟩
    have hpzv : pz v ∈ z := (z.projectionOnto W hW v).2
    have hzv := hzc _ hpzv
    show (ex (pw v))⁻¹ * (ex (pz v) * ex (pw v)) ∈ Subgroup.center G
    rwa [← Subgroup.mem_center_iff.1 hzv (ex (pw v)), inv_mul_cancel_left]
  have := isClosed_center G
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_of_injOn_closedBall (f := f)
    (continuous_quotient_mk'.comp (hexs.continuous.comp continuous_subtype_val)) hfinj hfimg
  exact ⟨W, e, he⟩

include E in
/-- **The universal cover of the quotient by the centre**, a topological group. -/
theorem exists_universalCover_quotient_center [IsTopologicalGroup G] :
    ∃ (P : Type u) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P)
      (_ : SimplyConnectedSpace P) (_ : LocallyPathConnectedSpace P) (_ : T2Space P)
      (p : P →* G ⧸ Subgroup.center G), IsCoveringMap p ∧ Surjective p ∧
        ∀ z, p z = 1 → z ∈ Subgroup.center P := by
  obtain ⟨W, e, he⟩ := exists_chart_quotient_center E G
  let Q := G ⧸ Subgroup.center G
  have := isClosed_center G
  let ch : ∀ q : Q, OpenPartialHomeomorph Q W := fun q =>
    (Homeomorph.mulLeft q⁻¹).toOpenPartialHomeomorph.trans e
  let _ : ChartedSpace W Q :=
    { atlas := Set.range ch
      chartAt := ch
      mem_chart_source := fun q => by simp [ch, he]
      chart_mem_atlas := fun q => mem_range_self q }
  have : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace E G
  have : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
  have : PathConnectedSpace Q :=
    QuotientGroup.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  have : LocallyPathConnectedSpace Q := ChartedSpace.locallyPathConnectedSpace W Q
  obtain ⟨P, tP, p, hp, hs, hsc⟩ :=
    (ChartedSpace.semilocallySimplyConnected W Q).exists_isCoveringMap_simplyConnectedSpace
  have : LocallyPathConnectedSpace P := hp.locallyPathConnectedSpace
  have : T2Space P := ⟨fun a b hab => by
    by_cases h : p a = p b
    · exact hp.isSeparatedMap a b h hab
    · exact separated_by_continuous hp.continuous h⟩
  obtain ⟨gP, hgP, hmul, hker⟩ := hp.exists_isTopologicalGroup hs
  exact ⟨P, gP, tP, hgP, hsc, inferInstance, inferInstance, MonoidHom.mk' p hmul, hp, hs, hker⟩

end Goldman.CompactErgodicity

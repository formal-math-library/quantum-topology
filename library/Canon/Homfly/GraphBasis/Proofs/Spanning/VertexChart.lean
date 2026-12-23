/-
A column round a plaque and the short ends of its legs.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Homfly.GraphBasis.Proofs.Spanning.LegGraph
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexMap
import Canon.Lemmas.Knot.SumConcordance.Tube

/-!
# The chart of a coupon

An embedded square and the short ends of the legs on its bases lie in an embedded column in which
the square is the standard square and the legs are graphs over the height that end straight at
given places in the middle lines of the two faces.

## Main results

* `SkeinStructure.GraphBasis.exists_couponChart`: the chart of a coupon.
* `SkeinStructure.GraphBasis.exists_vertexChart`: that of a coupon with all legs on its top base.
-/

open RibbonGraphB DGGPR.Spanning Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

/-- Round a compact piece on which a map of space is an injective immersion with values in an open
set it stays so. -/
theorem exists_tubeRadius {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hinj : InjOn Φ K)
    (hdet : ∀ v ∈ K, 0 < det3 (fderiv ℝ Φ v (1, 0, 0)) (fderiv ℝ Φ v (0, 1, 0))
      (fderiv ℝ Φ v (0, 0, 1))) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hKO : MapsTo Φ K O) :
    ∃ r > 0, InjOn Φ (Metric.thickening r K) ∧ ∀ v ∈ Metric.thickening r K, Φ v ∈ O ∧
      0 < det3 (fderiv ℝ Φ v (1, 0, 0)) (fderiv ℝ Φ v (0, 1, 0)) (fderiv ℝ Φ v (0, 0, 1)) := by
  obtain ⟨r₀, hr₀, hr₀inj, -⟩ := NormalBand.exists_pos_injOn_thickening (hΦ.of_le (by simp)) hK
    hinj fun v hv => injective_of_det3_pos _ (hdet v hv)
  have hcd : ∀ v : ℝ × ℝ × ℝ, Continuous fun w => fderiv ℝ Φ w v := fun v =>
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : Continuous fun w => det3 (fderiv ℝ Φ w (1, 0, 0)) (fderiv ℝ Φ w (0, 1, 0))
      (fderiv ℝ Φ w (0, 0, 1)) := by
    have := hcd (1, 0, 0)
    have := hcd (0, 1, 0)
    have := hcd (0, 0, 1)
    simp only [det3]
    fun_prop
  obtain ⟨r₁, hr₁, hr₁m⟩ := hK.exists_thickening_subset_open
    ((hO.preimage hΦ.continuous).inter (isOpen_lt continuous_const hdc))
    fun v hv => ⟨hKO hv, hdet v hv⟩
  exact ⟨min r₀ r₁, lt_min hr₀ hr₁, hr₀inj.mono (Metric.thickening_mono (min_le_left _ _) _),
    fun v hv => hr₁m (Metric.thickening_mono (min_le_right _ _) _ hv)⟩

/-- A leg on the bottom base is a leg on the top base of the square turned over, with the opposite
framing. -/
theorem isLegAt_turn {γ ν : ℝ → ℝ × ℝ × ℝ} {P : ℝ × ℝ → ℝ × ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    {e top : Bool} {x : ℝ} (h : IsLegAt γ ν P e top x) :
    IsLegAt γ (fun s => (if top then 1 else -1 : ℝ) • ν s)
      (fun q => P (q.1, if top then q.2 else 1 - q.2)) e true x := by
  cases top
  · obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
    have hd : HasFDerivAt (fun q : ℝ × ℝ => P (q.1, 1 - q.2)) ((fderiv ℝ P (x, 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))) (x, 1) := by
      have h4 : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, 1 - q.2) : ℝ × ℝ))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, 1) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub 1)
      have h5 := (hP.differentiable (by simp) (x, 1 - 1)).hasFDerivAt
      rw [sub_self] at h5
      exact HasFDerivAt.comp (x, (1 : ℝ)) (by simpa using h5) h4
    have e1 : level true = 1 := if_pos rfl
    have e0 : level false = 0 := if_neg Bool.false_ne_true
    have d1 : ((fderiv ℝ P (x, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (-ContinuousLinearMap.snd ℝ ℝ ℝ))) (1, 0) = fderiv ℝ P (x, 0) (1, 0) := by simp
    have d2 : ((fderiv ℝ P (x, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (-ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 1) = -fderiv ℝ P (x, 0) (0, 1) := by
      rw [← map_neg]
      simp
    rw [e0] at h1 h2 h3
    simp only [IsLegAt, Bool.false_eq_true, if_false, e1, sub_self, hd.fderiv, d1, d2]
    refine ⟨h1, ⟨a, b, hb, ?_⟩, ?_⟩
    · rw [h2]
      simp [outward]
    · have : det3 (fderiv ℝ P (x, 0) (1, 0)) (-fderiv ℝ P (x, 0) (0, 1)) ((-1 : ℝ) • ν (level e)) =
          det3 (fderiv ℝ P (x, 0) (1, 0)) (fderiv ℝ P (x, 0) (0, 1)) (ν (level e)) := by
        simp only [det3, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rwa [this]
  · simpa using h

/-- **The chart of a coupon.**  An embedded square in an open set and the short ends of the legs
attached to its bases lie in an embedded column in the open set in which the square is the
standard square and the legs are framed graphs over the height that run straight to given places
of the middle lines of the two faces; no other short points of the legs are in the column. -/
theorem exists_couponChart {n : Bool → ℕ} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    {P : ℝ × ℝ → ℝ × ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (himm : ∀ q ∈ unitSquare, Injective (fderiv ℝ P q)) (hinj : InjOn P unitSquare)
    (hPO : ∀ q ∈ unitSquare, P q ∈ O) {γ ν : ∀ top, Fin (n top) → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ top i, ContDiff ℝ ∞ (γ top i)) (hν : ∀ top i, ContDiff ℝ ∞ (ν top i))
    {x y : ∀ top, Fin (n top) → ℝ} (hx : ∀ top, StrictMono (x top))
    (hy : ∀ top, StrictMono (y top)) (hxm : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1)
    (hym : ∀ top i, y top i ∈ Ioo (0 : ℝ) 1)
    (hleg : ∀ top i, IsLegAt (γ top i) (ν top i) P false top (x top i))
    {η : ℝ} (hη : 0 < η) (hγP : ∀ top i, ∀ s ∈ Ioc 0 η, γ top i s ∉ P '' unitSquare) :
    ∃ (δ : ℝ) (U : Set (ℝ × ℝ × ℝ)) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (a b σ τ : ∀ top, Fin (n top) → ℝ → ℝ),
      0 < δ ∧ δ < 1 / 3 ∧ IsOpen U ∧ column ⊆ U ∧ ContDiffOn ℝ ∞ Ψ U ∧ InjOn Ψ U ∧ MapsTo Ψ U O ∧
      (∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
        (fderiv ℝ Ψ p (0, 0, 1))) ∧
      (∀ q ∈ unitSquare, Ψ (RibbonDiagramB.square q) = P q) ∧ ∀ top,
      (∀ i, ContDiff ℝ ∞ (a top i) ∧ ContDiff ℝ ∞ (b top i) ∧ ContDiff ℝ ∞ (σ top i) ∧
        ContDiff ℝ ∞ (τ top i)) ∧
      (∀ i, a top i (2 / 3) = 1 / 2 ∧ deriv (a top i) (2 / 3) = 0 ∧
        b top i (2 / 3) = 1 / 4 + x top i / 2 ∧ τ top i (2 / 3) = 0) ∧
      (∀ i, ∀ z ∈ Icc (2 / 3 : ℝ) 2, a top i z ∈ Ioo (0 : ℝ) 1 ∧ b top i z ∈ Ioo (0 : ℝ) 1 ∧
        τ top i z ∈ Icc 0 η ∧ 0 < deriv (τ top i) z ∧
        γ top i (τ top i z) = Ψ (a top i z, b top i z, heightAt top z) ∧
        ∃ μ > (0 : ℝ), ∃ k : ℝ, fderiv ℝ Ψ (a top i z, b top i z, heightAt top z)
          (1, σ top i z, 0) = μ • ν top i (τ top i z) + k • deriv (γ top i) (τ top i z)) ∧
      (∀ z ∈ Icc (2 / 3 : ℝ) 2, StrictMono fun i => b top i z) ∧
      (∀ i, ∀ z ∈ Icc (1 - δ) 2, a top i z = 1 / 2 ∧ b top i z = y top i ∧ σ top i z = 0) ∧
      ∀ i, ∀ s ∈ Icc 0 η, γ top i s ∈ Ψ '' column → s ∈ τ top i '' Icc (2 / 3) 2 := by
  -- the tube round the plaque
  obtain ⟨Φ, hΦ, hsq, hdet⟩ := exists_plaqueTube hP himm
  set core : Set (ℝ × ℝ × ℝ) := RibbonDiagramB.square '' unitSquare
  have hcorec : IsCompact core := (isCompact_Icc.prod isCompact_Icc).image
    (by unfold RibbonDiagramB.square; fun_prop)
  have hcore : ∀ top, ∀ v ∈ core, turn top v ∈ core := by
    rintro top _ ⟨q, hq, rfl⟩
    rw [turn_square]
    refine mem_image_of_mem _ ⟨hq.1, ?_⟩
    cases top
    · exact ⟨sub_nonneg.2 hq.2.2, sub_le_self _ hq.2.1⟩
    · exact hq.2
  have hthick : ∀ top r, ∀ v ∈ Metric.thickening r core, turn top v ∈ Metric.thickening r core :=
    fun top r v hv => by
      obtain ⟨w, hw, hd⟩ := Metric.mem_thickening_iff.1 hv
      exact Metric.mem_thickening_iff.2 ⟨_, hcore top w hw, by rwa [dist_turn]⟩
  obtain ⟨r₀, hr₀, hr₀inj, hr₀m⟩ := exists_tubeRadius hΦ hcorec
    (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
      rw [hsq, hsq] at h
      rw [hinj hq hq' h])
    (by rintro _ ⟨q, hq, rfl⟩; exact hdet q hq) hO
    (by rintro _ ⟨q, hq, rfl⟩; rw [hsq]; exact hPO q hq)
  -- the legs as graphs, those on the bottom base in the turned tube
  have hΦt : ∀ top, ContDiff ℝ ∞ (Φ ∘ turn top) := fun top => hΦ.comp (contDiff_turn top)
  have hΦd : ∀ top v, fderiv ℝ (Φ ∘ turn top) v = (fderiv ℝ Φ (turn top v)).comp (turnL top) :=
    fun top v =>
      ((hΦ.differentiable (by simp) _).hasFDerivAt.comp v (hasFDerivAt_turn top v)).fderiv
  choose T X Y S ρ hρ hT hX hY hS hT0 hX0 hX'0 hY0 hloc using fun top i =>
    exists_legGraph (hΦt top) (P := fun q => P (q.1, if top then q.2 else 1 - q.2))
      (fun q => by rw [Function.comp_apply, turn_square, hsq])
      (by
        simp only [hΦd, ContinuousLinearMap.comp_apply]
        rw [det3_map, det3_turnL]
        refine mul_pos (hr₀m _ (Metric.self_subset_thickening hr₀ _ (hcore top _
          ⟨(x top i, 1), ⟨Ioo_subset_Icc_self (hxm top i), right_mem_Icc.2 zero_le_one⟩,
            rfl⟩))).2 (by norm_num [det3]))
      (hγ top i) ((hν top i).const_smul (if top then 1 else -1 : ℝ)) (isLegAt_turn hP (hleg top i))
  obtain ⟨ρ₀, hρ₀, hρ₀m⟩ : ∃ ρ₀ > (0 : ℝ), ∀ ζ, |ζ - 2 / 3| ≤ ρ₀ → ∀ top i,
      |ζ - 2 / 3| ≤ ρ top i ∧ T top i ζ < η ∧
        (X top i ζ, Y top i ζ, ζ) ∈ Metric.thickening r₀ core := by
    have h : ∀ top i, ∀ᶠ ζ in 𝓝 (2 / 3 : ℝ), |ζ - 2 / 3| ≤ ρ top i ∧ T top i ζ < η ∧
        (X top i ζ, Y top i ζ, ζ) ∈ Metric.thickening r₀ core := fun top i => by
      refine Eventually.and ?_ (Eventually.and
        ((hT top i).continuous.continuousAt.eventually_lt continuousAt_const
          (by rw [hT0]; exact hη))
        (((hX top i).continuous.prodMk ((hY top i).continuous.prodMk continuous_id)).continuousAt
          |>.eventually_mem (Metric.isOpen_thickening.mem_nhds ?_)))
      · exact ((continuous_sub_right (2 / 3 : ℝ)).abs.continuousAt.eventually_lt continuousAt_const
          (by simpa using hρ top i)).mono fun _ h => h.le
      · refine Metric.self_subset_thickening hr₀ _ ⟨(x top i, 1),
          ⟨Ioo_subset_Icc_self (hxm top i), right_mem_Icc.2 zero_le_one⟩, ?_⟩
        simp only [hX0, hY0, id_eq, RibbonDiagramB.square]
        norm_num
    obtain ⟨ε, hε, hεm⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (eventually_all.2 fun top => eventually_all.2 (h top))
    exact ⟨ε, hε, fun ζ hζ => hεm (by rwa [Metric.mem_closedBall, Real.dist_eq])⟩
  have hI : ∀ ζ ∈ Icc (2 / 3 : ℝ) (2 / 3 + ρ₀), |ζ - 2 / 3| ≤ ρ₀ := fun ζ hζ =>
    abs_le.2 ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have hTm : ∀ top i, StrictMonoOn (T top i) (Icc (2 / 3) (2 / 3 + ρ₀)) := fun top i =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hT top i).continuous.continuousOn fun ζ hζ =>
      (hloc top i ζ (hρ₀m ζ (hI ζ (interior_subset hζ)) top i).1).1
  have hs₁ : ∀ top i, T top i (2 / 3 + ρ₀) ∈ Ioo 0 η := fun top i =>
    ⟨hT0 top i ▸ hTm top i (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith), (hρ₀m _ (by rw [add_sub_cancel_left, abs_of_pos hρ₀]) top i).2.1⟩
  -- the rest of the legs stays away
  set E : Set (ℝ × ℝ × ℝ) := ⋃ top, ⋃ i, γ top i '' Icc (T top i (2 / 3 + ρ₀)) η
  have hEc : IsClosed E :=
    (isCompact_iUnion fun top => isCompact_iUnion fun i =>
      isCompact_Icc.image (hγ top i).continuous).isClosed
  obtain ⟨r₂, hr₂, hr₂m⟩ := hcorec.exists_thickening_subset_open
    (hEc.isOpen_compl.preimage hΦ.continuous) (by
      rintro _ ⟨q, hq, rfl⟩ hmem
      obtain ⟨top, hmem⟩ := mem_iUnion.1 hmem
      obtain ⟨i, s, hs, e⟩ := mem_iUnion.1 hmem
      exact hγP top i s ⟨(hs₁ top i).1.trans_le hs.1, hs.2⟩
        (by rw [e, hsq]; exact mem_image_of_mem _ hq))
  obtain ⟨F, G, C, a, b, σ, hF, hFinj, hFdet, hFm, hFsq, hFG⟩ := exists_slabMap hx hy hxm hym hX hY
    hS hX0 hX'0 hY0 (lt_min hr₀ hr₂) hρ₀
  have hFr₀ : ∀ p, F p ∈ Metric.thickening r₀ core := fun p =>
    Metric.thickening_mono (min_le_left r₀ r₂) core (hFm p)
  let sg (top : Bool) : ℝ := if top then 1 else -1
  refine ⟨1 / 12, univ, Φ ∘ F, fun top i z => if top then a top i z else 1 - a top i z, b,
    fun top i z => sg top * σ top i z, fun top i z => T top i (C top z), by norm_num, by norm_num,
    isOpen_univ, subset_univ _, (hΦ.comp hF).contDiffOn,
    fun p _ p' _ h => hFinj (hr₀inj (hFr₀ p) (hFr₀ p') h), fun p _ => (hr₀m _ (hFr₀ p)).1,
    fun p _ => ?_, fun q hq => ?_, fun top => ?_⟩
  · rw [fderiv_comp p (hΦ.differentiable (by simp) _) (hF.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [det3_map]
    exact mul_pos (hr₀m _ (hFr₀ p)).2 (hFdet p)
  · rw [Function.comp_apply, hFsq q hq, hsq]
  obtain ⟨hFt, hG, hFz, hC, hC', hC23, hCle, habσ, hbase, hgraph, hord, hend⟩ := hFG top
  have hCmono := strictMono_of_deriv_pos hC'
  -- the point of the column
  have hpt : ∀ i z, (if top then a top i z else 1 - a top i z, b top i z, heightAt top z) =
      turn top (a top i z, b top i z, z) := fun i z => by cases top <;> rfl
  refine ⟨fun i => ⟨?_, (habσ i).2.1, contDiff_const.mul (habσ i).2.2, (hT top i).comp hC⟩,
    fun i => ⟨?_, ?_, (hbase i).2.2, by simp [hC23, hT0]⟩,
    fun i z hz => ?_, hord, fun i z hz => ?_, fun i t ht hmem => ?_⟩
  · cases top
    · exact contDiff_const.sub (habσ i).1
    · exact (habσ i).1
  · cases top
    · show 1 - a false i (2 / 3) = 1 / 2
      rw [(hbase i).1]
      norm_num
    · exact (hbase i).1
  · cases top
    · show deriv (fun z => 1 - a false i z) (2 / 3) = 0
      rw [deriv_const_sub, (hbase i).2.1, neg_zero]
    · exact (hbase i).2.1
  · have hζ : C top z ∈ Icc (2 / 3 : ℝ) (2 / 3 + ρ₀) := ⟨hC23 ▸ hCmono.monotone hz.1, hCle z⟩
    obtain ⟨hTi, hpt', μ, hμ, k, hfr⟩ := hloc top i (C top z) (hρ₀m _ (hI _ hζ) top i).1
    obtain ⟨ha, hb, hGp, hGd⟩ := hgraph i z hz
    have hz4 : 1 / 4 < ((a top i z, b top i z, z) : ℝ × ℝ × ℝ).2.2 := by
      show 1 / 4 < z
      linarith [hz.1]
    simp only [hpt]
    refine ⟨?_, hb, ⟨(hT0 top i).symm.trans_le ((hTm top i).monotoneOn (left_mem_Icc.2
      (by linarith)) hζ hζ.1), (hρ₀m _ (hI _ hζ) top i).2.1.le⟩, ?_, ?_, μ, hμ, sg top * k, ?_⟩
    · cases top
      · exact ⟨by simpa using ha.2, by simpa using ha.1⟩
      · exact ha
    · show 0 < deriv (T top i ∘ C top) z
      rw [deriv_comp _ ((hT top i).differentiable (by simp) _) (hC.differentiable (by simp) _)]
      exact mul_pos hTi (hC' z)
    · rw [Function.comp_apply, hFt _ hz4, hGp, ← hpt', Function.comp_apply]
    · have hev : F ∘ turn top =ᶠ[𝓝 (a top i z, b top i z, z)] turn top ∘ G top :=
        eventually_of_mem ((isOpen_lt continuous_const (by fun_prop : Continuous
          fun p : ℝ × ℝ × ℝ => p.2.2)).mem_nhds hz4) hFt
      have h1 := hev.fderiv_eq (𝕜 := ℝ)
      rw [((hF.differentiable (by simp) _).hasFDerivAt.comp _ (hasFDerivAt_turn top _)).fderiv,
        ((hasFDerivAt_turn top _).comp _ (hG.differentiable (by simp) _).hasFDerivAt).fderiv] at h1
      have h2 := congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => A (1, σ top i z, 0)) h1
      simp only [ContinuousLinearMap.comp_apply, hGd] at h2
      have h3 : ((1, sg top * σ top i z, 0) : ℝ × ℝ × ℝ) =
          sg top • turnL top (1, σ top i z, 0) := by
        cases top <;> simp [sg, turnL_apply]
      rw [hΦd, ContinuousLinearMap.comp_apply] at hfr
      rw [fderiv_comp _ (hΦ.differentiable (by simp) _) (hF.differentiable (by simp) _),
        ContinuousLinearMap.comp_apply, h3, map_smul, map_smul, h2, hFt _ hz4, hGp, hfr]
      simp only [smul_add, smul_smul]
      cases top <;> simp [sg]
  · obtain ⟨h1, h2, h3⟩ := hend i z ⟨by linarith [hz.1], hz.2⟩
    refine ⟨?_, h2, (congrArg (sg top * ·) h3).trans (mul_zero _)⟩
    cases top
    · show 1 - a false i z = 1 / 2
      rw [h1]
      norm_num
    · exact h1
  · obtain ⟨p, hp, hpe⟩ := hmem
    have hlt : t < T top i (2 / 3 + ρ₀) := by
      by_contra h
      exact hr₂m (Metric.thickening_mono (min_le_right r₀ r₂) core (hFm p))
        (mem_iUnion.2 ⟨top, mem_iUnion.2 ⟨i, t, ⟨not_lt.1 h, ht.2⟩, hpe.symm⟩⟩)
    obtain ⟨ζ, hζ, hTζ⟩ := intermediate_value_Icc (show (2 / 3 : ℝ) ≤ 2 / 3 + ρ₀ by linarith)
      (hT top i).continuous.continuousOn (show t ∈ Icc (T top i (2 / 3)) (T top i (2 / 3 + ρ₀)) from
        ⟨(hT0 top i).trans_le ht.1, hlt.le⟩)
    obtain ⟨hρi, -, hmem'⟩ := hρ₀m ζ (hI ζ hζ) top i
    have hFp : F p = turn top (X top i ζ, Y top i ζ, ζ) := hr₀inj (hFr₀ p) (hthick top _ _ hmem')
      (by
        have h := (hloc top i ζ hρi).2.1
        rw [Function.comp_apply] at h
        rw [h, hTζ]
        exact hpe)
    have hz : C top (turn top p).2.2 = ζ := by rw [← hFz, turn_turn, hFp, turn_turn]
    refine ⟨(turn top p).2.2, ⟨hCmono.le_iff_le.1 (hC23.trans_le (hz ▸ hζ.1)), ?_⟩, ?_⟩
    · cases top
      · show 1 - p.2.2 ≤ 2
        linarith [hp.2.1]
      · exact hp.2.2
    · show T top i (C top (turn top p).2.2) = t
      rw [hz, hTζ]

/-- **The chart of a vertex.**  An embedded square in an open set and the short ends of the legs
attached to its top base lie in an embedded column in the open set in which the square is the
standard square and the legs are framed graphs over the height that run straight to given places
of the middle line of the top face; no other short points of the legs are in the column. -/
theorem exists_vertexChart {n : ℕ} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    {P : ℝ × ℝ → ℝ × ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (himm : ∀ q ∈ unitSquare, Injective (fderiv ℝ P q)) (hinj : InjOn P unitSquare)
    (hPO : ∀ q ∈ unitSquare, P q ∈ O) {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hν : ∀ i, ContDiff ℝ ∞ (ν i)) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hxm : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hym : ∀ i, y i ∈ Ioo (0 : ℝ) 1) (hleg : ∀ i, IsLegAt (γ i) (ν i) P false true (x i))
    {η : ℝ} (hη : 0 < η) (hγP : ∀ i, ∀ s ∈ Ioc 0 η, γ i s ∉ P '' unitSquare) :
    ∃ (δ : ℝ) (U : Set (ℝ × ℝ × ℝ)) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (a b σ τ : Fin n → ℝ → ℝ),
      0 < δ ∧ δ < 1 / 3 ∧ IsOpen U ∧ column ⊆ U ∧ ContDiffOn ℝ ∞ Ψ U ∧ InjOn Ψ U ∧ MapsTo Ψ U O ∧
      (∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
        (fderiv ℝ Ψ p (0, 0, 1))) ∧
      (∀ q ∈ unitSquare, Ψ (RibbonDiagramB.square q) = P q) ∧
      (∀ i, ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (b i) ∧ ContDiff ℝ ∞ (σ i) ∧
        ContDiff ℝ ∞ (τ i)) ∧
      (∀ i, a i (2 / 3) = 1 / 2 ∧ deriv (a i) (2 / 3) = 0 ∧ b i (2 / 3) = 1 / 4 + x i / 2 ∧
        τ i (2 / 3) = 0) ∧
      (∀ i, ∀ z ∈ Icc (2 / 3 : ℝ) 2, a i z ∈ Ioo (0 : ℝ) 1 ∧ b i z ∈ Ioo (0 : ℝ) 1 ∧
        τ i z ∈ Icc 0 η ∧ 0 < deriv (τ i) z ∧ γ i (τ i z) = Ψ (a i z, b i z, z) ∧
        ∃ μ > (0 : ℝ), ∃ k : ℝ, fderiv ℝ Ψ (a i z, b i z, z) (1, σ i z, 0) =
          μ • ν i (τ i z) + k • deriv (γ i) (τ i z)) ∧
      (∀ z ∈ Icc (2 / 3 : ℝ) 2, StrictMono fun i => b i z) ∧
      (∀ i, ∀ z ∈ Icc (1 - δ) 2, a i z = 1 / 2 ∧ b i z = y i ∧ σ i z = 0) ∧
      ∀ i, ∀ s ∈ Icc 0 η, γ i s ∈ Ψ '' column → s ∈ τ i '' Icc (2 / 3) 2 := by
  obtain ⟨δ, U, Ψ, a, b, σ, τ, hδ, hδ', hU, hcol, hΨ, hi, hm, hd, hsq, h⟩ :=
    exists_couponChart (n := fun top => cond top n 0) hO hP himm hinj hPO
      (γ := fun | true => γ | false => fun i => i.elim0)
      (ν := fun | true => ν | false => fun i => i.elim0)
      (fun | true => hγ | false => fun i => i.elim0) (fun | true => hν | false => fun i => i.elim0)
      (x := fun | true => x | false => fun i => i.elim0)
      (y := fun | true => y | false => fun i => i.elim0)
      (fun | true => hx | false => fun i => i.elim0) (fun | true => hy | false => fun i => i.elim0)
      (fun | true => hxm | false => fun i => i.elim0)
      (fun | true => hym | false => fun i => i.elim0)
      (fun | true => hleg | false => fun i => i.elim0) hη
      (fun | true => hγP | false => fun i => i.elim0)
  exact ⟨δ, U, Ψ, a true, b true, σ true, τ true, hδ, hδ', hU, hcol, hΨ, hi, hm, hd, hsq, h true⟩

end SkeinStructure.GraphBasis

end

/-
The index of the operator of a branched system.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushLocal
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex
import Canon.Lemmas.FloerAnalysis.TR.TurnedBijective

/-!
# The index of a branched system

The pushed operator of the strip has constant coefficients at the ends, so its index is the
difference of the sums of the whole turns of the speeds; as the speeds differ from the angle of
the system by whole turns, this is the difference of the sums of the speeds over `π`.  The operator
of an exact system has the same index.  An arbitrary system becomes exact by a change of the terms
of order zero near the branch points, which is compact and keeps the index.

## Main results

* `BorderedFloer.Strips.Index.PushFrame.isFredholm_index_pushed`: the operator of the strip.
* `BorderedFloer.Strips.Index.BranchedSystem.index_operator_eq`: **the index of the operator of a
  branched system**.
-/

open scoped ENNReal Manifold ContDiff Topology ComplexConjugate
open Set Filter Function FloerAnalysis FloerAnalysis.Gauge HeegaardFloer StripCover MeasureTheory
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}
  {S S' : GluingSystem ι 1} {D : BranchedSystem X g S S'}
  {r : ι → ι → Transfer 1} {ν : ι → Transfer 1} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Jc Ac : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

namespace PushFrame

variable (F : PushFrame D)

/-- A frame that is real at both edges and turns at a speed turns by whole turns. -/
theorem exists_int_turns {t : ℝ} {φ : Fin g → ℝ} {B : Matrix D.Column (Fin g) ℂ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ n j, F.frame (s, t) n j =
      Complex.exp (((s * (φ j - D.angle) : ℝ) : ℂ) * Complex.I) * B n j) (j : Fin g) :
    ∃ m : ℤ, φ j = D.angle + m * Real.pi := by
  have h0 : ((0 : ℝ), t) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, trivial⟩
  have h1 : ((1 : ℝ), t) ∈ strip := ⟨right_mem_Icc.2 zero_le_one, trivial⟩
  have hB : ∀ n, F.frame (0, t) n j = B n j := fun n => by
    rw [h 0 (left_mem_Icc.2 zero_le_one) n j, zero_mul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
  obtain ⟨n, hn⟩ : ∃ n, B n j ≠ 0 := by
    by_contra! h'
    refine one_ne_zero (α := ℂ) ?_
    have hv := F.injective _ h0 (Pi.single j 1) (by
      funext n
      rw [Matrix.mulVec_single_one]
      exact (hB n).trans (h' n))
    simpa using congrFun hv j
  have him : (B n j).im = 0 := hB n ▸ F.real _ h0 (.inl rfl) n j
  have h' := F.real _ h1 (.inr rfl) n j
  rw [h 1 (right_mem_Icc.2 zero_le_one) n j, Complex.mul_im, him, mul_zero, zero_add, one_mul,
    Complex.exp_ofReal_mul_I_im] at h'
  rcases mul_eq_zero.1 h' with hs | hre
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hs
    exact ⟨m, by linarith⟩
  · exact absurd (Complex.ext hre him) hn

variable [CompactSpace X]

/-- **The index of the operator of the strip** with the pushed structure and a coefficient that
has the speeds at the ends. -/
theorem isFredholm_index_pushed (hp : 2 < p) (hp' : p ≠ ⊤)
    {A : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hA : ContDiffOn ℝ ∞ A strip)
    (htop : ∀ y ∈ strip, F.far < y.2 → A y = CR.diagTerm (fun l _ => F.speedTop l) (0, 0))
    (hbot : ∀ y ∈ strip, y.2 < -F.far → A y = CR.diagTerm (fun l _ => F.speedBot l) (0, 0)) :
    IsCoeff (fun x => F.structureFamily (1, x)) A ∧
      (chartOperator p (fun x => F.structureFamily (1, x)) A).IsFredholm ∧
      ((chartOperator p (fun x => F.structureFamily (1, x)) A).toLinearMap.index : ℝ) =
        (∑ j, (F.speedTop j - F.speedBot j)) / Real.pi := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hJ := F.isTamedFamily
  have hJs := F.smooth_structureFamily
  have hend : ∀ T : ℝ,
      IsTamedFamily (fun q => F.structureFamily (q.1, q.2.1, T)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => F.structureFamily (q.1, q.2.1, T))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun T =>
    ⟨⟨fun τ hτ s hs _ => hJ.sq τ hτ s hs T, fun s hs _ => hJ.start s hs T,
      fun τ hτ s hs _ => hJ.tamed τ hτ s hs T⟩,
      hJs.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
        ).contDiffOn fun q hq => ⟨hq.1, hq.2.1, trivial⟩⟩
  obtain ⟨hlim, hdlim⟩ := TR.hasEndLimits_of_static (T := F.far) (J := F.structureFamily)
    (Jp := fun a => F.structureFamily (a.1, a.2, F.far))
    (Jm := fun a => F.structureFamily (a.1, a.2, -F.far)) hJs (hend _).2 (hend _).2
    (fun q hq ht => F.structureFamily_far_top hq.2.1 ht)
    (fun q hq ht => F.structureFamily_far_bot hq.2.1 ht)
  have hAlim : TR.HasEndLimits (fun q : ℝ × ℝ × ℝ => A q.2)
      (fun _ => CR.diagTerm (fun l _ => F.speedTop l) (0, 0))
      (fun _ => CR.diagTerm (fun l _ => F.speedBot l) (0, 0)) := by
    have hev : ∀ (τ s : ℝ) {l : Filter ℝ} {U : Set ℝ}, U ∈ l → ∀ B,
        (∀ y ∈ strip, y.2 ∈ U → A y = B) →
        Tendsto (fun q : ℝ × ℝ × ℝ => A q.2) (endFilter τ s l) (𝓝 B) :=
      fun τ s l U hU B hB => tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_mem_endFilter τ s l,
          (tendsto_snd.comp tendsto_snd).eventually hU] with q hq hqU
        exact (hB q.2 ⟨hq.2.1, trivial⟩ hqU).symm
    exact ⟨hA.continuousOn.comp continuous_snd.continuousOn fun q hq => ⟨hq.2.1, trivial⟩,
      fun τ _ s _ => hev τ s (Ioi_mem_atTop F.far) _ htop,
      fun τ _ s _ => hev τ s (Iio_mem_atBot (-F.far)) _ hbot⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hlim.exists_bound
    obtain ⟨C', hC'⟩ := hAlim.exists_bound
    exact ⟨hJs.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨h1, hx⟩, hA.continuousOn, max C C', fun x hx =>
      ⟨(hC (1, x) ⟨h1, hx⟩).trans (le_max_left _ _),
        (hC' (1, x) ⟨h1, hx⟩).trans (le_max_right _ _)⟩⟩
  obtain ⟨hF, hi⟩ := TR.isFredholm_index_linOperator_of_tamedFamily (p := p) hp hp' hJ hJs
    (hend F.far).1 (hend F.far).2 (hend (-F.far)).1 (hend (-F.far)).2 hlim hdlim
    (fun k => fun n => (F.speed_ne k n).1) (fun k => fun n => (F.speed_ne k n).2) hAlim
    (fun τ hτ => F.isTurnedTame_top hτ) (fun τ hτ => F.isTurnedTame_bot hτ)
  refine ⟨hF, (congrArg (fun z : ℤ => (z : ℝ)) hi).trans ?_⟩
  rw [← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨m, hm⟩ := F.exists_int_turns (t := F.time) (φ := F.speedTop) (B := F.top)
    (fun s hs n j => F.frame_top (s, F.time) ⟨hs, trivial⟩ le_rfl n j) j
  obtain ⟨m', hm'⟩ := F.exists_int_turns (t := -F.time) (φ := F.speedBot) (B := F.bot)
    (fun s hs n j => F.frame_bot (s, -F.time) ⟨hs, trivial⟩ le_rfl n j) j
  rw [hm, hm', add_div, add_div, mul_div_cancel_right₀ _ Real.pi_ne_zero,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, Int.floor_add_intCast, Int.floor_add_intCast,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, sub_div,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  push_cast
  rfl

end PushFrame

variable [CompactSpace X]

namespace PushFrame

variable (F : PushFrame D)

/-- The operator of an exact system has the index of the operator of the strip. -/
theorem index_operator_eq_of_isExact (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) (hex : D.IsExact)
    (hr : D.IsReading r ν) (hc : D.IsCoeffs Jc Ac)
    (hF : (S.operator S' p r ν Jc Ac).IsFredholm) :
    ((S.operator S' p r ν Jc Ac).toLinearMap.index : ℝ) =
      (∑ j, (F.speedTop j - F.speedBot j)) / Real.pi := by
  obtain ⟨A, hAs, hA, htop, hbot⟩ := F.exists_coefficient hex
  obtain ⟨I, hsing, hread, hfield⟩ := F.exists_intertwiner hg
  obtain ⟨hJA, hFA, hi⟩ := F.isFredholm_index_pushed hp hp' hAs htop hbot
  rw [I.index_eq hg hp hp' hFA hF
    (fun a ξ η ha _ hξ hη k => F.operator_pull_ae I hread hfield hp' hr hc hA hJA a ξ η ha hξ hη k)
    fun U hU hBU η hη f hf => ?_]
  · exact hi
  rw [hsing] at hBU ⊢
  exact F.exists_localPreimage I hread hfield hg hp hp' hex hr hc hU hBU hη f hf

end PushFrame

/-- A field smooth near a point agrees near it with one smooth of compact support. -/
theorem exists_compactSupport_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {O : Set (ℝ × ℝ)} (hO : IsOpen O) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ O)
    (hf : ContDiffOn ℝ ∞ f O) :
    ∃ d : ℝ × ℝ → E, (ContDiff ℝ ∞ d ∧ HasCompactSupport d) ∧ ∀ᶠ x in 𝓝 x₀, d x = f x := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hx₀)
  let θ : ContDiffBump x₀ := ⟨R / 4, R / 2, by linarith, by linarith⟩
  have hθO : tsupport θ ⊆ O := by
    rw [θ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show R / 2 < R by linarith)).trans hball
  refine ⟨fun x => θ x • f x, ⟨contDiff_iff_contDiffAt.2 fun x => ?_,
    θ.hasCompactSupport.smul_right⟩, ?_⟩
  · by_cases hx : x ∈ tsupport θ
    · exact θ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds (hθO hx)))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · filter_upwards [θ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_smul]

namespace BranchedSystem

variable (D)

omit [DecidableEq ι] [CompactSpace X] in
/-- Terms of order zero that make the system exact differ from its own by terms with compact
support inside the charts of the branch points. -/
theorem exists_correction :
    ∃ δ : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      (∀ k ∉ D.branched, δ k = 0) ∧ (∀ k, ContDiff ℝ ∞ (δ k) ∧ HasCompactSupport (δ k)) ∧
      ∀ k ∈ D.branched, ∀ᶠ x in 𝓝 (equivRealProdCLM (D.center k)), ∀ c : ℂ,
        fderiv ℝ (fun z => lineFrame (D.lead k z)) x (1, 0) c +
          D.lead k x (fderiv ℝ (fun z => lineFrame (D.lead k z)) x (0, 1) c) +
          (D.zeroth k x + δ k x) (lineFrame (D.lead k x) c) = 0 := by
  classical
  have h : ∀ k ∈ D.branched, ∃ d : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      (ContDiff ℝ ∞ d ∧ HasCompactSupport d) ∧
      ∀ᶠ x in 𝓝 (equivRealProdCLM (D.center k)), ∀ c : ℂ,
        fderiv ℝ (fun z => lineFrame (D.lead k z)) x (1, 0) c +
          D.lead k x (fderiv ℝ (fun z => lineFrame (D.lead k z)) x (0, 1) c) +
          (D.zeroth k x + d x) (lineFrame (D.lead k x) c) = 0 := fun k hk => by
    obtain ⟨O, hOmem, hO, hxO⟩ := eventually_nhds_iff.1 (D.eventually_seen hk)
    have hOd : O ⊆ D.toBranchedCharts.dom k := fun x hx => (hOmem x hx).1
    let L : ℝ × ℝ → ℂ →L[ℝ] (Fin 1 → ℂ) := fun z => lineFrame (D.lead k z)
    have hL : ContDiffOn ℝ ∞ L O := contDiffOn_clm_apply.2 fun a => by
      simp only [L, lineFrame_apply]
      exact contDiffOn_const.add
        ((((D.smooth_coeff k).1.mono hOd).clm_apply contDiffOn_const).const_smul _)
    have hdL : ∀ e, ContDiffOn ℝ ∞ (fun x => fderiv ℝ L x e) O := fun e =>
      (hL.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    let Δ : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun x =>
      -((fderiv ℝ L x (1, 0) + (D.lead k x).comp (fderiv ℝ L x (0, 1)) +
        (D.zeroth k x).comp (L x)).comp (coordMap (D.lead k x)))
    have hco : ContDiffOn ℝ ∞ (fun x => coordMap (D.lead k x)) O :=
      contDiffOn_clm_apply.2 fun v => (contDiffOn_lineCoord ((D.smooth_coeff k).1.mono hOd)
        contDiffOn_const fun x hx => D.positive k x (hOd hx)).congr
          fun x _ => coordMap_apply _ _
    have hΔ : ContDiffOn ℝ ∞ Δ O :=
      (((((hdL _).add (((D.smooth_coeff k).1.mono hOd).clm_comp (hdL _))).add
        (((D.smooth_coeff k).2.mono hOd).clm_comp hL))).clm_comp hco).neg
    obtain ⟨d, hd, hd'⟩ := exists_compactSupport_eventuallyEq hO hxO hΔ
    refine ⟨d, hd, ?_⟩
    filter_upwards [hd', hO.mem_nhds hxO] with x hdx hx c
    have hc : coordMap (D.lead k x) (L x c) = c := by
      rw [coordMap_apply, lineCoord_lineFrame (D.positive k x (hOd hx))]
    show _ + (D.zeroth k x + d x) (L x c) = 0
    rw [hdx]
    simp only [add_apply, Δ, neg_apply, ContinuousLinearMap.comp_apply, hc, L]
    abel
  choose d hd hex using h
  refine ⟨fun k => if hk : k ∈ D.branched then d k hk else 0, fun k hk => dif_neg hk,
    fun k => ?_, fun k hk => ?_⟩
  · by_cases hk : k ∈ D.branched
    · simp only [dif_pos hk]
      exact hd k hk
    · simp only [dif_neg hk]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · simp only [dif_pos hk]
    exact hex k hk

omit [DecidableEq ι] [CompactSpace X] in
/-- A change of the terms of order zero with compact supports keeps the index. -/
theorem index_operator_add (hp : 2 < p) (hp' : p ≠ ⊤)
    {J A δ : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hc : ∀ j, IsCoeff (J j) (A j))
    (hδ : ∀ j, Continuous (δ j) ∧ HasCompactSupport (δ j))
    (hF : (S.operator S' p r ν J A).IsFredholm) :
    (∀ j, IsCoeff (J j) (fun x => A j x + δ j x)) ∧
      (S.operator S' p r ν J fun j x => A j x + δ j x).IsFredholm ∧
      (S.operator S' p r ν J fun j x => A j x + δ j x).toLinearMap.index =
        (S.operator S' p r ν J A).toLinearMap.index := by
  classical
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hb : ∀ j, ∃ C, ∀ x, ‖δ j x‖ ≤ C := fun j =>
    (hδ j).1.bounded_above_of_compact_support (hδ j).2
  have hc' : ∀ j, IsCoeff (J j) (fun x => A j x + δ j x) := fun j => by
    obtain ⟨C, hC⟩ := (hc j).bound
    obtain ⟨C', hC'⟩ := hb j
    exact ⟨(hc j).continuousOn_lead, (hc j).continuousOn_zero.add (hδ j).1.continuousOn,
      C + C', fun x hx => ⟨(hC x hx).1.trans (le_add_of_nonneg_right
        ((norm_nonneg _).trans (hC' x))),
        (norm_add_le _ _).trans (add_le_add (hC x hx).2 (hC' x))⟩⟩
  let Z : ι → TR.StripSections 1 p →L[ℝ] Lp (Fin 1 → ℂ) p (volume.restrict strip) :=
    fun j => CR.zeroOrder (δ j)
  have hK : ∀ j, IsCompactOperator (Z j) := fun j => by
    obtain ⟨R, hR⟩ := (hδ j).2.isCompact.bddAbove_image continuous_snd.abs.continuousOn
    obtain ⟨C', hC'⟩ := hb j
    refine CR.isCompactOperator_zeroOrder (CR.hasEquicontinuousReps hp hp' _ _)
      (hδ j).1.continuousOn ⟨C', fun x _ => hC' x⟩ fun ε hε => ⟨R + 1, fun x _ hxR => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport (f := δ j) fun h => by linarith [hR ⟨x, h, rfl⟩],
      norm_zero]
    exact hε.le
  have hop : ∀ j, chartOperator p (J j) (fun x => A j x + δ j x) =
      chartOperator p (J j) (A j) + Z j := fun j => by
    obtain ⟨C', hC'⟩ := hb j
    refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
    rw [add_apply]
    filter_upwards [Lp.coeFn_add (chartOperator p (J j) (A j) ξ) (Z j ξ),
      TR.linOperator_ae_eq (hc' j).continuousOn_lead (hc' j).continuousOn_zero (hc' j).bound ξ,
      TR.linOperator_ae_eq (hc j).continuousOn_lead (hc j).continuousOn_zero (hc j).bound ξ,
      CR.zeroOrder_ae_eq (hδ j).1.continuousOn ⟨C', fun x _ => hC' x⟩ ξ, CR.rep_ae_eq ξ]
      with x h1 h2 h3 h4 h5
    refine h2.trans (Eq.trans ?_ h1.symm)
    rw [Pi.add_apply]
    refine Eq.trans ?_ (congrArg₂ (· + ·) h3 h4).symm
    rw [← h5, add_apply]
    abel
  let K : S.sections p →L[ℝ] S'.values p := (combineValue S'.glue p).rangeRestrict ∘L
    (ContinuousLinearMap.piMap fun j => (ν j).pullValue p ∘L Z j) ∘L
      combine r p ∘L (S.sections p).subtypeL
  have hKc : IsCompactOperator K := by
    have h : IsCompactOperator (ContinuousLinearMap.piMap fun j =>
        (ν j).pullValue p ∘L Z j) :=
      FloerAnalysis.Punctured.isCompactOperator_pi (X := ι → TR.StripSections 1 p)
        (Y := fun _ : ι => Lp (Fin 1 → ℂ) p (volume.restrict strip)) fun j =>
          (((hK j).clm_comp ((ν j).pullValue p)).comp_clm
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => TR.StripSections 1 p) j))
    exact (h.comp_clm (combine r p ∘L (S.sections p).subtypeL)).clm_comp
      (combineValue S'.glue p).rangeRestrict
  have heq : (S.operator S' p r ν J fun j x => A j x + δ j x) = S.operator S' p r ν J A + K := by
    refine ContinuousLinearMap.ext fun η => ?_
    simp only [GluingSystem.operator, K, add_apply, ContinuousLinearMap.comp_apply, hop]
    rw [← map_add]
    refine congrArg _ (funext fun j => ?_)
    simp
  have := completeSpace_stripBoundarySpace (V := Fin 1 → ℂ) hp hp' (fun _ => CR.realSubspace 1)
    fun _ => CR.realSubspace 1
  have := S.completeSpace_sections hp hp'
  have := S'.completeSpace_values (p := p) hp'
  rw [heq]
  exact ⟨hc', isFredholm_add_compact hF hKc⟩

/-- **The index of the operator of a branched system** is the sum of the differences of the speeds
of a frame over `π`. -/
theorem index_operator_eq (F : PushFrame D) (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hr : D.IsReading r ν) (hc : D.IsCoeffs Jc Ac)
    (hF : (S.operator S' p r ν Jc Ac).IsFredholm) :
    ((S.operator S' p r ν Jc Ac).toLinearMap.index : ℝ) =
      (∑ j, (F.speedTop j - F.speedBot j)) / Real.pi := by
  obtain ⟨δ, hδ0, hδ, hex⟩ := D.exists_correction
  obtain ⟨hc', hF', hi⟩ := index_operator_add hp hp' hc.coeff
    (fun j => ⟨(hδ j).1.continuous, (hδ j).2⟩) hF
  let D' : BranchedSystem X g S S' :=
    { D with
      zeroth := fun k x => D.zeroth k x + δ k x
      smooth_coeff := fun k => ⟨(D.smooth_coeff k).1,
        (D.smooth_coeff k).2.add (hδ k).1.contDiffOn⟩
      coeff_top := fun j x hx h => ⟨(D.coeff_top j x hx h).1, by
        show D.zeroth _ x + δ _ x = _
        rw [hδ0 _ (D.end_unbranched j).1, (D.coeff_top j x hx h).2]
        exact add_zero _⟩
      coeff_bot := fun j x hx h => ⟨(D.coeff_bot j x hx h).1, by
        show D.zeroth _ x + δ _ x = _
        rw [hδ0 _ (D.end_unbranched j).2, (D.coeff_bot j x hx h).2]
        exact add_zero _⟩ }
  let F' : PushFrame D' :=
    ⟨F.proj, F.proj_eq, F.frame, F.smooth, F.proj_frame, F.injective, F.frame_colSolve, F.real,
      F.time, F.height_lt, F.top, F.bot, F.speedTop, F.speedBot, F.speed_ne, F.frame_top,
      F.frame_bot⟩
  have hr' : D'.IsReading r ν :=
    ⟨hr.reading_mult, hr.reading_map, hr.cutoff_mult, hr.cutoff_map⟩
  have hcc : D'.IsCoeffs Jc fun j x => Ac j x + δ j x :=
    ⟨hc', fun j x hx hψ => ⟨(hc.agree j x hx hψ).1,
      congrArg (· + δ j x) (hc.agree j x hx hψ).2⟩⟩
  rw [← hi]
  exact F'.index_operator_eq_of_isExact hg hp hp' hex hr' hcc hF'

end BranchedSystem

end BorderedFloer.Strips.Index

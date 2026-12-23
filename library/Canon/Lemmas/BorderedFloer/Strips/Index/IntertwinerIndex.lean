/-
The index of an operator pushed down to one strip.
-/
import Canon.Lemmas.Analysis.Normed.DenseIntertwine
import Canon.Lemmas.BorderedFloer.Strips.Index.Intertwiner
import Canon.Lemmas.BorderedFloer.Strips.Linear.Operator

/-!
# The index of a pushed down operator

An intertwiner gives an injective map of sections and an injective map of classes with dense
range.  So if an operator on the system and one on the strip agree on pulled smooth sections, and
near the singular values every solution is pulled back from a section, their indices are equal.

## Main results

* `BorderedFloer.Strips.Index.Intertwiner.index_eq`.
-/

open scoped ENNReal ContDiff Topology ComplexConjugate
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

/-- A finite set in an open set has a smooth function of compact support there, one near it. -/
theorem exists_isCutoff (B : Finset (ℝ × ℝ)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hB : ↑B ⊆ U) (hUs : U ⊆ interior strip) :
    ∃ χ, IsCutoff B χ ∧ tsupport χ ⊆ U := by
  classical
  have h : ∀ b ∈ B, ∃ φ : ℝ × ℝ → ℝ, tsupport φ ⊆ U ∧ HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
      ∀ᶠ y in 𝓝 b, φ y = 1 := fun b hb => by
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hB hb))
    let φ : ContDiffBump b := ⟨r / 3, r / 2, by linarith, by linarith⟩
    refine ⟨φ, ?_, φ.hasCompactSupport, φ.contDiff, φ.eventuallyEq_one⟩
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  choose! φ hφU hφc hφs hφ1 using h
  set χ : ℝ × ℝ → ℝ := fun y => 1 - ∏ b ∈ B, (1 - φ b y)
  set K := ⋃ b ∈ B, tsupport (φ b)
  have hKc : IsCompact K := B.finite_toSet.isCompact_biUnion fun b hb => hφc b hb
  have hsub : tsupport χ ⊆ K := closure_minimal (fun y hy => by_contra fun hK => hy (by
      show 1 - ∏ b ∈ B, (1 - φ b y) = 0
      rw [Finset.prod_eq_one fun b hb => ?_, sub_self]
      rw [image_eq_zero_of_notMem_tsupport fun h' => hK (mem_biUnion hb h'), sub_zero]))
    hKc.isClosed
  have hKU : K ⊆ U := iUnion₂_subset hφU
  refine ⟨χ, ⟨contDiff_const.sub (contDiff_prod fun b hb => contDiff_const.sub (hφs b hb)),
    hKc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans (hKU.trans hUs),
    fun b hb => ?_⟩, hsub.trans hKU⟩
  filter_upwards [hφ1 b hb] with y hy
  show 1 - ∏ b ∈ B, (1 - φ b y) = 1
  rw [Finset.prod_eq_zero hb (by rw [hy, sub_self]), sub_zero]

/-- Cutting off a set that shrinks to one where a map vanishes tends to nothing in `L^p`. -/
theorem tendsto_eLpNorm_indicator_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {f : α → E} (hf : MemLp f p μ)
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ᵐ x ∂μ, f x ≠ 0 → ∀ᶠ n in atTop, x ∉ A n) :
    Tendsto (fun n => eLpNorm ((A n).indicator f) p μ) atTop (𝓝 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpt : ∀ n x, ‖(A n).indicator f x‖ₑ ^ p.toReal =
      (A n).indicator (fun x => ‖f x‖ₑ ^ p.toReal) x := fun n x => by
    by_cases hx : x ∈ A n <;> simp [hx, hq]
  have hlim : Tendsto (fun n => ∫⁻ x, ‖(A n).indicator f x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hm : AEMeasurable (fun x => ‖f x‖ₑ ^ p.toReal) μ := hf.1.enorm.pow_const _
    rw [← lintegral_zero (α := α) (μ := μ)]
    simp only [hpt]
    refine tendsto_lintegral_of_dominated_convergence' _ (fun n => hm.indicator (hA n))
      (fun n => Eventually.of_forall fun x => indicator_le_self _ _ x)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hf.2).ne ?_
    filter_upwards [h] with x hx
    by_cases h0 : f x = 0
    · refine tendsto_const_nhds.congr fun n => ?_
      by_cases hxn : x ∈ A n <;> simp [hxn, h0, hq]
    · exact tendsto_const_nhds.congr' ((hx h0).mono fun n hn => by simp [hn])
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hlim
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hq)] at h2
  simpa [Function.comp_def, eLpNorm_eq_eLpNorm' hp0 hp,
    eLpNorm'_eq_lintegral_enorm] using h2

/-- A smooth section of compact support has dense values in the sections. -/
theorem dense_compactSupport {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) :
    Dense {ξ : TR.StripSections g p | ∃ a : ℝ × ℝ → Fin g → ℂ, ContDiff ℝ ∞ a ∧
      HasCompactSupport a ∧ EqOn (CR.rep ξ) a strip} := fun ξ => by
  obtain ⟨a, ha, hlim⟩ := CR.exists_jets_tendsto hp' ξ
  choose s hs using fun n => exists_section_of_compactSupport
    ((ha n).1.of_le (by simp)) (ha n).2.1
    (F₀ := fun _ => CR.realSubspace g) (F₁ := fun _ => CR.realSubspace g) (p := p)
    fun t => ⟨fun k => ((ha n).2.2 t k).1, fun k => ((ha n).2.2 t k).2⟩
  refine mem_closure_of_tendsto (b := atTop) (f := s) ?_ (.of_forall fun n =>
    ⟨a n, (ha n).1, (ha n).2.1,
    CR.rep_eqOn (s n) (ha n).1.continuous.continuousOn
      ((hs n).mono fun x hx => congrArg Prod.fst hx)⟩)
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact hlim.congr fun n => eLpNorm_congr_ae ((hs n).symm.sub (EventuallyEq.refl _ _))

/-- A section times a cut-off function is a section. -/
theorem exists_cutSection {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {B : Finset (ℝ × ℝ)}
    {χ : ℝ × ℝ → ℝ} (hχ : IsCutoff B χ) (ξ : TR.StripSections g p) :
    ∃ ξ₀ : TR.StripSections g p, EqOn (CR.rep ξ₀) (fun y => χ y • CR.rep ξ y) strip := by
  obtain ⟨τ, hτm, hτK, hτ0⟩ := Transfer.exists_of_compact (OpenPartialHomeomorph.refl ℂ)
    differentiableOn_id differentiableOn_id (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (F := fun y => χ y • ContinuousLinearMap.id ℝ (Fin g → ℂ))
    (hχ.smooth.smul contDiff_const) hχ.compact (fun _ _ => mem_univ _)
    fun x _ _ v hv => Submodule.smul_mem _ _ hv
  have hτ : ∀ y, τ.mult y = χ y • ContinuousLinearMap.id ℝ (Fin g → ℂ) := fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact hτK y hy
    · have h0 := image_eq_zero_of_notMem_tsupport hy
      rw [hτ0 (x := y) (by rw [h0]; exact zero_smul ℝ (ContinuousLinearMap.id ℝ (Fin g → ℂ))),
        h0]
      exact (zero_smul ℝ (ContinuousLinearMap.id ℝ (Fin g → ℂ))).symm
  refine ⟨τ.pullSection p ξ, fun y hy => (τ.rep_pullSection hp' ξ hy).trans ?_⟩
  have he : holoMap τ.map y = y := by
    rw [hτm]
    exact Complex.equivRealProdCLM.apply_symm_apply y
  rw [hτ, he, smul_apply, ContinuousLinearMap.id_apply]

/-- The classes that vanish near a finite set. -/
def vanishingNear {p : ℝ≥0∞} [Fact (1 ≤ p)] (B : Finset (ℝ × ℝ)) (g : ℕ) :
    Submodule ℝ (Lp (Fin g → ℂ) p (volume.restrict strip)) :=
  { carrier := {η | ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ↑B ⊆ U ∧
      ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ U → η x = 0}
    zero_mem' := ⟨univ, isOpen_univ, subset_univ _,
      (Lp.coeFn_zero _ _ _).mono fun x hx _ => hx⟩
    add_mem' := fun {η η'} ⟨U, hU, hB, h⟩ ⟨U', hU', hB', h'⟩ =>
      ⟨U ∩ U', hU.inter hU', subset_inter hB hB', by
        filter_upwards [h, h', Lp.coeFn_add η η'] with x hx hx' he hxU
        rw [he, Pi.add_apply, hx hxU.1, hx' hxU.2, add_zero]⟩
    smul_mem' := fun r η ⟨U, hU, hB, h⟩ => ⟨U, hU, hB, by
      filter_upwards [h, Lp.coeFn_smul r η] with x hx he hxU
      rw [he, Pi.smul_apply, hx hxU, smul_zero]⟩ }

/-- The classes that vanish near a finite set are dense. -/
theorem dense_vanishingNear {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (B : Finset (ℝ × ℝ)) (hp' : p ≠ ⊤) :
    Dense (vanishingNear (p := p) B g : Set (Lp (Fin g → ℂ) p (volume.restrict strip))) :=
  fun η => by
  let U : ℕ → Set (ℝ × ℝ) := fun n => ⋃ b ∈ B, Metric.ball b (1 / (n + 1))
  have hUm : ∀ n, MeasurableSet (U n) := fun n =>
    (isOpen_biUnion fun b _ => Metric.isOpen_ball).measurableSet
  let z : ℕ → Lp (Fin g → ℂ) p (volume.restrict strip) := fun n =>
    ((Lp.memLp η).indicator (hUm n).compl).toLp _
  refine mem_closure_of_tendsto (b := atTop) (f := z) ?_ (.of_forall fun n => ⟨U n,
    isOpen_biUnion fun b _ => Metric.isOpen_ball,
    fun b hb => mem_biUnion hb (Metric.mem_ball_self Nat.one_div_pos_of_nat),
    ((Lp.memLp η).indicator (hUm n).compl).coeFn_toLp.mono fun x hx hxU => by
      rw [hx, indicator_of_notMem (not_not.2 hxU)]⟩)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_indicator_zero (zero_lt_one.trans_le Fact.out).ne' hp' (Lp.memLp η)
    hUm (μ := volume.restrict strip) ?_).congr fun n => ?_
  · filter_upwards [ae_restrict_of_ae (μ := (volume : Measure (ℝ × ℝ))) (s := strip)
      (measure_eq_zero_iff_ae_notMem.1 (B.finite_toSet.measure_zero volume))] with x hx _
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (B.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hr] with n hn
    simp only [U, mem_iUnion, not_exists]
    intro b hb hxb
    refine hball ?_ hb
    rw [Metric.mem_ball] at hxb
    rw [Metric.mem_ball']
    exact hxb.trans hn
  · rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [((Lp.memLp η).indicator (hUm n).compl).coeFn_toLp] with x hx
    simp only [Pi.neg_apply, Pi.sub_apply, z, hx]
    by_cases hxU : x ∈ U n <;> simp [hxU]

namespace Intertwiner

variable {g n : ℕ} {ι : Type*} [Fintype ι] {S S' : GluingSystem ι 1} (I : Intertwiner S S' g)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The pulled maps along the readings of almost equal maps are almost equal. -/
theorem ae_pullConj_congr {η η' : ℝ × ℝ → Fin g → ℂ} (h : η =ᵐ[volume.restrict strip] η')
    (k : ι) : pullConj (I.read k) (I.field k) η =ᵐ[volume.restrict strip]
      pullConj (I.read k) (I.field k) η' := by
  rcases I.kind k with ⟨hT, -⟩ | ⟨σ, hmap, hmult⟩
  · filter_upwards [h] with x hx
    simp only [pullConj, hT]
    rw [show holoMap id x = x from Complex.equivRealProdCLM.apply_symm_apply x, hx]
  · filter_upwards [σ.ae_comp_eq h] with x hx
    rw [hmap] at hx
    by_cases hs : x ∈ tsupport σ.mult
    · simp only [pullConj, hx hs]
    · rw [hmult] at hs
      simp [pullConj, image_eq_zero_of_notMem_tsupport hs]

omit [Fact (1 ≤ p)] [Fintype ι] in
/-- Undoing almost equal families gives almost equal maps. -/
theorem ae_push_congr (src : Fin n → ι) (ρ : Fin n → Transfer g)
    {f f' : ι → ℝ × ℝ → Fin 1 → ℂ} (h : ∀ k, f k =ᵐ[volume.restrict strip] f' k) :
    push src ρ f =ᵐ[volume.restrict strip] push src ρ f' := by
  filter_upwards [ae_all_iff.2 fun l => (ρ l).ae_mult_comp
    (f := fun y => pad g (f (src l) y)) (g := fun y => pad g (f' (src l) y))
    ((h (src l)).mono fun y hy => congrArg (pad g) hy)] with y hy
  exact Finset.sum_congr rfl fun l _ => hy l

omit [Fintype ι] in
/-- The map of sections made by transfers from a family of sections. -/
theorem exists_pushSection (hp : 2 < p) (hp' : p ≠ ⊤) (src : Fin n → ι) (ρ : Fin n → Transfer g) :
    ∃ P : (ι → TR.StripSections 1 p) →L[ℝ] TR.StripSections g p, ∀ f, ∀ y ∈ strip,
      CR.rep (P f) y = push src ρ (fun k => CR.rep (f k)) y := by
  obtain ⟨L, hL, -⟩ := exists_postComp (p := p) hp hp' (pad g)
    fun z hz => pad_mem_realSubspace hz
  refine ⟨∑ l, ((ρ l).pullSection p).comp (L.comp (ContinuousLinearMap.proj (src l))),
    fun f y hy => ?_⟩
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(ρ l).rep_pullSection hp' _ hy]
  by_cases hg : y ∈ tsupport (ρ l).mult
  · rw [hL _ _ ((ρ l).holoMap_mem_strip hy hg)]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hg]

omit [Fintype ι] in
/-- The class made by transfers from a family of classes. -/
theorem exists_pushValue (hp' : p ≠ ⊤) (src : Fin n → ι) (ρ : Fin n → Transfer g) :
    ∃ P : (ι → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ]
        Lp (Fin g → ℂ) p (volume.restrict strip), ∀ f,
      P f =ᵐ[volume.restrict strip] push src ρ fun k => f k := by
  refine ⟨∑ l, ((ρ l).pullValue p).comp (((pad g).compLpL p (volume.restrict strip)).comp
    (ContinuousLinearMap.proj (src l))), fun f => ?_⟩
  rw [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun l => (ρ l).pullValue p
      ((pad g).compLpL p (volume.restrict strip) (f (src l))),
    ae_all_iff.2 fun l => (ρ l).coeFn_pullValue hp'
      ((pad g).compLpL p (volume.restrict strip) (f (src l))),
    ae_all_iff.2 fun l => (ρ l).ae_mult_comp ((pad g).coeFn_compLpL (f (src l)))] with y h₁ h₂ h₃
  refine h₁.trans ?_
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (h₂ l).trans (h₃ l)

/-- **The pull of sections.** -/
theorem exists_sectionMap (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ Φ : TR.StripSections g p →L[ℝ] S.sections p, Function.Injective Φ ∧
      ∀ ξ k, ∀ x ∈ strip,
        CR.rep ((Φ ξ).1 k) x = pullFun (I.read k) (I.field k) (CR.rep ξ) x := by
  choose P hP using I.exists_pullSection (p := p) hg hp hp'
  have hmem : ∀ ξ, ContinuousLinearMap.pi P ξ ∈ S.sections p := fun ξ =>
    (S.mem_sections_iff hp hp').2 (funext fun k => GLUB.eq_of_rep_eqOn hp hp' fun x hx => by
      rw [rep_combine hp' _ _ _ hx, ContinuousLinearMap.pi_apply, hP k ξ x hx]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (I.fixed (CR.rep ξ) k x hx)
      by_cases hg' : x ∈ tsupport (S.glue k i).mult
      · rw [ContinuousLinearMap.pi_apply, hP i ξ _ ((S.glue k i).holoMap_mem_strip hx hg')]
      · simp [image_eq_zero_of_notMem_tsupport hg'])
  refine ⟨(ContinuousLinearMap.pi P).codRestrict _ hmem, ?_, fun ξ k x hx => hP k ξ x hx⟩
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => GLUB.eq_of_rep_eqOn hp hp' ?_
  have h0 : ∀ k, ∀ x ∈ strip, pullFun (I.read k) (I.field k) (CR.rep ξ) x = 0 := fun k x hx => by
    rw [← hP k ξ x hx, show P k ξ = 0 from congrFun (congrArg Subtype.val hξ) k, map_zero]
    rfl
  have hoff : EqOn (CR.rep ξ) 0 (strip \ ↑I.sing) := fun y hy => by
    obtain ⟨χ, hχ, hχy⟩ := exists_isCutoff I.sing
      (isOpen_interior.sdiff (isClosed_singleton (x := y)))
      (fun b hb => ⟨I.sing_subset hb, fun h => hy.2 (show y ∈ (I.sing : Set (ℝ × ℝ)) from
        h ▸ hb)⟩) sdiff_subset
    obtain ⟨n, src, ρ, -, hρ, -⟩ := I.recon χ hχ
    have h := hρ (CR.rep ξ) y hy.1
    rw [image_eq_zero_of_notMem_tsupport fun h' => (hχy h').2 rfl, sub_zero, one_smul] at h
    rw [← h]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : y ∈ tsupport (ρ l).mult
    · simp [h0 _ _ ((ρ l).holoMap_mem_strip hy.1 hl)]
    · simp [image_eq_zero_of_notMem_tsupport hl]
  rw [map_zero]
  refine hoff.of_subset_closure (CR.continuousOn_rep ξ) continuousOn_const sdiff_subset ?_
  intro x hx
  have hd : Dense ((↑I.sing : Set (ℝ × ℝ))ᶜ) :=
    Dense.sdiff_finite (t := (↑I.sing : Set (ℝ × ℝ))) dense_univ I.sing.finite_toSet
      |>.mono (by rw [← compl_eq_univ_sdiff])
  have hx' : x ∈ closure (interior strip) := by
    show x ∈ closure (interior (Icc (0 : ℝ) 1 ×ˢ univ))
    rw [interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq, closure_Ioo zero_ne_one,
      closure_univ]
    exact hx
  exact closure_mono (inter_subset_inter_left _ interior_subset)
    (closure_minimal (hd.open_subset_closure_inter isOpen_interior) isClosed_closure hx')

/-- The truncations of a fixed family of classes. -/
theorem exists_truncations (hp' : p ≠ ⊤) (y : S'.values p) :
    ∃ (U : ℕ → Set (ℝ × ℝ)) (f : ℕ → ι → ℝ × ℝ → Fin 1 → ℂ) (z : ℕ → S'.values p),
      (∀ n, IsOpen (U n) ∧ ↑I.sing ⊆ U n) ∧ (∀ n, IsFixed S' (f n)) ∧
      (∀ n k, ((z n).1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip] f n k) ∧
      (∀ n k x, holoMap (I.read k) x ∈ U n → f n k x = 0) ∧ Tendsto z atTop (𝓝 y) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let F : ι → ℝ × ℝ → Fin 1 → ℂ := fun k x =>
    ∑ i, (S'.glue k i).mult x (y.1 i (holoMap (S'.glue k i).map x))
  have hF : ∀ k, (y.1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip] F k := fun k => by
    have h := coeFn_combineValue hp' S'.glue y.1 k
    rwa [(S'.mem_values_iff hp').1 y.2] at h
  have hFfix : IsFixed S' F := fun k x hx => by
    simp only [F, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => S'.idem k i x hx (y.1 i)
  let U : ℕ → Set (ℝ × ℝ) := fun n => ⋃ b ∈ I.sing, Metric.ball b (1 / (n + 1))
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_biUnion fun b _ => Metric.isOpen_ball
  let A : ι → ℕ → Set (ℝ × ℝ) := fun k n => holoMap (I.read k) ⁻¹' U n
  have hA : ∀ k n, MeasurableSet (A k n) := fun k n =>
    (Complex.equivRealProdCLM.continuous.measurable.comp ((I.measurable_read k).comp
      Complex.equivRealProdCLM.symm.continuous.measurable)) (hUo n).measurableSet
  let f : ℕ → ι → ℝ × ℝ → Fin 1 → ℂ := fun n k => (A k n)ᶜ.indicator (F k)
  have hfix : ∀ n, IsFixed S' (f n) := fun n k x hx => by
    have hterm : ∀ i, (S'.glue k i).mult x (f n i (holoMap (S'.glue k i).map x)) =
        if x ∈ A k n then 0 else (S'.glue k i).mult x (F i (holoMap (S'.glue k i).map x)) :=
      fun i => by
        by_cases hM : (S'.glue k i).mult x = 0
        · simp [hM]
        have hiff : holoMap (S'.glue k i).map x ∈ A i n ↔ x ∈ A k n := by
          simp only [A, mem_preimage, I.compat k i x hx hM]
        by_cases hxA : x ∈ A k n
        · simp [f, hxA, hiff.2 hxA]
        · simp [f, hxA, mt hiff.1 hxA]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    by_cases hxA : x ∈ A k n
    · simp [f, hxA]
    · simp [f, hxA, hFfix k x hx]
  have hmem : ∀ n k, MemLp (f n k) p (volume.restrict strip) := fun n k =>
    ((Lp.memLp (y.1 k)).ae_eq (hF k)).indicator (hA k n).compl
  let zc : ℕ → ι → Lp (Fin 1 → ℂ) p (volume.restrict strip) := fun n k => (hmem n k).toLp (f n k)
  have hz : ∀ n, zc n ∈ S'.values p := fun n => (S'.mem_values_iff hp').2 (funext fun k => Lp.ext
    (by
      filter_upwards [coeFn_combineValue hp' S'.glue (zc n) k,
        ae_all_iff.2 fun i => (S'.glue k i).ae_mult_comp (hmem n i).coeFn_toLp,
        (hmem n k).coeFn_toLp, ae_restrict_mem CR.measurableSet_strip] with x h₁ h₂ h₃ hx
      refine h₁.trans (Eq.trans ?_ h₃.symm)
      rw [← hfix n k x hx]
      exact Finset.sum_congr rfl fun i _ => h₂ i))
  refine ⟨U, f, fun n => ⟨zc n, hz n⟩,
    fun n => ⟨hUo n, fun b hb => mem_biUnion hb (Metric.mem_ball_self Nat.one_div_pos_of_nat)⟩,
    hfix, fun n k => (hmem n k).coeFn_toLp, fun n k x hx => indicator_of_notMem (not_not.2 hx) _,
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun k => ?_)⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hlim := tendsto_eLpNorm_indicator_zero hp0 hp' ((Lp.memLp (y.1 k)).ae_eq (hF k))
    (hA k) (μ := volume.restrict strip) (by
      filter_upwards [I.null k] with x hx h0
      have hnB : holoMap (I.read k) x ∉ I.sing := fun hB => h0 (by
        simp only [F]
        exact Finset.sum_eq_zero fun i _ => by simp [hx hB i])
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
        (I.sing.finite_toSet.isClosed.isOpen_compl.mem_nhds hnB)
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hr] with n hn
      simp only [A, U, mem_preimage, mem_iUnion, not_exists]
      intro b hb hxb
      refine hball ?_ hb
      rw [Metric.mem_ball] at hxb
      rw [Metric.mem_ball']
      exact hxb.trans hn)
  refine hlim.congr fun n => ?_
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hmem n k).coeFn_toLp, hF k] with x hx hx'
  simp only [Pi.neg_apply, Pi.sub_apply, zc, hx, hx', f]
  by_cases hxA : x ∈ A k n <;> simp [hxA]

/-- **The pull of forms** is injective with dense range. -/
theorem exists_valueMap (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ Ψ : Lp (Fin g → ℂ) p (volume.restrict strip) →L[ℝ] S'.values p,
      Function.Injective Ψ ∧ DenseRange Ψ ∧ ∀ η k, ((Ψ η).1 k : ℝ × ℝ → Fin 1 → ℂ)
        =ᵐ[volume.restrict strip] pullConj (I.read k) (I.field k) η := by
  choose P hP using I.exists_pullValue (p := p) hg hp hp'
  have hmem : ∀ η, ContinuousLinearMap.pi P η ∈ S'.values p := fun η =>
    (S'.mem_values_iff hp').2 (funext fun k => Lp.ext (by
      filter_upwards [coeFn_combineValue hp' S'.glue (ContinuousLinearMap.pi P η) k,
        ae_all_iff.2 fun i => (S'.glue k i).ae_mult_comp (hP i η), hP k η,
        ae_restrict_mem CR.measurableSet_strip] with x h₁ h₂ h₃ hx
      exact h₁.trans (((Finset.sum_congr rfl fun i _ => h₂ i).trans
        (I.fixed' η k x hx)).trans h₃.symm)))
  set Ψ := (ContinuousLinearMap.pi P).codRestrict _ hmem
  refine ⟨Ψ, (injective_iff_map_eq_zero _).2 fun η hη => ?_, fun y => ?_, fun η k => hP k η⟩
  · have h0 : ∀ k, pullConj (I.read k) (I.field k) η =ᵐ[volume.restrict strip]
        fun _ => (0 : Fin 1 → ℂ) := fun k => by
      have h := congrFun (congrArg Subtype.val hη) k
      refine (hP k η).symm.trans ?_
      rw [show P k η = 0 from h]
      exact Lp.coeFn_zero _ _ _
    let U : ℕ → Set (ℝ × ℝ) := fun n =>
      interior strip ∩ ⋃ b ∈ I.sing, Metric.ball b (1 / (n + 1))
    choose χ hχ hχU using fun n => exists_isCutoff I.sing (U := U n)
      (isOpen_interior.inter (isOpen_biUnion fun b _ => Metric.isOpen_ball))
      (fun b hb => ⟨I.sing_subset hb,
        mem_biUnion hb (Metric.mem_ball_self Nat.one_div_pos_of_nat)⟩) inter_subset_left
    choose m src ρ σ hρ hσ hρ' hσ' using fun n => I.recon (χ n) (hχ n)
    refine Lp.ext ?_
    have hnull : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∉ (I.sing : Set (ℝ × ℝ)) :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
        (I.sing.finite_toSet.measure_zero volume))
    filter_upwards [ae_all_iff.2 fun n => ae_push_congr (src n) (σ n) h0,
      Lp.coeFn_zero (Fin g → ℂ) p (volume.restrict strip), hnull,
      ae_restrict_mem CR.measurableSet_strip] with x hx hx0 hxB hxS
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (I.sing.finite_toSet.isClosed.isOpen_compl.mem_nhds hxB)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hχ0 : χ n x = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hχU n h).2
      refine hball ?_ hb
      rw [Metric.mem_ball] at hxb
      rw [Metric.mem_ball']
      exact hxb.trans hn
    have h := (hσ n η x hxS).symm.trans (hx n)
    rw [hχ0, sub_zero, one_smul] at h
    rw [hx0, h]
    simp [push]
  · obtain ⟨U, f, z, hU, hfix, hzf, hfU, hlim⟩ := I.exists_truncations hp' y
    refine mem_closure_of_tendsto hlim (.of_forall fun n => ?_)
    obtain ⟨χ, hχ, hχU⟩ := exists_isCutoff I.sing (isOpen_interior.inter (hU n).1)
      (fun b hb => ⟨I.sing_subset hb, (hU n).2 hb⟩) inter_subset_left
    obtain ⟨m, src, ρ, σ, -, -, -, hσ'⟩ := I.recon χ hχ
    obtain ⟨Q, hQ⟩ := exists_pushValue (p := p) hp' src σ
    refine ⟨Q (z n).1, Subtype.ext (funext fun k => Lp.ext ?_)⟩
    filter_upwards [hP k (Q (z n).1),
      I.ae_pullConj_congr ((hQ (z n).1).trans (ae_push_congr src σ (hzf n))) k, hzf n k,
      ae_restrict_mem CR.measurableSet_strip] with x h₁ h₂ h₃ hx
    refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
    rw [hσ' _ (hfix n) k x hx]
    by_cases hxU : holoMap (I.read k) x ∈ U n
    · rw [hfU n k x hxU, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hxU (hχU h).2, sub_zero, one_smul]

/-- Two parts split by a cut-off function pull back to a value split by it. -/
theorem pullFun_eq_of_cutoff {χ : ℝ × ℝ → ℝ} {r c q : ℝ × ℝ → Fin g → ℂ} {k : ι} {x : ℝ × ℝ}
    {v : Fin 1 → ℂ} (hr : EqOn r (fun y => χ y • c y + q y) strip) (hx : x ∈ strip)
    (hq : pullFun (I.read k) (I.field k) q x = (1 - χ (holoMap (I.read k) x)) • v)
    (hv : χ (holoMap (I.read k) x) ≠ 0 → v = pullFun (I.read k) (I.field k) c x) :
    pullFun (I.read k) (I.field k) r x = v := by
  rw [I.pullFun_congr hr k hx]
  simp only [pullFun] at hq hv ⊢
  rw [map_add, map_smul, hq]
  by_cases h0 : χ (holoMap (I.read k) x) = 0
  · simp [h0]
  · rw [← hv h0, ← add_smul, add_sub_cancel, one_smul]

/-- A section of the system that near the singular values is pulled from a section of the strip
is pulled from a section of the strip. -/
theorem exists_preimage (hp : 2 < p) (hp' : p ≠ ⊤) (Φ : TR.StripSections g p →L[ℝ] S.sections p)
    (hΦ : ∀ ξ k, ∀ x ∈ strip,
      CR.rep ((Φ ξ).1 k) x = pullFun (I.read k) (I.field k) (CR.rep ξ) x)
    (f : S.sections p) (hf : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ↑I.sing ⊆ V ∧
      ∃ ξ₁ : TR.StripSections g p, ∀ k, ∀ x ∈ strip, holoMap (I.read k) x ∈ V →
        CR.rep (f.1 k) x = pullFun (I.read k) (I.field k) (CR.rep ξ₁) x) :
    f ∈ range Φ := by
  obtain ⟨V, hV, hBV, ξ₁, hcf⟩ := hf
  obtain ⟨χ, hχ, hχV⟩ := exists_isCutoff I.sing (isOpen_interior.inter hV)
    (fun b hb => ⟨I.sing_subset hb, hBV hb⟩) inter_subset_left
  obtain ⟨n, src, ρ, -, -, -, hρ, -⟩ := I.recon χ hχ
  obtain ⟨ξ₀, hrep₀⟩ := exists_cutSection hp' hχ ξ₁
  have hQ' := exists_pushSection (p := p) hp hp' src ρ
  obtain ⟨Q, hQ⟩ := hQ'
  have hfix : IsFixed S fun k => CR.rep (f.1 k) := fun m y hy => by
    rw [← rep_combine hp' _ _ _ hy, (S.mem_sections_iff hp hp').1 f.2]
  have hadd : EqOn (CR.rep (ξ₀ + Q f.1))
      (fun y => χ y • CR.rep ξ₁ y + push src ρ (fun i => CR.rep (f.1 i)) y) strip := fun y hy =>
    (congrFun (map_add CR.rep ξ₀ (Q f.1)) y).trans (congrArg₂ (· + ·) (hrep₀ hy) (hQ _ y hy))
  have key : ∀ k, ∀ x ∈ strip,
      pullFun (I.read k) (I.field k) (CR.rep (ξ₀ + Q f.1)) x = CR.rep (f.1 k) x := fun k x hx =>
    I.pullFun_eq_of_cutoff hadd hx (hρ _ hfix k x hx)
      fun h0 => hcf k x hx (hχV (subset_tsupport _ h0)).2
  refine ⟨ξ₀ + Q f.1, ?_⟩
  refine Subtype.ext ?_
  funext k
  exact GLUB.eq_of_rep_eqOn hp hp' fun x hx => (hΦ _ k x hx).trans (key k x hx)

/-- Agreement on pulled smooth sections gives agreement. -/
theorem comm_of_smooth (hp' : p ≠ ⊤)
    {D : TR.StripSections g p →L[ℝ] Lp (Fin g → ℂ) p (volume.restrict strip)}
    {D' : S.sections p →L[ℝ] S'.values p}
    {Φ : TR.StripSections g p →L[ℝ] S.sections p}
    (hΦ : ∀ ξ k, ∀ x ∈ strip,
      CR.rep ((Φ ξ).1 k) x = pullFun (I.read k) (I.field k) (CR.rep ξ) x)
    {Ψ : Lp (Fin g → ℂ) p (volume.restrict strip) →L[ℝ] S'.values p}
    (hΨ : ∀ η k, ((Ψ η).1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip]
      pullConj (I.read k) (I.field k) η)
    (hcomm : ∀ (a : ℝ × ℝ → Fin g → ℂ) (ξ : TR.StripSections g p) (η : S.sections p),
      ContDiff ℝ ∞ a → HasCompactSupport a → EqOn (CR.rep ξ) a strip →
      (∀ k, EqOn (CR.rep (η.1 k)) (pullFun (I.read k) (I.field k) a) strip) →
      ∀ k, ((D' η).1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip]
        pullConj (I.read k) (I.field k) (D ξ)) :
    D'.comp Φ = Ψ.comp D := by
  have hc₁ : Continuous fun ξ => D' (Φ ξ) := D'.continuous.comp Φ.continuous
  have hc₂ : Continuous fun ξ => Ψ (D ξ) := Ψ.continuous.comp D.continuous
  have h := Continuous.ext_on (dense_compactSupport (g := g) hp') hc₁ hc₂ (by
    rintro ξ ⟨a, ha, hac, hξ⟩
    refine Subtype.ext ?_
    funext k
    refine Lp.ext ?_
    exact (hcomm a ξ (Φ ξ) ha hac hξ (fun k x hx => (hΦ ξ k x hx).trans
      (I.pullFun_congr hξ k hx)) k).trans (hΨ (D ξ) k).symm)
  exact ContinuousLinearMap.ext fun ξ => congrFun h ξ

/-- **The index of a pushed down operator.**  If `D'` takes pulled smooth sections to the pulled
values of `D`, and near the singular values the solutions of `D' f` equal to a pulled class that
vanishes there are pulled from sections of the strip, then `D'` and `D` have equal indices. -/
theorem index_eq (hg : 0 < g) (hp : 2 < p) (hp' : p ≠ ⊤)
    {D : TR.StripSections g p →L[ℝ] Lp (Fin g → ℂ) p (volume.restrict strip)}
    {D' : S.sections p →L[ℝ] S'.values p} (hD : D.IsFredholm) (hD' : D'.IsFredholm)
    (hcomm : ∀ (a : ℝ × ℝ → Fin g → ℂ) (ξ : TR.StripSections g p) (η : S.sections p),
      ContDiff ℝ ∞ a → HasCompactSupport a → EqOn (CR.rep ξ) a strip →
      (∀ k, EqOn (CR.rep (η.1 k)) (pullFun (I.read k) (I.field k) a) strip) →
      ∀ k, ((D' η).1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip]
        pullConj (I.read k) (I.field k) (D ξ))
    (hlocal : ∀ U : Set (ℝ × ℝ), IsOpen U → ↑I.sing ⊆ U →
      ∀ η : Lp (Fin g → ℂ) p (volume.restrict strip),
      (∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ U → η x = 0) →
      ∀ f : S.sections p, (∀ k, ((D' f).1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip]
        pullConj (I.read k) (I.field k) η) →
      ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ↑I.sing ⊆ V ∧ ∃ ξ : TR.StripSections g p,
        ∀ k, ∀ x ∈ strip, holoMap (I.read k) x ∈ V →
          CR.rep (f.1 k) x = pullFun (I.read k) (I.field k) (CR.rep ξ) x) :
    D'.toLinearMap.index = D.toLinearMap.index := by
  obtain ⟨Φ, hΦi, hΦ⟩ := I.exists_sectionMap (p := p) hg hp hp'
  obtain ⟨Ψ, hΨi, hΨd, hΨ⟩ := I.exists_valueMap (p := p) hg hp hp'
  refine FredholmComparison.index_eq_of_denseIntertwine hD hD' Φ Ψ hΦi hΨi ?_ hΨd
    (vanishingNear (p := p) I.sing g) (dense_vanishingNear I.sing hp') ?_
  · exact I.comm_of_smooth hp' hΦ hΨ hcomm
  · rintro η ⟨U, hU, hB, hη⟩ f hf
    refine I.exists_preimage hp hp' Φ hΦ f ?_
    exact hlocal U hU hB η hη f fun k => by
      rw [congrFun (congrArg Subtype.val hf) k]
      exact hΨ η k

end Intertwiner

end BorderedFloer.Strips.Index

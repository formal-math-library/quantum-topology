/-
Lemmas only: almost all values of a map are regular together with given equations.
-/
import Canon.Lemmas.BareCurves.Position
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Values that are regular together with given equations

Almost all values `c` of a smooth map `y` are regular, also together with equations that are regular
at their zeros.  If there are too many such equations, they have no solutions with `y z = c`, for
almost all `c`; for this `y` need only be locally Lipschitz.

## Main results

* `BareCurves.ae_surjective_fderiv_prod`: values that are regular together with equations.
* `BareCurves.dimH_le_of_surjective`: the dimension of the zeros of regular equations.
* `BareCurves.ae_forall_apply_ne`: too many equations.
-/

open FloerAnalysis Function MeasureTheory Module Set
open scoped ContDiff Topology

namespace BareCurves

/-- For almost all `c` the map `(h, Φ)` is regular at its zeros `(c, 0)`, if `Φ` is regular at its
zeros. -/
theorem ae_surjective_fderiv_prod {V P L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (μ : Measure P) [μ.IsAddHaarMeasure] {W : Set V} (hW : IsOpen W)
    {h : V → P} (hh : ContDiffOn ℝ ∞ h W) {Φ : V → L} (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hs : ∀ w ∈ W, Φ w = 0 → Surjective (fderiv ℝ Φ w)) :
    ∀ᵐ c ∂μ, ∀ w ∈ W, Φ w = 0 → h w = c → Surjective (fderiv ℝ (fun v => (h v, Φ v)) w) := by
  let F (z : P × V) : P × L := (h z.2 - z.1, Φ z.2)
  have hU : IsOpen (univ ×ˢ W : Set (P × V)) := isOpen_univ.prod hW
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ W) :=
    ((hh.comp contDiff_snd.contDiffOn fun z hz => hz.2).sub contDiff_fst.contDiffOn).prodMk
      (hΦ.comp contDiff_snd.contDiffOn fun z hz => hz.2)
  have hd {z : P × V} (hz : z.2 ∈ W) : HasFDerivAt F
      (((fderiv ℝ h z.2).comp (.snd ℝ P V) - .fst ℝ P V).prod ((fderiv ℝ Φ z.2).comp (.snd ℝ P V)))
        z := by
    have h1 := ((hh.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hΦ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp z hasFDerivAt_snd).sub hasFDerivAt_fst).prodMk (h2.comp z hasFDerivAt_snd)
  have hcV := FiniteDimensional.complete ℝ V
  have hcL := FiniteDimensional.complete ℝ (P × L)
  let Z : Set (P × V) := {z | z.2 ∈ W ∧ F z = 0}
  have h1 (z : P × V) (hz : z ∈ Z) := exists_nhds_null_singular_parameters μ hU hF (z₀ := z)
    ⟨mem_univ _, hz.1⟩ (by
      rw [(hd hz.1).fderiv]
      rintro ⟨p, l⟩
      obtain ⟨v, hv⟩ := hs z.2 hz.1 (congrArg Prod.snd hz.2) l
      exact ⟨(fderiv ℝ h z.2 v - p, v), by simp [hv]⟩)
  choose! N hN hzN hNU hN0 using h1
  obtain ⟨T, hTZ, hT, hZT⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Z) (f := N)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((hN z hz).mem_nhds (hzN z hz))
  rw [ae_iff]
  refine measure_mono_null (fun c hc => ?_) ((measure_biUnion_null_iff hT).2 fun z hz =>
    hN0 z (hTZ hz))
  simp only [mem_ofPred_eq, not_forall] at hc
  obtain ⟨w, hw, hw0, hwc, hns⟩ := hc
  have h2 : (c, w) ∈ Z := ⟨hw, Prod.ext (sub_eq_zero.2 hwc) hw0⟩
  obtain ⟨z, hz, hzw⟩ := mem_iUnion₂.1 (hZT h2)
  refine mem_iUnion₂.2 ⟨z, hz, (c, w), ⟨hzw, h2.2, fun hs' => hns ?_⟩, rfl⟩
  have h3 := ((hh.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((hΦ.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  rw [h3.fderiv]
  rw [(hd hw).fderiv] at hs'
  exact fun q => (hs' q).imp fun v hv => by simpa using hv

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {U : Set V} {y : V → P}

/-- **The zeros of regular equations** have the Hausdorff dimension that one expects. -/
theorem dimH_le_of_surjective {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {Φ : V → L} {Z : Set V} (h : ∀ w ∈ Z, Φ w = 0 ∧
      ∃ Φ' : V →L[ℝ] L, HasStrictFDerivAt Φ Φ' w ∧ Surjective Φ') :
    dimH Z ≤ (finrank ℝ V - finrank ℝ L : ℕ) := by
  have := FiniteDimensional.complete ℝ V
  by_contra hd
  obtain ⟨w, hw, h1⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH (not_le.1 hd)
  obtain ⟨hw0, Φ', hΦ, hs⟩ := h w hw
  have hs' : Φ'.range = ⊤ := LinearMap.range_eq_top.2 hs
  obtain ⟨K, t, ht, hK⟩ := (hΦ.to_implicitFunction hs').exists_lipschitzOnWith
  have h2 : Filter.Tendsto (fun x => (hΦ.implicitToOpenPartialHomeomorph Φ Φ' hs' x).2) (𝓝 w)
      (𝓝 0) := by
    have h3 := (hΦ.implicitToOpenPartialHomeomorph Φ Φ' hs').continuousAt
      (hΦ.mem_implicitToOpenPartialHomeomorph_source hs')
    have h4 := continuous_snd.continuousAt.tendsto.comp h3
    rwa [hΦ.implicitToOpenPartialHomeomorph_self hs'] at h4
  refine (h1 (hΦ.implicitFunction Φ Φ' hs' (Φ w) '' t) ?_).not_ge (hK.dimH_image_le.trans ?_)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h2 ht),
      mem_nhdsWithin_of_mem_nhds (hΦ.eq_implicitFunction hs')] with x hx hxt hxe
    rw [(h x hx).1, ← hw0] at hxe
    exact ⟨_, hxt, hxe⟩
  · refine (dimH_mono (subset_univ t)).trans (le_of_eq ?_)
    have h3 := LinearMap.finrank_range_add_finrank_ker Φ'.toLinearMap
    rw [Real.dimH_univ_eq_finrank]
    congr 1
    rw [hs', finrank_top] at h3
    omega

/-- If there are too many equations, then for almost all `c` there are no pairs with `y z = c`. -/
theorem ae_forall_apply_ne (hy : LocallyLipschitzOn U y) {Q : Type} [TopologicalSpace Q]
    [SecondCountableTopology Q] {T : Set (V × Q)} (hTU : ∀ x ∈ T, x.1 ∈ U)
    (hT : ∀ x ∈ T, ∃ e : Equations V Q, e.pairs ∈ 𝓝[T] x ∧
      finrank ℝ V + e.a < finrank ℝ P + e.b) : ∀ᵐ c ∂μ, ∀ x ∈ T, y x.1 ≠ c := by
  choose e heT hd using fun x : T => hT x x.2
  obtain ⟨C, hC, hTC⟩ := TopologicalSpace.countable_cover_nhds fun x : T =>
    preimage_coe_mem_nhds_subtype.2 (heT x)
  let Z (x : T) : Set (V × (Fin (e x).a → ℝ)) := {w ∈ (e x).domain | w.1 ∈ U ∧ (e x).map w = 0}
  have h1 (x : T) : μ ((fun w => y w.1) '' Z x) = 0 := by
    obtain h2 | ⟨w, hw⟩ := (Z x).eq_empty_or_nonempty
    · simp [h2]
    have h2 := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (e x).map w).toLinearMap) ((e x).surjective w hw.1 hw.2.2)
    have h3 : dimH (Z x) ≤ (finrank ℝ (V × (Fin (e x).a → ℝ)) - finrank ℝ (Fin (e x).b → ℝ) : ℕ) :=
      dimH_le_of_surjective (Φ := (e x).map) fun w hw => ⟨hw.2.2, _,
        ((e x).contDiffOn.contDiffAt ((e x).isOpen_domain.mem_nhds hw.1)).hasStrictFDerivAt
          (by simp), (e x).surjective w hw.1 hw.2.2⟩
    have h4 := hd x
    refine measure_zero_of_dimH_lt (d := finrank ℝ P) (by
      rw [NNReal.coe_natCast]
      exact Measure.absolutelyContinuous_isAddHaarMeasure _ _)
        (((dimH_image_le_of_locally_lipschitzOn fun w hw => ?_).trans h3).trans_lt ?_)
    · obtain ⟨K, t, ht, hK⟩ := hy hw.2.1
      refine ⟨K, Prod.fst ⁻¹' t, ?_, ?_⟩
      · exact (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun w hw => hw.2.1) ht
      · exact fun a ha b hb => (hK ha hb).trans (by gcongr; exact le_max_left _ _)
    · rw [finrank_prod, finrank_fin_fun, finrank_fin_fun] at h2 ⊢
      exact_mod_cast (by omega : _ < _)
  refine measure_mono_null (fun c hc => ?_) ((measure_biUnion_null_iff hC).2 fun x _ => h1 x)
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hc
  obtain ⟨x, hx, hxc⟩ := hc
  obtain ⟨x₀, hx₀, hx'⟩ := mem_iUnion₂.1 (hTC.ge (mem_univ ⟨x, hx⟩))
  obtain ⟨h2, h3⟩ := (e x₀).mem x hx'
  exact mem_iUnion₂.2 ⟨x₀, hx₀, _, ⟨h2, hTU x hx, h3⟩, hxc⟩

end BareCurves

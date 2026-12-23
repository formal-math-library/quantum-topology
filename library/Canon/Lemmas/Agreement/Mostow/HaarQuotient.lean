import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Invariant measures on coset spaces and fundamental domains

Let `Γ` be a discrete subgroup of a second countable locally compact group `G` with a measure `μ`
that is a Haar measure and invariant on the right. The coset space `G ⧸ Γ` has a non-zero finite
invariant measure if and only if a fundamental domain of `Γ` has finite measure.

* `RefAgreement.Mostow.exists_finite_smulInvariantMeasure_iff`
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

namespace RefAgreement.Mostow

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ]
  [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] {F : Set G}

/-- The measure of a fundamental domain, moved to the coset space, is invariant. -/
theorem smulInvariantMeasure_map_mk_restrict [μ.IsMulLeftInvariant]
    (hF : IsFundamentalDomain Γ.op F μ) :
    SMulInvariantMeasure G (G ⧸ Γ) ((μ.restrict F).map QuotientGroup.mk) := by
  have hπ : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  refine ⟨fun g A hA => ?_⟩
  have hA' : MeasurableSet ((fun x : G ⧸ Γ => g • x) ⁻¹' A) :=
    (continuous_const_smul g).measurable hA
  rw [Measure.map_apply hπ hA', Measure.map_apply hπ hA, Measure.restrict_apply (hπ hA'),
    Measure.restrict_apply (hπ hA)]
  have e1 : QuotientGroup.mk ⁻¹' ((fun x : G ⧸ Γ => g • x) ⁻¹' A) ∩ F =
      (fun x => g * x) ⁻¹' ((QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' A ∩ g • F) := by
    ext x; simp [mem_smul_set_iff_inv_smul_mem]
  rw [e1, measure_preimage_mul]
  refine (hF.smul_of_comm g).measure_set_eq hF (hπ hA) fun γ => ?_
  ext x
  simp only [mem_preimage]
  rw [show ((γ • x : G) : G ⧸ Γ) = (x : G ⧸ Γ) from QuotientGroup.eq.2 (by
    change (x * MulOpposite.unop (γ : Gᵐᵒᵖ))⁻¹ * x ∈ Γ
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact Γ.inv_mem γ.2)]

/-- A null set of the coset space has a null preimage in the group. -/
theorem measure_preimage_mk_eq_zero (hF : IsFundamentalDomain Γ.op F μ) {A : Set (G ⧸ Γ)}
    (hA : MeasurableSet A) (h : (μ.restrict F).map QuotientGroup.mk A = 0) :
    μ (QuotientGroup.mk ⁻¹' A) = 0 := by
  have hπ : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  rw [Measure.map_apply hπ hA, Measure.restrict_apply (hπ hA)] at h
  refine hF.measure_zero_of_invariant _ (fun γ => ?_) h
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  simp only [mem_preimage]
  rw [show ((γ⁻¹ • x : G) : G ⧸ Γ) = (x : G ⧸ Γ) from QuotientGroup.eq.2 (by
    change (x * MulOpposite.unop ((γ⁻¹ : Γ.op) : Gᵐᵒᵖ))⁻¹ * x ∈ Γ
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact Γ.inv_mem (γ⁻¹).2)]

/-- The measure of a fundamental domain on the coset space is σ-finite. -/
theorem sigmaFinite_map_mk_restrict [SigmaCompactSpace G] [IsFiniteMeasureOnCompacts μ]
    [T2Space (G ⧸ Γ)] (hF : IsFundamentalDomain Γ.op F μ) :
    SigmaFinite ((μ.restrict F).map (QuotientGroup.mk : G → G ⧸ Γ)) := by
  have hπ : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  refine ⟨⟨fun n => QuotientGroup.mk '' compactCovering G n, fun _ => trivial, fun n => ?_, ?_⟩⟩
  · have hK : IsCompact (compactCovering G n) := isCompact_compactCovering G n
    have hA : IsCompact ((QuotientGroup.mk : G → G ⧸ Γ) '' compactCovering G n) :=
      hK.image continuous_quotient_mk'
    rw [Measure.map_apply hπ hA.measurableSet, Measure.restrict_apply (hπ hA.measurableSet)]
    refine lt_of_le_of_lt ?_ (hK.measure_lt_top (μ := μ))
    calc μ (QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' compactCovering G n) ∩ F)
        ≤ μ (⋃ γ : Γ.op, (γ • compactCovering G n) ∩ F) := measure_mono (by
          rintro x ⟨⟨y, hy, hxy⟩, hx⟩
          refine mem_iUnion.2 ⟨⟨MulOpposite.op (y⁻¹ * x), QuotientGroup.eq.1 hxy⟩, ?_, hx⟩
          exact ⟨y, hy, show y * (y⁻¹ * x) = x from mul_inv_cancel_left y x⟩)
      _ ≤ ∑' γ : Γ.op, μ ((γ • compactCovering G n) ∩ F) := measure_iUnion_le _
      _ = μ (compactCovering G n) := (hF.measure_eq_tsum _).symm
  · rw [← image_iUnion, iUnion_compactCovering, image_univ_of_surjective]
    exact QuotientGroup.mk_surjective

/-- An invariant σ-finite measure on the coset space has the null sets of a fundamental domain
among its null sets. -/
theorem absolutelyContinuous_of_smulInvariantMeasure [SecondCountableTopology G]
    [SigmaFinite μ] [NeZero μ] (hF : IsFundamentalDomain Γ.op F μ) (ν : Measure (G ⧸ Γ))
    [SigmaFinite ν] [SMulInvariantMeasure G (G ⧸ Γ) ν] :
    ν ≪ (μ.restrict F).map QuotientGroup.mk := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
  have h0 := measure_preimage_mk_eq_zero hF hA h
  have hm : Measurable fun p : G × (G ⧸ Γ) => p.1 • p.2 :=
    (continuous_smul : Continuous fun p : G × (G ⧸ Γ) => p.1 • p.2).measurable
  have hS : MeasurableSet ((fun p : G × (G ⧸ Γ) => p.1 • p.2) ⁻¹' A) := hm hA
  have h1 : μ.prod ν ((fun p : G × (G ⧸ Γ) => p.1 • p.2) ⁻¹' A) = 0 := by
    rw [Measure.prod_apply_symm hS]
    refine (lintegral_congr fun q => ?_).trans lintegral_zero
    induction q using QuotientGroup.induction_on with
    | H x => exact (measure_preimage_mul_right μ x _).trans h0
  rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at h1
  obtain ⟨g, hg⟩ := h1.exists
  exact (measure_preimage_smul ν g A).symm.trans hg

/-- If the coset space has a non-zero finite invariant measure, a fundamental domain has finite
measure. -/
theorem measure_lt_top_of_smulInvariantMeasure [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space (G ⧸ Γ)] [μ.IsHaarMeasure]
    (hF : IsFundamentalDomain Γ.op F μ)
    (ν : Measure (G ⧸ Γ)) [IsFiniteMeasure ν] [SMulInvariantMeasure G (G ⧸ Γ) ν] (hν : ν ≠ 0) :
    μ F < ∞ := by
  have hπ : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
  set νF : Measure (G ⧸ Γ) := (μ.restrict F).map QuotientGroup.mk with hνF
  have : SigmaFinite νF := sigmaFinite_map_mk_restrict hF
  have : SMulInvariantMeasure G (G ⧸ Γ) νF := smulInvariantMeasure_map_mk_restrict hF
  set D := ν.rnDeriv νF with hD
  have hDm : Measurable D := Measure.measurable_rnDeriv ν νF
  have hwD : νF.withDensity D = ν :=
    Measure.withDensity_rnDeriv_eq ν νF (absolutelyContinuous_of_smulInvariantMeasure hF ν)
  have hlift : ∀ {p : G ⧸ Γ → Prop}, (∀ᵐ q ∂νF, p q) → ∀ᵐ x : G ∂μ, p x := fun {p} h => by
    obtain ⟨N, hN, hN', hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    exact ae_iff.2 (measure_mono_null (fun x hx => hN hx) (measure_preimage_mk_eq_zero hF hN' hN0))
  have hinv : ∀ g : G, ∀ᵐ q ∂νF, D (g • q) = D q := fun g => by
    have hg : MeasurePreserving (fun q : G ⧸ Γ => g • q) νF νF := measurePreserving_smul g νF
    refine (withDensity_eq_iff_of_sigmaFinite (hDm.comp hg.measurable).aemeasurable
      hDm.aemeasurable).1 ?_
    ext A hA
    rw [withDensity_apply _ hA, hwD]
    have h1 := hg.setLIntegral_comp_preimage (f := D)
      (s := (fun q : G ⧸ Γ => g⁻¹ • q) ⁻¹' A) ((continuous_const_smul g⁻¹).measurable hA) hDm
    have e : (fun q : G ⧸ Γ => g • q) ⁻¹' ((fun q : G ⧸ Γ => g⁻¹ • q) ⁻¹' A) = A := by
      ext q; simp
    rw [e] at h1
    rw [show (∫⁻ a in A, (D ∘ fun q => g • q) a ∂νF) = _ from h1,
      ← withDensity_apply _ ((continuous_const_smul g⁻¹).measurable hA), hwD,
      measure_preimage_smul]
  set m : Measure G := μ.withDensity fun x => D (x : G ⧸ Γ) with hm
  have : SigmaFinite m :=
    SigmaFinite.withDensity_of_ne_top (hlift ((ν.rnDeriv_lt_top νF).mono fun q h => h.ne))
  have : m.IsMulLeftInvariant := by
    refine forall_measure_preimage_mul_iff m |>.1 fun g s hs => ?_
    rw [hm, withDensity_apply _ ((measurable_const_mul g) hs), withDensity_apply _ hs]
    rw [← (measurePreserving_mul_left μ g).setLIntegral_comp_preimage (f := fun x : G => D x) hs
      (hDm.comp hπ)]
    exact lintegral_congr_ae (ae_restrict_of_ae ((hlift (hinv g)).mono fun x hx => hx.symm))
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  have hK : μ K ≠ 0 := (Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have hc := measure_eq_div_smul m μ hK K.isCompact.measure_lt_top.ne
  set c := m K / μ K
  have hmF : ν univ = c * μ F := by
    rw [← smul_eq_mul, ← Measure.smul_apply, ← hc, hm, withDensity_apply' _ F, ← hwD,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hνF, lintegral_map hDm hπ]
  have h0 : ν univ ≠ 0 := Measure.measure_univ_ne_zero.2 hν
  exact lt_top_iff_ne_top.2 fun htop => measure_ne_top ν univ (by
    rw [hmF, htop, ENNReal.mul_top fun hc0 => h0 (by rw [hmF, hc0, zero_mul])])

/-- For a discrete subgroup the coset space has a non-zero finite invariant measure if and only if
a given fundamental domain has finite measure. -/
theorem exists_finite_smulInvariantMeasure_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {F : Set G} (hF : IsFundamentalDomain Γ.op F μ) :
    (∃ ν : Measure (G ⧸ Γ), ν ≠ 0 ∧ ν univ < ∞ ∧ SMulInvariantMeasure G (G ⧸ Γ) ν) ↔ μ F < ∞ := by
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  constructor
  · rintro ⟨ν, hν, hfin, hinv⟩
    have : IsFiniteMeasure ν := ⟨hfin⟩
    exact measure_lt_top_of_smulInvariantMeasure hF ν hν
  · intro hfin
    have hπ : Measurable (QuotientGroup.mk : G → G ⧸ Γ) := continuous_quotient_mk'.measurable
    have hu : (μ.restrict F).map QuotientGroup.mk (univ : Set (G ⧸ Γ)) = μ F := by
      rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    refine ⟨_, Measure.measure_univ_ne_zero.1 ?_, hu.trans_lt hfin,
      smulInvariantMeasure_map_mk_restrict hF⟩
    rw [hu]
    exact hF.measure_ne_zero (NeZero.ne μ)

end RefAgreement.Mostow

/-
Uniqueness of the invariant measure on the right cosets of a closed subgroup.
-/
import Canon.NumberTheory.Automorphic.CuspidalCohomology
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Uniqueness of the measure of a period integral

Let `L` be a closed subgroup of a locally compact group `H` with a countable basis.  A measure `ν`
on the right cosets of `L` gives a measure on `H`: average over each coset, then integrate against
`ν`.  This measure determines `ν`, and if `ν` is invariant under right translation, then it is left
invariant, because the average is taken over the inverse of the coset.  So Haar measure being unique
up to a factor, the same is true of an invariant measure on the cosets.

## Main results

* `ComplementaryLemmas.bind_cosetMeasure_injective`: the measure on `H` determines the one on the cosets.
* `ComplementaryLemmas.exists_eq_smul_of_isPeriodMeasure`: uniqueness up to a factor.
* `ComplementaryLemmas.isDistinguished_congr`: distinction does not depend on the measure.
-/

open MeasureTheory Set Topology AutomorphicRepresentation
open scoped Pointwise ENNReal

noncomputable section

namespace ComplementaryLemmas

section Coset

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  {L : Subgroup H} (η : Measure L)

/-- A closed subgroup meets `K⁻¹ K` in a set of finite measure if `K` is compact. -/
theorem measure_coe_preimage_lt_top [IsFiniteMeasureOnCompacts η] (hL : IsClosed (L : Set H))
    {K : Set H} (hK : IsCompact K) : η ((↑) ⁻¹' (K⁻¹ * K)) < ⊤ :=
  (hL.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.inv.mul hK)).measure_lt_top

variable [BorelSpace H] [η.IsMulLeftInvariant]

/-- A left invariant measure of `L` carried over to the inverse `x⁻¹ L` of the coset `L x`. -/
def cosetMeasure : Quotient (QuotientGroup.rightRel L) → Measure H :=
  Quotient.lift (fun x => η.map fun l : L => x⁻¹ * (l : H)) fun x y h => by
    let a : L := ⟨y * x⁻¹, QuotientGroup.rightRel_apply.1 h⟩
    have hf : (fun l : L => y⁻¹ * (l : H)) = (fun l : L => x⁻¹ * (l : H)) ∘ fun l => a⁻¹ * l := by
      ext l
      simp [a, mul_assoc]
    change η.map _ = η.map _
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]

theorem cosetMeasure_mk (x : H) {s : Set H} (hs : MeasurableSet s) :
    cosetMeasure η (Quotient.mk'' x) s = η {l : L | x⁻¹ * (l : H) ∈ s} :=
  Measure.map_apply (by fun_prop) hs

theorem cosetMeasure_quotientTranslate (h : H) (q : Quotient (QuotientGroup.rightRel L))
    {s : Set H} (hs : MeasurableSet s) :
    cosetMeasure η (quotientTranslate L h⁻¹ q) s = cosetMeasure η q ((h * ·) ⁻¹' s) := by
  induction q using Quotient.inductionOn' with | h x => ?_
  change cosetMeasure η (Quotient.mk'' (x * h⁻¹)) s = _
  rw [cosetMeasure_mk η _ hs, cosetMeasure_mk η _ (measurable_const_mul h hs)]
  simp [mul_assoc]

/-- The measure of a coset is concentrated on the inverse of the coset. -/
theorem cosetMeasure_inter (q : Quotient (QuotientGroup.rightRel L)) {s : Set H}
    (hs : MeasurableSet s) {t : Set (Quotient (QuotientGroup.rightRel L))} (ht : MeasurableSet t) :
    cosetMeasure η q ((fun y => Quotient.mk'' y⁻¹) ⁻¹' t ∩ s) =
      t.indicator (fun q => cosetMeasure η q s) q := by
  have hm : Measurable fun y : H => (Quotient.mk'' y⁻¹ : Quotient (QuotientGroup.rightRel L)) :=
    measurable_quotient_mk''.comp measurable_inv
  induction q using Quotient.inductionOn' with | h x => ?_
  rw [cosetMeasure_mk η _ ((hm ht).inter hs)]
  have h : ∀ l : L, (Quotient.mk'' (x⁻¹ * (l : H))⁻¹ : Quotient (QuotientGroup.rightRel L)) =
      Quotient.mk'' x := fun l => Quotient.sound' (QuotientGroup.rightRel_apply.2 (by simp))
  by_cases hx : (Quotient.mk'' x : Quotient (QuotientGroup.rightRel L)) ∈ t
  · rw [indicator_of_mem hx, cosetMeasure_mk η _ hs]
    simp only [mem_inter_iff, mem_preimage, h, hx, true_and]
  · rw [indicator_of_notMem hx]
    simp only [mem_inter_iff, mem_preimage, h, hx, false_and, ofPred_false, measure_empty]

/-- A compact set meets the cosets in sets of bounded measure, and only those of a compact set. -/
theorem cosetMeasure_le_indicator {K : Set H} (hK : MeasurableSet K)
    (q : Quotient (QuotientGroup.rightRel L)) :
    cosetMeasure η q K ≤ ((fun y => Quotient.mk'' y⁻¹) '' K).indicator
      (fun _ => η ((↑) ⁻¹' (K⁻¹ * K))) q := by
  induction q using Quotient.inductionOn' with | h x => ?_
  rw [cosetMeasure_mk η x hK]
  obtain h | ⟨l, hl⟩ := {l : L | x⁻¹ * (l : H) ∈ K}.eq_empty_or_nonempty
  · rw [h, measure_empty]
    exact zero_le
  · have hx : (Quotient.mk'' x : Quotient (QuotientGroup.rightRel L)) ∈
        (fun y => Quotient.mk'' y⁻¹) '' K :=
      ⟨x⁻¹ * l, hl, Quotient.sound' (QuotientGroup.rightRel_apply.2 (by simp))⟩
    rw [indicator_of_mem hx, ← measure_preimage_mul η l⁻¹ ((↑) ⁻¹' (K⁻¹ * K))]
    exact measure_mono fun k hk => ⟨_, inv_mem_inv.2 hl, _, hk, by simp [mul_assoc]⟩

variable [SecondCountableTopology H] [SFinite η]

theorem measurable_cosetMeasure : Measurable (cosetMeasure η) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => measurable_from_quotient.2 ?_
  have h : MeasurableSet {p : H × L | p.1⁻¹ * (p.2 : H) ∈ s} :=
    (show Measurable fun p : H × L => p.1⁻¹ * (p.2 : H) by fun_prop) hs
  have hf : (fun q => cosetMeasure η q s) ∘ Quotient.mk'' =
      fun x : H => η (Prod.mk x ⁻¹' {p : H × L | p.1⁻¹ * (p.2 : H) ∈ s}) :=
    funext fun x => cosetMeasure_mk η x hs
  exact hf ▸ measurable_measure_prodMk_left h

/-- The measure on the group determines the measure on those cosets that a set `s` meets in a set of
positive measure, if all these measures are finite. -/
theorem restrict_eq_withDensity (ν : Measure (Quotient (QuotientGroup.rightRel L))) {s : Set H}
    (hs : MeasurableSet s) (hfin : ∀ q, cosetMeasure η q s ≠ ⊤) :
    ν.restrict {q | cosetMeasure η q s ≠ 0} =
      (((ν.bind (cosetMeasure η)).restrict s).map fun y => Quotient.mk'' y⁻¹).withDensity
        (fun q => cosetMeasure η q s)⁻¹ := by
  have hm : Measurable fun y : H => (Quotient.mk'' y⁻¹ : Quotient (QuotientGroup.rightRel L)) :=
    measurable_quotient_mk''.comp measurable_inv
  have hF : Measurable fun q => cosetMeasure η q s :=
    (Measure.measurable_coe hs).comp (measurable_cosetMeasure η)
  have h : ((ν.bind (cosetMeasure η)).restrict s).map (fun y => Quotient.mk'' y⁻¹) =
      ν.withDensity fun q => cosetMeasure η q s := by
    ext t ht
    rw [Measure.map_apply hm ht, Measure.restrict_apply (hm ht),
      Measure.bind_apply ((hm ht).inter hs) (measurable_cosetMeasure η).aemeasurable,
      withDensity_apply _ ht, ← lintegral_indicator ht]
    exact lintegral_congr fun q => cosetMeasure_inter η q hs ht
  have hs₀ : MeasurableSet {q | cosetMeasure η q s ≠ 0} := hF (measurableSet_singleton 0).compl
  rw [h, ← withDensity_mul _ hF hF.inv, ← withDensity_indicator_one hs₀]
  congr 1
  ext q
  by_cases hq : cosetMeasure η q s = 0
  · simp [hq]
  · simp [hq, ENNReal.mul_inv_cancel hq (hfin q)]

/-- The measure on the group is left invariant if the one on the cosets is invariant. -/
theorem isMulLeftInvariant_bind {ν : Measure (Quotient (QuotientGroup.rightRel L))}
    (hν : ∀ (h : H) (s : Set (Quotient (QuotientGroup.rightRel L))), MeasurableSet s →
      ν (quotientTranslate L h ⁻¹' s) = ν s) :
    (ν.bind (cosetMeasure η)).IsMulLeftInvariant := by
  refine ⟨fun h => ?_⟩
  have hT : Measurable (quotientTranslate L h⁻¹) :=
    measurable_from_quotient.2 (measurable_quotient_mk''.comp (measurable_mul_const _))
  have hνT : ν.map (quotientTranslate L h⁻¹) = ν := by
    ext s hs
    rw [Measure.map_apply hT hs, hν _ s hs]
  ext s hs
  have hm := measurable_cosetMeasure η
  have hF : Measurable fun q => cosetMeasure η q s := (Measure.measurable_coe hs).comp hm
  rw [Measure.map_apply (measurable_const_mul h) hs,
    Measure.bind_apply (measurable_const_mul h hs) hm.aemeasurable,
    Measure.bind_apply hs hm.aemeasurable]
  nth_rw 2 [← hνT]
  rw [lintegral_map hF hT]
  exact lintegral_congr fun q => (cosetMeasure_quotientTranslate η h q hs).symm

variable (hL : IsClosed (L : Set H)) [IsFiniteMeasureOnCompacts η]
include hL

/-- The measure on the group is finite on compact sets if the one on the cosets is. -/
theorem isFiniteMeasureOnCompacts_bind (ν : Measure (Quotient (QuotientGroup.rightRel L)))
    [IsFiniteMeasureOnCompacts ν] : IsFiniteMeasureOnCompacts (ν.bind (cosetMeasure η)) := by
  refine ⟨fun K hK => (measure_mono subset_closure).trans_lt ?_⟩
  have hm : MeasurableSet (closure K) := isClosed_closure.measurableSet
  rw [Measure.bind_apply hm (measurable_cosetMeasure η).aemeasurable]
  refine (lintegral_mono (cosetMeasure_le_indicator η hm)).trans_lt
    ((lintegral_indicator_const_le _ _).trans_lt (ENNReal.mul_lt_top
      (measure_coe_preimage_lt_top η hL hK.closure) (hK.closure.image ?_).measure_lt_top))
  exact continuous_quotient_mk'.comp continuous_inv

/-- **The measure on the group determines the measure on the cosets.** -/
theorem bind_cosetMeasure_injective [LocallyCompactSpace H] [η.IsOpenPosMeasure] :
    Function.Injective fun ν : Measure (Quotient (QuotientGroup.rightRel L)) =>
      ν.bind (cosetMeasure η) := fun ν₁ ν₂ h => by
  let K := CompactExhaustion.choice H
  have hU : ⋃ n, {q | cosetMeasure η q (interior (K n)) ≠ 0} = univ := by
    refine eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn' with | h x => ?_
    obtain ⟨n, hn⟩ := K.exists_mem x⁻¹
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [mem_ofPred_eq, cosetMeasure_mk η _ isOpen_interior.measurableSet]
    exact ((isOpen_interior.preimage (by fun_prop)).measure_pos η
      ⟨1, by simpa using K.subset_interior_succ n hn⟩).ne'
  refine Measure.ext_of_iUnion_eq_univ hU fun n => ?_
  have hfin : ∀ q, cosetMeasure η q (interior (K n)) ≠ ⊤ := fun q =>
    ((cosetMeasure_le_indicator η isOpen_interior.measurableSet q).trans_lt
      ((indicator_le_self _ _ _).trans_lt ((measure_mono (preimage_mono (mul_subset_mul
        (inv_subset_inv.2 interior_subset) interior_subset))).trans_lt
          (measure_coe_preimage_lt_top η hL (K.isCompact n))))).ne
  rw [restrict_eq_withDensity η ν₁ isOpen_interior.measurableSet hfin,
    restrict_eq_withDensity η ν₂ isOpen_interior.measurableSet hfin]
  exact congrArg (fun μ : Measure H => ((μ.restrict _).map _).withDensity _) h

end Coset

/-- **Uniqueness of the measure of a period integral**, up to a factor. -/
theorem exists_eq_smul_of_isPeriodMeasure {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] {L : Subgroup H} (hL : IsClosed (L : Set H))
    {ν₁ ν₂ : Measure (Quotient (QuotientGroup.rightRel L))} (h₁ : IsPeriodMeasure L ν₁)
    (h₂ : IsPeriodMeasure L ν₂) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ν₂ = c • ν₁ := by
  have : LocallyCompactSpace L := hL.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace L := hL.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let η : Measure L := Measure.haar
  have hinj := bind_cosetMeasure_injective η hL
  have key : ∀ {ν : Measure (Quotient (QuotientGroup.rightRel L))}, IsPeriodMeasure L ν →
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ν.bind (cosetMeasure η) = c • Measure.haar := fun {ν} hν => by
    have := hν.isFiniteMeasureOnCompacts
    have := isFiniteMeasureOnCompacts_bind η hL ν
    have := isMulLeftInvariant_bind η hν.measure_preimage
    have h := Measure.isMulLeftInvariant_eq_smul (ν.bind (cosetMeasure η)) Measure.haar
    refine ⟨_, fun h0 => hν.ne_zero (hinj (h.trans ?_)), ENNReal.coe_ne_top, h⟩
    rw [ENNReal.coe_eq_zero.1 h0, zero_smul]
    exact (Measure.bind_zero_left _).symm
  obtain ⟨c₁, h0₁, ht₁, e₁⟩ := key h₁
  obtain ⟨c₂, h0₂, ht₂, e₂⟩ := key h₂
  refine ⟨c₂ / c₁, (ENNReal.div_pos h0₂ ht₁).ne', ENNReal.div_ne_top ht₂ h0₁, hinj ?_⟩
  change ν₂.bind _ = ((c₂ / c₁) • ν₁).bind _
  rw [Measure.bind_smul, e₁, e₂, smul_smul, ENNReal.div_mul_cancel h0₁ ht₁]

/-- A period integral is zero for one measure if and only if it is zero for the other. -/
theorem periodIntegral_eq_zero_iff {G H : Type*} [Group G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] (ι : H →* G) (Γ : Subgroup H) (A : Subgroup G)
    (hL : IsClosed ((Γ ⊔ A.comap ι : Subgroup H) : Set H))
    {ν₁ ν₂ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.comap ι)))}
    (h₁ : IsPeriodMeasure _ ν₁) (h₂ : IsPeriodMeasure _ ν₂) (χ : H →* ℂˣ) (φ : G → ℂ) :
    AutomorphicForm.periodIntegral ι Γ A ν₂ χ φ = 0 ↔
      AutomorphicForm.periodIntegral ι Γ A ν₁ χ φ = 0 := by
  obtain ⟨c, h0, ht, rfl⟩ := exists_eq_smul_of_isPeriodMeasure hL h₁ h₂
  rw [AutomorphicForm.periodIntegral, integral_smul_measure, smul_eq_zero_iff_right
    (ENNReal.toReal_ne_zero.2 ⟨h0, ht⟩), AutomorphicForm.periodIntegral]

/-- **Distinction does not depend on the measure** of the period integral. -/
theorem isDistinguished_congr {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace M] {𝓜 : ModelWithCorners ℝ E M} {Ginf : Type*} [Group Ginf]
    [TopologicalSpace Ginf] [ChartedSpace M Ginf] [LieGroup 𝓜 (⊤ : ℕ∞) Ginf] {Gfin : Type*}
    [Group Gfin] [TopologicalSpace Gfin] [IsTopologicalGroup Gfin] [LocallyCompactSpace Ginf]
    [LocallyCompactSpace Gfin] [SecondCountableTopology Ginf] [SecondCountableTopology Gfin]
    [MeasurableSpace Ginf] [MeasurableSpace Gfin] [BorelSpace Ginf] [BorelSpace Gfin]
    {Kinf : Subgroup Ginf} (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (Γ : Subgroup (Ginf × Gfin))
    (A : Subgroup Ginf) (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
    (𝒩 : Set (Subgroup (Ginf × Gfin))) (μN : ∀ N : Subgroup (Ginf × Gfin),
      Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
    (hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N)) (ν : Measure (Ginf × Gfin))
    [ν.IsHaarMeasure] {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
    {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf} {Vi Vf : Type*}
    [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf] [Module ℂ Vf]
    (hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ) (Hg : Subgroup (Ginf × Gfin))
    (hHg : IsClosed (Hg : Set (Ginf × Gfin)))
    (hL : IsClosed ((Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg : Subgroup Hg) : Set Hg))
    {ν₁ ν₂ : Measure (Quotient (QuotientGroup.rightRel
      (Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg)))}
    (h₁ : IsPeriodMeasure _ ν₁) (h₂ : IsPeriodMeasure _ ν₂) (χ : Hg →ₜ* ℂˣ)
    (hχ : ∀ h ∈ Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg, χ h = 1)
    (Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi) (ρf : Representation ℂ Gfin Vf) :
    IsDistinguished D Γ A μ 𝒩 μN hμN ν hμ Hg hHg ν₁ h₁ χ hχ Mi ρf ↔
      IsDistinguished D Γ A μ 𝒩 μN hμN ν hμ Hg hHg ν₂ h₂ χ hχ Mi ρf := by
  have : IsTopologicalGroup Ginf := topologicalGroup_of_lieGroup 𝓜 (⊤ : ℕ∞)
  have : LocallyCompactSpace Hg := hHg.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology Hg :=
    hHg.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  exact exists_congr fun φ => and_congr_right fun _ => and_congr_right fun _ =>
    (periodIntegral_eq_zero_iff Hg.subtype (Γ.subgroupOf Hg) (A.prod ⊥) hL h₁ h₂ χ φ).not.symm

end ComplementaryLemmas

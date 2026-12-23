import Canon.NumberTheory.Automorphic.AutomorphicRepresentation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# The invariant measure on the idèle classes of the rational numbers

The quotient of the idèles `ℝˣ × (𝔸ᶠ)ˣ` of `ℚ` by `ℚˣ` and the positive reals is covered by the
compact group `Ẑˣ`, since the class number of `ℚ` is one. So it carries a finite non-zero measure
that is invariant under translation, the image of the Haar measure of `Ẑˣ`.

## Main results

* `ComplementaryLemmas.isL2QuotientMeasure_map_haar`: the image of the Haar measure of a compact subgroup
  of a commutative group on a quotient that it covers is finite, non-zero and invariant.
* `ComplementaryLemmas.exists_valuation_eq_finiteIdele`: over a principal ideal domain every finite idèle
  has the valuations of an element of the fraction field.
* `ComplementaryLemmas.isL2QuotientMeasure_idele`: the measure for the idèles of `ℚ`.
-/

open MeasureTheory AutomorphicRepresentation IsDedekindDomain
open scoped RestrictedProduct

noncomputable section

namespace ComplementaryLemmas

section Commutative

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- The measure on `H \ G` that is the image of the Haar measure of a compact subgroup `C`. -/
def mapHaar (H C : Subgroup G) [CompactSpace C] : Measure (Quotient (QuotientGroup.rightRel H)) :=
  Measure.map (fun c : C => (Quotient.mk'' (c : G) : Quotient (QuotientGroup.rightRel H)))
    Measure.haar

/-- In a commutative group `G = H C` with `C` compact, the image on `H \ G` of the Haar measure of
`C` is finite, non-zero and invariant under translation. -/
theorem isL2QuotientMeasure_map_haar (H C : Subgroup G) [CompactSpace C] (h : H ⊔ C = ⊤) :
    IsL2QuotientMeasure H (mapHaar H C) := by
  have hm : Measurable
      fun c : C => (Quotient.mk'' (c : G) : Quotient (QuotientGroup.rightRel H)) :=
    measurable_quotient_mk''.comp measurable_subtype_coe
  refine ⟨?_, fun h0 => ?_, fun g s hs => ?_⟩
  · exact Measure.isFiniteMeasure_map _ _
  · have h1 := congrArg (fun μ : Measure _ => μ Set.univ) h0
    simp only [mapHaar, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      Measure.coe_zero, Pi.zero_apply] at h1
    exact isOpen_univ.measure_ne_zero Measure.haar Set.univ_nonempty h1
  · obtain ⟨y, hy, c, hc, rfl⟩ := Subgroup.mem_sup.1 (h ▸ Subgroup.mem_top g)
    have hq : Measurable (quotientTranslate H (y * c)) :=
      measurable_from_quotient.2 (measurable_quotient_mk''.comp (measurable_mul_const _))
    rw [mapHaar, Measure.map_apply hm (hq hs), Measure.map_apply hm hs]
    have h2 : (fun c : C => (Quotient.mk'' (c : G) : Quotient (QuotientGroup.rightRel H))) ⁻¹'
        (quotientTranslate H (y * c) ⁻¹' s) = (fun d : C => d * ⟨c, hc⟩) ⁻¹'
          ((fun c : C => (Quotient.mk'' (c : G) : Quotient (QuotientGroup.rightRel H))) ⁻¹' s) := by
      ext d
      have h3 : quotientTranslate H (y * c) (Quotient.mk'' (d : G)) =
          (Quotient.mk'' ((d : G) * c) : Quotient (QuotientGroup.rightRel H)) := by
        refine Quotient.sound' (QuotientGroup.rightRel_apply.2 ?_)
        have h4 : (d : G) * c * ((d : G) * (y * c))⁻¹ = y⁻¹ := by
          rw [mul_left_comm (d : G) y c, mul_inv_rev y, mul_inv_cancel_left]
        rw [h4]
        exact H.inv_mem hy
      simp only [Set.mem_preimage, h3, Subgroup.coe_mul]
    rw [h2, measure_preimage_mul_right]

end Commutative

/-- A topological group with a totally disconnected compact open subgroup has a basis of
neighbourhoods of `1` consisting of compact open subgroups. -/
theorem compactOpenBasis_of_isOpen {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) [CompactSpace K] [TotallyDisconnectedSpace K] (hK : IsOpen (K : Set G)) :
    Subgroup.CompactOpenBasis G := by
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨L, hL, hLt⟩ =>
    Filter.mem_of_superset (hL.1.mem_nhds L.one_mem) hLt⟩⟩
  obtain ⟨U, hUt, hU, h1⟩ := mem_nhds_iff.1 ht
  obtain ⟨L, hL⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage continuous_subtype_val) (show ((1 : K) : G) ∈ U from h1)
  refine ⟨L.toSubgroup.map K.subtype, ⟨hK.isOpenMap_subtype_val _ L.isOpen',
    L.isClosed.isCompact.image continuous_subtype_val⟩, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  exact hUt (hL hl)

section FiniteIdele

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- A prime of a principal ideal domain has a generator, which is a unit at all other primes. -/
theorem exists_uniformiser [IsPrincipalIdealRing R] (v : HeightOneSpectrum R) :
    ∃ π : Kˣ, v.valuation K (π : K) = WithZero.exp (-1 : ℤ) ∧
      ∀ w ≠ v, w.valuation K (π : K) = 1 := by
  obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  replace hr : v.asIdeal = Ideal.span {r} := hr
  have h0 : r ≠ 0 := fun h => v.ne_bot (by rw [hr, h, Ideal.span_singleton_eq_bot])
  refine ⟨Units.mk0 (algebraMap R K r) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 h0),
    ?_, fun w hw => ?_⟩
  · rw [Units.val_mk0, v.valuation_of_algebraMap, v.intValuation_singleton h0 hr]
  · rw [Units.val_mk0, w.valuation_eq_one_iff_notMem]
    refine fun hm => hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top ?_).symm)
    rwa [hr, Ideal.span_singleton_le_iff_mem]

/-- Over a principal ideal domain every finite idèle has the valuations of an element of the
fraction field. -/
theorem exists_valuation_eq_finiteIdele [IsPrincipalIdealRing R] (x : (FiniteAdeleRing R K)ˣ) :
    ∃ q : Kˣ, ∀ v : HeightOneSpectrum R,
      v.valuation K (q : K) = Valued.v ((x : FiniteAdeleRing R K) v) := by
  classical
  choose π hπ hπ' using exists_uniformiser (R := R) (K := K)
  obtain ⟨h0, h1⟩ := FiniteAdeleRing.isUnit_iff.1 x.isUnit
  have hfin := Filter.eventually_cofinite.1 h1
  let f : HeightOneSpectrum R → ℤ := fun v => WithZero.log (Valued.v ((x : FiniteAdeleRing R K) v))
  have hf : ∀ v, Valued.v ((x : FiniteAdeleRing R K) v) = WithZero.exp (f v) := fun v =>
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (h0 v))).symm
  refine ⟨∏ v ∈ hfin.toFinset, π v ^ (-f v), fun w => ?_⟩
  have hw : ∀ v ≠ w, w.valuation K ((π v ^ (-f v) : Kˣ) : K) = 1 := fun v hv => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ' v w hv.symm, one_zpow]
  rw [Units.coe_prod, map_prod, hf w]
  by_cases hm : w ∈ hfin.toFinset
  · rw [Finset.prod_eq_single_of_mem w hm fun v _ hv => hw v hv, Units.val_zpow_eq_zpow_val,
      map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_neg, neg_smul, neg_neg, smul_eq_mul, mul_one]
  · rw [Finset.prod_eq_one fun v hv => hw v fun h => hm (h ▸ hv), ← hf w]
    exact (not_not.1 fun h => hm (hfin.mem_toFinset.2 h)).symm

/-- The valuation at `v` of a product of finite adèles. -/
theorem valued_mul_apply (x y : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    Valued.v ((x * y) v) = Valued.v (x v) * Valued.v (y v) := map_mul Valued.v _ _

/-- The valuations of a finite idèle and of its inverse are inverse to each other. -/
theorem valued_mul_valued_inv (x : (FiniteAdeleRing R K)ˣ) (v : HeightOneSpectrum R) :
    Valued.v ((x : FiniteAdeleRing R K) v) *
      Valued.v (((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v) = 1 := by
  rw [← valued_mul_apply, Units.mul_inv]
  exact map_one _

variable (R K) in
/-- The finite idèles that are units at every place. -/
def integralUnits : Subgroup (FiniteAdeleRing R K)ˣ where
  carrier := {x | ∀ v, Valued.v ((x : FiniteAdeleRing R K) v) = 1}
  one_mem' _ := map_one _
  mul_mem' {x y} hx hy v := by rw [Units.val_mul, valued_mul_apply, hx v, hy v, one_mul]
  inv_mem' {x} hx v := by
    have h := valued_mul_valued_inv x v
    rwa [hx v, one_mul] at h

/-- A finite idèle is a unit at every place when it and its inverse are integral. -/
theorem mem_integralUnits_iff {x : (FiniteAdeleRing R K)ˣ} : x ∈ integralUnits R K ↔
    (∀ v : HeightOneSpectrum R, (x : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K) ∧
      ∀ v : HeightOneSpectrum R,
        ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K := by
  refine ⟨fun hx => ⟨fun v => (hx v).le, fun v => (inv_mem hx v).le⟩, fun ⟨h1, h2⟩ v => ?_⟩
  exact (h1 v).antisymm (valued_mul_valued_inv x v ▸ mul_le_of_le_one_right' (h2 v))

/-- The quotient of a finite idèle by an element of the field with the same valuations is a unit at
every place. -/
theorem inv_mul_mem_integralUnits {x : (FiniteAdeleRing R K)ˣ} {q : Kˣ}
    (hq : ∀ v : HeightOneSpectrum R,
      v.valuation K (q : K) = Valued.v ((x : FiniteAdeleRing R K) v)) :
    (FiniteAdeleRing.unitEmbedding R K q)⁻¹ * x ∈ integralUnits R K := fun v => by
  have hy : Valued.v ((FiniteAdeleRing.unitEmbedding R K q : FiniteAdeleRing R K) v) =
      Valued.v ((x : FiniteAdeleRing R K) v) :=
    (v.valuedAdicCompletion_eq_valuation' (q : K)).trans (hq v)
  rw [Units.val_mul, valued_mul_apply, ← hy, mul_comm]
  exact valued_mul_valued_inv _ v

end FiniteIdele

section Rational

/-- `ℤ_v` is compact: it is the closed unit ball of `ℚ_p`. -/
theorem isCompact_adicCompletionIntegers_rat (v : HeightOneSpectrum ℤ) :
    IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have h := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).image_eq
  have h1 : (PadicInt.subring (Rat.HeightOneSpectrum.primesEquiv v) :
      Set ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) = Metric.closedBall 0 1 := by
    ext x
    exact mem_closedBall_zero_iff.symm
  refine (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.isCompact_image.1 ?_
  refine (h.trans h1).symm ▸ isCompact_closedBall 0 1

/-- The integral finite adèles of `ℚ` are compact. -/
theorem isCompact_integralAdeles_rat : IsCompact {x : FiniteAdeleRing ℤ ℚ |
    ∀ v : HeightOneSpectrum ℤ, x v ∈ v.adicCompletionIntegers ℚ} := by
  have h (v : HeightOneSpectrum ℤ) : CompactSpace (v.adicCompletionIntegers ℚ) :=
    isCompact_iff_compactSpace.1 (isCompact_adicCompletionIntegers_rat v)
  have h1 := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
    (𝓕 := Filter.cofinite)).continuous
  rwa [RestrictedProduct.range_structureMap] at h1

/-- The finite idèles of `ℚ` that are units at every prime form a compact group. -/
instance compactSpace_integralUnits_rat : CompactSpace (integralUnits ℤ ℚ) := by
  have : T2Space (FiniteAdeleRing ℤ ℚ) := inferInstanceAs (T2Space
    (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))
  have h := isCompact_integralAdeles_rat
  refine isCompact_iff_compactSpace.1 ?_
  convert Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (h.prod (h.image MulOpposite.continuous_op)) using 1
  ext x
  refine mem_integralUnits_iff.trans ⟨fun hx => ⟨hx.1, _, hx.2, rfl⟩, ?_⟩
  rintro ⟨h1, y, h2, h3⟩
  exact ⟨h1, MulOpposite.op_injective h3 ▸ h2⟩

/-- The finite idèles of `ℚ` are a totally disconnected group. -/
instance totallyDisconnectedSpace_finiteIdele_rat :
    TotallyDisconnectedSpace (FiniteAdeleRing ℤ ℚ)ˣ := by
  have h (v : HeightOneSpectrum ℤ) : TotallyDisconnectedSpace (v.adicCompletion ℚ) := by
    have : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.symm
      |>.totallyDisconnectedSpace
  have : TotallyDisconnectedSpace (FiniteAdeleRing ℤ ℚ) :=
    ⟨isTotallyDisconnected_of_image (f := fun (x : FiniteAdeleRing ℤ ℚ) v => x v)
      RestrictedProduct.continuous_coe.continuousOn DFunLike.coe_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- The finite idèles of `ℚ` that are units at every prime form an open subgroup. -/
theorem isOpen_integralUnits_rat : IsOpen (integralUnits ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)ˣ) := by
  have h : IsOpen {x : FiniteAdeleRing ℤ ℚ | ∀ v, x v ∈ v.adicCompletionIntegers ℚ} :=
    RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _
  convert (h.preimage Units.continuous_val).inter (h.preimage Units.continuous_coe_inv) using 1
  exact Set.ext fun x => mem_integralUnits_iff

/-- The finite idèles of `ℚ` have a basis of neighbourhoods of `1` of compact open subgroups. -/
theorem compactOpenBasis_finiteIdele_rat : Subgroup.CompactOpenBasis (FiniteAdeleRing ℤ ℚ)ˣ :=
  compactOpenBasis_of_isOpen _ isOpen_integralUnits_rat

/-- The rational numbers in the idèles of `ℚ`, embedded diagonally. -/
abbrev rationalIdeles : Subgroup (ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ) :=
  ((Units.map (algebraMap ℚ ℝ : ℚ →* ℝ)).prod (FiniteAdeleRing.unitEmbedding ℤ ℚ)).range

/-- The idèles of `ℚ` that are `1` at the real place and units at every prime. -/
abbrev integralIdeles : Subgroup (ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ) := .prod ⊥ (integralUnits ℤ ℚ)

/-- The idèles of `ℚ` that are `1` at the real place and units at every prime form a compact
group. -/
instance compactSpace_integralIdeles : CompactSpace integralIdeles :=
  isCompact_iff_compactSpace.1
    (isCompact_singleton.prod (isCompact_iff_compactSpace.2 compactSpace_integralUnits_rat))

/-- Every idèle of `ℚ` is the product of a rational number, a positive real number and an idèle that
is `1` at the real place and a unit at every prime. -/
theorem rationalIdeles_sup_sup : rationalIdeles ⊔ (Units.posSubgroup ℝ).prod ⊥ ⊔ integralIdeles =
    ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨q, hq, hx⟩ : ∃ q : ℚˣ, (∀ v : HeightOneSpectrum ℤ, v.valuation ℚ (q : ℚ) =
      Valued.v ((x.2 : FiniteAdeleRing ℤ ℚ) v)) ∧ 0 < (((q : ℚ) : ℝ)⁻¹ * (x.1 : ℝ)) := by
    obtain ⟨q, hq⟩ := exists_valuation_eq_finiteIdele (K := ℚ) x.2
    have h0 : ((q : ℚ) : ℝ)⁻¹ * (x.1 : ℝ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Rat.cast_ne_zero.2 q.ne_zero)) x.1.ne_zero
    rcases lt_or_gt_of_ne h0 with h | h
    · refine ⟨-q, fun v => ?_, ?_⟩
      · rw [Units.val_neg, Valuation.map_neg, hq v]
      · rw [Units.val_neg, Rat.cast_neg, inv_neg, neg_mul]
        exact neg_pos.2 h
    · exact ⟨q, hq, h⟩
  have h1 : x = (Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) q, FiniteAdeleRing.unitEmbedding ℤ ℚ q) *
      ((Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) q)⁻¹ * x.1, 1) *
      (1, (FiniteAdeleRing.unitEmbedding ℤ ℚ q)⁻¹ * x.2) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.mk_mul_mk, mul_one, mul_inv_cancel_left]
    · simp only [Prod.mk_mul_mk, mul_one, mul_inv_cancel_left]
  have h2 : (Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) q)⁻¹ * x.1 ∈ Units.posSubgroup ℝ := by
    rw [Units.mem_posSubgroup, Units.val_mul, Units.val_inv_eq_inv_val]
    exact hx
  rw [h1]
  exact mul_mem (Subgroup.mem_sup_left (mul_mem (Subgroup.mem_sup_left ⟨q, rfl⟩)
    (Subgroup.mem_sup_right ⟨h2, Subgroup.mem_bot.2 rfl⟩))) (Subgroup.mem_sup_right
      ⟨Subgroup.mem_bot.2 rfl, inv_mul_mem_integralUnits hq⟩)

/-- On the idèle classes of `ℚ` modulo the positive real numbers there is a finite non-zero measure
that is invariant under translation. -/
theorem isL2QuotientMeasure_idele [MeasurableSpace ℝˣ] [BorelSpace ℝˣ]
    [MeasurableSpace (FiniteAdeleRing ℤ ℚ)ˣ] [BorelSpace (FiniteAdeleRing ℤ ℚ)ˣ]
    [SecondCountableTopologyEither ℝˣ (FiniteAdeleRing ℤ ℚ)ˣ] :
    IsL2QuotientMeasure (rationalIdeles ⊔ (Units.posSubgroup ℝ).prod ⊥)
      (mapHaar (rationalIdeles ⊔ (Units.posSubgroup ℝ).prod ⊥) integralIdeles) :=
  isL2QuotientMeasure_map_haar _ _ rationalIdeles_sup_sup

end Rational

end ComplementaryLemmas

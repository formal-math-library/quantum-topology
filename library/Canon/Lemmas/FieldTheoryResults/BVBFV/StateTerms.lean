/-
The states of BF-like theories have one composite field at each point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.StateSpace
import Canon.Lemmas.FieldTheoryResults.BVBFV.PrincipalPart
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# States with one field at each point

In a Feynman graph each composite boundary field has a vertex of its own.  So the orders in `ħ` of
the state are sums of integrals over configurations of points at which the fields sit, no two of
them at one point.  So its principal part is all of it that has no composite fields.

## Main results

* `FieldTheoryResults.BVBFV.exists_injective_terms_of_hasLogTerms`: such functionals in terms of smooth forms.
* `FieldTheoryResults.BVBFV.exists_injective_terms`: **states have one field at each point.**
* `FieldTheoryResults.BVBFV.isPrincipalState_orderCoefficient`: **the principal part of the state of a
  manifold** is the state without composite fields.
* `FieldTheoryResults.BVBFV.hasNoPrincipalPart_iff_of_isSummedState`: it has none if and only if it vanishes
  without composite fields.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV Supplements.ResidualTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- The sign between the values of composite fields and of fields of one letter. -/
def letterSign (c : Fin k → WordKind ι) (q : Fin k → ℕ) : ℤˣ :=
  (∑ a, (compositeDegree n (c a).1 (c a).2.1.length - compositeDegree n (c a).1 1) *
    (∑ b ∈ Finset.Ici a, q b : ℕ)).negOnePow

/-- The values of a functional given by forms depend on the words of the fields by a sign only. -/
theorem pointFunctional_eq_mul (c : Fin k → WordKind ι) (κ : List (PointForm n N k))
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    pointFunctional oN c κ q β = (letterSign (n := n) c q : ℤ) * pointFunctional oN
      (singleFields (fun a => (c a).1) fun a => (c a).2.1.head (c a).2.2) κ q β := by
  simp only [pointFunctional, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  by_cases h : x.2.1 + ∑ a, q a = k * n
  swap
  · have h0 : productIntegrand (x.withFields fun a => (β a).1) = fun _ _ _ => 0 := by
      funext z y w
      refine Complex.ofReal_eq_zero.2 (dif_neg fun h' => h ?_)
      simpa [PointForm.withFields, degreeSum, degreeSum_fields] using h'
    have h1 : configurationIntegral (emptyOrientation n) oN
        (productIntegrand (x.withFields fun a => (β a).1)) = 0 := by
      rw [h0]
      simpa using configurationIntegral_mul_left (emptyOrientation n) oN (m := k) 0 fun _ _ _ => 0
    rw [h1, mul_zero, mul_zero, mul_zero]
  have hs : ∀ a : Fin k, ∑ b ∈ Finset.Iio a, q b + ∑ b ∈ Finset.Ici a, q b = ∑ b, q b := fun a => by
    rw [← Finset.sum_compl_add_sum (Finset.Ici a),
      show (Finset.Ici a)ᶜ = Finset.Iio a from Finset.ext fun b => by simp]
  have key : (∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
        (k * n + x.2.1 + ∑ b ∈ Finset.Iio a, q b : ℕ)).negOnePow = letterSign (n := n) c q *
      (∑ a, (compositeDegree n (c a).1 1 - (q a : ℤ)) *
        (k * n + x.2.1 + ∑ b ∈ Finset.Iio a, q b : ℕ)).negOnePow := by
    rw [letterSign, ← Int.negOnePow_add, Int.negOnePow_eq_iff, even_iff_two_dvd,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => ⟨(compositeDegree n (c a).1 (c a).2.1.length -
      compositeDegree n (c a).1 1) * (k * n - ∑ b ∈ Finset.Ici a, (q b : ℤ)), ?_⟩
    have h1 := hs a
    zify at h h1 ⊢
    linear_combination (compositeDegree n (c a).1 (c a).2.1.length -
      compositeDegree n (c a).1 1) * (h + h1)
  rw [key]
  simp [singleFields]
  ring

/-- **A functional of composite fields that is given by forms with logarithmic corners** is
determined by its values on fields with disjoint supports. -/
theorem pointFunctional_eq_zero_of_disjoint (hA : IsClopen aPart) {c : Fin k → WordKind ι}
    {κ : List (PointForm n N k)} (hκ : ∀ x ∈ κ, IsLogForm x.2.2)
    (h : ∀ q (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) → pointFunctional oN c κ q β = 0)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    pointFunctional oN c κ q β = 0 := by
  rw [pointFunctional_eq_mul, pointFunctional_eq_zero hA hκ (fun q β hβ => ?_) q β, mul_zero]
  have h1 := (pointFunctional_eq_mul c κ (fun a => q a) β).symm.trans (h _ β hβ)
  exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 (Units.ne_zero _))

open Classical in
/-- **Regular functionals with one field at each point**: if forms with logarithmic corners on
configurations of one point for each field give a regular functional, then it is a sum of integrals
of smooth forms on compactified configurations in which no two fields sit at one point. -/
theorem exists_injective_terms_of_hasLogTerms (hA : IsClopen aPart) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} (h : GluedRegular.HasLogTerms oN c Φ)
    (hΦ : IsConfigurationSum oN c Φ) :
    ∃ ts : List (ConfigurationTerm n N k), (∀ t ∈ ts, Injective t.place) ∧
      ∀ q β, Φ q β = (ts.map fun t => t.value oN c q β).sum := by
  obtain ⟨κ, hκ, hv⟩ := h
  obtain ⟨ts, hts⟩ := hΦ
  let p : ConfigurationTerm n N k → Bool := fun t => decide (Injective t.place)
  obtain ⟨κ', hκ', hv'⟩ := exists_pointForms (oN := oN) hA c (ts := ts.filter p)
    fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2
  refine ⟨ts.filter p, fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2, fun q β => ?_⟩
  have hsub : ∀ q (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      pointFunctional oN c (κ ++ κ'.map fun x => (-x.1, x.2)) q β =
        Φ q β - ((ts.filter p).map fun t => t.value oN c q β).sum := fun q β => by
    have h1 : Φ q β = pointFunctional oN c κ q β :=
      (hv q β).trans (congrArg List.sum (List.map_congr_left fun x _ => by
        rw [CornerTerm.value, one_mul, parameterExponent_formTerm, ← mul_assoc]
        rfl))
    have h2 : pointFunctional oN c (κ'.map fun x => (-x.1, x.2)) q β =
        -1 * pointFunctional oN c κ' q β := by
      simp only [pointFunctional, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simp only [comp_apply, neg_mul, one_mul]
      rfl
    rw [hv', h1, sub_eq_add_neg, ← neg_one_mul, ← h2]
    simp only [pointFunctional, List.map_append, List.sum_append]
  refine sub_eq_zero.1 ((hsub q β).symm.trans
    (pointFunctional_eq_zero_of_disjoint hA (fun x hx => ?_) (fun q β hβ => ?_) q β))
  · rcases List.mem_append.1 hx with hx | hx
    · exact hκ x hx
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      exact (hκ' x hx').1
  · rw [hsub, hts, ← ((List.filter_append_perm p ts).map _).sum_eq, List.map_append,
      List.sum_append, add_sub_cancel_left]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    exact t.value_eq_zero _ (by simpa [p] using (List.mem_filter.1 ht).2) hβ

/-- The functionals that forms with logarithmic corners give on one point for each field. -/
def logTerms (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι) :
    Submodule ℂ (FieldFunction n N aPart c) where
  carrier := {Φ | GluedRegular.HasLogTerms oN c Φ}
  add_mem' := .add
  zero_mem' := ⟨[], by simp, by simp⟩
  smul_mem' z _ h := h.const_mul z

variable {P : PolarisedManifold n} {W : ResidualSpace P} [Fintype ι] [DecidableEq ι]
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {ψ : List (W.fields ι).Point → LaurentSeries ℂ}

/-- **In the orders of a state** forms with logarithmic corners stand on a point for each field. -/
theorem hasLogTerms_orderCoefficient (hn : 1 ≤ n) (hV : ∀ t, 3 ≤ V.arity t)
    (hψ : W.IsSummedState V ψ) (r : List ((Bool × ι × W.Res) × ℝ)) (c : Fin k → WordKind ι)
    (e : ℤ) : GluedRegular.HasLogTerms P.boundaryOrientation c (orderCoefficient ψ r c e) := by
  obtain ⟨κ, f, hκ, hf, rfl⟩ := isSummedState_iff.1 hψ
  obtain ⟨e₀, z, -, rfl⟩ := exists_eq_single hκ
  have h1 : orderCoefficient f r c (e - e₀) ∈ logTerms P.boundaryOrientation c :=
    orderCoefficient_state_mem V.toInteraction hV W _
      (GluedRegular.hasLogTerms_coeff_feynmanState hn V.toInteraction W c) hf r (e - e₀)
  have h2 : orderCoefficient (HahnSeries.single e₀ z • f) r c e =
      z • orderCoefficient f r c (e - e₀) :=
    funext₂ fun q β => HahnSeries.coeff_single_mul (x := f _)
  exact h2 ▸ (logTerms _ c).smul_mem z h1

/-- **States have one field at each point.**  The orders in `ħ` of the state of a BF-like theory are
sums of integrals over configurations of points at which the composite fields sit, no two of them at
one point. -/
theorem exists_injective_terms (hn : 1 ≤ n) (hV : ∀ t, 3 ≤ V.arity t) (hψ : W.IsSummedState V ψ)
    (h : IsRegularState P.boundaryOrientation ψ) (r : List ((Bool × ι × W.Res) × ℝ))
    (c : Fin k → WordKind ι) (e : ℤ) :
    ∃ ts : List (ConfigurationTerm n P.N k), (∀ t ∈ ts, Injective t.place) ∧
      ∀ q β, orderCoefficient ψ r c e q β =
        (ts.map fun t => t.value P.boundaryOrientation c q β).sum :=
  exists_injective_terms_of_hasLogTerms P.isClopen_aPart
    (hasLogTerms_orderCoefficient hn hV hψ r c e) ((h r k c).2 e)

/-- **The principal part of the state of a manifold** is the state without composite fields: all
that it is on fields of one letter, as no two of them sit at one point. -/
theorem isPrincipalState_orderCoefficient (hn : 1 ≤ n) (hV : ∀ t, 3 ≤ V.arity t)
    (hψ : W.IsSummedState V ψ) (h : IsRegularState P.boundaryOrientation ψ) :
    IsPrincipalState P.boundaryOrientation ψ fun r _ b i e =>
      orderCoefficient ψ r (singleFields b i) e := fun r k b i e => by
  obtain ⟨ts, hts, hv⟩ := exists_injective_terms hn hV hψ h r (singleFields b i) e
  exact ⟨ts, [], hts, by simp, fun q β => ⟨hv q β, by simp⟩⟩

/-- **The state of a manifold has no principal part** if and only if it vanishes without composite
fields. -/
theorem hasNoPrincipalPart_iff_of_isSummedState (hn : 1 ≤ n) (hV : ∀ t, 3 ≤ V.arity t)
    (hψ : W.IsSummedState V ψ) (h : IsRegularState P.boundaryOrientation ψ) :
    HasNoPrincipalPart P.boundaryOrientation ψ ↔
      ∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ),
        orderCoefficient ψ r (singleFields b i) e = 0 := by
  have hp := isPrincipalState_orderCoefficient hn hV hψ h
  exact forall₅_congr fun r k b i e => ⟨fun h0 => (hp r k b i e).unique P.isClopen_aPart h0,
    fun h0 => (congrArg (IsPrincipalPart P.boundaryOrientation ψ r b i e) h0).mp (hp r k b i e)⟩

end FieldTheoryResults.BVBFV

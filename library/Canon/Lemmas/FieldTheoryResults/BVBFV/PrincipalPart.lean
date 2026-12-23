/-
The principal part of a regular functional of boundary fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Kernels
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Signs
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Indicator
import Canon.FieldTheoryResults.BVBFV.PrincipalPart

/-!
# Principal parts

A regular functional of one-letter fields is the sum of terms with all fields at different points
and of terms on diagonals.  The latter vanish on fields with disjoint supports, and the former are
determined by their values on such fields, so the principal part is well defined.  So are the forms
that give it, at distinct points and up to their division into a sum.

## Main definitions

* `FieldTheoryResults.BVBFV.fieldCoefficient`: the coefficients of forms that stand behind the fields.
* `FieldTheoryResults.BVBFV.principalKernel`: the kernel for given degrees of the fields.

## Main results

* `FieldTheoryResults.BVBFV.exists_isPrincipalPart`: **a regular functional has principal parts**, given by
  forms with logarithmic corners.
* `FieldTheoryResults.BVBFV.IsPrincipalPart.unique`: **a functional has one principal part.**
* `FieldTheoryResults.BVBFV.isPrincipalPart_zero_iff`: it is zero if and only if the functional vanishes on
  fields with disjoint supports.
* `FieldTheoryResults.BVBFV.existsUnique_isPrincipalState_of_mem_stateSpace`: **every state has exactly one
  principal part.**
* `FieldTheoryResults.BVBFV.isPrincipalState_iff_of_mem_stateSpace`: it is the sum of integrals over
  configurations of different points that agrees with the state on fields with disjoint supports.
* `FieldTheoryResults.BVBFV.exists_hasPrincipalForms`: the forms that give the principal parts of a state.
* `FieldTheoryResults.BVBFV.HasPrincipalForms.sum_wedgeValue_eq`: **their forms are determined at distinct
  points.**
* `FieldTheoryResults.BVBFV.HasPrincipalForms.sum_product_eq`: so are the integrals of the products of the
  forms of two principal parts.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {deg : ρ → ℕ} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The exponent of the sign of the parameters for one form. -/
theorem parameterExponent_formTerm {D : ℕ} (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (c : Fin k → WordKind ι) (q : Fin k → ℕ) : (formTerm γ).parameterExponent c q =
      ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
        (k * n + D + ∑ b ∈ Finset.Iio a, q b : ℕ) := by
  simp only [CornerTerm.parameterExponent, Finset.filter_gt_eq_Iio]

open Classical in
/-- **A term with all fields at different points** is given by a form with logarithmic corners that
lives where the fields do. -/
theorem exists_pointForm (hA : IsClopen aPart) (c : Fin k → WordKind ι)
    {t : ConfigurationTerm n N k} (ht : Injective t.place) :
    ∃ x : PointForm n N k, (IsLogForm x.2.2 ∧
        ∀ y, (∃ a, y a ∉ bif (c a).1 then aPart else aPartᶜ) → x.2.2 y = 0) ∧
      ∀ q (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        t.value oN c q β = pointFunctional oN c [x] q β := by
  obtain ⟨u, hu, hp, hv⟩ := exists_cornerTerm_placed (aPart := aPart) (oN := oN) t.place
    (isLogForm_of_isSmoothOnCompactification t.isSmooth) c t.weight
  obtain ⟨D, w, γ, hγ, hw⟩ := exists_logForm_of_injective (aPart := aPart) oN c hu
    fun a a' h => ht ((hp a a').1 h)
  refine ⟨(w, ⟨D, fun y => if ∀ a, y a ∈ bif (c a).1 then aPart else aPartᶜ then γ y else 0⟩),
    ⟨hγ.indicator fun a => by cases (c a).1; exacts [hA.compl, hA],
      fun y ⟨a, ha⟩ => if_neg fun h => ha (h a)⟩,
    fun q β => (hv q β).symm.trans ((hw q β).trans ?_)⟩
  simp only [pointFunctional, List.map_singleton, List.sum_singleton, parameterExponent_formTerm]
  refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun _ => funext fun y => funext fun v =>
    congrArg Complex.ofReal ?_))
  by_cases h : ∀ a, y a ∈ bif (c a).1 then aPart else aPartᶜ
  · dsimp only [PointForm.withFields]
    rw [if_pos h]
    rfl
  obtain ⟨a, ha⟩ := not_forall.1 h
  have h0 : (⟨q a, 0⟩ : HomForm (PowerVector n k)) ∈ fieldFactors (fun a => (β a).1) y :=
    List.mem_ofFn.2 ⟨a, congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun v =>
      DFunLike.congr_fun ((β a).2.2 _ ha) _)⟩
  exact (wedgeValue_eq_zero_of_mem (List.mem_cons_of_mem _ h0) _).trans
    (wedgeValue_eq_zero_of_mem (List.mem_cons_of_mem _ h0) _).symm

/-- **A term on a diagonal** vanishes on fields with disjoint supports. -/
theorem ConfigurationTerm.value_eq_zero (c : Fin k → WordKind ι) {t : ConfigurationTerm n N k}
    (ht : ¬ Injective t.place) {q : Fin k → ℕ} {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) : t.value oN c q β = 0 := by
  obtain ⟨u, -, hp, hv⟩ := exists_cornerTerm_placed (aPart := aPart) (oN := oN) t.place
    (isLogForm_of_isSmoothOnCompactification t.isSmooth) c t.weight
  exact (hv q β).symm.trans (value_eq_zero_of_not_injective oN
    (fun h => ht fun a a' he => h ((hp a a').2 he)) hβ)

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The product of fields and a form behind them. -/
theorem wedgeValue_fieldFactors_append (x : PointForm n N k) {q : Fin k → ℕ}
    (β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ) :
    (fun (_ : Fin 0 → Empty) y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        ((wedgeValue (fieldFactors β y ++ [⟨x.2.1, x.2.2 y⟩]) fun r => (v r).2 : ℝ) : ℂ)) =
      fun z y v => (-1) ^ (x.2.1 * ∑ a, q a) * productIntegrand (x.withFields β) z y v := by
  funext z y v
  rw [wedgeValue_kernel_left, show degreeSum (fieldFactors β y) = ∑ a, q a from degreeSum_ofFn _]
  push_cast
  rfl

/-- The functional given by forms, with the forms behind the fields. -/
theorem pointFunctional_eq_sum (c : Fin k → WordKind ι) (κ : List (PointForm n N k))
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    pointFunctional oN c κ q β = ∑ j : Fin κ.length,
      κ[(j : ℕ)].1 * (-1) ^ (κ[(j : ℕ)].2.1 * ∑ a, q a) *
          (((formTerm κ[(j : ℕ)].2.2).parameterExponent c q).negOnePow : ℤˣ) *
        configurationIntegral (emptyOrientation n) oN
          (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
            ((wedgeValue (fieldFactors (fun a => (β a).1) y ++
              [⟨κ[(j : ℕ)].2.1, κ[(j : ℕ)].2.2 y⟩]) fun r => (v r).2 : ℝ) : ℂ)) := by
  rw [pointFunctional, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ m : ℕ, ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  rw [wedgeValue_fieldFactors_append κ[(j : ℕ)] fun a => (β a).1, configurationIntegral_mul_left,
    mul_right_comm _ ((-1 : ℂ) ^ _), mul_assoc _ ((-1 : ℂ) ^ _), ← mul_assoc ((-1 : ℂ) ^ _), h1,
    one_mul, parameterExponent_formTerm]

/-- **A functional given by forms with logarithmic corners is determined by fields with disjoint
supports.** -/
theorem pointFunctional_eq_zero (hA : IsClopen aPart) {b : Fin k → Bool} {i : Fin k → ι}
    {κ : List (PointForm n N k)} (hκ : ∀ x ∈ κ, IsLogForm x.2.2)
    (h : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
        pointFunctional oN (singleFields b i) κ (fun a => (q a : ℕ)) β = 0) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((singleFields b i a).inDegree (q a))) :
    pointFunctional oN (singleFields b i) κ q β = 0 := by
  by_cases hq : ∀ a, q a ≤ n
  swap
  · obtain ⟨a, ha⟩ := not_forall.1 hq
    have h0 : ∀ y, (⟨q a, 0⟩ : HomForm (PowerVector n k)) ∈ fieldFactors (fun a => (β a).1) y :=
      fun y => List.mem_ofFn.2 ⟨a, congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun v =>
        DFunLike.congr_fun (ContinuousAlternatingMap.eq_zero_of_finrank_lt
          (E := EuclideanSpace ℝ (Fin n)) (by simpa using ha) ((β a).1 (y a))) _)⟩
    rw [pointFunctional_eq_sum]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    simp only [wedgeValue_eq_zero_of_mem (List.mem_append_left _ (h0 _)), Complex.ofReal_zero]
    simpa using configurationIntegral_mul_left (emptyOrientation n) oN (m := k) 0 fun _ _ _ => 0
  obtain ⟨q, rfl⟩ : ∃ q' : Fin k → Fin (n + 1), q = fun a => (q' a : ℕ) :=
    ⟨fun a => ⟨q a, Nat.lt_succ_of_le (hq a)⟩, rfl⟩
  have hκ' : ∀ j : Fin κ.length, IsLogForm κ[(j : ℕ)].2.2 := fun j => hκ _ (List.getElem_mem _)
  have h1 := isPrincipalKernel_combinedKernel hA oN hκ' (F := 0) (b := b) (i := i) (q := q) (e := 0)
    fun β' hβ' => (h q β' hβ').symm.trans (pointFunctional_eq_sum _ _ _ _)
  have h2 := PrincipalKernel.isPrincipalKernel_zero (aPart := aPart) (oN := oN) (F := 0) (b := b)
    (i := i) (q := q) (e := 0) fun _ _ => rfl
  rw [pointFunctional_eq_sum, ← (configurationIntegral_combinedKernel
    (deg := fun r => n - (q r : ℕ)) (fun r => Nat.add_sub_cancel' (hq r)) (fun a => (β a).2.2) _
      fun j => isConfigurationIntegrable_fieldFactors_append oN (fun a => (β a).2.1) (hκ' j)).2]
  refine (configurationIntegral_congr (F' := fun _ _ _ => 0) fun x y _ hy _ w => ?_).2.trans
    (by simpa using
      configurationIntegral_mul_left (emptyOrientation n) oN (m := k) 0 fun _ _ _ => 0)
  have h3 := PrincipalKernel.eq_of_injective hA h1 h2 hy [] (fieldFactors (fun a => (β a).1) y)
    fun a => (w a).2
  refine (congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * b) h3.1 h3.2).trans ?_
  simp [wedgeValue_eq_zero_of_mem (List.mem_cons_self)]

/-- **Terms with all fields at different points** are given by forms with logarithmic corners that
live where the fields do. -/
theorem exists_pointForms (hA : IsClopen aPart) (c : Fin k → WordKind ι)
    {ts : List (ConfigurationTerm n N k)} (hts : ∀ t ∈ ts, Injective t.place) :
    ∃ κ : List (PointForm n N k), (∀ x ∈ κ, IsLogForm x.2.2 ∧
        ∀ y, (∃ a, y a ∉ bif (c a).1 then aPart else aPartᶜ) → x.2.2 y = 0) ∧
      ∀ q (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        (ts.map fun t => t.value oN c q β).sum = pointFunctional oN c κ q β := by
  induction ts with
  | nil => exact ⟨[], by simp, fun _ _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨x, hx, hv⟩ := exists_pointForm (oN := oN) hA c (hts t List.mem_cons_self)
    obtain ⟨κ, hκ, hw⟩ := ih fun u hu => hts u (List.mem_cons_of_mem t hu)
    refine ⟨x :: κ, List.forall_mem_cons.2 ⟨hx, hκ⟩, fun q β => ?_⟩
    rw [List.map_cons, List.sum_cons, hv, hw]
    simp [pointFunctional]

variable {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
  {r : List ((Bool × ι × ρ) × ℝ)} {b : Fin k → Bool} {i : Fin k → ι} {e : ℤ}
  {Φ Φ' : FieldFunction n N aPart (singleFields b i)}

/-- On fields with disjoint supports a functional is its principal part. -/
theorem IsPrincipalPart.apply_of_disjoint (h : IsPrincipalPart oN F r b i e Φ) {q : Fin k → ℕ}
    {β : ∀ a, KindForms n N aPart ((singleFields b i a).inDegree (q a))}
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) :
    orderCoefficient F r (singleFields b i) e q β = Φ q β := by
  obtain ⟨ts, us, -, hus, hv⟩ := h
  rw [(hv q β).2, add_eq_left]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  exact u.value_eq_zero _ (hus u hu) hβ

/-- Sums of terms with all fields at different points are determined by fields with disjoint
supports. -/
theorem eq_of_forall_disjoint (hA : IsClopen aPart) {ts ts' : List (ConfigurationTerm n N k)}
    (hts : ∀ t ∈ ts, Injective t.place) (hts' : ∀ t ∈ ts', Injective t.place)
    (hv : ∀ q β, Φ q β = (ts.map fun t => t.value oN (singleFields b i) q β).sum)
    (hv' : ∀ q β, Φ' q β = (ts'.map fun t => t.value oN (singleFields b i) q β).sum)
    (h : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
        Φ (fun a => (q a : ℕ)) β = Φ' (fun a => (q a : ℕ)) β) : Φ = Φ' := by
  obtain ⟨κ, hκ, hw⟩ := exists_pointForms (oN := oN) hA (singleFields b i)
    (ts := ts ++ ts'.map fun t => { t with weight := -t.weight })
    (List.forall_mem_append.2 ⟨hts, List.forall_mem_map.2 hts'⟩)
  have hsub : ∀ q β, pointFunctional oN (singleFields b i) κ q β = Φ q β - Φ' q β := fun q β => by
    rw [← hw, List.map_append, List.sum_append, ← hv q β, hv' q β, sub_eq_add_neg,
      List.map_map, ← neg_one_mul, ← List.sum_map_mul_left]
    refine congrArg (_ + List.sum ·) (List.map_congr_left fun t _ => ?_)
    simp only [ConfigurationTerm.value, comp_apply, mul_assoc, neg_mul, one_mul]
    rfl
  funext q β
  exact sub_eq_zero.1 ((hsub q β).symm.trans (pointFunctional_eq_zero hA (fun x hx => (hκ x hx).1)
    (fun q β hβ => (hsub (fun a => (q a : ℕ)) β).trans (sub_eq_zero.2 (h q β hβ))) q β))

/-- **A functional has one principal part.** -/
theorem IsPrincipalPart.unique (hA : IsClopen aPart) (h : IsPrincipalPart oN F r b i e Φ)
    (h' : IsPrincipalPart oN F r b i e Φ') : Φ = Φ' := by
  obtain ⟨ts, us, hts, -, hv⟩ := id h
  obtain ⟨ts', us', hts', -, hv'⟩ := id h'
  exact eq_of_forall_disjoint hA hts hts' (fun q β => (hv q β).1) (fun q β => (hv' q β).1)
    fun q β hβ => (h.apply_of_disjoint hβ).symm.trans (h'.apply_of_disjoint hβ)

open Classical in
/-- **A regular functional has principal parts**, given by forms with logarithmic corners that live
where the fields do. -/
theorem exists_isPrincipalPart (hA : IsClopen aPart)
    (hF : IsConfigurationSum oN (singleFields b i) (orderCoefficient F r (singleFields b i) e)) :
    ∃ κ : List (PointForm n N k), (∀ x ∈ κ, IsLogForm x.2.2 ∧
        ∀ y, (∃ a, y a ∉ bif b a then aPart else aPartᶜ) → x.2.2 y = 0) ∧
      IsPrincipalPart oN F r b i e (pointFunctional oN (singleFields b i) κ) := by
  obtain ⟨ts, hts⟩ := hF
  let p : ConfigurationTerm n N k → Bool := fun t => decide (Injective t.place)
  obtain ⟨κ, hκ, hv⟩ := exists_pointForms (oN := oN) hA (singleFields b i) (ts := ts.filter p)
    fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2
  refine ⟨κ, hκ, ts.filter p, ts.filter fun t => !p t,
    fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2, fun t ht => by
      simpa [p] using (List.mem_filter.1 ht).2, fun q β => ⟨(hv q β).symm, ?_⟩⟩
  rw [hts, ← hv, ← List.sum_append, ← List.map_append]
  exact (((List.filter_append_perm p ts).map _).sum_eq).symm

/-- **The principal part is zero if and only if the functional vanishes on fields with disjoint
supports.** -/
theorem isPrincipalPart_zero_iff (hA : IsClopen aPart)
    (hF : IsConfigurationSum oN (singleFields b i) (orderCoefficient F r (singleFields b i) e)) :
    IsPrincipalPart oN F r b i e 0 ↔
      ∀ (q : Fin k → Fin (n + 1)) (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
        (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
          orderCoefficient F r (singleFields b i) e (fun a => (q a : ℕ)) β = 0 := by
  refine ⟨fun h q β hβ => h.apply_of_disjoint hβ, fun h => ?_⟩
  obtain ⟨κ, hκ, hp⟩ := exists_isPrincipalPart hA hF
  rwa [show pointFunctional oN (singleFields b i) κ = 0 from funext₂ (pointFunctional_eq_zero hA
    (fun x hx => (hκ x hx).1) fun q β hβ => (hp.apply_of_disjoint hβ).symm.trans (h q β hβ))] at hp

/-- **The principal part** of a regular functional is the sum of integrals over configurations of
different points that agrees with it on fields with disjoint supports. -/
theorem isPrincipalPart_iff (hA : IsClopen aPart)
    (hF : IsConfigurationSum oN (singleFields b i) (orderCoefficient F r (singleFields b i) e)) :
    IsPrincipalPart oN F r b i e Φ ↔
      (∃ ts : List (ConfigurationTerm n N k), (∀ t ∈ ts, Injective t.place) ∧
        ∀ q β, Φ q β = (ts.map fun t => t.value oN (singleFields b i) q β).sum) ∧
      ∀ (q : Fin k → Fin (n + 1)) (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
        (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
          Φ (fun a => (q a : ℕ)) β =
            orderCoefficient F r (singleFields b i) e (fun a => (q a : ℕ)) β := by
  refine ⟨fun h => ⟨?_, fun q β hβ => (h.apply_of_disjoint hβ).symm⟩, fun ⟨⟨ts, hts, hv⟩, h⟩ => ?_⟩
  · obtain ⟨ts, us, hts, -, hv⟩ := h
    exact ⟨ts, hts, fun q β => (hv q β).1⟩
  · obtain ⟨κ, -, hp⟩ := exists_isPrincipalPart hA hF
    obtain ⟨ts', us', hts', -, hv'⟩ := id hp
    rwa [eq_of_forall_disjoint hA hts hts' hv (fun q β => (hv' q β).1)
      fun q β hβ => (h q β hβ).trans (hp.apply_of_disjoint hβ)]

/-- **Every state has exactly one principal part.** -/
theorem existsUnique_isPrincipalState_of_mem_stateSpace (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart ρ deg oN) : ∃! Φ, IsPrincipalState oN F Φ := by
  choose κ _ hκ using fun (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (b : Fin k → Bool)
    (i : Fin k → ι) (e : ℤ) => exists_isPrincipalPart hA ((hF.2.2 r k (singleFields b i)).2 e)
  exact ⟨_, hκ, fun Φ h => by
    funext r k b i e
    exact (h r k b i e).unique hA (hκ r k b i e)⟩

/-- **The principal part of a state** is the family of sums of integrals over configurations of
different points that agrees with the state on fields with disjoint supports. -/
theorem isPrincipalState_iff_of_mem_stateSpace (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart ρ deg oN)
    {Φ : List ((Bool × ι × ρ) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPart (singleFields b i)} :
    IsPrincipalState oN F Φ ↔
      ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ),
        (∃ ts : List (ConfigurationTerm n N k), (∀ t ∈ ts, Injective t.place) ∧
          ∀ q β, Φ r k b i e q β = (ts.map fun t => t.value oN (singleFields b i) q β).sum) ∧
        ∀ (q : Fin k → Fin (n + 1)) (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
          (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
            Φ r k b i e (fun a => (q a : ℕ)) β =
              orderCoefficient F r (singleFields b i) e (fun a => (q a : ℕ)) β :=
  forall₅_congr fun r k b i e => isPrincipalPart_iff hA ((hF.2.2 r k (singleFields b i)).2 e)

/-- **A state has no principal part if and only if it vanishes on all fields with disjoint
supports.** -/
theorem hasNoPrincipalPart_iff_of_mem_stateSpace (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart ρ deg oN) : HasNoPrincipalPart oN F ↔
      ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ)
        (q : Fin k → Fin (n + 1)) (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
        (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
          orderCoefficient F r (singleFields b i) e (fun a => (q a : ℕ)) β = 0 :=
  forall₅_congr fun r k b i e =>
    isPrincipalPart_zero_iff hA ((hF.2.2 r k (singleFields b i)).2 e)

/-- A form with logarithmic corners that lives where the fields do belongs to them. -/
theorem PointForm.isAdmissible {x : PointForm n N k} {b : Fin k → Bool} (hx : IsLogForm x.2.2)
    (h0 : ∀ y, (∃ a, y a ∉ bif b a then aPart else aPartᶜ) → x.2.2 y = 0) :
    x.IsAdmissible aPart oN b := by
  refine ⟨hx.1, h0, fun q β => ?_⟩
  have h := isConfigurationIntegrable_wedgeValue oN (x.2 :: List.ofFn fun a =>
    (⟨q a, pointForm a (β a).1⟩ : Σ d, (Fin k → N) → PowerVector n k [⋀^Fin d]→L[ℝ] ℝ))
    (List.forall_mem_cons.2 ⟨hx, fun f hf => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
      exact isLogForm_pointForm a (β a).2.1⟩)
  simp only [List.map_cons, List.map_ofFn] at h
  exact h

/-- **The principal parts of a state** on a given number of fields are given by forms with
logarithmic corners, none below a common order. -/
theorem exists_hasPrincipalForms [Finite ι] (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) (k : ℕ) :
    ∃ (m : ℤ) (κ : (Fin k → Bool) → (Fin k → ι) → ℤ → List (PointForm n N k)), ∀ b i e,
      (e < m → κ b i e = []) ∧ (∀ x ∈ κ b i e, IsLogForm x.2.2) ∧
      HasPrincipalForms oN F b i e (κ b i e) := by
  choose e₀ he₀ using fun bi : (Fin k → Bool) × (Fin k → ι) =>
    (hF.2.2 [] k (singleFields bi.1 bi.2)).1
  obtain ⟨m, hm⟩ := (Set.finite_range e₀).bddBelow
  suffices h : ∀ b i e, ∃ κ : List (PointForm n N k), (e < m → κ = []) ∧
      (∀ x ∈ κ, IsLogForm x.2.2) ∧ HasPrincipalForms oN F b i e κ by
    choose κ hκ using h
    exact ⟨m, κ, hκ⟩
  intro b i e
  by_cases he : e < m
  · exact ⟨[], fun _ => rfl, by simp, by simp, [], [], by simp, by simp, fun q β => ⟨rfl,
      (he₀ (b, i) e (he.trans_le (hm ⟨(b, i), rfl⟩)) q β).trans (by simp [pointFunctional])⟩⟩
  · obtain ⟨κ, hκ, hp⟩ := exists_isPrincipalPart hA ((hF.2.2 [] k (singleFields b i)).2 e)
    exact ⟨κ, fun h => absurd h he, fun x hx => (hκ x hx).1,
      fun x hx => PointForm.isAdmissible (hκ x hx).1 (hκ x hx).2, hp⟩

/-- The coefficients of forms that stand behind fields of degrees `q`. -/
def fieldCoefficient (c : Fin k → WordKind ι) (κ : List (PointForm n N k)) (q : Fin k → ℕ)
    (j : Fin κ.length) : ℂ :=
  κ[(j : ℕ)].1 * (-1) ^ (κ[(j : ℕ)].2.1 * ∑ a, q a) *
    (((formTerm κ[(j : ℕ)].2.2).parameterExponent c q).negOnePow : ℤˣ)

/-- The kernel that forms give for fields of degrees `q`: their parts of the complementary
degrees. -/
def principalKernel (aPart : Set N) (b : Fin k → Bool) (i : Fin k → ι) (κ : List (PointForm n N k))
    (q : Fin k → Fin (n + 1)) : ComplexKernel n N k :=
  combinedKernel (fun j : Fin κ.length => κ[(j : ℕ)].2.1) (fun j => κ[(j : ℕ)].2.2) aPart b
    (fun r => n - (q r : ℕ)) (fieldCoefficient (letterKind b i) κ fun a => (q a : ℕ))

/-- **The forms of a principal part** give a principal kernel in the degrees of the fields. -/
theorem HasPrincipalForms.isPrincipalKernel (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ} {b : Fin k → Bool}
    {i : Fin k → ι} {e : ℤ} {κ : List (PointForm n N k)} (h : HasPrincipalForms oN F b i e κ)
    (q : Fin k → Fin (n + 1)) :
    IsPrincipalKernel aPart oN F b i q e (principalKernel aPart b i κ q) := by
  refine isPrincipalKernel_combinedKernel_of_isSmooth hA (fun j => (h.1 _ (List.getElem_mem _)).1)
    (fun j β => ?_) fun β hβ => (h.2.apply_of_disjoint (q := fun a => (q a : ℕ)) (β := β) hβ).trans
      (pointFunctional_eq_sum _ _ _ _)
  have h1 := (h.1 _ (List.getElem_mem j.2)).2.2 (fun a => (q a : ℕ)) fun a =>
    ⟨(β a).1, (β a).2.1, fun y hy => absurd trivial hy⟩
  rw [wedgeValue_fieldFactors_append κ[(j : ℕ)] fun a => (β a).1]
  exact h1.mul_left _

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- A form is the sum of its parts of the degrees complementary to those of fields. -/
theorem sum_blockPart_complement {D : ℕ} (γ : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    ∑ q : Fin k → Fin (n + 1), blockPart (fun r => n - (q r : ℕ)) γ = γ := by
  classical
  let φ : (Fin k → Fin (n + 1)) ↪ (Fin k → ℕ) := ⟨fun q r => n - (q r : ℕ), fun q q' h =>
    funext fun r => Fin.ext (by
      have h1 : n - (q r : ℕ) = n - (q' r : ℕ) := congrFun h r
      have := (q r).isLt
      have := (q' r).isLt
      omega)⟩
  conv_rhs => rw [← sum_blockPart γ]
  rw [show (∑ q : Fin k → Fin (n + 1), blockPart (fun r => n - (q r : ℕ)) γ) =
    ∑ d ∈ Finset.univ.map φ, blockPart d γ from
      (Finset.sum_map _ φ fun d => blockPart d γ).symm]
  refine Finset.sum_congr_of_eq_on_inter (fun d _ hd => blockPart_eq_zero_of_notMem hd γ)
    (fun d _ hd => by_contra fun h => hd (Finset.mem_map.2
      ⟨fun r => ⟨n - d r, by omega⟩, Finset.mem_univ _, funext fun r => ?_⟩)) fun _ _ _ => rfl
  have : d r ≤ n := not_lt.1 fun hr => h (blockPart_eq_zero_of_lt hr γ)
  show n - (n - d r) = d r
  omega

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The products with the kernel in given degrees of the fields are, up to one constant, those with
the parts of the forms. -/
theorem exists_wedgeValue_principalKernel (aPart : Set N) (b : Fin k → Bool) (i : Fin k → ι)
    (q : Fin k → Fin (n + 1)) : ∃ s : ℂ, s ≠ 0 ∧ ∀ (κ : List (PointForm n N k)) (y : Fin k → N)
      (pre post : List (HomForm (PowerVector n k))) (m : ℕ) (w : Fin m → PowerVector n k),
      let K := principalKernel aPart b i κ q
      (wedgeValue (pre ++ ⟨K.1, K.2.1 y⟩ :: post) w : ℂ) +
          Complex.I * (wedgeValue (pre ++ ⟨K.1, K.2.2 y⟩ :: post) w : ℂ) =
        partsIndicator aPart b y * (s * (κ.map fun x => x.1 * (wedgeValue (pre ++
          ⟨x.2.1, blockPart (fun r => n - (q r : ℕ)) (x.2.2 y)⟩ :: post) w : ℂ)).sum) := by
  let ε : ℕ → ℂ := fun D => (-1) ^ (D * ∑ a, (q a : ℕ)) *
    ((∑ a, (compositeDegree n (b a) 1 - (q a : ℤ)) *
      (k * n + D + ∑ c ∈ Finset.Iio a, (q c : ℕ) : ℕ)).negOnePow : ℤˣ)
  refine ⟨leftSign n (fun r => n - (q r : ℕ)) * ε (∑ r, (n - (q r : ℕ))), ?_,
    fun κ y pre post m w => ?_⟩
  · refine mul_ne_zero (Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul_eq_one
      (leftSign_mul_self n _))) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
    exact_mod_cast Units.ne_zero _
  have hε : ∀ j : Fin κ.length, fieldCoefficient (letterKind b i) κ (fun a => (q a : ℕ)) j =
      κ[(j : ℕ)].1 * ε κ[(j : ℕ)].2.1 := fun j => by
    rw [fieldCoefficient, parameterExponent_formTerm, mul_assoc]
    rfl
  simp only [principalKernel, combinedKernel, wedgeValue_combinedPart]
  rw [← Fin.sum_univ_fun_getElem κ fun x => x.1 * (wedgeValue (pre ++
    ⟨x.2.1, blockPart (fun r => n - (q r : ℕ)) (x.2.2 y)⟩ :: post) w : ℂ)]
  push_cast
  rw [mul_left_comm Complex.I, ← mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : κ[(j : ℕ)].2.1 = ∑ r, (n - (q r : ℕ))
  · rw [← h]
    have h1 := Complex.re_add_im (fieldCoefficient (letterKind b i) κ (fun a => (q a : ℕ)) j)
    rw [hε] at h1 ⊢
    linear_combination (leftSign n (fun r => n - (q r : ℕ)) : ℂ) * (wedgeValue (pre ++
      ⟨κ[(j : ℕ)].2.1, blockPart (fun r => n - (q r : ℕ)) (κ[(j : ℕ)].2.2 y)⟩ :: post) w : ℂ) * h1
  · rw [blockPart_eq_zero_of_sum_ne h, wedgeValue_eq_zero_of_mem (q := κ[(j : ℕ)].2.1) (by simp)]
    simp

/-- **The forms of a principal part are determined at distinct points**: in each degree their
sum. -/
theorem HasPrincipalForms.sum_wedgeValue_eq (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ} {b : Fin k → Bool}
    {i : Fin k → ι} {e : ℤ} {κ κ' : List (PointForm n N k)} (h : HasPrincipalForms oN F b i e κ)
    (h' : HasPrincipalForms oN F b i e κ') {y : Fin k → N} (hy : Injective y) (f : ℕ → ℂ)
    (pre post : List (HomForm (PowerVector n k))) {m : ℕ} (w : Fin m → PowerVector n k) :
    (κ.map fun x => x.1 * f x.2.1 *
        (wedgeValue (pre ++ ⟨x.2.1, x.2.2 y⟩ :: post) w : ℂ)).sum =
      (κ'.map fun x => x.1 * f x.2.1 *
        (wedgeValue (pre ++ ⟨x.2.1, x.2.2 y⟩ :: post) w : ℂ)).sum := by
  by_cases hin : ∀ a, y a ∈ bif b a then aPart else aPartᶜ
  swap
  · have h0 : ∀ μ : List (PointForm n N k), HasPrincipalForms oN F b i e μ → (μ.map fun x =>
        x.1 * f x.2.1 * (wedgeValue (pre ++ ⟨x.2.1, x.2.2 y⟩ :: post) w : ℂ)).sum = 0 := fun μ hμ =>
      List.sum_eq_zero fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        rw [(hμ.1 x hx).2.1 y (not_forall.1 hin), wedgeValue_eq_zero_of_mem (q := x.2.1) (by simp)]
        simp
    rw [h0 κ h, h0 κ' h']
  have key : ∀ q : Fin k → Fin (n + 1),
      (κ.map fun x => x.1 * (wedgeValue (pre ++
        ⟨x.2.1, blockPart (fun r => n - (q r : ℕ)) (x.2.2 y)⟩ :: post) w : ℂ)).sum =
      (κ'.map fun x => x.1 * (wedgeValue (pre ++
        ⟨x.2.1, blockPart (fun r => n - (q r : ℕ)) (x.2.2 y)⟩ :: post) w : ℂ)).sum := fun q => by
    obtain ⟨s, hs, hv⟩ := exists_wedgeValue_principalKernel aPart b i q
    have h1 := PrincipalKernel.eq_of_injective hA (h.isPrincipalKernel hA q)
      (h'.isPrincipalKernel hA q) hy pre post w
    have h2 := (hv κ y pre post m w).symm.trans ((congrArg₂ (fun a b : ℝ =>
      (a : ℂ) + Complex.I * b) h1.1 h1.2).trans (hv κ' y pre post m w))
    rw [partsIndicator_of_mem hin, Complex.ofReal_one, one_mul, one_mul] at h2
    exact mul_left_cancel₀ hs h2
  have hexp : ∀ μ : List (PointForm n N k), (μ.map fun x =>
      x.1 * f x.2.1 * (wedgeValue (pre ++ ⟨x.2.1, x.2.2 y⟩ :: post) w : ℂ)).sum =
        ∑ q : Fin k → Fin (n + 1), f (∑ r, (n - (q r : ℕ))) * (μ.map fun x => x.1 *
          (wedgeValue (pre ++ ⟨x.2.1, blockPart (fun r => n - (q r : ℕ)) (x.2.2 y)⟩ :: post) w :
            ℂ)).sum := fun μ => by
    induction μ with
    | nil => simp
    | cons x μ ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      congr 1
      conv_lhs => rw [← sum_blockPart_complement (x.2.2 y)]
      rw [QuantisationTheory.BVBFV.wedgeValue_sum, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : x.2.1 = ∑ r, (n - (q r : ℕ))
      · rw [← hq]
        ring
      · rw [blockPart_eq_zero_of_sum_ne hq, wedgeValue_eq_zero_of_mem (q := x.2.1) (by simp)]
        simp
  rw [hexp, hexp]
  exact Finset.sum_congr rfl fun q _ => congrArg _ (key q)

/-- A sum over pairs of entries of two lists. -/
theorem sum_map_product {α β : Type*} (l : List α) (l' : List β) (f : α × β → ℂ) :
    ((l ×ˢ l').map f).sum = (l.map fun x => (l'.map fun x' => f (x, x')).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.product_cons, ih, comp_def]

/-- An integral of a sum over a list. -/
theorem sum_map_configurationIntegral {α : Type*} (l : List α) (c : α → ℂ)
    (Φ : α → (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ)
    (hΦ : ∀ x ∈ l, IsConfigurationIntegrable (emptyOrientation n) oN (Φ x)) :
    IsConfigurationIntegrable (emptyOrientation n) oN
        (fun z y v => (l.map fun x => c x * Φ x z y v).sum) ∧
      configurationIntegral (emptyOrientation n) oN
          (fun z y v => (l.map fun x => c x * Φ x z y v).sum) =
        (l.map fun x => c x * configurationIntegral (emptyOrientation n) oN (Φ x)).sum := by
  have h := configurationIntegral_finsetSum (oM := emptyOrientation n) (oN := oN) Finset.univ
    (fun (j : Fin l.length) z y v => c l[(j : ℕ)] * Φ l[(j : ℕ)] z y v)
    fun j _ => (hΦ l[(j : ℕ)] (List.getElem_mem j.2)).mul_left (c l[(j : ℕ)])
  have hΦ' := funext fun z => funext fun y => funext fun v =>
    Fin.sum_univ_fun_getElem l fun x => c x * Φ x z y v
  refine ⟨hΦ' ▸ h.1, (congrArg _ hΦ'.symm).trans (h.2.trans ?_)⟩
  simp only [configurationIntegral_mul_left]
  exact Fin.sum_univ_fun_getElem l fun x =>
    c x * configurationIntegral (emptyOrientation n) oN (Φ x)

/-- **The integrals of the products of the forms of two principal parts** are determined by the two
functionals: in each pair of degrees their sum. -/
theorem HasPrincipalForms.sum_product_eq (hA : IsClopen aPart) {A : Set N} (hA' : IsClopen A)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n N ι A).Point → LaurentSeries ℂ} {b b' : Fin k → Bool}
    {i i' : Fin k → ι} {e e' : ℤ} {κ μ κ' μ' : List (PointForm n N k)}
    (hκ : HasPrincipalForms oN F b i e κ) (hμ : HasPrincipalForms oN F b i e μ)
    (hκ' : HasPrincipalForms oN G b' i' e' κ') (hμ' : HasPrincipalForms oN G b' i' e' μ')
    (hint : ∀ x ∈ κ ×ˢ κ', IsConfigurationIntegrable (emptyOrientation n) oN
      (productIntegrand fun y => [⟨x.1.2.1, x.1.2.2 y⟩, ⟨x.2.2.1, x.2.2.2 y⟩]))
    (hint' : ∀ x ∈ μ ×ˢ μ', IsConfigurationIntegrable (emptyOrientation n) oN
      (productIntegrand fun y => [⟨x.1.2.1, x.1.2.2 y⟩, ⟨x.2.2.1, x.2.2.2 y⟩])) (f : ℕ → ℕ → ℂ) :
    ((κ ×ˢ κ').map fun x => x.1.1 * x.2.1 * f x.1.2.1 x.2.2.1 *
        configurationIntegral (emptyOrientation n) oN
          (productIntegrand fun y => [⟨x.1.2.1, x.1.2.2 y⟩, ⟨x.2.2.1, x.2.2.2 y⟩])).sum =
      ((μ ×ˢ μ').map fun x => x.1.1 * x.2.1 * f x.1.2.1 x.2.2.1 *
        configurationIntegral (emptyOrientation n) oN
          (productIntegrand fun y => [⟨x.1.2.1, x.1.2.2 y⟩, ⟨x.2.2.1, x.2.2.2 y⟩])).sum := by
  rw [← (sum_map_configurationIntegral (κ ×ˢ κ') (fun x => x.1.1 * x.2.1 * f x.1.2.1 x.2.2.1) _
      hint).2, ← (sum_map_configurationIntegral (μ ×ˢ μ')
      (fun x => x.1.1 * x.2.1 * f x.1.2.1 x.2.2.1) _ hint').2]
  refine (configurationIntegral_congr fun z y _ hy _ v => ?_).2
  have h1 : ∀ x' : PointForm n N k, _ := fun x' => hκ.sum_wedgeValue_eq hA hμ hy
    (fun d => x'.1 * f d x'.2.1) [] [⟨x'.2.1, x'.2.2 y⟩] fun r => (v r).2
  have h2 : ∀ x : PointForm n N k, _ := fun x => hκ'.sum_wedgeValue_eq hA' hμ' hy
    (fun d => x.1 * f x.2.1 d) [⟨x.2.1, x.2.2 y⟩] [] fun r => (v r).2
  have hcomm : ∀ (l l' : List (PointForm n N k)) (F : PointForm n N k → PointForm n N k → ℂ),
      (l.map fun x => (l'.map fun x' => F x x').sum).sum =
        (l'.map fun x' => (l.map fun x => F x x').sum).sum := fun l l' F => by
    simpa using Multiset.sum_map_sum_map (l : Multiset (PointForm n N k))
      (l' : Multiset (PointForm n N k)) (f := F)
  let W : PointForm n N k → PointForm n N k → ℂ := fun x x' => x.1 * x'.1 * f x.2.1 x'.2.1 *
    productIntegrand (fun y => [⟨x.2.1, x.2.2 y⟩, ⟨x'.2.1, x'.2.2 y⟩]) z y v
  have h3 : ∀ x, (κ'.map (W x)).sum = (μ'.map (W x)).sum := fun x => by
    have h := h2 x
    simp only [← mul_assoc, mul_comm _ x.1] at h
    exact h
  have h4 : ∀ x', (κ.map fun x => W x x').sum = (μ.map fun x => W x x').sum := fun x' => by
    have h := h1 x'
    simp only [← mul_assoc] at h
    exact h
  rw [sum_map_product, sum_map_product]
  show (κ.map fun x => (κ'.map (W x)).sum).sum = (μ.map fun x => (μ'.map (W x)).sum).sum
  simp only [h3]
  rw [hcomm κ μ' W, hcomm μ μ' W]
  simp only [h4]

end FieldTheoryResults.BVBFV

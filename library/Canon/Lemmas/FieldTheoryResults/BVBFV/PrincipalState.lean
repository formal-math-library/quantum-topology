/-
The principal part of a state is the principal part of a state with its fields at different points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers
import Canon.Lemmas.FieldTheoryResults.BVBFV.PrincipalPart
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.States
import Canon.FieldTheoryResults.BVBFV.GaussianPairing

/-!
# The principal part of a state is a state

A regular functional is a combination of integrals over configurations of points at which the
fields sit.  Those in which no two fields sit at one point make up a regular functional, and so do
the others.  Hence a state is the sum of a state with integrals of the first kind and a state with
integrals of the second kind.  The first one is its principal part, and it alone enters pairings.

## Main results

* `FieldTheoryResults.BVBFV.exists_mem_separatedSums`: **every state is a sum of one of each kind.**
* `FieldTheoryResults.BVBFV.exists_isPrincipalPart_iff`: **the principal part of a state is a state.**
* `FieldTheoryResults.BVBFV.exists_principalState`, `FieldTheoryResults.BVBFV.exists_principalState_right`: in pairings
  the states with integrals of the first kind can take the place of all others.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}

variable (oN) in
/-- The sums of integrals over configurations of points at which the fields of the words `c` sit.
In each of the integrals no two fields sit at one point if `s` is true, and two fields do if `s` is
false. -/
def separatedSums (c : Fin k → WordKind ι) (s : Prop) :
    Submodule ℂ (FieldFunction n N aPart c) where
  carrier := {Φ | ∃ ts : List (ConfigurationTerm n N k), (∀ t ∈ ts, (Injective t.place ↔ s)) ∧
    ∀ q β, Φ q β = (ts.map fun t => t.value oN c q β).sum}
  add_mem' := by
    rintro Φ Ψ ⟨ts, ht, hv⟩ ⟨us, hu, hw⟩
    exact ⟨ts ++ us, List.forall_mem_append.2 ⟨ht, hu⟩, fun q β => by simp [hv, hw]⟩
  zero_mem' := ⟨[], by simp, by simp⟩
  smul_mem' := by
    rintro z Φ ⟨ts, ht, hv⟩
    refine ⟨ts.map fun t => { t with weight := z * t.weight }, fun t h => ?_, fun q β => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
      exact ht u hu
    · simp only [Pi.smul_apply, smul_eq_mul, hv]
      rw [List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      simp only [ConfigurationTerm.value, comp_apply, mul_assoc]
      rfl

variable (ι ρ aPart deg oN) in
/-- The regular functionals that are given by integrals of the one kind. -/
def separatedFunctionals (s : Prop) :
    Submodule ℂ (List (compositeSpace n N ι ρ aPart deg).Point → ℂ) :=
  Submodule.span ℂ {F | ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m d : ℕ)
    (I : Fin k → WordKind ι) (place : Fin k → Fin m)
    (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ), (Injective place ↔ s) ∧
    IsSmoothOnCompactification L ∧ IsExpression oN E I place L F}

/-- Their values on fields. -/
theorem mem_separatedSums {s : Prop} {H : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hH : H ∈ separatedFunctionals ι ρ aPart deg oN s) (r : List ((Bool × ι × ρ) × ℝ))
    (c : Fin k → WordKind ι) :
    (fun q β => H (variableList r (fun a => (c a).inDegree (q a)) β)) ∈ separatedSums oN c s := by
  induction hH using Submodule.span_induction with
  | mem H h =>
    obtain ⟨E, k', m, d, I, place, L, hs, hL, h⟩ := h
    simp only [h.2 r c]
    refine (separatedSums oN c s).smul_mem (E r) ?_
    by_cases hk : k = k'
    · subst hk
      refine (congrArg (· ∈ separatedSums oN c s) (funext₂ fun q β => ?_)).mp
        ((separatedSums oN c s).sum_mem (t := Finset.univ) fun (π : Equiv.Perm (Fin k)) _ =>
          (separatedSums oN c s).smul_mem ((((permutationExponent π fun a =>
            compositeDegree n (c a).1 (c a).2.1.length).negOnePow : ℤˣ) : ℤ) *
              ∏ a, wordWeight n (I a).1 (I a).2.1.get (c (π.symm a)))
            ⟨[⟨1, m, place ∘ π, d, L, hL⟩], by simpa using hs, fun q β => rfl⟩)
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Pi.smul_apply, Pi.smul_apply, List.map_singleton, List.sum_singleton,
        value_eq_weight_mul, one_mul, smul_eq_mul, mul_right_comm, ← placedValue_permutation,
        mul_right_comm]
      rfl
    · have : IsEmpty (Fin k ≃ Fin k') := ⟨fun π => hk (by simpa using Fintype.card_congr π)⟩
      exact (congrArg (· ∈ separatedSums oN c s) (funext₂ fun q β => (Fintype.sum_empty _).symm)).mp
        (separatedSums oN c s).zero_mem
  | zero => exact (separatedSums oN c s).zero_mem
  | add H K _ _ hH hK => exact (separatedSums oN c s).add_mem hH hK
  | smul z H _ hH => exact (separatedSums oN c s).smul_mem z hH

/-- **A regular functional is a sum of one of each kind.** -/
theorem exists_add_eq_of_mem_regularFunctionals
    {H : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hH : H ∈ regularFunctionals ι ρ aPart deg oN) :
    ∃ H₁ ∈ separatedFunctionals ι ρ aPart deg oN True,
      ∃ H₂ ∈ separatedFunctionals ι ρ aPart deg oN False, H₁ + H₂ = H := by
  refine Submodule.mem_sup.1 (Submodule.span_le.2 ?_ hH)
  rintro H ⟨E, k, m, d, I, place, L, hL, h⟩
  by_cases hp : Injective place
  · exact Submodule.mem_sup_left (Submodule.subset_span
      ⟨E, k, m, d, I, place, L, iff_true_intro hp, hL, h⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨E, k, m, d, I, place, L, iff_false_intro hp, hL, h⟩)

/-- They are regular functionals. -/
theorem separatedFunctionals_le (s : Prop) :
    separatedFunctionals ι ρ aPart deg oN s ≤ regularFunctionals ι ρ aPart deg oN :=
  Submodule.span_mono fun _ ⟨E, k, m, d, I, place, L, _, h⟩ => ⟨E, k, m, d, I, place, L, h⟩

/-- **Every state is a sum of one of each kind**: in all integrals of the first one no two fields
sit at one point, and in all those of the second one two fields do. -/
theorem exists_mem_separatedSums [Finite ι] [Finite ρ]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart ρ deg oN) :
    ∃ F₁ ∈ stateSpace ι aPart ρ deg oN, ∀ (r : List ((Bool × ι × ρ) × ℝ)) {k : ℕ}
      (c : Fin k → WordKind ι) (e : ℤ), orderCoefficient F₁ r c e ∈ separatedSums oN c True ∧
        orderCoefficient (F - F₁) r c e ∈ separatedSums oN c False := by
  classical
  have key : ∀ w : ℤ, ∃ e₀ : ℤ, ∀ e : ℤ, ∃ H ∈ separatedFunctionals ι ρ aPart deg oN True,
      ∃ K ∈ separatedFunctionals ι ρ aPart deg oN False, (e < e₀ → H = 0) ∧
        ∀ l, listWeight l = w → (F l).coeff e = H l + K l := fun w => by
    obtain ⟨e₀, h⟩ := isFormalSum_of_mem_stateSpace hF w
    refine ⟨e₀, fun e => ?_⟩
    obtain ⟨G, hG, h0, hl⟩ := h e
    by_cases he : e < e₀
    · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, fun _ => rfl, fun l h => by
        rw [hl l h, h0 he, Pi.zero_apply, add_zero]⟩
    · obtain ⟨H, hH, K, hK, rfl⟩ := exists_add_eq_of_mem_regularFunctionals hG
      exact ⟨H, hH, K, hK, fun h => absurd h he, hl⟩
  choose e₀ H hH K hK h0 hl using key
  let F₁ : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ := fun l =>
    HahnSeries.ofSuppBddBelow (fun e => H (listWeight l) e l) ⟨e₀ (listWeight l), fun e he =>
      not_lt.1 fun h => he (congrFun (h0 _ e h) l)⟩
  refine ⟨F₁, mem_stateSpace_of_isFormalSum fun w => ⟨e₀ w, fun e =>
    ⟨H w e, separatedFunctionals_le True (hH w e), h0 w e, fun l h => h ▸ rfl⟩⟩, fun r k c e => ?_⟩
  let w : ℤ := r.length + ∑ a, ((c a).2.1.length : ℤ)
  have hw := listWeight_variableList (n := n) (N := N) (aPart := aPart) (deg := deg) r c
  have h1 : (fun q β => H w e (variableList r (fun a => (c a).inDegree (q a)) β)) =
      orderCoefficient F₁ r c e := funext₂ fun q β => by
    rw [show w = _ from (hw q β).symm]
    rfl
  have h2 : (fun q β => K w e (variableList r (fun a => (c a).inDegree (q a)) β)) =
      orderCoefficient (F - F₁) r c e := funext₂ fun q β =>
    (sub_eq_iff_eq_add'.2 (hl w e _ (hw q β))).symm.trans
      ((congrArg _ (congrFun₂ h1 q β)).trans (HahnSeries.coeff_sub ..).symm)
  exact ⟨h1 ▸ mem_separatedSums (hH w e) r c, h2 ▸ mem_separatedSums (hK w e) r c⟩

/-- **The principal part of a state is a state**: every state `F` has the principal part of a state
`F₁` in which no two fields sit at one point, and this is all that `F₁` is without composite
fields. -/
theorem exists_isPrincipalPart_iff [Finite ι] [Finite ρ] (hA : IsClopen aPart)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart ρ deg oN) :
    ∃ F₁ ∈ stateSpace ι aPart ρ deg oN, ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ)
      (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) (Φ : FieldFunction n N aPart (singleFields b i)),
      (IsPrincipalPart oN F r b i e Φ ↔ Φ = orderCoefficient F₁ r (singleFields b i) e) ∧
        (IsPrincipalPart oN F₁ r b i e Φ ↔ Φ = orderCoefficient F₁ r (singleFields b i) e) := by
  obtain ⟨F₁, h₁, h⟩ := exists_mem_separatedSums hF
  refine ⟨F₁, h₁, fun r k b i e Φ => ?_⟩
  obtain ⟨ts, ht, hv⟩ := (h r (singleFields b i) e).1
  obtain ⟨us, hu, hw⟩ := (h r (singleFields b i) e).2
  have hp : IsPrincipalPart oN F r b i e (orderCoefficient F₁ r (singleFields b i) e) := by
    refine ⟨ts, us, fun t h => (ht t h).2 trivial, fun u h => (hu u h).1, fun q β =>
      ⟨hv q β, sub_eq_iff_eq_add'.1 ?_⟩⟩
    rw [← hw]
    exact (HahnSeries.coeff_sub ..).symm
  have hp₁ : IsPrincipalPart oN F₁ r b i e (orderCoefficient F₁ r (singleFields b i) e) :=
    ⟨ts, [], fun t h => (ht t h).2 trivial, by simp, fun q β => ⟨hv q β, by simp⟩⟩
  exact ⟨⟨fun h => h.unique hA hp, fun h => h ▸ hp⟩, ⟨fun h => h.unique hA hp₁, fun h => h ▸ hp₁⟩⟩

/-- The principal part of a state from those of its coefficients. -/
theorem isPrincipalState_iff_eq
    {F F₁ : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (h : ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ) Φ,
      IsPrincipalPart oN F r b i e Φ ↔ Φ = orderCoefficient F₁ r (singleFields b i) e)
    (Φ : List ((Bool × ι × ρ) × ℝ) → ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι),
      ℤ → FieldFunction n N aPart (singleFields b i)) :
    IsPrincipalState oN F Φ ↔ Φ = fun r _ b i => orderCoefficient F₁ r (singleFields b i) := by
  simp only [IsPrincipalState, h, funext_iff]

/-- **Several fields at one point do not matter.**  A state `F` has the principal part and the
pairings of a state `F₁` in which no two fields sit at one point, so that its principal part is all
that it is without composite fields. -/
theorem exists_principalState [Fintype ι] (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) :
    ∃ F₁ ∈ stateSpace ι aPart Empty Empty.elim oN,
      (∀ Φ, (IsPrincipalState oN F Φ ↔ IsPrincipalState oN F₁ Φ) ∧
        (IsPrincipalState oN F₁ Φ ↔
          Φ = fun r _ b i => orderCoefficient F₁ r (singleFields b i))) ∧
      ∀ G z, IsGaussianPairing oN F G z ↔ IsGaussianPairing oN F₁ G z := by
  obtain ⟨F₁, h₁, h⟩ := exists_isPrincipalPart_iff hA hF
  have hF₁ := isPrincipalState_iff_eq fun r k b i e Φ => (h r k b i e Φ).2
  exact ⟨F₁, h₁, fun Φ => ⟨(isPrincipalState_iff_eq (fun r k b i e Φ => (h r k b i e Φ).1) Φ).trans
    (hF₁ Φ).symm, hF₁ Φ⟩, fun G z => by simp only [IsGaussianPairing, HasPrincipalForms, h]⟩

/-- The same for the second state of a pairing. -/
theorem exists_principalState_right [Fintype ι] (hA : IsClopen aPart)
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ}
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim (-oN)) :
    ∃ G₁ ∈ stateSpace ι aPartᶜ Empty Empty.elim (-oN),
      (∀ Φ, (IsPrincipalState oN G Φ ↔ IsPrincipalState oN G₁ Φ) ∧
        (IsPrincipalState oN G₁ Φ ↔
          Φ = fun r _ b i => orderCoefficient G₁ r (singleFields b i))) ∧
      ∀ (F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ) z,
        IsGaussianPairing oN F G z ↔ IsGaussianPairing oN F G₁ z := by
  rw [stateSpace_neg] at hG ⊢
  obtain ⟨G₁, h₁, h⟩ := exists_isPrincipalPart_iff hA.compl hG
  have hG₁ := isPrincipalState_iff_eq fun r k b i e Φ => (h r k b i e Φ).2
  exact ⟨G₁, h₁, fun Φ => ⟨(isPrincipalState_iff_eq (fun r k b i e Φ => (h r k b i e Φ).1) Φ).trans
    (hG₁ Φ).symm, hG₁ Φ⟩, fun F z => by simp only [IsGaussianPairing, HasPrincipalForms, h]⟩

end FieldTheoryResults.BVBFV

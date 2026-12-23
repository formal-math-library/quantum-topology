/-
Paths of boundary operators that move by conjugation.
-/
import Canon.FieldTheoryResults.BVBFV.Conjugation
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Paths of boundary operators that move by conjugation

The equation `dΩ/dt = [Ω, τ]` and the operator `Ω 0` determine the operators `Ω t`.  For a constant
`τ` they are the conjugates `exp (-t τ) Ω 0 exp (t τ)`, which Hadamard's formula expands in the
iterated commutators of `Ω 0` with `τ`.

## Main results

* `FieldTheoryResults.BVBFV.eqOn_of_isConjugation`: there is one path at most.
* `FieldTheoryResults.BVBFV.isConjugation_const_iff`: the solution of the equation for a constant `τ`.
-/

open Finset

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι ρ : Type} {deg : ρ → ℕ} {P : PolarisedManifold n}

/-- The state `F` has no terms of order below `c`. -/
private def Below (c : ℤ) (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation) : Prop :=
  ∀ l e, 2 * e + listWeight l < c → (F.1 l).coeff e = 0

variable {c : ℤ} {F G : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}

private theorem Below.mono {c' : ℤ} (h : c' ≤ c) (hF : Below c F) : Below c' F :=
  fun l e he => hF l e (he.trans_le h)

private theorem Below.sub (hF : Below c F) (hG : Below c G) : Below c (F - G) := fun l e he =>
  (HahnSeries.coeff_sub ..).trans ((congrArg₂ _ (hF l e he) (hG l e he)).trans (sub_zero 0))

private theorem RaisesOrder.below {T : StateOperator P ι deg} (hT : RaisesOrder T)
    (hF : Below c F) : Below (c + 1) (T F) :=
  fun l e he => hT c F hF l e (by linarith)

/-- Operators that start at zero and solve the equation up to a given order are zero up to it. -/
private theorem below_of_hasDerivWithinAt {D τ : ℝ → StateOperator P ι deg} {M : ℕ} (h0 : D 0 = 0)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, RaisesOrder (τ t) ∧ ∀ (c : ℤ)
      (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation), Below c F →
        Below c (D t F) ∧ ∀ l e, 2 * e + listWeight l < c + M →
          HasDerivWithinAt (fun s => ((D s F).1 l).coeff e)
            (((D t (τ t F) - τ t (D t F)).1 l).coeff e) (Set.Icc 0 1) t) :
    ∀ m ≤ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (c : ℤ)
      (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation), Below c F →
        Below (c + m) (D t F) := by
  intro m hm
  induction m with
  | zero => exact fun t ht c F hF => ((h t ht).2 c F hF).1.mono (by simp)
  | succ m ih =>
    intro t ht c F hF l e he
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => ((D r F).1 l).coeff e) 0 (Set.Icc 0 1) s := fun s hs => by
      have ih := ih (Nat.le_of_succ_le hm) s hs
      refine (((h s hs).2 c F hF).2 l e (he.trans_le (by omega))).congr_deriv
        ((((ih _ _ ((h s hs).1.below hF)).mono ?_).sub (((h s hs).1.below (ih c F hF)).mono ?_))
          l e he) <;> push_cast <;> linarith
    refine (constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
      (fun s hs => (hd s (Set.Ico_subset_Icc_self hs)).derivWithin
        (uniqueDiffOn_Icc one_pos s (Set.Ico_subset_Icc_self hs))) t ht).trans ?_
    simp [h0]

/-- States that agree up to every order are equal. -/
private theorem eq_of_below (h : ∀ m : ℕ, Below (c + m) (F - G)) : F = G := by
  refine Subtype.ext (funext fun l => HahnSeries.ext (funext fun e => sub_eq_zero.1 ?_))
  refine (HahnSeries.coeff_sub ..).symm.trans (h (2 * e + listWeight l - c + 1).toNat l e ?_)
  have := Int.self_le_toNat (2 * e + listWeight l - c + 1)
  linarith

/-- **The start and the operators `τ` determine the path.** -/
theorem eqOn_of_isConjugation {Ω Ω' τ : ℝ → StateOperator P ι deg} (h : IsConjugation Ω τ)
    (h' : IsConjugation Ω' τ) (h0 : Ω 0 = Ω' 0) : Set.EqOn Ω Ω' (Set.Icc 0 1) := by
  refine fun t ht => LinearMap.ext fun F => ?_
  obtain ⟨-, c, hc⟩ := F.2
  refine eq_of_below (c := c) fun m => below_of_hasDerivWithinAt (D := fun t => Ω t - Ω' t)
    (sub_eq_zero.2 h0) (fun s hs => ⟨(h s hs).2.2.2.1, fun c F hF => ⟨?_, fun l e _ => ?_⟩⟩) m
    le_rfl t ht c F hc
  · exact (((h s hs).2.2.1.below hF).sub ((h' s hs).2.2.1.below hF)).mono (by simp)
  · refine (((h s hs).2.2.2.2 F l e).sub ((h' s hs).2.2.2.2 F l e)).congr_deriv ?_
    have h1 : ((Ω s * τ s - τ s * Ω s) F) - ((Ω' s * τ s - τ s * Ω' s) F) =
        (Ω s - Ω' s) (τ s F) - τ s ((Ω s - Ω' s) F) := by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
      abel
    exact congrArg (fun G => (G.1 l).coeff e) h1

section Constant

variable {Ω₀ τ : StateOperator P ι deg}

/-- The commutators of `Ω₀` with `τ`. -/
private def iterated (Ω₀ τ : StateOperator P ι deg) (k : ℕ) : StateOperator P ι deg :=
  (fun A => ⁅A, τ⁆)^[k] Ω₀

private theorem iterated_succ (k : ℕ)
    (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation) :
    iterated Ω₀ τ (k + 1) F = iterated Ω₀ τ k (τ F) - τ (iterated Ω₀ τ k F) := by
  rw [iterated, Function.iterate_succ_apply', Ring.lie_def]
  rfl

private theorem below_iterated (hΩ : RaisesOrder Ω₀) (hτ : RaisesOrder τ) (k : ℕ)
    (hF : Below c F) : Below (c + k + 1) (iterated Ω₀ τ k F) := by
  induction k generalizing c F with
  | zero => exact (hΩ.below hF).mono (by simp)
  | succ k ih =>
    rw [iterated_succ]
    exact ((ih (hτ.below hF)).mono (by push_cast; linarith)).sub
      ((hτ.below (ih hF)).mono (by push_cast; linarith))

/-- The sum of the first commutators, divided by factorials. -/
private def partialSum (Ω₀ τ : StateOperator P ι deg) (K : ℕ) (t : ℝ) : StateOperator P ι deg :=
  ∑ k ∈ range K, (HahnSeries.C ((t : ℂ) ^ k / k.factorial) : LaurentSeries ℂ) • iterated Ω₀ τ k

private theorem coeff_partialSum (K : ℕ) (t : ℝ)
    (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (e : ℤ) :
    ((partialSum Ω₀ τ K t F).1 l).coeff e =
      ∑ k ∈ range K, (t : ℂ) ^ k / k.factorial * ((iterated Ω₀ τ k F).1 l).coeff e := by
  simp only [partialSum, LinearMap.sum_apply, LinearMap.smul_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply, HahnSeries.coeff_sum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]

private theorem below_partialSum (hΩ : RaisesOrder Ω₀) (hτ : RaisesOrder τ) (K : ℕ) (t : ℝ)
    (hF : Below c F) : Below (c + 1) (partialSum Ω₀ τ K t F) := fun l e he => by
  rw [coeff_partialSum]
  exact sum_eq_zero fun k _ => by
    rw [below_iterated hΩ hτ k hF l e (by omega), mul_zero]

/-- The partial sums solve the equation up to the order of the last term. -/
private theorem hasDerivWithinAt_partialSum (hΩ : RaisesOrder Ω₀) (hτ : RaisesOrder τ) (K : ℕ)
    (t : ℝ) (hF : Below c F) (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (e : ℤ)
    (he : 2 * e + listWeight l < c + K) :
    HasDerivWithinAt (fun s => ((partialSum Ω₀ τ K s F).1 l).coeff e)
      (((partialSum Ω₀ τ K t (τ F) - τ (partialSum Ω₀ τ K t F)).1 l).coeff e) (Set.Icc 0 1) t := by
  have h : partialSum Ω₀ τ K t (τ F) - τ (partialSum Ω₀ τ K t F) =
      ∑ k ∈ range K, (HahnSeries.C ((t : ℂ) ^ k / k.factorial) : LaurentSeries ℂ) •
        iterated Ω₀ τ (k + 1) F := by
    simp only [partialSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← sum_sub_distrib, ← smul_sub, iterated_succ]
  have h' : ((partialSum Ω₀ τ K t (τ F) - τ (partialSum Ω₀ τ K t F)).1 l).coeff e =
      ∑ k ∈ range K, (t : ℂ) ^ k / k.factorial * ((iterated Ω₀ τ (k + 1) F).1 l).coeff e := by
    simp only [h, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, HahnSeries.coeff_sum,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul]
  simp only [h', coeff_partialSum]
  cases K with
  | zero => simpa using hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℂ)
  | succ K =>
    have hk : ∀ k ∈ range K, HasDerivWithinAt (fun s : ℝ => (s : ℂ) ^ (k + 1) / (k + 1).factorial *
        ((iterated Ω₀ τ (k + 1) F).1 l).coeff e)
        ((t : ℂ) ^ k / k.factorial * ((iterated Ω₀ τ (k + 1) F).1 l).coeff e) (Set.Icc 0 1) t := by
      refine fun k _ => (((hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal.hasDerivWithinAt.div_const
        _).mul_const _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      rw [mul_div_mul_left _ _ (Nat.cast_add_one_ne_zero k)]
    rw [sum_range_succ, below_iterated hΩ hτ (K + 1) hF l e (by omega), mul_zero, add_zero]
    simpa only [sum_range_succ', pow_zero] using (HasDerivWithinAt.fun_sum hk).add_const _

/-- **Constant generators conjugate by their exponential**: operators `Ω t` move by conjugation with
a constant `τ` if and only if `Ω t = exp (-t τ) Ω 0 exp (t τ)`, the sum of the iterated commutators
`[…[[Ω 0, τ], τ], …, τ]` with the coefficients `t ^ k / k!`. -/
theorem isConjugation_const_iff {Ω : ℝ → StateOperator P ι deg} (h : IsGenerator τ)
    (hdeg : ∀ m F, HasDegree m F.1 → HasDegree m (τ F).1) (hord : RaisesOrder τ)
    (h0 : RaisesOrder (Ω 0)) :
    IsConjugation Ω (fun _ => τ) ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ F l e, ((Ω t F).1 l).coeff e =
      ∑ᶠ k : ℕ, (t : ℂ) ^ k / k.factorial * (((fun A => ⁅A, τ⁆)^[k] (Ω 0) F).1 l).coeff e := by
  have hsum : ∀ (t : ℝ) (c : ℤ) F, Below c F → ∀ (K : ℕ) l e, 2 * e + listWeight l < c + K →
      ∑ᶠ k : ℕ, (t : ℂ) ^ k / k.factorial * (((fun A => ⁅A, τ⁆)^[k] (Ω 0) F).1 l).coeff e =
        ((partialSum (Ω 0) τ K t F).1 l).coeff e := fun t c F hF K l e he => by
    rw [coeff_partialSum]
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    by_contra hK
    refine hk (mul_eq_zero_of_right _ (below_iterated h0 hord k hF l e ?_))
    simp only [coe_range, Set.mem_Iio, not_lt] at hK
    omega
  have hcomm : ∀ (A B : StateOperator P ι deg) F, (A * τ - τ * A) F - (B (τ F) - τ (B F)) =
      (A - B) (τ F) - τ ((A - B) F) := fun A B F => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    abel
  constructor
  · intro hΩ t ht F l e
    obtain ⟨-, c, hc⟩ := F.2
    set K := (2 * e + listWeight l - c).toNat
    have hK : 2 * e + listWeight l < c + (K + 1 : ℕ) := by omega
    rw [hsum t c F hc (K + 1) l e hK, ← sub_eq_zero, ← HahnSeries.coeff_sub]
    refine below_of_hasDerivWithinAt (D := fun t => Ω t - partialSum (Ω 0) τ (K + 1) t)
      (τ := fun _ => τ) ?_ (fun s hs => ⟨hord, fun c F hF => ⟨?_, fun l e he => ?_⟩⟩) (K + 1) le_rfl
      t ht c F hc l e hK
    · simp [partialSum, sum_range_succ', iterated]
    · exact (((hΩ s hs).2.2.1.below hF).sub (below_partialSum h0 hord _ s hF)).mono (by simp)
    · exact (((hΩ s hs).2.2.2.2 F l e).sub
        (hasDerivWithinAt_partialSum h0 hord (K + 1) s hF l e he)).congr_deriv
          (congrArg (fun G => (G.1 l).coeff e) (hcomm _ _ F))
  · intro hΩ t ht
    refine ⟨h, hdeg, fun c F hF l e he => ?_, hord, fun F l e => ?_⟩
    · rw [hΩ t ht, hsum t c F hF 1 l e (by push_cast; linarith)]
      exact below_partialSum h0 hord 1 t hF l e (by linarith)
    obtain ⟨-, c, hc⟩ := F.2
    set K := (2 * e + listWeight l - c + 1).toNat
    have hK : 2 * e + listWeight l < c + K := by omega
    refine ((hasDerivWithinAt_partialSum h0 hord K t hc l e hK).congr_deriv ?_).congr
      (fun s hs => (hΩ s hs F l e).trans (hsum s c F hc K l e hK))
      ((hΩ t ht F l e).trans (hsum t c F hc K l e hK))
    have h1 : Below (c + K) ((Ω t - partialSum (Ω 0) τ K t) (τ F) -
        τ ((Ω t - partialSum (Ω 0) τ K t) F)) := by
      have h2 : ∀ F, Below c F → Below (c + K) ((Ω t - partialSum (Ω 0) τ K t) F) :=
        fun F hF l e he => (HahnSeries.coeff_sub ..).trans
          (sub_eq_zero.2 ((hΩ t ht F l e).trans (hsum t c F hF K l e he)))
      exact (h2 _ ((hord.below hc).mono (by simp))).sub ((hord.below (h2 F hc)).mono (by simp))
    rw [← hcomm] at h1
    exact (sub_eq_zero.1 ((HahnSeries.coeff_sub ..).symm.trans (h1 l e hK))).symm

end Constant

end FieldTheoryResults.BVBFV

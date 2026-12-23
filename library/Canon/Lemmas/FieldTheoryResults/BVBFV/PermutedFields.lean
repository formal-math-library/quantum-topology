/-
Integrals of forms on configurations against composite fields, as functions of the fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Blocks
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Permutations
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals

/-!
# Integrals over configurations as functions of their fields

The integral of a form with logarithmic corners against composite fields at points of a
configuration is linear in each field.  If the fields are taken in another order, together with
their points, it changes by a constant sign and the Koszul sign of their parameters.

## Main results

* `FieldTheoryResults.BVBFV.placedValue_update_add`, `FieldTheoryResults.BVBFV.placedValue_update_smul`: the integral is
  linear in each field.
* `FieldTheoryResults.BVBFV.placedValue_permutation`: **the fields in another order.**
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- **A product of forms with a form in front, in another order.** -/
theorem wedgeValue_cons_ofFn_permutation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k M : ℕ} (K : HomForm V) (f : Fin k → HomForm V) (π : Equiv.Perm (Fin k)) (w : Fin M → V) :
    wedgeValue (K :: List.ofFn f) w =
      (((permutationExponent π fun a => ((f a).1 : ℤ)).negOnePow : ℤˣ) : ℤ) *
        wedgeValue (K :: List.ofFn fun a => f (π.symm a)) w := by
  let W : GradedSpace.{0} :=
    { Index := ℕ
      space := fun q => V [⋀^Fin q]→L[ℝ] ℝ
      degree := fun q => q }
  refine apply_ofFn_eq_permutation (W := W) (fun l => wedgeValue (K :: l) w)
    (fun pre post x y => ?_) f π
  have key : ∀ (pre : List (HomForm V)) (x y : HomForm V) (M : ℕ) (w : Fin M → V),
      wedgeValue (pre ++ x :: y :: post) w =
        (-1) ^ (x.1 * y.1) * wedgeValue (pre ++ y :: x :: post) w := by
    intro pre x y
    induction pre with
    | nil => exact fun M w => wedgeValue_swap x y post w
    | cons a pre ih =>
      exact fun M w => wedgeValue_cons_congr a (degreeSum_perm
        ((List.Perm.swap y x post).append_left pre)) ih w
  refine (key (K :: pre) x y M w).trans (congrArg (· * _) ?_)
  show _ = ((((x.1 : ℤ) * (y.1 : ℤ)).negOnePow : ℤˣ) : ℝ)
  rw [← Nat.cast_mul]
  exact (signValue_negOnePow _).symm

/-- The parities of the signs of permuted fields: `u` are the parities of the parameters, `q` those
of the forms. -/
theorem sum_inversions_add {k : ℕ} (π : Equiv.Perm (Fin k)) (u q : Fin k → ZMod 2) (C : ZMod 2) :
    (∑ a, ∑ b, if a < b ∧ π b < π a then u a * u b else 0) +
        (∑ a, u (π.symm a) * (C + ∑ b, if b < a then q (π.symm b) else 0)) +
          (∑ a, ∑ b, if a < b ∧ π b < π a then q a * q b else 0) =
      (∑ a, ∑ b, if a < b ∧ π b < π a then (u a + q a) * (u b + q b) else 0) +
        ∑ a, u a * (C + ∑ b, if b < a then q b else 0) := by
  have h1 : (∑ a, u (π.symm a) * (C + ∑ b, if b < a then q (π.symm b) else 0)) =
      ∑ a, u a * (C + ∑ b, if π b < π a then q b else 0) := by
    refine (Fintype.sum_equiv π _ _ fun a => ?_).symm
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun s => u a * (C + s)) (Fintype.sum_equiv π _ _ fun b => by
      rw [Equiv.symm_apply_apply])
  have h2 : (∑ a, ∑ b, if a < b ∧ π b < π a then q a * u b else 0) =
      ∑ a, ∑ b, if b < a ∧ π a < π b then u a * q b else 0 := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h3 : ∀ a b, (if π b < π a then u a * q b else 0) = (if b < a then u a * q b else 0) +
      (if a < b ∧ π b < π a then u a * q b else 0) +
        if b < a ∧ π a < π b then u a * q b else 0 := by
    intro a b
    rcases eq_or_ne a b with rfl | hab
    · simp
    have hab' : π a ≠ π b := fun h => hab (π.injective h)
    rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hab' with h' | h' <;>
      simp [h, h', h.not_gt, h'.not_gt, CharTwo.add_self_eq_zero]
  have h4 : ∀ a b, (if a < b ∧ π b < π a then (u a + q a) * (u b + q b) else 0) =
      (if a < b ∧ π b < π a then u a * u b else 0) +
        (if a < b ∧ π b < π a then u a * q b else 0) +
        ((if a < b ∧ π b < π a then q a * u b else 0) +
          if a < b ∧ π b < π a then q a * q b else 0) := by
    intro a b
    split_ifs
    · ring
    · simp
  rw [h1]
  simp only [h4, Finset.sum_add_distrib]
  rw [h2]
  simp only [mul_add, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_add_distrib, h3]
  ring

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

/-- **An integral with its fields in another order** is, up to a constant sign and the Koszul sign
of the parameters, that with the fields at their points. -/
theorem placedValue_permutation (oN : Manifold.Orientation (𝓡 n) N) (place : Fin k → Fin m)
    (γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ)
    (c : Fin k → WordKind ι) (π : Equiv.Perm (Fin k)) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    (((permutationExponent π fun a =>
        compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)).negOnePow : ℤˣ) : ℤ) *
      placedValue oN place γ (fun a => c (π.symm a)) (fun a => q (π.symm a))
        (fun a => β (π.symm a)) =
      (((permutationExponent π fun a =>
        compositeDegree n (c a).1 (c a).2.1.length).negOnePow : ℤˣ) : ℤ) *
        placedValue oN (place ∘ π) γ c q β := by
  have hw : ∀ (y : Fin m → N) (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m),
      (wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm ((place ∘ π) a) (β a).1 y⟩ : HomForm (PowerVector n m)))
          (fun r => (w r).2) : ℂ) =
      (((permutationExponent π fun a => (q a : ℤ)).negOnePow : ℤˣ) : ℤ) *
        (wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a =>
          (⟨q (π.symm a), pointForm (place a) (β (π.symm a)).1 y⟩ : HomForm (PowerVector n m)))
            (fun r => (w r).2) : ℂ) := by
    intro y w
    rw [wedgeValue_cons_ofFn_permutation _ _ π]
    simp only [comp_apply, Equiv.apply_symm_apply, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [placedValue, placedValue]
  simp only [hw]
  rw [configurationIntegral_mul_left]
  simp only [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg (fun s : ℤˣ => ((s : ℤ) : ℂ) * _) (negOnePow_eq_of_cast ?_)
  have h := sum_inversions_add π
    (fun a => (compositeDegree n (c a).1 (c a).2.1.length : ZMod 2) - (q a : ZMod 2))
    (fun a => (q a : ZMod 2)) ((m * n + d : ℕ) : ZMod 2)
  simp only [sub_add_cancel] at h
  simp only [permutationExponent, Finset.sum_filter]
  push_cast at h ⊢
  linear_combination h - (∑ a, ∑ b, if a < b ∧ π b < π a then (q a : ZMod 2) * q b else 0) *
    CharTwo.two_eq_zero (R := ZMod 2)

section Linear

variable (oN : Manifold.Orientation (𝓡 n) N) (place : Fin k → Fin m)
  {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ}
  (c : Fin k → WordKind ι) (q : Fin k → ℕ)
  (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) (a : Fin k)

/-- **An integral is additive in each field.** -/
theorem placedValue_update_add (hγ : IsLogForm γ)
    (α α' : KindForms n N aPart ((c a).inDegree (q a))) :
    placedValue oN place γ c q (update β a (α + α')) =
      placedValue oN place γ c q (update β a α) + placedValue oN place γ c q (update β a α') := by
  rw [placedValue, placedValue, placedValue, ← mul_add, ← configurationIntegral_add
    (isConfigurationIntegrable_placed place hγ (fun a => (c a).inDegree (q a)) _)
    (isConfigurationIntegrable_placed place hγ (fun a => (c a).inDegree (q a)) _)]
  refine congrArg (_ * ·) (congrArg _ (funext fun _ => funext fun y => funext fun w => ?_))
  obtain ⟨pre, post, h⟩ := Kernel.exists_ofFn_update_eq
    (fun b (α : KindForms n N aPart ((c b).inDegree (q b))) =>
      (⟨q b, pointForm (place b) α.1 y⟩ : HomForm (PowerVector n m))) β a
  rw [← Complex.ofReal_add, Complex.ofReal_inj, h, h, h]
  exact wedgeValue_add (⟨d, γ y⟩ :: pre) post (pointForm (place a) α.1 y)
    (pointForm (place a) α'.1 y) _

/-- **An integral is homogeneous in each field.** -/
theorem placedValue_update_smul (s : ℝ) (α : KindForms n N aPart ((c a).inDegree (q a))) :
    placedValue oN place γ c q (update β a (s • α)) =
      s * placedValue oN place γ c q (update β a α) := by
  rw [placedValue, placedValue, mul_left_comm]
  refine congrArg (_ * ·) ((congrArg _ (funext fun _ => funext fun y => funext fun w => ?_)).trans
    (configurationIntegral_mul_left _ oN _ _))
  obtain ⟨pre, post, h⟩ := Kernel.exists_ofFn_update_eq
    (fun b (α : KindForms n N aPart ((c b).inDegree (q b))) =>
      (⟨q b, pointForm (place b) α.1 y⟩ : HomForm (PowerVector n m))) β a
  rw [← Complex.ofReal_mul, Complex.ofReal_inj, h, h]
  exact wedgeValue_smul (⟨d, γ y⟩ :: pre) post s (pointForm (place a) α.1 y) _

end Linear

end FieldTheoryResults.BVBFV

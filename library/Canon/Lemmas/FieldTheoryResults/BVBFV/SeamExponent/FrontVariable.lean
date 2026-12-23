/-
A variable in front of a sum with marked variables, as a function of fields on a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Residual
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.SlotSeries

/-!
# A variable in front of a sum with marked variables

A variable in front of a sum over graphs is single or meets one of the others.  Among these are
fields on a seam, which only a residual coordinate meets: in such a graph the field is integrated
against the restriction of the representative of the coordinate to the seam.

## Main definitions

* `BVBFV.residualOnSeam`: this restriction.

## Main results

* `BVBFV.markedSum_append_cons`
* `BVBFV.fieldSeries_markedSum_cons_residual`
* `BVBFV.fieldSeries_markedSum_cons_field`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Function Set Module
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section GaugeData

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {D : GaugeData n M N} {V : Interaction n M ι}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **A variable behind others**: it is single, or meets one before or one behind it. -/
theorem markedSum_append_cons (hn : n ≠ 0) (hdeg : ∀ r, D.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V D oM oN) (Y l a : List (D.variables ι).Point)
    (x : (D.variables ι).Point) :
    markedSum oM oN V Y (l ++ x :: a) =
      koszulSign StateRing ((D.variables ι).listDegree l) ((D.variables ι).degree x.1) *
          markedSum oM oN V (Y ++ [x]) (l ++ a) +
        (∑ j : Fin l.length, koszulSign StateRing
            ((D.variables ι).listDegree l) ((D.variables ι).degree x.1) *
          (koszulSign StateRing
            ((D.variables ι).listDegree (l.take j)) ((D.variables ι).degree (l.get j).1) *
              (leafPairing oN x (l.get j) * markedSum oM oN V Y (l.eraseIdx j ++ a)))) +
        ∑ j : Fin a.length, koszulSign StateRing
            ((D.variables ι).listDegree (a.take j)) ((D.variables ι).degree (a.get j).1) *
          (leafPairing oN x (a.get j) * markedSum oM oN V Y (l ++ a.eraseIdx j)) := by
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [coeff_markedSum_expand hn hdeg hconv, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [map_add, map_sum, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, coeff_koszulSign_mul_stateRing,
    leafPairing_eq_constantCoefficient, coeff_constantCoefficient_mul_stateRing, sub_neg_eq_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  have hp := signParity_mul_leafValue (oN := oN) hdeg ((D.variables ι).listDegree l) x (a.get j)
  rw [mul_add, signParity_add] at hp
  rw [add_mul, signParity_add]
  conv_rhs => rw [← hp]
  ring

end GaugeData

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} (G : BoundaryGluing M₂ M₁ M) (W : ResidualSpace M₂)
  {ι : Type}

/-- The restriction to the seam of a multiple of a representative of a residual field. -/
def residualOnSeam (s : W.Res) (v : ℝ) :
    (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (W.deg s)]→L[ℝ] ℝ :=
  pullback (𝓡 n) (𝓡 n) G.seam₁ (pullback (𝓡 n) (𝓡∂ (n + 1)) M₂.incl (v • (W.chi s).1))

/-- It is smooth. -/
theorem isSmoothForm_residualOnSeam (s : W.Res) (v : ℝ) :
    IsSmoothForm (𝓡 n) (residualOnSeam G W s v) :=
  (((W.chi s).2.1.const_smul v).pullback M₂.smooth_incl).pullback G.seam₁_spec.1

variable {G W}

open Classical in
/-- **The component of a residual coordinate and a field on the seam.** -/
theorem leafPairing_residual_field (inA : Bool) (i₀ i : ι) (s : W.Res) (v : ℝ) {q : ℕ}
    (β : sideForms n M₂.N M₂.aPartᶜ q) (hβ : ∀ z ∉ range G.seam₁, β.1 z = 0) :
    leafPairing M₂.boundaryOrientation (⟨Sum.inl (inA, i₀, s), v⟩ : (W.gaugeData.variables ι).Point)
        ⟨Sum.inr (false, ⟨[i], List.cons_ne_nil _ _⟩, q), β⟩ =
      if inA = true ∧ i = i₀ then constantCoefficient
        (signParity ((1 - (W.deg s : ℤ)) * ((n : ℤ) - 1) + n) * Complex.I *
          ((Manifold.integral (𝓡 n) G.seamOrientation (wedgeForms
            (pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) (residualOnSeam G W s v)) : ℝ) : ℂ)) (-1)
      else 0 := by
  refine (zero_add _).trans ?_
  refine (congrArg (_ * ·) (frontPairing_fieldB (gd := W.gaugeData) i β inA i₀ s v)).trans ?_
  by_cases h : inA = true ∧ i = i₀
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul]
    refine (smul_constantCoefficient _ _ _).trans (congrArg (constantCoefficient · (-1)) ?_)
    rw [show Manifold.integral (𝓡 n) M₂.boundaryOrientation (wedgeForms β.1
        (pullback (𝓡 n) (𝓡∂ (n + 1)) W.gaugeData.incl (v • W.gaugeData.chi s))) = _ from
      integral_seam₁ G ⟨β.1, β.2.1, hβ⟩ ((W.chi s).2.1.const_smul v)]
    show signParity ((1 - (W.deg s : ℤ)) * (compositeDegree n false 1 - (q : ℤ))) *
      (signParity ((q : ℤ) * (1 - (W.deg s : ℤ))) * ((-1) ^ n * Complex.I) * _) = _
    rw [← signParity_natCast, show compositeDegree n false 1 = (n : ℤ) - 1 by
      simp [compositeDegree], ← mul_assoc, ← mul_assoc, ← mul_assoc, ← signParity_add,
      ← signParity_add]
    exact congrArg (fun c => signParity c * _ * _) (by ring)
  · rw [if_neg fun h' => h ⟨h'.1, h'.2.symm⟩, if_neg h, mul_zero]

/-- The sign of a field on the seam that meets a residual coordinate. -/
theorem signParity_residual_field {k p : ℕ} (r : Fin (k + 1)) (q : Fin (k + 1) → Fin (n + 1))
    (h : (q r : ℕ) + p = n) :
    signParity ((∑ j, ((n : ℤ) - 1 - (q j : ℕ))) * (1 - (p : ℤ)) +
        (∑ j, if j < r then (n : ℤ) - 1 - (q j : ℕ) else 0) * ((n : ℤ) - 1 - (q r : ℕ)) +
        ((1 - (p : ℤ)) * ((n : ℤ) - 1) + n)) =
      signParity ((1 - (p : ℤ)) * n + n + (1 - (p : ℤ)) * laterParity r q) := by
  refine signParity_congr ?_
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hq : ((q r : ℕ) : ZMod 2) = n - p := by
    have h' := congrArg (Nat.cast : ℕ → ZMod 2) h
    push_cast at h'
    linear_combination h'
  rw [Fin.sum_univ_succAbove (fun j => (n : ℤ) - 1 - (q j : ℕ)) r, sum_ite_lt_eq_sum_succAbove r,
    laterParity]
  push_cast [apply_ite (Int.cast : ℤ → ZMod 2), hq]
  rw [show (∑ j : Fin k, ((n : ZMod 2) - 1 - (q (r.succAbove j) : ℕ))) =
      (∑ j : Fin k, if r ≤ j.castSucc then 0 else (n : ZMod 2) - 1 - (q (r.succAbove j) : ℕ)) +
        ∑ j : Fin k, if r ≤ j.castSucc then (seamParity n (q (r.succAbove j)) : ZMod 2) else 0 by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [seamParity]
      push_cast
      linear_combination (- 1 - ((q (r.succAbove j) : ℕ) : ZMod 2)) * h2
    · simp]
  generalize (∑ j : Fin k, if r ≤ j.castSucc then (0 : ZMod 2) else
    (n : ZMod 2) - 1 - (q (r.succAbove j) : ℕ)) = A
  generalize (∑ j : Fin k, if r ≤ j.castSucc then (seamParity n (q (r.succAbove j)) : ZMod 2)
    else 0) = B
  generalize (n : ZMod 2) = n'
  generalize (p : ZMod 2) = p'
  revert A B n' p'
  decide

/-- A sum over the positions of a family. -/
theorem sum_positions_ofFn {α A : Type*} [AddCommMonoid A] {k : ℕ} (f : Fin (k + 1) → α)
    (F : List α → α → List α → A) :
    ∑ j : Fin (List.ofFn f).length,
        F ((List.ofFn f).take j) ((List.ofFn f).get j) ((List.ofFn f).eraseIdx j) =
      ∑ r : Fin (k + 1), F ((List.ofFn f).take r) (f r) (List.ofFn (f ∘ r.succAbove)) := by
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun j => ?_
  rw [← eraseIdx_ofFn, List.get_ofFn]
  rfl

section Series

variable {k : ℕ} {P : PolarisedManifold n} {U : ResidualSpace P} {V : Interaction n P.M ι}

/-- The sign of a variable that passes fields on one side. -/
theorem koszulSign_sideVariables (b : ℤ) (inA : Bool) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (q r)) :
    koszulSign StateRing ((U.gaugeData.variables ι).listDegree (sideVariables U.deg inA i β)) b =
      koszulSign StateRing b
        (∑ r, bif inA then 1 + ((q r : ℕ) : ℤ) else 1 + n + ((q r : ℕ) : ℤ)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [koszulSign_comm, koszulSign, koszulSign]
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : StateRing)) (negOnePow_congr_cast ?_)
  rw [Int.cast_mul, Int.cast_mul, GradedSpace.listDegree, sideVariables, List.map_ofFn,
    List.sum_ofFn, Int.cast_sum, Int.cast_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun r _ => ?_)
  show ((compositeDegree n inA 1 - ((q r : ℕ) : ℤ) : ℤ) : ZMod 2) = _
  cases inA <;> simp only [compositeDegree, cond_true, cond_false] <;> push_cast
  · linear_combination (-1 - ((q r : ℕ) : ZMod 2)) * h2
  · linear_combination (- ((q r : ℕ) : ZMod 2)) * h2

/-- **A boundary field in front of a sum with marked variables**: it is single, or meets a residual
coordinate. -/
theorem fieldSeries_markedSum_cons_field (hn : n ≠ 0) (inA : Bool)
    (Y a : List (U.gaugeData.variables ι).Point) {x : (U.gaugeData.variables ι).Point}
    (hx : isResidualVariable x = false) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (q r)) :
    fieldSeries inA (markedSum (G := U.gaugeData) P.orientation P.boundaryOrientation V Y)
        (x :: a) k i q β =
      koszulSign StateRing ((U.gaugeData.variables ι).degree x.1)
          (∑ r, bif inA then 1 + ((q r : ℕ) : ℤ) else 1 + n + ((q r : ℕ) : ℤ)) *
          fieldSeries inA (markedSum (G := U.gaugeData) P.orientation P.boundaryOrientation V
            (Y ++ [x])) a k i q β +
        ∑ j : Fin a.length, koszulSign StateRing ((U.gaugeData.variables ι).listDegree (a.take j))
            ((U.gaugeData.variables ι).degree (a.get j).1) *
          (leafPairing P.boundaryOrientation x (a.get j) *
            fieldSeries inA (markedSum (G := U.gaugeData) P.orientation P.boundaryOrientation V Y)
              (a.eraseIdx j) k i q β) := by
  refine (markedSum_append_cons hn U.deg_le (feynmanStateConverges U V) Y
    (sideVariables U.deg inA i β) a x).trans (congrArg₂ (· + ·) ((congrArg₂ (· + ·)
      (congrArg (· * _) (koszulSign_sideVariables _ inA i q β))
        (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)) rfl)
  have h : ∀ z ∈ sideVariables U.deg inA i β, isResidualVariable (G := U.gaugeData) z = false :=
    List.forall_mem_ofFn_iff.2 fun r => rfl
  rw [leafPairing_eq_zero_of_alike (hx.trans (h _ (List.get_mem _ j)).symm), zero_mul, mul_zero,
    mul_zero]

end Series

/-- **A residual coordinate in front of a sum with marked variables**: it is single, or meets a
field on the seam, or meets another variable. -/
theorem fieldSeries_markedSum_cons_residual [DecidableEq ι] {k : ℕ} {V : Interaction n M₂.M ι}
    (hn : n ≠ 0) (Y a : List (W.gaugeData.variables ι).Point) (inA : Bool) (i₀ : ι) (s : W.Res)
    (v : ℝ) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (β : ∀ r, sideForms n M₂.N M₂.aPartᶜ (q r)) (hβ : ∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) :
    fieldSeries false (markedSum (G := W.gaugeData) M₂.orientation M₂.boundaryOrientation V Y)
        ((⟨Sum.inl (inA, i₀, s), v⟩ : (W.gaugeData.variables ι).Point) :: a) k i q β =
      koszulSign StateRing ((W.gaugeData.variables ι).degree (Sum.inl (inA, i₀, s)))
          (∑ r, (1 + n + ((q r : ℕ) : ℤ))) *
          fieldSeries false (markedSum (G := W.gaugeData) M₂.orientation M₂.boundaryOrientation V
            (Y ++ [(⟨Sum.inl (inA, i₀, s), v⟩ : (W.gaugeData.variables ι).Point)])) a k i q β +
        (if inA then slotSeries i₀ (residualOnSeam G W s v) (fieldSeries false (markedSum
          (G := W.gaugeData) M₂.orientation M₂.boundaryOrientation V Y) a) k i q β else 0) +
        ∑ j : Fin a.length, koszulSign StateRing ((W.gaugeData.variables ι).listDegree (a.take j))
            ((W.gaugeData.variables ι).degree (a.get j).1) *
          (leafPairing M₂.boundaryOrientation
              (⟨Sum.inl (inA, i₀, s), v⟩ : (W.gaugeData.variables ι).Point) (a.get j) *
            fieldSeries false (markedSum (G := W.gaugeData) M₂.orientation M₂.boundaryOrientation V
              Y) (a.eraseIdx j) k i q β) := by
  refine (markedSum_append_cons hn W.deg_le (feynmanStateConverges W V) Y
    (sideVariables W.deg false i β) a _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg (· * _) (koszulSign_sideVariables _ false i q β)) ?_) rfl)
  cases k with
  | zero => exact (Finset.univ_eq_empty (α := Fin 0) ▸ Finset.sum_empty).trans (ite_self _).symm
  | succ k =>
    refine (sum_positions_ofFn (fun r =>
      (⟨Sum.inr (false, ⟨[i r], List.cons_ne_nil _ _⟩, q r), β r⟩ :
        (W.gaugeData.variables ι).Point)) fun p z l => koszulSign StateRing
        ((W.gaugeData.variables ι).listDegree (sideVariables W.deg false i β))
          ((W.gaugeData.variables ι).degree (Sum.inl (inA, i₀, s))) *
        (koszulSign StateRing ((W.gaugeData.variables ι).listDegree p)
          ((W.gaugeData.variables ι).degree z.1) *
            (leafPairing M₂.boundaryOrientation
              (⟨Sum.inl (inA, i₀, s), v⟩ : (W.gaugeData.variables ι).Point) z *
              markedSum M₂.orientation M₂.boundaryOrientation V Y (l ++ a)))).trans ?_
    cases inA
    · exact Finset.sum_eq_zero fun r _ => by
        rw [leafPairing_residual_field false i₀ (i r) s v (β r) (hβ r), if_neg (by simp), zero_mul,
          mul_zero, mul_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [leafPairing_residual_field true i₀ (i r) s v (β r) (hβ r)]
    by_cases hr : i r = i₀
    swap
    · rw [if_neg fun h => hr h.2, if_neg hr, zero_mul, mul_zero, mul_zero]
    have hd : ∀ j, (W.gaugeData.variables ι).degree (Sum.inr (false, ⟨[i j], List.cons_ne_nil _ _⟩,
        (q j : ℕ))) = (n : ℤ) - 1 - (q j : ℕ) := fun j => by
      show compositeDegree n false 1 - ((q j : ℕ) : ℤ) = _
      simp [compositeDegree]
    have hm : ∀ (b c b' c' : ℤ) (z : ℂ) (F : StateRing), koszulSign StateRing b c *
        (koszulSign StateRing b' c' * (constantCoefficient z (-1) * F)) =
          constantCoefficient (signParity (b * c + b' * c') * z) (-1) * F := fun b c b' c' z F => by
      rw [← mul_assoc (koszulSign _ b' c'), FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul b',
        smul_constantCoefficient, ← mul_assoc, FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul,
        smul_constantCoefficient, ← mul_assoc, ← signParity_add]
    rw [if_pos ⟨rfl, hr⟩, if_pos hr]
    refine (hm _ _ _ _ _ _).trans (congrArg (fun z => constantCoefficient z (-1) * _) ?_)
    by_cases hq : (q r : ℕ) + W.deg s = n
    swap
    · rw [slotNumber, Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; exact hq)]
      simp
    rw [slotNumber, ← signParity_residual_field r q hq, ← mul_assoc, ← mul_assoc, ← signParity_add]
    refine congrArg (fun c => signParity (c + _) * _ * _) (congrArg₂ (· + ·)
      (congrArg₂ (· * ·) ?_ rfl) (congrArg₂ (· * ·) ?_ (hd r)))
    · rw [sideVariables, GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun j _ => hd j
    · exact (listDegree_take_ofFn _ r).trans (Finset.sum_congr rfl fun j _ => by rw [← hd j])

end BVBFV

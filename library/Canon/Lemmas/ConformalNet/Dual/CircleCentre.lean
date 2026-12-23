/-
Operators that commute with both halves of a vacuum circle of a finite net.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCommutant
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.ConformalNet.Dual.CircleCorner
import Canon.Lemmas.ConformalNet.FiniteSummands

/-!
# What commutes with both halves of a vacuum circle

On the vacuum circle of a finite net an operator that commutes with both halves is constant on
each summand, so it commutes with whatever commutes with the projections of the summands.

## Main results

* `ConformalNet.Net.CircleRep.commute_of_commute_split`: commuting with an arc and its complement
  is commuting with the two halves.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net.CircleRep

variable {A : Net} {C : CircleRep A}

/-- For an irreducible summand an operator commuting with both halves is a scalar on its range. -/
theorem IsVacuum.exists_mul_projAct_eq (hC : C.IsVacuum) (P : CentralFamily A)
    (hirr : P.summand.IsIrreducible) {T : C.space →L[ℂ] C.space}
    (hu : ∀ x, Commute T (C.act upperHalf upperHalf_length x))
    (hl : ∀ x, Commute T (C.act lowerHalf lowerHalf_length x)) :
    ∃ c : ℂ, T * C.projAct P = c • C.projAct P := by
  have hTP : Commute (C.projAct P) T := (hu _).symm
  have hmem : ∀ v : fixedSpace (C.projAct P), T v.1 ∈ fixedSpace (C.projAct P) := fun v =>
    (mem_fixedSpace _).2 ((DFunLike.congr_fun hTP.eq v.1).trans
      (congrArg T ((mem_fixedSpace _).1 v.2)))
  let T' : (C.corner P).space →L[ℂ] (C.corner P).space :=
    (T ∘L (fixedSpace (C.projAct P)).subtypeL).codRestrict _ hmem
  obtain ⟨c, hc⟩ := (hC.corner P).exists_eq_smul_one hirr T'
    (fun y => ContinuousLinearMap.ext fun v => Subtype.ext
      (DFunLike.congr_fun (hu (P.extend upperHalf y)).eq v.1))
    (fun y => ContinuousLinearMap.ext fun v => Subtype.ext
      (DFunLike.congr_fun (hl (P.extend lowerHalf y)).eq v.1))
  refine ⟨c, ContinuousLinearMap.ext fun v => ?_⟩
  have hv : C.projAct P v ∈ fixedSpace (C.projAct P) := (mem_fixedSpace _).2 (by
    rw [← mul_apply_eq_comp, (C.isStarProjection_projAct P).isIdempotentElem.eq])
  exact congrArg Subtype.val (DFunLike.congr_fun hc ⟨_, hv⟩)

/-- An operator that commutes with both halves commutes with what commutes with the blocks of
irreducible summands of sum one. -/
theorem IsVacuum.commute_of_centralFamily (hC : C.IsVacuum) {n : ℕ} (P : Fin n → CentralFamily A)
    (hirr : ∀ i, (P i).summand.IsIrreducible) (hone : ∑ i, C.projAct (P i) = 1)
    {T : C.space →L[ℂ] C.space} (hu : ∀ x, Commute T (C.act upperHalf upperHalf_length x))
    (hl : ∀ x, Commute T (C.act lowerHalf lowerHalf_length x)) {b : C.space →L[ℂ] C.space}
    (hb : ∀ i, Commute (C.projAct (P i)) b) : Commute T b := by
  choose c hc using fun i => hC.exists_mul_projAct_eq (P i) (hirr i) hu hl
  have hT : T = ∑ i, c i • C.projAct (P i) := by
    rw [← Finset.sum_congr rfl fun i _ => hc i, ← Finset.mul_sum, hone, mul_one]
  rw [hT]
  exact Commute.sum_left _ _ _ fun i _ => (hb i).smul_left _

/-- An operator that commutes with an arc inside the upper half and with its complement commutes
with both halves. -/
theorem commute_of_commute_split (hA : A.IsConformal) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (h₁ : a - -a < 4) (h₂ : 4 - a - a < 4) {T : C.space →L[ℂ] C.space}
    (hJ : ∀ x, Commute T (C.act ⟨-a, a, by linarith⟩ h₁ x))
    (hK : ∀ x, Commute T (C.act ⟨a, 4 - a, by linarith⟩ h₂ x)) :
    (∀ x, Commute T (C.act upperHalf upperHalf_length x)) ∧
      ∀ x, Commute T (C.act lowerHalf lowerHalf_length x) := by
  let K : Interval := ⟨a, 4 - a, by linarith⟩
  have hKle : ∀ {L : Interval} (hL : L.hi - L.lo < 4) (e₁ : a ≤ L.lo) (e₂ : L.hi ≤ 4 - a) x,
      Commute T (C.act L hL x) := fun {L} hL e₁ e₂ x => by
    rw [← C.act_incl hL (K := K) h₂ (Interval.Emb.incl e₁ e₂) (fun _ => rfl) x]
    exact hK _
  refine ⟨?_, hKle lowerHalf_length ha₁.le (show (3 : ℝ) ≤ 4 - a by linarith)⟩
  let L : Interval := ⟨-1, a, by linarith⟩
  have hL : L.hi - L.lo < 4 := by show a - -1 < 4; linarith
  refine commute_act_of_halves hA upperHalf upperHalf_length (m := a)
    (show (-1 : ℝ) < a by linarith) (show a < (1 : ℝ) from ha₁) hL (by show 1 - a < 4; linarith)
    (commute_act_of_halves hA L hL (m := -a) (show (-1 : ℝ) < -a by linarith)
      (show -a < a by linarith) (by show -a - -1 < 4; linarith) h₁ (fun x => ?_) hJ)
    (hKle _ le_rfl (show (1 : ℝ) ≤ 4 - a by linarith))
  -- the part before the arc is a translate of one in the complement
  let P₀ : Interval := L.initial (show L.lo < -a by show (-1 : ℝ) < -a; linarith)
  have hP₀ : (P₀.shifted 4).hi - (P₀.shifted 4).lo < 4 := by
    show -a + 4 - (-1 + 4) < 4
    linarith
  refine (C.act_translate _ hP₀ (P₀.toShifted 4) (fun _ => rfl) x).symm ▸ ?_
  exact hKle hP₀ (show a ≤ -1 + 4 by linarith) (show -a + 4 ≤ 4 - a by linarith) _

end Net.CircleRep

end ConformalNet

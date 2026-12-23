/-
The maps of a fusion of defects, with the colours exchanged.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.Exchanged

/-!
# The maps of an exchanged fusion

With the colours exchanged the second defect of a fusion comes first. Its continued white part is
the old continued black part; the continued black part is the old continued white part up to an
inclusion.

## Main definitions

* `ConformalNet.BiInterval.rightPartExchanged`: that inclusion.

## Main results

* `ConformalNet.BiInterval.IsLeftContinuation.exchanged`,
  `ConformalNet.BiInterval.IsRightContinuation.exists_exchanged`: continuations are exchanged.
* `ConformalNet.BicolouredNet.bijective_map_rightPartExchanged`: the inclusion gives a bijection.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BiInterval

variable {I J : BiInterval}

/-- A continued black part, seen as a continued white part. -/
def rightPartExchanged (I : BiInterval) : Emb I.rightPart.exchanged I.exchanged.leftPart :=
  Emb.incl (show -I.hi ≤ -I.hi from le_rfl)
    (show - -(1 / 3 : ℝ) ≤ 1 / 3 by norm_num)

/-- It keeps the orientation. -/
theorem isPreserving_rightPartExchanged (I : BiInterval) :
    I.rightPartExchanged.IsPreserving := rfl

/-- A continued white part, seen as a continued black part. -/
def rightPartExchangedInv (I : BiInterval) : Emb I.exchanged.leftPart I.rightPart.exchanged :=
  Emb.incl (show -I.hi ≤ -I.hi from le_rfl)
    (show (1 / 3 : ℝ) ≤ - -(1 / 3) by norm_num)

/-- A left continuation becomes a right one. -/
theorem IsLeftContinuation.exchanged {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') :
    IsRightContinuation f.exchanged
      (f'.exchanged : Emb I.exchanged.rightPart J.exchanged.rightPart) := fun x' => by
  have hx' : -(x' : ℝ) ∈ I.leftPart.toInterval.carrier := Interval.neg_mem_of_reverse x'.2
  refine ⟨fun hle => ?_, fun x hx hpos => ?_⟩
  · show -(f'.toFun ⟨-(x' : ℝ), hx'⟩ : ℝ) = x'
    rw [(h ⟨_, hx'⟩).1 (neg_nonneg.2 hle), neg_neg]
  · exact congrArg Neg.neg ((h ⟨_, hx'⟩).2 ⟨-(x : ℝ), Interval.neg_mem_of_reverse x.2⟩
      (congrArg Neg.neg hx) (neg_nonpos.2 hpos))

/-- A right continuation becomes a left one. -/
theorem IsRightContinuation.exists_exchanged {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') :
    ∃ g : Emb I.exchanged.leftPart J.exchanged.leftPart, IsLeftContinuation f.exchanged g ∧
      g.comp I.rightPartExchanged = J.rightPartExchanged.comp f'.exchanged := by
  refine ⟨J.rightPartExchanged.comp (f'.exchanged.comp I.rightPartExchangedInv), fun x' => ?_,
    Emb.ext (funext fun _ => Subtype.ext rfl)⟩
  have hx' : -(x' : ℝ) ∈ I.rightPart.toInterval.carrier :=
    Interval.neg_mem_of_reverse (I.rightPartExchangedInv.toFun x').2
  refine ⟨fun hle => ?_, fun x hx hneg => ?_⟩
  · show -(f'.toFun ⟨-(x' : ℝ), hx'⟩ : ℝ) = x'
    rw [(h ⟨_, hx'⟩).1 (neg_nonpos.2 hle), neg_neg]
  · exact congrArg Neg.neg ((h ⟨_, hx'⟩).2 ⟨-(x : ℝ), Interval.neg_mem_of_reverse x.2⟩
      (congrArg Neg.neg hx) (neg_nonneg.2 hneg))

end BiInterval

variable {A B : Net}

/-- The inclusion gives a bijection. -/
theorem BicolouredNet.bijective_map_rightPartExchanged (D : BicolouredNet A B) (I : BiInterval) :
    Function.Bijective (D.map I.rightPartExchanged) := by
  refine Function.bijective_iff_has_inverse.2 ⟨D.map I.rightPartExchangedInv,
    fun x => ?_, fun x => ?_⟩ <;> exact (D.map_comp _ _ x).symm.trans (D.map_id _ x)

end ConformalNet

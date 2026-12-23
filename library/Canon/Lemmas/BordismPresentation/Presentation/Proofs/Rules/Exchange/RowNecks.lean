/-
The necks of a standard component as parametrised loops.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Neck

/-!
# The necks of a row of handles

A row of `k` handles has `k + 1` necks: its incoming end and the incoming ends of the rows of its
last handles.  As loops in the standard component they parametrise `componentNeck`.

## Main definitions

* `BordismPresentation.StandardPiece.rowNeck`: the necks of a row.
* `BordismPresentation.StandardPiece.componentNeckLoop`: the necks of a component.

## Main results

* `range_componentNeckLoop`: the loops go around the necks.
* `suffixPiece_rowNeck`: the necks of the last handles are necks of the whole row.
* `rowNeck_castSucc`: the incoming end of a handle is the neck before it.
-/

open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Model

variable (J : BuildInput)

/-- The neck of a row of `k` handles before the handle `j`, and its end for `j = k`. -/
def rowNeck : ∀ k, Fin (k + 1) → circle.carrier → (handlesValue J k).carrier
  | 0 => fun _ w => (handlesValue J 0).inCollar (halfLineMk 0, w)
  | k + 1 => Fin.cases (fun w => (handlesValue J (k + 1)).inCollar (halfLineMk 0, w))
      fun j => glueR (handleBordism J) (handlesValue J k) ∘ rowNeck k j

/-- The neck of a standard component with `k` handles after the first `j` of them. -/
def componentNeckLoop (k : ℕ) (j : Fin (k + 1)) : circle.carrier →
    (valueBordism (fun _ => J.data.obj) (dataHom J.data)
      (closedComponentSentence.{0} k)).carrier :=
  glueR J.unit _ ∘ glueL (handlesValue J k) (BordismB.reverse J.unit) ∘ rowNeck J k j

variable {J}

/-- The first neck is the incoming end of the row. -/
theorem rowNeck_zero : ∀ (k : ℕ) (w : circle.carrier),
    rowNeck J k 0 w = (handlesValue J k).inCollar (halfLineMk 0, w)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- The start of the last handles of a row is one of its necks. -/
theorem suffixPiece_inCollar : ∀ (j l : ℕ) (w : circle.carrier),
    suffixPiece J j l ((handlesValue J l).inCollar (halfLineMk 0, w)) =
      rowNeck J (l + j) ⟨j, by omega⟩ w
  | 0, l, w => (rowNeck_zero l w).symm
  | j + 1, l, w =>
    congrArg (glueR (handleBordism J) (handlesValue J (l + j))) (suffixPiece_inCollar j l w)

/-- **The loops go around the necks.** -/
theorem range_componentNeckLoop (a b : ℕ) :
    range (componentNeckLoop J (b + a) ⟨a, by omega⟩) = componentNeck J a b :=
  congrArg range (funext fun w => congrArg (fun v => glueR J.unit _ (glueL _ _ v))
    (suffixPiece_inCollar a b w).symm)

/-- The necks of the last handles of a row are necks of the row. -/
theorem suffixPiece_rowNeck : ∀ (a b j : ℕ) (hj : j < b + 1) (w : circle.carrier),
    suffixPiece J a b (rowNeck J b ⟨j, hj⟩ w) = rowNeck J (b + a) ⟨j + a, by omega⟩ w
  | 0, _, _, _, _ => rfl
  | a + 1, b, j, hj, w =>
    congrArg (glueR (handleBordism J) (handlesValue J (b + a))) (suffixPiece_rowNeck a b j hj w)

/-- The incoming end of a handle is the neck before it. -/
theorem rowNeck_castSucc : ∀ (k : ℕ) (i : Fin k) (w : circle.carrier),
    rowNeck J k i.castSucc w =
      handlesPiece J k i ((handleBordism J).inCollar (halfLineMk 0, w))
  | 0, i, _ => i.elim0
  | k + 1, i, w => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (glueR _ _) (rowNeck_castSucc k i w)

/-- The necks are continuous. -/
theorem continuous_rowNeck : ∀ (k : ℕ) (j : Fin (k + 1)), Continuous (rowNeck J k j)
  | 0, _ => (handlesValue J 0).isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  | k + 1, j => by
    induction j using Fin.cases with
    | zero =>
      exact (handlesValue J (k + 1)).isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)
    | succ j =>
      exact (isGluing_glueL_glueR _ _).continuous_right.comp (continuous_rowNeck k j)

end BordismPresentation.StandardPiece

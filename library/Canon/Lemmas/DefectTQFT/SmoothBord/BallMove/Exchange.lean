/-
Exchanging a ball in a decorated bordism.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Category
import Canon.Lemmas.OrientedStratified.Labelled.Cut
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Exchange of balls

A monoidal functor that takes one value on two balls with the same boundary does not see the
difference when one of them is replaced by the other in a bordism.

## Main results

* `DefectTQFT.DecoratedBord.toHom_eq_of_isCut`: the morphism of a bordism that contains a ball.
* `DefectTQFT.DecoratedBord.map_toHom_eq_of_isCut`: the exchange.
-/

open CategoryTheory MonoidalCategory OrientedStratified

noncomputable section

universe u v w

namespace DefectTQFT.DecoratedBord

open DecoratedClosed

variable {n : ℕ} {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}
  {M N S : DecoratedClosed F} {W W' : DecoratedBord M N} {B B' : DecoratedBord (empty F) S}
  {U : DecoratedBord (M.sum S) N}

/-- A bordism that contains the part `B` is the composite of `B` and the rest. -/
theorem toHom_eq_of_isCut {i : B.carrier → W.carrier} {j : U.carrier → W.carrier}
    {c : S.carrier × ℝ → W.carrier}
    (h : LabelledBord.IsCut W.toLabelledBord B.toLabelledBord U.toLabelledBord i j c) :
    W.toHom = ((ρ_ M).inv ≫ M ◁ B.toHom) ≫ U.toHom :=
  Quotient.sound (LabelledBord.equiv_equivalence.symm (LabelledBord.equiv_equivalence.trans
    (LabelledBord.comp_congr (LabelledBord.ofHomeo_comp _ _ _)
      (LabelledBord.equiv_equivalence.refl _)) h.equiv))

/-- **Exchange**: a monoidal functor that takes one value on two parts with the same boundary takes
one value on two bordisms that differ only there. -/
theorem map_toHom_eq_of_isCut {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {Z : DecoratedClosed F ⥤ C} [Z.Monoidal] {i : B.carrier → W.carrier} {j : U.carrier → W.carrier}
    {c : S.carrier × ℝ → W.carrier}
    (h : LabelledBord.IsCut W.toLabelledBord B.toLabelledBord U.toLabelledBord i j c)
    {i' : B'.carrier → W'.carrier} {j' : U.carrier → W'.carrier} {c' : S.carrier × ℝ → W'.carrier}
    (h' : LabelledBord.IsCut W'.toLabelledBord B'.toLabelledBord U.toLabelledBord i' j' c')
    (hB : Z.map B.toHom = Z.map B'.toHom) : Z.map W.toHom = Z.map W'.toHom := by
  rw [toHom_eq_of_isCut h, toHom_eq_of_isCut h', Z.map_comp, Z.map_comp, Z.map_comp, Z.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft, hB]

end DefectTQFT.DecoratedBord

end

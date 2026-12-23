import Canon.CobordismSingularities.Collar.Proofs.AttachLabels
import Canon.CobordismSingularities.Proofs.Assembly.SumSquares

/-!
# The square of the collar parts

Let `U` be a part of a diagram, `V x` a part for each label, any two meeting inside `U`, and let
the union of all these be an equivalence into a larger part `W`.  When, label by label, a map
`A x ⟶ B x` is a model of the inclusion of `U ⊓ V x` in `V x`, up to a cocartesian square, the
square of the disjoint unions of the models, `U` and `W` is cocartesian.

For a link that is not empty the maps of the models are equivalences; for an empty link only the
square is cocartesian, the models forgetting the bordism off the stratum.

## Main results

* `CobordismSingularities.Excision.isCocartesianFor_models`: the square in `U` and `W`.
* `CobordismSingularities.Excision.isCocartesianFor_models_of_isEquivFor`: models by equivalences.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open Collar (attached le_attached partsTop partsBottom partsLeft)

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {F : Diagram N} {ι : Type}
  {U W : Sub F} {V : ι → Sub F} {A B : ι → Diagram N} {l : ∀ x, A x ⟶ B x}
  {p : ∀ x, A x ⟶ (Sub.inter U (V x)).toDiagram} {q : ∀ x, B x ⟶ (V x).toDiagram}

variable (hC : IsTarget C) (hmeet : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U)
  (hW : attached U V ≤ W) (he : IsEquivFor C (Sub.homOfLE hW))
  (w : ∀ x, p x ≫ Sub.homOfLE (Sub.inter_le_right U (V x)) = l x ≫ q x)
  (h : ∀ x, IsCocartesianFor C (p x) (l x) (Sub.homOfLE (Sub.inter_le_right U (V x))) (q x))

include hC hmeet he w h in
/-- **The square of the collar parts.** The models of the parts of the labels, with `U` and a
part in which the union of all these parts is an equivalence, form a cocartesian square. -/
theorem isCocartesianFor_models :
    IsCocartesianFor C (sigmaMap p ≫ partsTop U V) (sigmaMap l)
      (Sub.homOfLE ((le_attached U V).trans hW))
      (sigmaMap q ≫ partsBottom U V ≫ Sub.homOfLE hW) := by
  have hsum : IsCocartesianFor C (sigmaMap p) (sigmaMap l) (partsLeft U V) (sigmaMap q) :=
    isCocartesianFor_sigmaMap hC w h
  have hatt := Collar.isCocartesianFor_attached_of_le hmeet hC hW he
  refine hsum.paste ?_ hatt
  rw [← reassoc_of% (Collar.isPushout_attached hmeet).w, Sub.homOfLE_comp]

/-- Models by equivalences give cocartesian squares: the case of a link that is not empty. -/
theorem isCocartesianFor_models_of_isEquivFor {P Q P' Q' : Diagram N} {i : P ⟶ Q} {a : P ⟶ P'}
    {b : Q ⟶ Q'} {j : P' ⟶ Q'} (ha : IsEquivFor C a) (hb : IsEquivFor C b)
    (w : a ≫ j = i ≫ b) : IsCocartesianFor C a i j b :=
  (isCocartesianFor_iff_bottom ha w).2 hb

end CobordismSingularities.Excision

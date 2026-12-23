/-
Models of the anomaly-free modular presentation with the standard values.
-/
import Canon.BordismPresentation.Generators
import Canon.Lemmas.Bicategory.ModularModelData

/-!
# Standard models

* `BordismPresentation.IsStandardModel φ`: the model `φ` of the anomaly-free modular presentation
  in the oriented bordism bicategory gives each generator the bordism it stands for.
-/

open CategoryTheory Bicategory BordismB

namespace BordismPresentation

/-- The model `φ` of the anomaly-free modular presentation in the oriented bordism bicategory of
dimensions one, two and three is *standard* if it gives each of the generators the manifold or
bordism it stands for: its values, read as data of a modular object with the values of the formal
inverses as inverse 2-cells, are standard (`BordismPresentation.IsStandard`).

See more: bdsv-extended-3d-bordism-modular-objects p.6
Convention: the conventions are those of `IsStandard`; a formal inverse has the inverse 2-cell as value, which the Inverses relations force on every model. -/
def IsStandardModel (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)) : Prop :=
  IsStandard (SymmetricMonoidalPresentation.Model.modularObjectData
    { obj := φ.obj, hom := φ.hom, hom₂ := φ.hom₂,
      rel_eq := fun r s h => φ.rel_eq r s (h.imp_right fun h => .inr (.inl h)) })

end BordismPresentation

import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Forgetting weights

Fields of a kind together with a weight map to the fields of the kind by forgetting it; over a
class of bordisms with fields lie the bordisms with any weights over its members.

## Main definitions

* `CobordismSingularities.Excision.weightedType D W`: fields of a kind with a weight.
* `CobordismSingularities.Excision.forgetWeight D W`: the map forgetting the weights.
* `CobordismSingularities.Excision.anyWeight W Z`: the class with arbitrary weights.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord colouredType fieldBordMap)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n : ℕ} (D : FieldType n) (W : Type) [TopologicalSpace W]

/-- The fields of a kind together with a weight. -/
abbrev weightedType : FieldType n :=
  colouredType D (fun (_ : W) _ ↦ True) fun _ _ _ _ ↦ trivial

/-- The map forgetting the weights. -/
def forgetWeight : fieldBord (weightedType D W) ⟶ fieldBord D :=
  fieldBordMap (D := weightedType D W) (E := D) ⟨Prod.fst, continuous_fst⟩ fun _ _ h ↦ h.1

variable {D}

/-- The bordisms with weighted fields over those of a class. -/
def anyWeight (Z : Local.Sub (fieldBord D)) : Local.Sub (fieldBord (weightedType D W)) :=
  Local.Sub.preimage (forgetWeight D W) Z

end CobordismSingularities.Excision

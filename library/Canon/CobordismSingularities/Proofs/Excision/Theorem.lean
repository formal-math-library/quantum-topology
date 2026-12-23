import Canon.CobordismSingularities.Proofs.Excision.CollarParts
import Canon.CobordismSingularities.Proofs.Excision.Export

/-!
# Excision for configurations: the union of the collar parts

The configurations without top stratum and, for each label of the greatest codimension, those
which are collar parts at the label lie in all configurations.  Their union is an equivalence into
all configurations for a target when that of parts with bands forgetting to them is one.

## Main results

* `CobordismSingularities.Excision.attached_le_configSub`: the parts lie in the configurations.
* `CobordismSingularities.Excision.isEquivFor_attached_configSub_of_forget`: the union is an
  equivalence into all configurations when that of parts with bands forgetting to them is one.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismLow.Opens (fieldBord)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open Collar (attached le_attached)

variable {n k : ℕ} (X : SingularityShape n (k + 1))

/-- The configurations without top stratum and the collar parts lie in all configurations. -/
theorem attached_le_configSub : attached (lowerSub X) (collarPartSub X) ≤ configSub X := by
  rintro d L σ (h | ⟨x, h⟩)
  exacts [h.1, h.1]

/-- The configurations without top stratum lie in all configurations. -/
theorem lowerSub_le_configSub : lowerSub X ≤ configSub X :=
  fun _ _ _ h ↦ h.1

variable {X} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsTarget C)

include hC in
/-- **Excision without bands.** When a map to the configurations takes the parts of a model to
those of configurations by equivalences and their union is an equivalence into the model, the
union of the parts of configurations is an equivalence into all configurations. -/
theorem isEquivFor_attached_configSub_of_forget {F : Diagram n}
    (η : F ⟶ fieldBord (configType X)) {U W : Sub F} {V : X.Label (Fin.last k).succ → Sub F}
    (hmeet : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U)
    (hU : Sub.MapsInto η U (lowerSub X)) (hV : ∀ x, Sub.MapsInto η (V x) (collarPartSub X x))
    (hW : Sub.MapsInto η W (configSub X)) (hle : attached U V ≤ W)
    (eU : IsEquivFor C (Sub.restrictMap η U (lowerSub X) hU))
    (eV : ∀ x, IsEquivFor C (Sub.restrictMap η (V x) (collarPartSub X x) (hV x)))
    (eUV : ∀ x, IsEquivFor C (Sub.restrictMap η (Sub.inter U (V x))
      (Sub.inter (lowerSub X) (collarPartSub X x)) fun z hz ↦ ⟨hU z hz.1, hV x z hz.2⟩))
    (eW : IsEquivFor C (Sub.restrictMap η W (configSub X) hW))
    (he : IsEquivFor C (Sub.homOfLE hle)) :
    IsEquivFor C (Sub.homOfLE (attached_le_configSub X)) :=
  isEquivFor_attached_of_forget hC η hmeet (collarPartSub_inter_le X) hU hV hW hle
    (attached_le_configSub X) eU eV eUV eW he

end CobordismSingularities.Excision

end

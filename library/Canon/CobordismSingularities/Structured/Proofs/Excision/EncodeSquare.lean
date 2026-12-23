import Canon.CobordismSingularities.Structured.Proofs.Excision.BandTheorem
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeBelow

/-!
# Excision for bordisms with structured singularities

When families of configurations can be smoothed, the encodings of a structured datum and of the
shorter datum are equivalences for every target.  So maps of products into the bordisms of the
two data form a cocartesian square with the inclusion when they lift to collar families and the
lifts form one with the inclusion of those without deepest stratum.

## Main results

* `CobordismSingularities.Structured.Excision.isEquivFor_encodeConfig`: the encoding.
* `CobordismSingularities.Structured.Excision.isCocartesianFor_of_collarLifts`: the square of
  bordisms.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat
open CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Every target sees the bordisms of a structured datum as its configurations**, when families
of configurations can be smoothed. -/
theorem isEquivFor_encodeConfig (hC : IsTarget C) (X : StructuredSingularityDatum n k)
    (hs : ∀ m K, HasConfigSmoothing (ofShape X.toStructuredShape) m K) :
    IsEquivFor C (encodeConfig X.toStructuredShape X.length_le X.isLink) :=
  (encodePresentation X.length_le (isLinkData_ofShape X) X.isLink X.isLinkBundle).isEquivFor hC
    (hasLinkProjections_ofShape X) hs isConfigPartOf_configSub

/-- **Excision for bordisms with structured singularities.** Let maps from `P` to the bordisms of
the shorter datum and from `Q` to those of the datum lift, encoded, to collar families. When the
lifts form a cocartesian square with the inclusion of collar families without deepest stratum,
the maps form one with the inclusion of the shorter datum. -/
theorem isCocartesianFor_of_collarLifts (hC : IsTarget C)
    {X : StructuredSingularityDatum n (k + 1)}
    (hs : ∀ m K, HasConfigSmoothing (ofShape X.toStructuredShape) m K) {P Q : Diagram n}
    {l : P ⟶ Q} {φ : P ⟶ Functor.uncurry.obj X.below.bord} {ψ : Q ⟶ Functor.uncurry.obj X.bord}
    {p : P ⟶ (collarLowerSub (ofShape X.toStructuredShape)).toDiagram}
    {q : Q ⟶ (collarSub (ofShape X.toStructuredShape)).toDiagram}
    (hp : φ ≫ encodeBelow X = p ≫ collarToConfigLower (ofShape X.toStructuredShape))
    (hq : ψ ≫ encodeConfig X.toStructuredShape X.length_le X.isLink =
      q ≫ collarToConfig (ofShape X.toStructuredShape))
    (w : p ≫ Sub.homOfLE (collarLowerSub_le_collarSub (ofShape X.toStructuredShape)) = l ≫ q)
    (hφψ : φ ≫ Functor.uncurry.map X.inclusion = l ≫ ψ)
    (h : IsCocartesianFor C p l
      (Sub.homOfLE (collarLowerSub_le_collarSub (ofShape X.toStructuredShape))) q) :
    IsCocartesianFor C φ l (Functor.uncurry.map X.inclusion) ψ := by
  refine (isCocartesianFor_iff_of_isEquivFor (.of_isLocal (isLocal_of_isIso (𝟙 P)) hC)
    (isEquivFor_encodeBelow hC hs) (.of_isLocal (isLocal_of_isIso (𝟙 Q)) hC)
    (isEquivFor_encodeConfig hC X hs) (hp.trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (encodeBelow_comp_homOfLE X).symm
    (hq.trans (Category.id_comp _).symm) hφψ ?_).2
    (h.paste (collarToConfigLower_homOfLE (ofShape X.toStructuredShape))
      (isCocartesianFor_collar_ofShape hC X.length_le X))
  rw [Category.assoc, collarToConfigLower_homOfLE, reassoc_of% w]

end CobordismSingularities.Structured.Excision

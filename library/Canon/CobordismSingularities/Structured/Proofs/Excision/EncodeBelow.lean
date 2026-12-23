import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Presentation
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeTopEmpty
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkProjectionsOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.TopEmptyBordisms

/-!
# The shorter datum among the structured configurations without deepest stratum

The encoding takes the bordisms of the shorter datum, as bordisms with empty deepest stratum, to
the configurations without deepest stratum, by a map that commutes strictly with the encoding and
that every target sees as an equivalence when families of configurations can be smoothed.

## Main definitions

* `CobordismSingularities.Structured.Excision.encodeBelow X`: the encoding of the shorter datum.

## Main results

* `encodeBelow_comp_homOfLE`: the square with the encoding commutes strictly.
* `isEquivFor_encodeBelow`: the equivalence.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat CobordismLow
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} {X : StructuredSingularityDatum n (k + 1)}

/-- A bordism has empty deepest stratum exactly when its encoded members have no value of the
greatest codimension. -/
theorem topEmptySub_mem_iff_encMembers (hk : k + 1 ≤ n) {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.bord).obj d).obj L) :
    (∀ s, HasStrataIn ({j | (j : ℕ) ≤ k} : Set (Fin (k + 1 + 1)))
      (encMembers (X := X.toStructuredShape) hk z s)) ↔ (topEmptySub X).Mem z :=
  (topEmpty_iff_codim_le (X := X.toStructuredShape) hk z).symm

variable (X) in
/-- **The encoding of the shorter datum, into configurations without deepest stratum.** -/
def encodeBelow :
    Functor.uncurry.obj X.below.bord ⟶ (lowerSub (ofShape X.toStructuredShape)).toDiagram :=
  Local.Sub.lift (Functor.uncurry.map X.inclusion ≫ encode X.toStructuredShape X.length_le)
    (lowerSub (ofShape X.toStructuredShape)) fun {d L} z ↦ by
    refine (isConfigPartOf_lowerSub _).2 ⟨isConfig_encodeFields X.length_le X.isLink _, ?_⟩
    refine hasStrataIn_fieldMembers_iff.1 fun s ↦ ?_
    let w := ((Functor.uncurry.map X.inclusion).app d).app L z
    have hw := congrFun (fieldMembers_encodeFields (a := L.unop) X.length_le w) s
    exact fun e v hv ↦ (topEmptySub_mem_iff_encMembers X.length_le w).2
      (mem_topEmptySub_inclusion X z) (stdToExt s) e v
      ((congrArg (fun μ ↦ μ.value e) hw).symm.trans hv)

variable (X) in
/-- The encoding of the shorter datum commutes strictly with the inclusion and the encoding. -/
theorem encodeBelow_comp_homOfLE :
    encodeBelow X ≫ Local.Sub.homOfLE (lowerSub_le_configSub (ofShape X.toStructuredShape)) =
      Functor.uncurry.map X.inclusion ≫ encodeConfig X.toStructuredShape X.length_le X.isLink :=
  rfl

variable (X) in
/-- The encoded bordisms with empty deepest stratum are presented by the smooth configurations
without deepest stratum. -/
def topEmptyPresentation :
    SmoothPresentation ({j | (j : ℕ) ≤ k} : Set (Fin (k + 1 + 1)))
      ((topEmptySub X).ι ≫ encode X.toStructuredShape X.length_le) :=
  (encodePresentation X.length_le (isLinkData_ofShape X) X.isLink X.isLinkBundle).restrict
    (subset_univ _) (topEmptySub X).ι (fun {_ _} _ _ h ↦ Subtype.ext h)
    fun z ↦ ⟨fun ⟨z', hz'⟩ ↦ hz' ▸ (topEmptySub_mem_iff_encMembers X.length_le z'.1).2 z'.2,
      fun h ↦ ⟨⟨z, (topEmptySub_mem_iff_encMembers X.length_le z).1 h⟩, rfl⟩⟩

/-- **Every target sees the shorter datum as the configurations without deepest stratum**, when
families of configurations can be smoothed. -/
theorem isEquivFor_encodeBelow {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C)
    (hs : ∀ m K, HasConfigSmoothing (ofShape X.toStructuredShape) m K) :
    IsEquivFor C (encodeBelow X) :=
  show IsEquivFor C (toTopEmptySub X ≫ Local.Sub.lift _ _
      ((topEmptyPresentation X).mem isConfigPartOf_lowerSub)) from
    IsEquivFor.comp
      (.of_isLocal (Local.isLocal_of_levelwise (isWeakEquivalence_toTopEmptySub X)) hC)
      ((topEmptyPresentation X).isEquivFor hC (hasLinkProjections_ofShape X) hs
        isConfigPartOf_lowerSub)

end CobordismSingularities.Structured.Excision

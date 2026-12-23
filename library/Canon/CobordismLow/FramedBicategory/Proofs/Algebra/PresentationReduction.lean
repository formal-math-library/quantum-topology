import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Criterion
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.DualData
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Swallowtail

/-!
# Equivalences out of the free fully dual pair

In the free symmetric monoidal bicategory on a fully dual pair the two points have duals and
each generating 1-morphism has a right adjoint. So a homomorphism out of it is an equivalence as
soon as it reaches every object and every 1-morphism out of the unit and is bijective on the
2-morphisms out of the identity of the unit.

## Main results

* `CobordismLow.FullyDualData.isLeftAdjoint_coev_evRight`: right adjoints of the coevaluation and
  of the right adjoint of the evaluation.
* `CobordismLow.FreeFramed.isEquivalence_of_unit_representatives`: the criterion for the free
  fully dual pair.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData

universe w v t

namespace FullyDualData

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : FullyDualData M)

/-- The coevaluation and the right adjoint of the evaluation have right adjoints. -/
theorem isLeftAdjoint_coev_evRight :
    IsLeftAdjoint D.coev ∧ IsLeftAdjoint D.evRight :=
  have h := isLeftAdjoint_of_dualData D.dualData D.adjLeft D.adjRight
  ⟨isLeftAdjoint_of_comp_right (braidingInverse D.plus D.minus) h.2.1, h.2.2.2⟩

end FullyDualData

namespace FreeFramed

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation

/-- The generating points have duals. -/
theorem nonempty_dualData (x : Canon.Bord2.Oriented.Point) :
    Nonempty (DualData (Free.mk (P := presentation) (.of x))) := by
  cases x with
  | plus => exact ⟨universalData.dualData⟩
  | minus => exact ⟨universalData.dualData.turn⟩

/-- The four generating 1-morphisms have right adjoints. -/
theorem isLeftAdjoint_elbow {a b : Word Canon.Bord2.Oriented.Point} (f : Elbow a b) :
    IsLeftAdjoint (Free.ofHom (P := presentation) f) := by
  cases f with
  | ev => exact IsLeftAdjoint.mk universalData.adjRight
  | coev => exact universalData.isLeftAdjoint_coev_evRight.1
  | evRight => exact universalData.isLeftAdjoint_coev_evRight.2
  | evLeft => exact IsLeftAdjoint.mk universalData.adjLeft

variable {C : Type t} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]

/-- A homomorphism out of the free fully dual pair is an equivalence if it reaches every object,
reaches the 1-morphisms from the unit to a family of objects representing all up to equivalence,
and is bijective on the 2-morphisms from the identity of the unit to a family representing its
endomorphisms up to isomorphism. -/
theorem isEquivalence_of_unit_representatives
    (H : SymmetricMonoidalHomomorphism presentation.Free C)
    (hobj : ∀ c : C, ∃ a, AreEquivalentObjects (H.obj a) c)
    {ι : Sort*} (w : ι → presentation.Free) (hw : ∀ a, ∃ i, AreEquivalentObjects a (w i))
    (hhom : ∀ (i : ι) (k : H.obj unit ⟶ H.obj (w i)), ∃ g, Nonempty (H.map g ≅ k))
    {κ : Sort*} (x : κ → ((unit : presentation.Free) ⟶ unit))
    (hx : ∀ y, ∃ j, Nonempty (y ≅ x j))
    (hend : ∀ j, Function.Bijective (H.map₂ : (𝟙 (unit : presentation.Free) ⟶ x j) → _)) :
    H.IsEquivalence :=
  isEquivalence_of_representatives H nonempty_dualData (fun f => isLeftAdjoint_elbow f) hobj
    w hw hhom x hx hend

end FreeFramed

end CobordismLow

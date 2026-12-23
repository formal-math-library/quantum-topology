/-
The circle data reach all objects and 1-cells.
-/
import Canon.Lemmas.BordismPresentation.CarriesComposites
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.Circle
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Reach
import Canon.Lemmas.BordismPresentation.Surfaces.Transport

/-!
# The circle data reach all objects and 1-cells

Let the surfaces of the data of a circle in a componentwise-signature bordism bicategory be
compared with those of an input of the circle.  A 1-cell between values of words has the bordism
of the oriented value of some sentence, up to isomorphism, and where lifts of invertible classes
are invertible it is then isomorphic to the value of that sentence.

## Main results

* `BordismPresentation.Signature.nonempty_iso_of_bord_iso`: isomorphic bordisms, isomorphic cells.
* `BordismPresentation.Signature.reaches_of_circleComparisons`: the homomorphism which
  carries a generating model to the model of the data reaches all objects and 1-cells.
-/

open CategoryTheory Bicategory Bordism BordismB BordismPresentation.Model
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- 1-cells with isomorphic bordisms are isomorphic. -/
theorem nonempty_iso_of_bord_iso (hinv : InvertibleOverCylinders B)
    {a b : B.toSymMonBicat.carrier} {X Y : (BordismBicat 1).carrier}
    (hx : (B.obj a).manifold = X) (hy : (B.obj b).manifold = Y) {f g : a ⟶ b}
    (e : B.cells.bord hx hy f ≅ B.cells.bord hx hy g) : Nonempty (f ≅ g) := by
  obtain ⟨c, d, h₁, h₂⟩ := e
  subst hx hy
  obtain ⟨γ, hγ⟩ := exists_bordismClass_eq B (f := f) (g := g) c
  have := isIso_of_vcomp_bordismClass hinv γ d (hγ ▸ h₁) (hγ ▸ h₂)
  exact ⟨asIso γ⟩

variable {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} (hx : (B.obj D.obj).manifold = circleObj)
  (em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul)
  (ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul)
  (eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit)
  (ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit)

include em ec eu ee

/-- **All objects and 1-cells are reached.** -/
theorem reaches_of_circleComparisons (hI : I.IsCircleInput) (hinv : InvertibleOverCylinders B)
    {hD : D.IsModular} {F : SymMonBicat.{0, 0, 0}}
    {W : SymmetricMonoidalHomomorphism F B.toSymMonBicat} {κ : braidedPresentation.{0}.Model F}
    (hκ : Function.Surjective κ.word) (hW : CarriesComposites W κ (modularModelOfData D hD)) :
    (∀ c : B.toSymMonBicat.carrier,
      ∃ x : F.carrier, Nonempty (Bicategory.Equivalence (W.obj x) c)) ∧
    ∀ (x y : F.carrier) (g : W.obj x ⟶ W.obj y), ∃ f : x ⟶ y, Nonempty (W.map f ≅ g) := by
  refine ⟨fun c => ?_, Surfaces.exists_iso_map W κ _ hκ hW.word hW.sentence
    fun {a b} g => ?_⟩
  · obtain ⟨w, hw⟩ := exists_equivalence_evalWord (o := fun _ => D.obj) hinv hx c
    exact ⟨κ.word w, by rw [hW.word w]; exact hw⟩
  · let ha := B.cells.obj_evalWord (o' := fun _ => circleObj) (fun _ => hx) a
    let hb := B.cells.obj_evalWord (o' := fun _ => circleObj) (fun _ => hx) b
    obtain ⟨s, ⟨i⟩⟩ := Surfaces.exists_model_sentence_iso
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) rfl
      (heq_of_eq (Generation.classOf_mul hI)) (heq_of_eq (Generation.classOf_comul hI))
      (heq_of_eq (Generation.classOf_unit hI)) (heq_of_eq (Generation.classOf_counit hI))
      (B.cells.bord ha hb g)
    exact ⟨s, nonempty_iso_of_bord_iso hinv ha hb
      (B.cells.sentenceCmp (fun _ => hx) (ForwardsData.genCmp hx em ec eu ee) s ≪≫ i)⟩

end BordismPresentation.Signature

/-
Joins of colours of ribbon data are natural once transpositions are.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.ReverseHexagon
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinBase
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Monodromy
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TriangleHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Joins of ribbon data

The pants absorbing an exchange by the reverse braiding absorb it back by the braiding, so for
ribbon data the hypotheses under which joins of colours are natural reduce to the naturality of
transpositions and the hexagon of the reverse braiding at the head.

## Main results

* `Push.Forest.pantsBraid_reverse`: the reverse braiding at the head.
* `Push.isNatural_join_of_transpose`: joins are natural once transpositions are.
* `Push.isPassSlide_of_transpose`: passages go along actions once transpositions are natural.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

section

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} (β : m ≅ braiding a a ≫ m)

/-- An automorphism before a braiding acts before the pants absorbing the exchange. -/
theorem pantsBraid_trans (K : m ≅ m) (c : M) :
    pantsBraid m (K ≪≫ β) c =
      whiskerLeftIso (associator a a c).inv (tensorIso K (Iso.refl (𝟙 c))) ≪≫
        pantsBraid m β c := by
  have e : tensorIso (K ≪≫ β) (Iso.refl (𝟙 c)) =
      tensorIso K (Iso.refl (𝟙 c)) ≪≫ tensorIso β (Iso.refl (𝟙 c)) := by
    refine Iso.ext ?_
    show tensorHom₂ (K.hom ≫ β.hom) (𝟙 (𝟙 c)) =
      tensorHom₂ K.hom (𝟙 (𝟙 c)) ≫ tensorHom₂ β.hom (𝟙 (𝟙 c))
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
  refine Iso.ext ?_
  simp only [pantsBraid, e]
  simp [bicategoricalIsoComp]

/-- The pants absorbing an exchange by the reverse braiding absorb it back by the braiding. -/
theorem pantsBraid_reverse (c : M) :
    pantsBraid m ((monodromy m β).symm ≪≫ β) c =
      (λ_ _).symm ≪≫ whiskerRightIso (swapHeadInvolution a a c).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (pantsBraid m β c).symm := by
  have h := pantsBraid_twice m β c
  rw [pantsBraid_trans]
  generalize pantsBraid m β c = p at h ⊢
  refine Iso.ext ?_
  have hK : (whiskerLeftIso (associator a a c).inv
      (tensorIso (monodromy m β).symm (Iso.refl (𝟙 c)))).hom =
      (whiskerLeftIso (associator a a c).inv
        (tensorIso (monodromy m β) (Iso.refl (𝟙 c)))).inv := rfl
  simp only [Iso.trans_hom, hK, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [Iso.inv_comp_eq, whiskerLeftIso_hom]
  rw [whiskerLeftIso_hom] at h
  rw [← h]
  simp

end

end BordismPresentation.Push.Forest

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The reverse braiding is the braiding after the monodromy undone. -/
theorem reverseBraid_eq :
    Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid =
      ((Forest.monodromy D.mul D.braid).symm ≪≫ D.braid :
        D.mul ≅ braiding D.obj D.obj ≫ D.mul) := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, Iso.symm_hom, eq_comm, Iso.inv_comp_eq]
  exact (Iso.comp_inv_eq _).1 (Planar.hom_comp_reverseBraid_inv _ D.mul D.braid)

/-- For ribbon data with the hexagon of the reverse braiding at the head, joins of colours are
natural once transpositions are. -/
theorem isNatural_join_of_transpose (hD : D.IsRibbon)
    (hx : Forest.HeadHexagon D.assoc
      (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
        D.mul ≅ braiding D.obj D.obj ≫ D.mul) (Forest.slots D.obj 0))
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit) (q : ℕ) :
    (Forest.ColourMap.join D.assoc D.braid q).IsNatural D.assoc D.leftUnit :=
  Forest.isNatural_join
      (headPentagon_slots D (rigidityLaw_of_isRibbon hD) (pentagonLaw_of_isRibbon hD) 0)
    (headTriangle_slots D (rigidityLaw_of_isRibbon hD) (triangleLaw_of_isRibbon hD) 0)
        (headTriangle_slots D (rigidityLaw_of_isRibbon hD) (triangleLaw_of_isRibbon hD) 1)
    ht hx (by rw [reverseBraid_eq]; exact Forest.pantsBraid_reverse D.braid _) q

/-- For ribbon data with the hexagon of the reverse braiding at the head, passages go along
actions once transpositions are natural. -/
theorem isPassSlide_of_transpose (hD : D.IsRibbon)
    (hx : Forest.HeadHexagon D.assoc
      (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
        D.mul ≅ braiding D.obj D.obj ≫ D.mul) (Forest.slots D.obj 0))
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit) :
    IsPassSlide D :=
  isPassSlide_of_isNatural ht (isNatural_join_of_transpose D hD hx ht)

end BordismPresentation.Push

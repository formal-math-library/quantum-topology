/-
The cells of the symmetric monoidal data with bounding manifolds, after forgetting them.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Cells
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SymMon

/-!
# The monoidal cells of the data with bounding manifolds

Forgetting the bounding manifolds is a strict symmetric monoidal homomorphism from the symmetric
monoidal bicategory of the data to the oriented bordism bicategory: the structure cells are lifts
of those below, and compare the same markings.

## Main results

* `BordismPresentation.Signature.monoidalCells hF`.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open Oriented Oriented.CobBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  {hP : IsClosedCompanion O T P} {a b : SigCat hO}

/-- The classes under two inverse 2-morphisms are inverse to each other. -/
theorem baseCell_inv {f g : a ⟶ b} (e : f ≅ g) {i : baseHom f ≅ baseHom g}
    (h : baseCell e.hom = i.hom) : baseCell e.inv = i.inv := by
  rw [← cancel_epi i.hom, i.hom_inv_id, ← h, ← baseCell_comp, e.hom_inv_id, baseCell_id]

/-- The class of the comparison of two markings is the comparison of the markings below. -/
theorem baseCell_comparison {f g : a ⟶ b} {mf : (companions hP).Marked f}
    {mg : (companions hP).Marked g} (h : mf.tight = mg.tight)
    {i : baseHom f ≅ companion (baseTight mf.tight)}
    {j : baseHom g ≅ companion (baseTight mg.tight)} (hi : baseCell mf.iso.hom = i.hom)
    (hj : baseCell mg.iso.hom = j.hom) :
    baseCell ((companions hP).comparison f g h).hom =
      (compareMarks i j (congrArg TightMap.under h)).hom :=
  (baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y) hi
    ((baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y)
      (baseCell_eqToHom (congrArg (companions hP).companion h)) (baseCell_inv _ hj))))

/-- The class of the cancellation of two inverse companions is the cancellation below. -/
theorem baseCell_cancelIso {φ : TightMap a.as b.as} {ψ : TightMap b.as a.as}
    (h : φ.trans ψ = TightMap.refl a.as) :
    baseCell ((companions hP).cancelIso (φ := φ) (ψ := ψ) h).hom =
      (cancelMarks (φ := baseTight φ) (ψ := baseTight ψ) (congrArg TightMap.under h)).hom :=
  (baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y) (baseCell_compCell_hom hP φ ψ)
    ((baseCell_comp _ _).trans (congrArg₂ (fun x y => x ≫ y)
      (baseCell_eqToHom (congrArg (companions hP).companion h)) (baseCell_unitCell_inv hP a))))

/-- The class of the inverse of a cancellation is the inverse of the cancellation below. -/
theorem baseCell_cancelIso_inv {φ : TightMap a.as b.as} {ψ : TightMap b.as a.as}
    (h : φ.trans ψ = TightMap.refl a.as) :
    baseCell ((companions hP).cancelIso (φ := φ) (ψ := ψ) h).inv =
      (cancelMarks (φ := baseTight φ) (ψ := baseTight ψ) (congrArg TightMap.under h)).inv :=
  baseCell_inv _ (baseCell_cancelIso h)

variable {a' b' c : SigCat hO} {hS : SumLaws O}

/-- The class of the marking of a composite is that of the composite of the markings below. -/
theorem baseCell_markedComp_eq {f : a ⟶ b} {g : b ⟶ c} {mf : (companions hP).Marked f}
    {mg : (companions hP).Marked g} {i : baseHom f ≅ companion (baseTight mf.tight)}
    {j : baseHom g ≅ companion (baseTight mg.tight)} (hi : baseCell mf.iso.hom = i.hom)
    (hj : baseCell mg.iso.hom = j.hom) :
    baseCell ((Companions.markedComp (companions hP) f g (mf := mf) (mg := mg)).iso.hom) =
      (markComp i j).hom :=
  baseCell_markedComp f g hi hj

/-- The class of the marking of a disjoint union is that of the disjoint union of the markings
below. -/
theorem baseCell_markedTensor_eq {f : a ⟶ a'} {g : b ⟶ b'} {mf : (companions hP).Marked f}
    {mg : (companions hP).Marked g} {i : baseHom f ≅ companion (baseTight mf.tight)}
    {j : baseHom g ≅ companion (baseTight mg.tight)} (hi : baseCell mf.iso.hom = i.hom)
    (hj : baseCell mg.iso.hom = j.hom) :
    baseCell ((TensorCompanions.markedTensor (tensorCompanions hP hS) f g (mf := mf)
      (mg := mg)).iso.hom) = (markSum i j).hom :=
  baseCell_markedTensor f g hi hj

variable (hF : IsClosedFamilies hO hP hS)

/-- Forgetting the bounding manifolds is a strict symmetric monoidal homomorphism to the oriented
bordism bicategory. -/
theorem monoidalCells :
    MonoidalCells 1 (symMonData hF).toSymMonBicat base baseHom baseCell where
  toBicategoryCells := cells hO
  map_tensorObj _ _ := rfl
  map_tensorUnit := rfl
  map_tensorHom _ _ := HEq.rfl
  map_tensorMap₂ η θ := heq_of_eq (bordismClass_classSum η θ)
  map_tensorIdIso a b := heq_of_eq (baseCell_mapId_hom hP hS a b)
  map_tensorMapComp f f' g g' := heq_of_eq (baseCell_mapComp_hom hP hS f f' g g')
  map_associator a b c :=
    ⟨HEq.rfl, HEq.rfl,
      heq_of_eq (baseCell_cancelIso_inv ((symMonData hF).assoc.hom_inv_app ((a, b), c))),
      heq_of_eq (baseCell_cancelIso ((symMonData hF).assoc.inv_hom_app ((a, b), c)))⟩
  map_assocNat f g h :=
    heq_of_eq (baseCell_overCell hP ((symMonData hF).assoc.hom.isOver ((f ×ₘ g) ×ₘ h)))
  map_pentagonator a b c d :=
    heq_of_eq (baseCell_comparison ((symMonData hF).pentagon_app a b c d)
      (baseCell_markedComp_eq (baseCell_markedTensor_eq (baseCell_id _)
        (baseCell_unitCell_hom hP d)) (baseCell_markedComp_eq (baseCell_id _)
          (baseCell_markedTensor_eq (baseCell_unitCell_hom hP a) (baseCell_id _))))
      (baseCell_markedComp_eq (baseCell_id _) (baseCell_id _)))
  map_leftUnitor a :=
    ⟨HEq.rfl, HEq.rfl,
      heq_of_eq (baseCell_cancelIso_inv ((symMonData hF).left.hom_inv_app a)),
      heq_of_eq (baseCell_cancelIso ((symMonData hF).left.inv_hom_app a))⟩
  map_leftUnitorNat f := heq_of_eq (baseCell_overCell hP ((symMonData hF).left.hom.isOver f))
  map_rightUnitor a :=
    ⟨HEq.rfl, HEq.rfl,
      heq_of_eq (baseCell_cancelIso_inv ((symMonData hF).right.hom_inv_app a)),
      heq_of_eq (baseCell_cancelIso ((symMonData hF).right.inv_hom_app a))⟩
  map_rightUnitorNat f := heq_of_eq (baseCell_overCell hP ((symMonData hF).right.hom.isOver f))
  map_twoUnitors a b :=
    ⟨heq_of_eq (baseCell_inv _ (baseCell_comparison ((symMonData hF).left_triangle_app a b)
        (baseCell_markedComp_eq (baseCell_id _) (baseCell_id _))
        (baseCell_markedTensor_eq (baseCell_id _) (baseCell_unitCell_hom hP b)))),
      heq_of_eq (baseCell_inv _ (baseCell_comparison ((symMonData hF).middle_triangle_app a b)
        (baseCell_markedComp_eq (baseCell_id _)
          (baseCell_markedTensor_eq (baseCell_unitCell_hom hP a) (baseCell_id _)))
        (baseCell_markedTensor_eq (baseCell_id _) (baseCell_unitCell_hom hP b)))),
      heq_of_eq (baseCell_inv _ (baseCell_comparison ((symMonData hF).right_triangle_app a b)
        (baseCell_markedComp_eq (baseCell_id _)
          (baseCell_markedTensor_eq (baseCell_unitCell_hom hP a) (baseCell_id _)))
        (baseCell_id _)))⟩
  map_braiding a b :=
    ⟨HEq.rfl, HEq.rfl,
      heq_of_eq (baseCell_cancelIso_inv ((symMonData hF).braid.hom_inv_app (a, b))),
      heq_of_eq (baseCell_cancelIso ((symMonData hF).braid.inv_hom_app (a, b)))⟩
  map_braidingNat f g :=
    heq_of_eq (baseCell_overCell hP ((symMonData hF).braid.hom.isOver (f ×ₘ g)))
  map_hexagonators a b c :=
    ⟨heq_of_eq (baseCell_comparison ((symMonData hF).hexR_app a b c)
        (baseCell_markedComp_eq (baseCell_id _)
          (baseCell_markedComp_eq (baseCell_id _) (baseCell_id _)))
        (baseCell_markedComp_eq (baseCell_markedTensor_eq (baseCell_id _)
          (baseCell_unitCell_hom hP c)) (baseCell_markedComp_eq (baseCell_id _)
            (baseCell_markedTensor_eq (baseCell_unitCell_hom hP b) (baseCell_id _))))),
      heq_of_eq (baseCell_comparison ((symMonData hF).hexS_app a b c)
        (baseCell_markedComp_eq (baseCell_id _)
          (baseCell_markedComp_eq (baseCell_id _) (baseCell_id _)))
        (baseCell_markedComp_eq (baseCell_markedTensor_eq (baseCell_unitCell_hom hP a)
          (baseCell_id _)) (baseCell_markedComp_eq (baseCell_id _)
            (baseCell_markedTensor_eq (baseCell_id _) (baseCell_unitCell_hom hP b)))))⟩
  map_syllepsis a b := heq_of_eq (baseCell_comparison ((symMonData hF).symm_app a b)
    (baseCell_id _) (baseCell_id _))

end BordismPresentation.Signature

end

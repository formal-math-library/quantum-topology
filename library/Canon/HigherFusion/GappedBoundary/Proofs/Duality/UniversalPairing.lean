/-
The two parts of a universal arrow are dual.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DualityData
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.Whiskering
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TensorObjects

/-!
# The parts of a universal arrow

Let an arrow from the fold of an object over `⟨2⟩` to a unit be universal among objects and arrows,
with a dualizable first part. Then the two parts are dual in the homotopy category of the whole
space, so the fold is the tensor product of the second part with its dual.

* `HigherFusion.PairingSpan.nonempty_exactPairing_parts`: the parts are dual.
* `HigherFusion.PairingSpan.nonempty_foldObj_iso`: the fold.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.LevelTheory
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace HigherFusion

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

variable (D) in
/-- The functors from the homotopy categories of objects and arrows to those of the space, as a map
of diagrams. -/
def fromBase : hoDiagram (baseTheory D) ⟶ hoDiagram D where
  app k := (FusionFieldTheory.lineImage (𝟙 D) k).toCatHom
  naturality _ _ g := Cat.ext (FusionFieldTheory.lineImage_gammaPr (𝟙 D) g)

/-- An object of the base is carried back to its object. -/
theorem lineImage_obj_baseObj (x : (D.obj (1 : ℕ)).Obj) :
    (FusionFieldTheory.lineImage (𝟙 D) 1).obj (hoCat.mk (baseObj (D.obj (1 : ℕ)) x)) =
      hoCat.mk x :=
  congrArg hoCat.mk (FusionFieldTheory.objectOf_objZero x)

namespace PairingSpan

variable (hD : IsSymmetricMonoidalComplete D) {T : (D.obj (2 : ℕ)).Obj} {O : (D.obj (0 : ℕ)).Obj}
  {a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj}

include hD

/-- **The parts of a universal arrow are dual.** -/
theorem nonempty_exactPairing_parts (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as) :
    letI := tensorCategory hD
    Nonempty (ExactPairing (hoCat.mk (secondPart T)) (hoCat.mk (firstPart T))) := by
  have hB := (isSymmetricMonoidalComplete_baseTheory D hD).1
  let hPB := CobordismLow.DualLink.segalDiagram_hoDiagram hB
  let hPD := FusionFieldTheory.segalDiagram_hoDiagram hD
  let mB : MonoidalCategory (hoCat ((baseTheory D).obj (1 : ℕ))) := hPB.monoidalCategory
  let sB : @SymmetricCategory (hoCat ((baseTheory D).obj (1 : ℕ))) _ mB := hPB.symmetricCategory
  let mD : MonoidalCategory (hoCat (D.obj (1 : ℕ))) := hPD.monoidalCategory
  let sD : @SymmetricCategory (hoCat (D.obj (1 : ℕ))) _ mD := hPD.symmetricCategory
  obtain ⟨h⟩ := CobordismLow.DualLink.nonempty_inducedComparisons_hoDiagram hB
  let υ : (hoCat.map ((baseTheory D).map (SegalGamma.ofFun (m' := 1) ![]))).obj
      (hoCat.mk (baseObj (D.obj (0 : ℕ)) O)) ≅ 𝟙_ _ :=
    eqToIso (congrArg (fun g => (hoCat.map ((baseTheory D).map g)).obj
      (hoCat.mk (baseObj (D.obj (0 : ℕ)) O))) (SegalGamma.hom_ext (by decide))) ≪≫
      (h.unitIso.app _).symm
  obtain ⟨p, -⟩ := hf.exists_exactPairing h υ hB
    ((CobordismLow.DualLink.isDualizable_iff_hasRightDual hB _).1 hd)
  obtain ⟨br⟩ := SegalDiagram.nonempty_braided_map (fromBase D) hPB hPD
  let F : hoCat ((baseTheory D).obj (1 : ℕ)) ⥤ hoCat (D.obj (1 : ℕ)) :=
    FusionFieldTheory.lineImage (𝟙 D) 1
  let _ : F.Monoidal := br.toMonoidal
  have q := @Functor.Monoidal.mapExactPairing _ _ mB _ _ mD F _ _ _ p
  have e : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      F.obj ((hoCat.map ((baseTheory D).map g)).obj (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))) =
        hoCat.mk (objMap (D.map g) T) := fun g =>
    (congrArg F.obj (congrArg hoCat.mk (objMap_map_baseObj D g T))).trans
      (lineImage_obj_baseObj _)
  exact ⟨@exactPairingCongr _ _ mD _ _ _ _ q (eqToIso (e _).symm) (eqToIso (e _).symm)⟩

/-- **The fold is the product of the second part with its dual.** -/
theorem nonempty_foldObj_iso (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as)
    {x y : (D.obj (1 : ℕ)).Obj} (hx : IsEquivalentObj (D.obj (1 : ℕ)) (secondPart T) x)
    (hxy : @ExactPairing _ _ (tensorCategory hD) (hoCat.mk x) (hoCat.mk y)) :
    letI := tensorCategory hD
    Nonempty (hoCat.mk (foldObj T) ≅ hoCat.mk x ⊗ hoCat.mk y) := by
  obtain ⟨p⟩ := nonempty_exactPairing_parts hD hf hd
  let hPD := FusionFieldTheory.segalDiagram_hoDiagram hD
  let mD : MonoidalCategory (hoCat (D.obj (1 : ℕ))) := hPD.monoidalCategory
  let sD : @SymmetricCategory (hoCat (D.obj (1 : ℕ))) _ mD := hPD.symmetricCategory
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hx
  let j := @rightDualIso _ _ mD _ _ _ (@exactPairingCongrLeft _ _ mD _ _ _ p i.symm) hxy
  obtain ⟨k⟩ := nonempty_iso_tensor_of_isTensorObj hD (x := firstPart T) (y := secondPart T)
    (z := foldObj T) ⟨T, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _, by
      rw [show TensorCat.foldMorphism = SegalGamma.ofFun (m' := 1) ![1, 1] from
        SegalGamma.hom_ext (by decide)]
      exact IsEquivalentObj.refl _ _⟩
  exact ⟨k.symm ≪≫ β_ _ _ ≪≫ tensorIso i j⟩

end PairingSpan

end HigherFusion

end

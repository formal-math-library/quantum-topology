import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsOne
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Comparisons

/-!
# Labelled objects and 1-morphisms in the monoidal homotopy category

In a presented space the objects of the sub-4-category label objects, and its central algebras
morphisms, of the monoidal category on points: regular algebras give identities, composites
composites, the vector spaces the unit, and products tensor products.

## Main definitions and results

* `BraidedDualizability.Objects.objLabel`, `arrLabel`
* `BraidedDualizability.Objects.arrLabel_regular`, `arrLabel_composite`, `exists_objLabel_iso`
* `BraidedDualizability.Objects.nonempty_vectIso`, `exists_productIso`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Objects

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

/-- The object of the category on points labelled by an object of the sub-4-category. -/
noncomputable abbrev objLabel (X : S.Obj) : gammaLevel (hoPointsDiagram P.monoidal.1) 1 :=
  (hoPointsFunctor P.monoidal 1).obj (hoCat.mk (P.obj X))

/-- The morphism labelled by a central algebra. -/
noncomputable abbrev arrLabel {X Y : S.Obj} (C : S.One X Y) : objLabel P X ⟶ objLabel P Y :=
  (hoPointsFunctor P.monoidal 1).map (hoCat.homMk (P.one C))

/-- The regular algebra labels the identity. -/
theorem arrLabel_regular (X : S.Obj) :
    arrLabel P (⟨CentralAlg.regular X.1, S.one_regular X.2⟩ : S.One X X) = 𝟙 _ := by
  rw [arrLabel, hoCat.homMk_eq_of_isEquivalentObj (P.one_regular X), hoCat.homMk_idHom,
    CategoryTheory.Functor.map_id]

/-- A composite labels the composite. -/
theorem arrLabel_composite {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z}
    (c : CentralAlg.Composite C.1 D.1 E.1) : arrLabel P C ≫ arrLabel P D = arrLabel P E := by
  obtain ⟨R⟩ := Reading.nonempty_spanReading (P.one_hcomp X Y Z)
  rw [arrLabel, arrLabel, arrLabel, ← Functor.map_comp]
  exact congrArg _ (Reading.homMk_comp_of_witness P.complete _ (R.first ⟨(C, D, E), c⟩)
    (R.second ⟨(C, D, E), c⟩) (R.third ⟨(C, D, E), c⟩))

/-- Every object is isomorphic to a labelled one. -/
theorem exists_objLabel_iso (x : gammaLevel (hoPointsDiagram P.monoidal.1) 1) :
    ∃ X, Nonempty (objLabel P X ≅ x) := by
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  let Q := hoPointsFunctor P.monoidal 1
  obtain ⟨p, hp⟩ := hoCat.mk_bijective.2 (Q.objPreimage x)
  obtain ⟨X, hX⟩ := P.obj_essSurj p
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hX
  exact ⟨X, ⟨Q.mapIso (i ≪≫ eqToIso hp) ≪≫ Q.objObjPreimageIso x⟩⟩

/-- Every morphism between labelled objects is labelled. -/
theorem arrLabel_surjective {X Y : S.Obj} (f : objLabel P X ⟶ objLabel P Y) :
    ∃ C : S.One X Y, arrLabel P C = f := by
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  obtain ⟨g, rfl⟩ := (hoPointsFunctor P.monoidal 1).map_surjective f
  obtain ⟨y, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice P.complete).1 g
  obtain ⟨C, hC⟩ := P.one_essSurj y
  exact ⟨C, congrArg _ (hoCat.homMk_eq_of_isEquivalentObj hC)⟩

/-- The vector spaces label the unit. -/
theorem nonempty_vectIso :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    Nonempty (𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1) ≅
      objLabel P ⟨BrTensCat.vect k, S.obj_vect⟩) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
  have hf : SegalGamma.unitHom (1 : ℕ) = gammaFromZero := SegalGamma.hom_ext (by decide)
  exact ⟨(gammaPr (hoPointsDiagram P.monoidal.1) gammaFromZero).mapIso
      ((segalDiagram_hoPointsDiagram P.monoidal.1).zeroIso _
        ((hoPointsFunctor P.monoidal 0).obj (hoCat.mk e))) ≪≫
    eqToIso (((congrArg (fun g => (hoCat.map (A.map g) ⋙ hoPointsFunctor P.monoidal 1).obj
      (hoCat.mk e)) hf).trans
        (Functor.congr_obj (hoPointsFunctor_naturality P.monoidal _) (hoCat.mk e))).symm) ≪≫
    (hoPointsFunctor P.monoidal 1).mapIso i⟩

/-- Products label tensor products, naturally in products of central algebras. -/
theorem exists_productIso :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∃ θ : ∀ {X Y Z : S.Obj}, BrTensCat.Product X.1 Y.1 Z.1 →
        (objLabel P X ⊗ objLabel P Y ≅ objLabel P Z),
      ∀ {X₁ X₂ X Y₁ Y₂ Y : S.Obj} {PX : BrTensCat.Product X₁.1 X₂.1 X.1}
        {PY : BrTensCat.Product Y₁.1 Y₂.1 Y.1} {C : S.One X₁ Y₁} {D : S.One X₂ Y₂} {E : S.One X Y},
          CentralAlg.Product C.1 D.1 PX PY E.1 →
            (arrLabel P C ⊗ₘ arrLabel P D) ≫ (θ PY).hom = (θ PX).hom ≫ arrLabel P E := by
  obtain ⟨θ, hnat, -⟩ := exists_tensorComparisons P.monoidal P.matchesProduct.1
  exact ⟨fun {X Y Z} T => θ ⟨(X, Y, Z), T⟩,
    fun {X₁ X₂ X Y₁ Y₂ Y PX PY C D E} h => hnat (τ := ⟨(X₁, X₂, X), PX⟩)
      (τ' := ⟨(Y₁, Y₂, Y), PY⟩) ⟨(C, D, E), h⟩⟩

end BraidedDualizability.Objects

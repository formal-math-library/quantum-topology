/-
The squares of a braided functor between two braided linear categories at their cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.TransportSquares
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The squares of a braided functor

A braided monoidal functor `g` between the categories of cells `K`, `K'` gives isomorphisms
`K'.mul (g x) (g y) ≅ g (K.mul x y)` and `K'.e 1 ≅ g (K.e 1)` from `μ` and `ε`.

* `TransportSquares.exists_functor_squares`: these extend to invertible squares at the products
  and at the units, which commute with the associators, the unitors and the braidings.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace TransportSquares

open FinSemisimpleLinCat DeligneSymMonBicat Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A A' : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalCategory A'.carrier] [BraidedCategory A'.carrier]
  (K : V.BraidedCells A) (K' : V.BraidedCells A') (g : A ⟶ A') [g.functor.Monoidal]

/-- The comparison of the products under a monoidal functor, read through the cells. -/
noncomputable def productComparison (x y : A) :
    K'.mul (g.functor.obj x) (g.functor.obj y) ≅ g.functor.obj (K.mul x y) :=
  (K'.μ _ _).symm ≪≫ Functor.Monoidal.μIso g.functor x y ≪≫ g.functor.mapIso (K.μ x y)

/-- The comparison of the units under a monoidal functor, read through the cells. -/
noncomputable def unitComparison :
    K'.e.functor.obj V.unitObj ≅ g.functor.obj (K.e.functor.obj V.unitObj) :=
  K'.ν.symm ≪≫ Functor.Monoidal.εIso g.functor ≪≫ g.functor.mapIso K.ν

/-- The comparison of the products is natural. -/
theorem productComparison_natural {x x' y y' : A} (f : x ⟶ x') (h : y ⟶ y') :
    K'.mulMap (g.functor.map f) (g.functor.map h) ≫ (productComparison K K' g x' y').hom =
      (productComparison K K' g x y).hom ≫ g.functor.map (K.mulMap f h) := by
  simp only [productComparison, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, K'.mulMap_eq, K.mulMap_eq, Category.assoc,
    Iso.hom_inv_id_assoc, Functor.map_comp, Iso.map_hom_inv_id_assoc]
  rw [μ_natural_assoc]

/-- The comparisons commute with the associativity isomorphisms. -/
theorem productComparison_assoc (x y z : A) :
    K'.assocIso (g.functor.obj x) (g.functor.obj y) (g.functor.obj z) ≪≫
        K'.m.functor.mapIso (V.pureIso (Iso.refl _) (productComparison K K' g y z)) ≪≫
          productComparison K K' g x (K.mul y z) =
      K'.m.functor.mapIso (V.pureIso (productComparison K K' g x y) (Iso.refl _)) ≪≫
        productComparison K K' g (K.mul x y) z ≪≫ g.functor.mapIso (K.assocIso x y z) := by
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom]
  change (K'.assocIso _ _ _).hom ≫ K'.mulMap (𝟙 _) (productComparison K K' g y z).hom ≫ _ =
    K'.mulMap (productComparison K K' g x y).hom (𝟙 _) ≫ _
  simp only [K'.mulMap_eq, K.assocIso_hom, K'.assocIso_hom, productComparison, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, id_tensorHom, tensorHom_id,
    Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp,
    Functor.map_comp, Iso.map_hom_inv_id_assoc]
  rw [μ_natural_left_assoc, μ_natural_right_assoc]
  simp only [← g.functor.map_comp_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc]
  simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.map_associator]
  simp

/-- The comparisons commute with the left unit isomorphisms. -/
theorem productComparison_leftUnit (x : A) :
    K'.m.functor.mapIso (V.pureIso (unitComparison K K' g) (Iso.refl (g.functor.obj x))) ≪≫
        productComparison K K' g (K.e.functor.obj V.unitObj) x ≪≫
          g.functor.mapIso (K.leftUnitIso x) =
      K'.leftUnitIso (g.functor.obj x) := by
  ext
  simp only [BraidedCells.leftUnitIso, Iso.trans_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom,
    Iso.symm_hom]
  change K'.mulMap _ (𝟙 _) ≫ _ ≫ g.functor.map (K.mulMap _ (𝟙 _) ≫ _) =
    K'.mulMap _ (𝟙 _) ≫ _
  simp only [K'.mulMap_eq, K.mulMap_eq, productComparison, unitComparison, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.εIso_hom,
    tensorHom_id, Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.comp_whiskerRight,
    Functor.map_comp, Iso.map_hom_inv_id_assoc]
  rw [μ_natural_left_assoc, ← g.functor.map_comp_assoc, ← MonoidalCategory.comp_whiskerRight,
    Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight, CategoryTheory.Functor.map_id, Category.id_comp]
  simp

/-- The comparisons commute with the right unit isomorphisms. -/
theorem productComparison_rightUnit (x : A) :
    K'.m.functor.mapIso (V.pureIso (Iso.refl (g.functor.obj x)) (unitComparison K K' g)) ≪≫
        productComparison K K' g x (K.e.functor.obj V.unitObj) ≪≫
          g.functor.mapIso (K.rightUnitIso x) =
      K'.rightUnitIso (g.functor.obj x) := by
  ext
  simp only [BraidedCells.rightUnitIso, Iso.trans_hom, Functor.mapIso_hom, pureIso, Iso.refl_hom,
    Iso.symm_hom]
  change K'.mulMap (𝟙 _) _ ≫ _ ≫ g.functor.map (K.mulMap (𝟙 _) _ ≫ _) =
    K'.mulMap (𝟙 _) _ ≫ _
  simp only [K'.mulMap_eq, K.mulMap_eq, productComparison, unitComparison, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.εIso_hom,
    id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.map_comp, Iso.map_hom_inv_id_assoc]
  rw [μ_natural_right_assoc, ← g.functor.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  simp

/-- The comparisons commute with the braiding isomorphisms. -/
theorem productComparison_braid (hg : ∀ x y : A,
      Functor.LaxMonoidal.μ g.functor x y ≫ g.functor.map (β_ x y).hom =
        (β_ (g.functor.obj x) (g.functor.obj y)).hom ≫ Functor.LaxMonoidal.μ g.functor y x)
    (x y : A) :
    K'.braidIso (g.functor.obj x) (g.functor.obj y) ≪≫ productComparison K K' g y x =
      productComparison K K' g x y ≪≫ g.functor.mapIso (K.braidIso x y) := by
  ext
  simp only [BraidedCells.braidIso, productComparison, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Functor.map_comp, Iso.map_hom_inv_id_assoc]
  rw [← reassoc_of% hg x y]

/-- A braided functor gives invertible squares at the products and at the units which commute
with the cells. -/
theorem exists_functor_squares (hg : ∀ x y : A,
      Functor.LaxMonoidal.μ g.functor x y ≫ g.functor.map (β_ x y).hom =
        (β_ (g.functor.obj x) (g.functor.obj y)).hom ≫ Functor.LaxMonoidal.μ g.functor y x) :
    ∃ (sm : V.monoidal.tensorHom g g ≫ K'.m ≅ K.m ≫ g)
      (se : 𝟙 V.monoidal.tensorUnit.unit ≫ K'.e ≅ K.e ≫ g),
      V.monoidal.tensorHom (V.monoidal.tensorHom g g) g ◁ K'.α.hom ≫
          (pasteSquare (V.monoidal.assocNat g g g)
            (pasteSquare (tensorSquare V (idSquare g) sm) sm)).hom =
        (pasteSquare (tensorSquare V sm (idSquare g)) sm).hom ≫ K.α.hom ▷ g ∧
      V.monoidal.tensorHom (𝟙 V.monoidal.tensorUnit.unit) g ◁ K'.l.hom ≫
          (V.monoidal.tensorUnit.lNat g).hom =
        (pasteSquare (tensorSquare V se (idSquare g)) sm).hom ≫ K.l.hom ▷ g ∧
      V.monoidal.tensorHom g (𝟙 V.monoidal.tensorUnit.unit) ◁ K'.r.hom ≫
          (V.monoidal.tensorUnit.rNat g).hom =
        (pasteSquare (tensorSquare V (idSquare g) se) sm).hom ≫ K.r.hom ▷ g ∧
      V.monoidal.tensorHom g g ◁ K'.c.hom ≫
          (pasteSquare (V.symmetric.braiding.bNat g g) sm).hom =
        sm.hom ≫ K.c.hom ▷ g := by
  obtain ⟨sm, hsm⟩ := V.box.exists_iso_of_pure (F := V.monoidal.tensorHom g g ≫ K'.m)
    (F' := K.m ≫ g)
    (fun x y => K'.m.functor.mapIso (V.box.mapPure g g x y) ≪≫ productComparison K K' g x y)
    fun {x x' y y'} f h => by
      simp only [categoryStruct_comp_functor, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
        Category.assoc]
      erw [← Category.assoc, ← K'.m.functor.map_comp, V.mapPure_natural g g f h,
        K'.m.functor.map_comp, Category.assoc]
      exact congrArg _ (productComparison_natural K K' g f h)
  obtain ⟨η, hη⟩ := V.generates_unitObj.exists_iso
    (F := (𝟙 V.monoidal.tensorUnit.unit ≫ K'.e).functor) (F' := (K.e ≫ g).functor)
    (fun _ => unitComparison K K' g) fun _ _ φ => by
      obtain ⟨a, rfl⟩ := V.exists_eq_smul φ
      simp [Functor.map_smul]
  have hse : appIso (Hom.isoMk η) V.unitObj = unitComparison K K' g :=
    Iso.ext (hη PUnit.unit)
  exact ⟨sm, Hom.isoMk η,
    assoc_square K K' g sm _ hsm (productComparison_assoc K K' g),
    leftUnit_square K K' g sm _ _ hsm _ hse (productComparison_leftUnit K K' g),
    rightUnit_square K K' g sm _ _ hsm _ hse (productComparison_rightUnit K K' g),
    braid_square K K' g sm _ hsm (productComparison_braid K K' g hg)⟩

end TransportSquares

end BordismPresentation

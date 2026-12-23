import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Canon.InfinityCat.CoherentNerve

/-!
# Simplicial subcategories

Let `C` be a simplicial category.  A type of objects `O` with a map to the objects of `C` and,
for every two of them, a subcomplex of the mapping object in `C` such that identities are members
and composites of members are members, form a simplicial category with a simplicial functor to
`C`, injective on mapping objects.  It is the device by which a simplicial category is cut out of
one whose mapping objects are easier to write down.

## Main definitions

* `InfinityCat.SimplicialSubcategory`: the data above;
* `InfinityCat.SimplicialSubcategory.Obj`: its objects, with the simplicial category structure;
* `InfinityCat.SimplicialSubcategory.inclusion`: the simplicial functor to `C`.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

namespace InfinityCat

/-- A simplicial subcategory of a simplicial category `C` on a type of objects `O`: a map `obj`
to the objects of `C` and subcomplexes of the mapping objects that contain the identities and
are closed under composition.

See more: standard textbooks
Convention: the map on objects need not be injective, so that objects of `C` with further structure can be the objects; with an injective one this is a subcategory in the usual sense, a collection of objects with a part of each of their mapping objects. -/
structure SimplicialSubcategory (C : Type u) [Category.{v} C] [SimplicialCategory C]
    (O : Type w) where
  /-- The object of `C` underlying an object. -/
  obj : O → C
  /-- The members of the mapping object. -/
  hom : ∀ x y : O, (sHom (obj x) (obj y)).Subcomplex
  /-- Identities are members. -/
  id_mem : ∀ x, homEquiv' (obj x) (obj x) (𝟙 (obj x)) ∈ (hom x x).obj (op ⦋0⦌)
  /-- Composites of members are members. -/
  comp_mem : ∀ {x y z : O} {d : SimplexCategoryᵒᵖ} {a : (sHom (obj x) (obj y)).obj d}
    {b : (sHom (obj y) (obj z)).obj d}, a ∈ (hom x y).obj d → b ∈ (hom y z).obj d →
      (sHomComp (obj x) (obj y) (obj z)).app d (a, b) ∈ (hom x z).obj d

namespace SimplicialSubcategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {O : Type w}
  (P : SimplicialSubcategory C O)

/-- The objects of a simplicial subcategory. -/
def Obj (_P : SimplicialSubcategory C O) : Type w :=
  O

/-- The maps of a simplicial subcategory: the maps of `C` that are members. -/
instance category : Category.{v} P.Obj where
  Hom x y := {f : P.obj x ⟶ P.obj y // homEquiv' _ _ f ∈ (P.hom x y).obj (op ⦋0⦌)}
  id x := ⟨𝟙 _, P.id_mem x⟩
  comp f g := ⟨f.1 ≫ g.1, by
    rw [CoherentNerve.homEquiv'_comp]
    exact P.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The composition of members. -/
noncomputable def homComp (x y z : P.Obj) :
    ((P.hom x y : SSet.{v}) ⊗ (P.hom y z : SSet.{v})) ⟶ (P.hom x z : SSet.{v}) :=
  Subcomplex.lift (((P.hom x y).ι ⊗ₘ (P.hom y z).ι) ≫ sHomComp _ _ _) (by
    rintro d _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
    exact P.comp_mem ha hb)

/-- The mapping objects of a simplicial subcategory are the subcomplexes of members. -/
noncomputable instance simplicialCategory : SimplicialCategory P.Obj where
  Hom x y := (P.hom x y : SSet.{v})
  id x := (SSet.unitHomEquiv _).symm
    ⟨homEquiv' (P.obj x) (P.obj x) (𝟙 _), P.id_mem x⟩
  comp := P.homComp
  id_comp x y := by
    rw [← cancel_mono (P.hom x y).ι]
    have h := EnrichedCategory.id_comp (V := SSet.{v}) (P.obj x) (P.obj y)
    ext d s
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h d) s.1)
    change (sHomComp _ _ _).app d ((sHom _ _).map (d.unop.const ⦋0⦌ 0).op
      (homEquiv' (P.obj x) (P.obj x) (𝟙 _)), s.1) = _
    rw [CoherentNerve.homEquiv'_id]
    exact congrArg (fun t => (sHomComp _ _ _).app d (t, s.1))
      (NatTrans.naturality_apply (eId SSet (P.obj x)) (d.unop.const ⦋0⦌ 0).op PUnit.unit).symm
  comp_id x y := by
    rw [← cancel_mono (P.hom x y).ι]
    have h := EnrichedCategory.comp_id (V := SSet.{v}) (P.obj x) (P.obj y)
    ext d s
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h d) s.1)
    change (sHomComp _ _ _).app d (s.1, (sHom _ _).map (d.unop.const ⦋0⦌ 0).op
      (homEquiv' (P.obj y) (P.obj y) (𝟙 _))) = _
    rw [CoherentNerve.homEquiv'_id]
    exact congrArg (fun t => (sHomComp _ _ _).app d (s.1, t))
      (NatTrans.naturality_apply (eId SSet (P.obj y)) (d.unop.const ⦋0⦌ 0).op PUnit.unit).symm
  assoc w x y z := by
    rw [← cancel_mono (P.hom w z).ι]
    have h := EnrichedCategory.assoc (V := SSet.{v}) (P.obj w) (P.obj x) (P.obj y) (P.obj z)
    ext d ⟨a, b, c⟩
    exact ConcreteCategory.congr_hom (congr_app h d)
      (show (sHom (P.obj w) (P.obj x) ⊗
        (sHom (P.obj x) (P.obj y) ⊗ sHom (P.obj y) (P.obj z)) : SSet.{v}).obj d from
          (a.1, b.1, c.1))
  homEquiv {x y} :=
    ({ toFun := fun f => ⟨homEquiv' _ _ f.1, f.2⟩
       invFun := fun v => ⟨(homEquiv' _ _).symm v.1, by
         rw [Equiv.apply_symm_apply]; exact v.2⟩
       left_inv := fun f => Subtype.ext ((homEquiv' _ _).symm_apply_apply f.1)
       right_inv := fun v => Subtype.ext ((homEquiv' _ _).apply_symm_apply v.1) } :
      (x ⟶ y) ≃ (P.hom x y : SSet.{v}) _⦋0⦌).trans (SSet.unitHomEquiv _).symm
  homEquiv_id _ := rfl
  homEquiv_comp {x y z} f g := by
    apply (SSet.unitHomEquiv _).injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    refine Subtype.ext ((CoherentNerve.homEquiv'_comp f.1 g.1).trans ?_)
    change _ = (sHomComp _ _ _).app (op ⦋0⦌)
      (((SSet.unitHomEquiv _) ((SSet.unitHomEquiv (P.hom x y : SSet.{v})).symm
          ⟨homEquiv' _ _ f.1, f.2⟩)).1,
        ((SSet.unitHomEquiv _) ((SSet.unitHomEquiv (P.hom y z : SSet.{v})).symm
          ⟨homEquiv' _ _ g.1, g.2⟩)).1)
    exact congrArg₂ (fun a b => (sHomComp _ _ _).app (op ⦋0⦌) (a, b))
      (congrArg Subtype.val ((SSet.unitHomEquiv (P.hom x y : SSet.{v})).apply_symm_apply
        ⟨homEquiv' _ _ f.1, f.2⟩)).symm
      (congrArg Subtype.val ((SSet.unitHomEquiv (P.hom y z : SSet.{v})).apply_symm_apply
        ⟨homEquiv' _ _ g.1, g.2⟩)).symm

/-- The simplicial functor from a simplicial subcategory to the category it is cut out of. -/
noncomputable def inclusion : EnrichedFunctor SSet.{v} P.Obj C where
  obj := P.obj
  map x y := (P.hom x y).ι
  map_id x := by
    apply (SSet.unitHomEquiv _).injective
    change ((SSet.unitHomEquiv _) ((SSet.unitHomEquiv (P.hom x x : SSet.{v})).symm
      ⟨homEquiv' (P.obj x) (P.obj x) (𝟙 _), P.id_mem x⟩)).1 = _
    exact (congrArg Subtype.val ((SSet.unitHomEquiv _).apply_symm_apply _)).trans
      (CoherentNerve.homEquiv'_id (P.obj x))
  map_comp x y z := rfl

end SimplicialSubcategory

end InfinityCat

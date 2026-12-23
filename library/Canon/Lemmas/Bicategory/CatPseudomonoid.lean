/-
Pseudomonoids in the cartesian monoidal bicategory of categories.
-/
import Canon.Lemmas.Bicategory.CatMonoidal
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Pseudomonoids in the bicategory of categories

In the cartesian monoidal bicategory `Cat` a multiplication on a category `V` is a functor
`T : V × V ⥤ V`, and an associator for it is a natural isomorphism with components
`T (T (x, y), z) ≅ T (x, T (y, z))`.  The pentagon equation of pseudomonoids for these cells is
the pentagon equation of Mac Lane for the components, and the triangle equation of
pseudomonoids is the triangle equation for the components.  So every monoidal category is a
pseudomonoid in `Cat`.

## Main statements

* `CategoryTheory.CatCartesian.pentagonLaw_iff`, `CategoryTheory.CatCartesian.triangleLaw_iff`:
  the two equations of pseudomonoids in `Cat`, in components.
* `CategoryTheory.CatCartesian.ofMonoidalCategory`: the pseudomonoid of a monoidal category.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

variable {V : Type u} [Category.{v} V] (T : V × V ⥤ V)

/-- The associator 2-cell of `Cat` of a natural isomorphism with components
`T (T (x, y), z) ≅ T (x, T (y, z))`. -/
def assocCell (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T) :
    tensorAssociator.tensorHom T.toCatHom (𝟙 (Cat.of V)) ≫ T.toCatHom ≅
      tensorAssociator.assocApp (Cat.of V) (Cat.of V) (Cat.of V) ≫
        tensorAssociator.tensorHom (𝟙 (Cat.of V)) T.toCatHom ≫ T.toCatHom :=
  Cat.Hom.isoMk a

set_option maxHeartbeats 4000000 in
-- the identity 2-cells of both pastings are removed one after the other
/-- The pentagon equation of pseudomonoids in `Cat`, for a functor `T : V × V ⥤ V` with a
natural isomorphism `a` with components `T (T (x, y), z) ≅ T (x, T (y, z))`, is the pentagon
equation for the components of `a`. -/
theorem pentagonLaw_iff
    (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T) :
    @Pseudomonoid.PentagonLaw _ _ _ (Cat.of V) pentagonator T.toCatHom (assocCell T a) ↔
      ∀ w x y z : V,
        T.map (a.hom.app ((w, x), y) ×ₘ 𝟙 z) ≫ a.hom.app ((w, T.obj (x, y)), z) ≫
            T.map (𝟙 w ×ₘ a.hom.app ((x, y), z)) =
          a.hom.app ((T.obj (w, x), y), z) ≫ a.hom.app ((w, x), T.obj (y, z)) := by
  refine Iff.trans (HasApp.eq_iff
    (C := prodObj (prodObj (prodObj (Cat.of V) (Cat.of V)) (Cat.of V)) (Cat.of V))
    (D := Cat.of V)
    (X := fun p : ((V × V) × V) × V => T.obj (T.obj (T.obj p.1.1, p.1.2), p.2))
    (Y := fun p : ((V × V) × V) × V => T.obj (p.1.1.1, T.obj (p.1.1.2, T.obj (p.1.2, p.2))))
    (Φ := fun p : ((V × V) × V) × V => T.map (a.hom.app p.1 ×ₘ 𝟙 p.2) ≫
      a.hom.app ((p.1.1.1, T.obj (p.1.1.2, p.1.2)), p.2) ≫
      T.map (𝟙 p.1.1.1 ×ₘ a.hom.app ((p.1.1.2, p.1.2), p.2)))
    (Ψ := fun p : ((V × V) × V) × V =>
      a.hom.app ((T.obj p.1.1, p.1.2), p.2) ≫ a.hom.app (p.1.1, T.obj (p.1.2, p.2)))
    (fun p => ?_) (fun p => ?_))
    ⟨fun h w x y z => h (((w, x), y), z), fun h p => h p.1.1.1 p.1.1.2 p.1.2 p.2⟩
  · refine HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.comp
      (HasApp.whiskerRight (HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom
        (HasApp.prodMap₂_left (hasApp_isoMk_hom a _) ?_) ?_)) _)
      (HasApp.isEqToHom_comp ?_ (HasApp.comp (HasApp.whiskerLeft _ (hasApp_isoMk_hom a _))
        (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_
          (HasApp.comp_isEqToHom (HasApp.whiskerLeft _ (HasApp.whiskerRight
            (HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom
              (HasApp.prodMap₂_right ?_ (hasApp_isoMk_hom a _)) ?_)) _)) ?_))))))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
  · refine HasApp.comp (HasApp.whiskerLeft _ (hasApp_isoMk_hom a _))
      (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_
        (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_
          (HasApp.comp_isEqToHom (HasApp.whiskerLeft _ (hasApp_isoMk_hom a _)) ?_))))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
        | apply IsEqToHom.prodMap₂

variable (u : Cat.chosenTerminal.{v, u} ⥤ V)

/-- The left unitor 2-cell of `Cat` of a natural isomorphism with components
`T (u, x) ≅ x`, for the unit functor `u` from the terminal category. -/
def leftUnitCell (l : u.prod (𝟭 V) ⋙ T ≅ CategoryTheory.Prod.snd _ V) :
    tensorAssociator.tensorHom u.toCatHom (𝟙 (Cat.of V)) ≫ T.toCatHom ≅
      tensorUnit.lApp (Cat.of V) :=
  Cat.Hom.isoMk l

/-- The right unitor 2-cell of `Cat` of a natural isomorphism with components
`T (x, u) ≅ x`, for the unit functor `u` from the terminal category. -/
def rightUnitCell (r : (𝟭 V).prod u ⋙ T ≅ CategoryTheory.Prod.fst V _) :
    tensorAssociator.tensorHom (𝟙 (Cat.of V)) u.toCatHom ≫ T.toCatHom ≅
      tensorUnit.rApp (Cat.of V) :=
  Cat.Hom.isoMk r

set_option maxHeartbeats 4000000 in
-- the identity 2-cells of both pastings are removed one after the other
/-- The triangle equation of pseudomonoids in `Cat`, for a functor `T : V × V ⥤ V`, a unit
functor `u` and natural isomorphisms `a`, `l`, `r` with components
`T (T (x, y), z) ≅ T (x, T (y, z))`, `T (u, x) ≅ x` and `T (x, u) ≅ x`, is the triangle
equation for the components. -/
theorem triangleLaw_iff
    (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T)
    (l : u.prod (𝟭 V) ⋙ T ≅ CategoryTheory.Prod.snd _ V)
    (r : (𝟭 V).prod u ⋙ T ≅ CategoryTheory.Prod.fst V _) :
    @Pseudomonoid.TriangleLaw _ _ _ (Cat.of V) _ twoUnitors T.toCatHom u.toCatHom (assocCell T a)
        (leftUnitCell T u l) (rightUnitCell T u r) ↔
      ∀ x y : V,
        a.hom.app ((x, u.obj unitPoint), y) ≫ T.map (𝟙 x ×ₘ l.hom.app (unitPoint, y)) =
          T.map (r.hom.app (x, unitPoint) ×ₘ 𝟙 y) := by
  refine Iff.trans (HasApp.eq_iff
    (C := prodObj (prodObj (Cat.of V) Cat.chosenTerminal) (Cat.of V))
    (D := Cat.of V)
    (X := fun p : (V × Cat.chosenTerminal.{v, u}) × V => T.obj (T.obj (p.1.1, u.obj p.1.2), p.2))
    (Y := fun p : (V × Cat.chosenTerminal.{v, u}) × V => T.obj (p.1.1, p.2))
    (Φ := fun p : (V × Cat.chosenTerminal.{v, u}) × V =>
      a.hom.app ((p.1.1, u.obj p.1.2), p.2) ≫ T.map (𝟙 p.1.1 ×ₘ l.hom.app (p.1.2, p.2)))
    (Ψ := fun p : (V × Cat.chosenTerminal.{v, u}) × V => T.map (r.hom.app p.1 ×ₘ 𝟙 p.2))
    (fun p => ?_) (fun p => ?_))
    ⟨fun h x y => h ((x, unitPoint), y), fun h p => h p.1.1 p.2⟩
  · refine HasApp.comp (HasApp.whiskerLeft _ (hasApp_isoMk_hom a _))
      (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_
        (HasApp.comp_isEqToHom (HasApp.whiskerLeft _ (HasApp.whiskerRight
          (HasApp.isEqToHom_comp ?_ (HasApp.prodMap₂_right ?_ (hasApp_isoMk_hom l _))) _)) ?_))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
  · refine HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.whiskerRight
      (HasApp.isEqToHom_comp ?_ (HasApp.prodMap₂_left (hasApp_isoMk_hom r _) ?_)) _))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-! ### Monoidal categories -/

section Monoidal

open MonoidalCategory

variable (V) [MonoidalCategory V]

/-- The associator of a monoidal category as a natural isomorphism between the two functors
`(V × V) × V ⥤ V`. -/
def associatorNatIso :
    (MonoidalCategory.tensor V).prod (𝟭 V) ⋙ MonoidalCategory.tensor V ≅
      prod.associator V V V ⋙ (𝟭 V).prod (MonoidalCategory.tensor V) ⋙
        MonoidalCategory.tensor V :=
  NatIso.ofComponents (fun p => α_ p.1.1 p.1.2 p.2) (by
    intro p q f
    exact associator_naturality f.1.1 f.1.2 f.2)

/-- The functor from the terminal category to a monoidal category which picks the unit. -/
abbrev unitFunctor : Cat.chosenTerminal.{v, u} ⥤ V :=
  (Functor.const _).obj (𝟙_ V)

/-- The left unitor of a monoidal category as a natural isomorphism between two functors
`1 × V ⥤ V`. -/
def leftUnitorNatIso :
    (unitFunctor V).prod (𝟭 V) ⋙ MonoidalCategory.tensor V ≅ CategoryTheory.Prod.snd _ V :=
  NatIso.ofComponents (fun p => λ_ p.2) (by
    intro p q f
    simp)

/-- The right unitor of a monoidal category as a natural isomorphism between two functors
`V × 1 ⥤ V`. -/
def rightUnitorNatIso :
    (𝟭 V).prod (unitFunctor V) ⋙ MonoidalCategory.tensor V ≅ CategoryTheory.Prod.fst V _ :=
  NatIso.ofComponents (fun p => ρ_ p.1) (by
    intro p q f
    simp)

/-- A monoidal category as a pseudomonoid in the cartesian monoidal bicategory `Cat`: the
multiplication is the tensor product functor, the unit is the unit object, and the 2-cells are
the associator and the unitors. -/
def ofMonoidalCategory : Pseudomonoid monoidalBicategory.{v, u} where
  carrier := Cat.of V
  mul := (MonoidalCategory.tensor V).toCatHom
  one := (unitFunctor V).toCatHom
  assoc := assocCell (MonoidalCategory.tensor V) (associatorNatIso V)
  leftUnit := leftUnitCell (MonoidalCategory.tensor V) (unitFunctor V) (leftUnitorNatIso V)
  rightUnit := rightUnitCell (MonoidalCategory.tensor V) (unitFunctor V) (rightUnitorNatIso V)
  pentagon := (pentagonLaw_iff (MonoidalCategory.tensor V) (associatorNatIso V)).2
    fun w x y z => by simp [associatorNatIso]
  triangle := (triangleLaw_iff (MonoidalCategory.tensor V) (unitFunctor V) (associatorNatIso V)
    (leftUnitorNatIso V) (rightUnitorNatIso V)).2 fun x y => by
    simp [associatorNatIso, leftUnitorNatIso, rightUnitorNatIso]

end Monoidal

end CategoryTheory.CatCartesian

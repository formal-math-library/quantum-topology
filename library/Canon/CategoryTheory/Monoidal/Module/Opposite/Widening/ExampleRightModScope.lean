import Canon.CategoryTheory.Monoidal.Module.Opposite

universe w v u v₁ u₁

open CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory

section ModLinear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {A : C} [MonObj A]

/-- The sum of two maps of left `A`-modules (`Mod.preadditive`) is computed in `C`,
`(f + g).hom = f.hom + g.hom`.

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem Mod.add_hom {M N : Mod C A} (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom :=
  rfl

/-- A scalar multiple of a map of left `A`-modules (`Mod.linear`) is computed in `C`,
`(r • f).hom = r • f.hom`.

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem Mod.smul_hom (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]
    {M N : Mod C A} (r : R) (f : M ⟶ N) : (r • f).hom = r • f.hom :=
  rfl

end ModLinear

section Scope

open scoped RightMod

/-- `RightMod` is wider than `Pr`: `Type u` carries no preadditive structure (a zero map
`PUnit ⟶ PEmpty` cannot exist), so it is no object of `Pr k`; yet for any monoid object `B` of
`Type u` the left action `RightMod.leftAction` of `Type u` on right `B`-modules stands, with
`c ⊙ₗ M` of underlying type `c ⊗ M.X`.

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.scope_types (B : Type u) [MonObj B] :
    IsEmpty (Preadditive (Type u)) ∧
      ∀ (c : Type u) (M : RightMod (Type u) B), (c ⊙ₗ M).X = (c ⊗ M.X : Type u) := by
  refine ⟨⟨fun P => ?_⟩, fun _ _ => rfl⟩
  let := P
  exact PEmpty.elim ((0 : (PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1}) PUnit.unit)

end Scope

section OverPr

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]
  [Pr.IsTensorCategory k A]

/-- A tensor category `A` in `Pr k` is monoidal preadditive: `X ⊗ -` and `- ⊗ Y` are additive,
as the tensor product is a 1-morphism of `Pr k` in each variable.

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem Pr.IsTensorCategory.monoidalPreadditive : MonoidalPreadditive A := by
  obtain ⟨hl, hr⟩ := Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
  refine
    { whiskerLeft_zero := fun {X _ _} => ?_
      zero_whiskerRight := fun {X _ _} => ?_
      whiskerLeft_add := fun {X _ _} f g => ?_
      add_whiskerRight := fun {X _ _} f g => ?_ }
  · have := (hl X).fst
    exact ((curriedTensor A).obj X).map_zero _ _
  · have := (hr X).fst
    exact ((curriedTensor A).flip.obj X).map_zero _ _
  · have := (hl X).fst
    exact ((curriedTensor A).obj X).map_add
  · have := (hr X).fst
    exact ((curriedTensor A).flip.obj X).map_add

/-- A tensor category `A` in `Pr k` is monoidal `k`-linear: `X ⊗ -` and `- ⊗ Y` are `k`-linear,
as the tensor product is a 1-morphism of `Pr k` in each variable.

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem Pr.IsTensorCategory.monoidalLinear :
    haveI := Pr.IsTensorCategory.monoidalPreadditive A
    MonoidalLinear k A := by
  obtain ⟨hl, hr⟩ := Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
  have := Pr.IsTensorCategory.monoidalPreadditive A
  refine
    { whiskerLeft_smul := fun X _ _ r f => ?_
      smul_whiskerRight := fun r _ _ f X => ?_ }
  · have := (hl X).fst
    have := (hl X).snd.1
    exact ((curriedTensor A).obj X).map_smul r f
  · have := (hr X).fst
    have := (hr X).snd.1
    exact ((curriedTensor A).flip.obj X).map_smul r f

open scoped RightMod in
/-- Over a tensor category `A` in `Pr k` and a monoid object `B` of `A`: with the two mixins
`Pr.IsTensorCategory.monoidalPreadditive` and `Pr.IsTensorCategory.monoidalLinear` in context,
instance search finds the preadditive, the `k`-linear and the left `A`-action structures of the
category of right `B`-modules, and they are `RightMod.preadditive`, `RightMod.linear` and
`RightMod.leftAction`.

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.instances_of_isTensorCategory (B : A) [MonObj B] :
    haveI := Pr.IsTensorCategory.monoidalPreadditive A
    haveI := Pr.IsTensorCategory.monoidalLinear A
    (inferInstance : Preadditive (RightMod A B)) = RightMod.preadditive (C := A) B ∧
      (inferInstance : Linear k (RightMod A B)) = RightMod.linear (C := A) B k ∧
      (inferInstance : MonoidalLeftAction A (RightMod A B)) = RightMod.leftAction :=
  ⟨rfl, rfl, rfl⟩

end OverPr

end CategoryTheory

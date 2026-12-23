import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.DeligneProduct.Solvable.MapBimod
import Canon.TensorCat.Deligne
import Canon.TensorCat.Graded
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Deligne products of solvable fusion categories: definitions

The constructions used to prove that a Deligne product of solvable fusion categories is
solvable.

* `CategoryTheory.Mon.prod`, `Bimod.prod`, `Bimod.prodFunctor`: the external product of two
  algebras, of two bimodules, in the product of two monoidal categories.
* `TensorCat.deligneMon T B B'`: the algebra `T (B, B')`.
* `TensorCat.deligneBimod T B B'`: the functor `(M, N) ↦ T (M, N)` from pairs of bimodules to
  bimodules over `T (B, B')`.
* `TensorCat.IsMultiplicativeDeligneProduct k T`: `T` exhibits a Deligne product and is
  compatible with units and tensor products up to isomorphism (no coherence).
* `TensorCat.IsDeligneProduct.leftDegree T γ g`: the direct sums of objects `T (X, Y)` with
  `X` of degree `g`.
-/

universe w v v₁ v₂ u₁ u₂ u₃ x

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The external product of two algebras, an algebra of the product category. -/
def Mon.prod (B : Mon C) (B' : Mon D) : Mon (C × D) where
  X := (B.X, B'.X)
  mon :=
    { one := Prod.mkHom η[B.X] η[B'.X]
      mul := Prod.mkHom μ[B.X] μ[B'.X]
      one_mul := Prod.ext (MonObj.one_mul B.X) (MonObj.one_mul B'.X)
      mul_one := Prod.ext (MonObj.mul_one B.X) (MonObj.mul_one B'.X)
      mul_assoc := Prod.ext (MonObj.mul_assoc B.X) (MonObj.mul_assoc B'.X) }

end CategoryTheory

namespace Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {A₁ A₂ : Mon C} {A₁' A₂' : Mon D}

/-- The external product of two bimodules, a bimodule of the product category over the
external products of the algebras. -/
def prod (M : Bimod A₁ A₂) (N : Bimod A₁' A₂') : Bimod (Mon.prod A₁ A₁') (Mon.prod A₂ A₂') where
  X := (M.X, N.X)
  actLeft := Prod.mkHom M.actLeft N.actLeft
  actRight := Prod.mkHom M.actRight N.actRight
  one_actLeft := Prod.ext M.one_actLeft N.one_actLeft
  left_assoc := Prod.ext M.left_assoc N.left_assoc
  actRight_one := Prod.ext M.actRight_one N.actRight_one
  right_assoc := Prod.ext M.right_assoc N.right_assoc
  middle_assoc := Prod.ext M.middle_assoc N.middle_assoc

/-- The external product of bimodules, as a functor. -/
def prodFunctor : Bimod A₁ A₂ × Bimod A₁' A₂' ⥤ Bimod (Mon.prod A₁ A₁') (Mon.prod A₂ A₂') where
  obj p := prod p.1 p.2
  map f :=
    { hom := Prod.mkHom f.1.hom f.2.hom
      left_act_hom := Prod.ext f.1.left_act_hom f.2.left_act_hom
      right_act_hom := Prod.ext f.1.right_act_hom f.2.right_act_hom }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

end Bimod

namespace TensorCat

section Defs

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E]
  (T : C × D ⥤ E) [T.LaxMonoidal] (B : Mon C) (B' : Mon D)

/-- The algebra `T (B, B')` of the target of a lax monoidal functor of two variables. -/
def deligneMon : Mon E := T.mapMon.obj (Mon.prod B B')

/-- The functor `(M, N) ↦ T (M, N)` from pairs of bimodules to bimodules over `T (B, B')`:
the algebra `T (B, B')` acts on `T (M, N)` through the actions of `B` on `M` and of `B'` on
`N`. -/
def deligneBimod : BimodCatB B × BimodCatB B' ⥤ BimodCatB (deligneMon T B B') :=
  (Bimod.prodFunctor (A₁ := B) (A₂ := B) (A₁' := B') (A₂' := B') ⋙
    T.mapBimod (A₁ := Mon.prod B B') (A₂ := Mon.prod B B') :)

end Defs

section Multiplicative

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- A functor `T : C × D ⥤ E` between `k`-linear monoidal categories exhibits `E` as a Deligne
product of `C` and `D` compatibly with the tensor products, up to isomorphism: it exhibits
`E` as the Deligne product, `T (𝟙, 𝟙)` is isomorphic to the unit object, and
`T (X, Y) ⊗ T (X', Y')` is isomorphic to `T (X ⊗ X', Y ⊗ Y')`. No coherence is asked. -/
structure IsMultiplicativeDeligneProduct (T : C × D ⥤ E) : Prop
    extends IsDeligneProduct k T where
  /-- The image of the pair of unit objects is the unit object. -/
  unit : Nonempty (T.obj (𝟙_ C, 𝟙_ D) ≅ 𝟙_ E)
  /-- The tensor product of two images is the image of the pair of tensor products. -/
  tensor (X X' : C) (Y Y' : D) :
    Nonempty (T.obj (X, Y) ⊗ T.obj (X', Y') ≅ T.obj (X ⊗ X', Y ⊗ Y'))

variable {k}

/-- The objects of a Deligne product that are direct sums of objects `T (X, Y)` with `X`
homogeneous of degree `g` for a grading of the first factor. -/
def IsDeligneProduct.leftDegree (T : C × D ⥤ E) {G : Type x} [Group G] (γ : Grading G C)
    (g : G) : ObjectProperty E := fun Z =>
  ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (b : Bicone fun i => T.obj (X i, Y i)),
    (∀ i, γ.component g (X i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)

end Multiplicative

end TensorCat

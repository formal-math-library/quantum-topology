/-
Modules of bimonads, Hopf monads, their antipodes and R-matrices.
-/
import Canon.CategoryTheory.Monad.HopfMonad.Bimonad
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Hopf monads

Let `T` be a monad on a monoidal category `C` whose functor is opmonoidal (comonoidal), that is,
an instance of Mathlib's `Functor.OplaxMonoidal`, with comultiplication `δ` and counit `η`, and
satisfies the laws `IsBimonad` of a bimonad where these are needed.

## Main definitions

* `CategoryTheory.Monad.Algebra.monoidalCategory T`: the monoidal category of modules
  (Eilenberg–Moore algebras) of a bimonad.
* `CategoryTheory.Monad.leftFusion`, `CategoryTheory.Monad.rightFusion`: the fusion operators.
* `CategoryTheory.Monad.IsHopfMonad T`: a bimonad whose fusion operators are invertible.
* `CategoryTheory.Monad.LeftAntipode`, `CategoryTheory.Monad.RightAntipode`: antipodes, for
  categories with the duals that they need.
* `CategoryTheory.Monad.IsRMatrix T R`: `R` is an R-matrix of the Hopf monad `T`.
* `CategoryTheory.Monad.IsBimonadHom f`: the morphism of monads `f` is opmonoidal.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory
open Functor.OplaxMonoidal (δ δ_natural_assoc δ_comp_η_tensorHom δ_comp_η_tensorHom_assoc δ_comp_tensorHom_η δ_comp_tensorHom_η_assoc)


variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : Monad C) [T.toFunctor.OplaxMonoidal]

attribute [reassoc] IsBimonad.unit_δ IsBimonad.mul_δ

namespace Algebra

variable {T} [T.IsBimonad]

/-- The monoidal category of modules (Eilenberg–Moore algebras) of a bimonad `T`:
`(M, r) ⊗ (N, s) = (M ⊗ N, (r ⊗ s) T₂(M, N))` with unit `(𝟙, T₀)`; tensor products of morphisms
and the coherence isomorphisms are those of `C`, so that the forgetful functor to `C` is strict
monoidal.

See more: bruguieres-virelizier-quantum-double-hopf p.13
Convention: the monoidal category of the first sentence of part (a); that this gives a bijection between bimonad structures and monoidal structures with strict monoidal forgetful functor is a theorem about it, not part of the definition. -/
@[simps! -isSimp, instance_reducible]
def monoidalCategory : MonoidalCategory T.Algebra where
  tensorObj M N :=
    { A := M.A ⊗ N.A
      a := δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)
      unit := by
        rw [IsBimonad.unit_δ_assoc, tensorHom_comp_tensorHom, M.unit, N.unit, id_tensorHom_id]
      assoc := by
        rw [IsBimonad.mul_δ_assoc, tensorHom_comp_tensorHom, M.assoc, N.assoc, T.map_comp,
          Category.assoc, ← δ_natural_assoc T.toFunctor, tensorHom_comp_tensorHom] }
  tensorUnit :=
    { A := 𝟙_ C
      a := Functor.OplaxMonoidal.η T.toFunctor
      unit := IsBimonad.unit_counit
      assoc := IsBimonad.mul_counit }
  whiskerLeft M _ _ f :=
    { f := 𝟙 M.A ⊗ₘ f.f
      h := by
        simp only [Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, Category.comp_id,
          T.map_id, Category.id_comp, f.h] }
  whiskerRight f N :=
    { f := f.f ⊗ₘ 𝟙 N.A
      h := by
        simp only [Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, Category.comp_id,
          T.map_id, Category.id_comp, f.h] }
  tensorHom f g :=
    { f := f.f ⊗ₘ g.f
      h := by
        simp only [Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, f.h, g.h] }
  associator M N P := isoMk (α_ M.A N.A P.A) (by
    simp only [Category.assoc]
    rw [← Category.id_comp M.a, ← Category.id_comp P.a, ← tensorHom_comp_tensorHom,
      ← tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, Category.id_comp, Category.id_comp,
      Category.assoc, associator_naturality,
      ← Functor.OplaxMonoidal.associativity_assoc])
  leftUnitor M := isoMk (λ_ M.A) (by
    simp only [Category.assoc]
    rw [δ_comp_η_tensorHom_assoc]
    simp)
  rightUnitor M := isoMk (ρ_ M.A) (by
    simp only [Category.assoc]
    rw [δ_comp_tensorHom_η_assoc]
    simp)
  tensorHom_def f g := by ext; simp [tensorHom_def]
  id_tensorHom_id M N := by ext; simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by ext; simp
  whiskerLeft_id M N := by ext; simp
  id_whiskerRight M N := by ext; simp
  associator_naturality f₁ f₂ f₃ := by ext; exact associator_naturality f₁.f f₂.f f₃.f
  leftUnitor_naturality f := by ext; simp
  rightUnitor_naturality f := by ext; simp
  pentagon M N P Q := by ext; simp
  triangle M N := by ext; simp

end Algebra

/-- The **left fusion operator** of an opmonoidal monad,
`H^l_{X,Y} = (TX ⊗ μ_Y) T₂(X, TY) : T(X ⊗ TY) ⟶ TX ⊗ TY`.

See more: Bruguières–Lack–Virelizier, Hopf monads on monoidal categories, §2.6 -/
def leftFusion (X Y : C) : T.obj (X ⊗ T.obj Y) ⟶ T.obj X ⊗ T.obj Y :=
  δ T.toFunctor X (T.obj Y) ≫ T.obj X ◁ T.μ.app Y

/-- The **right fusion operator** of an opmonoidal monad,
`H^r_{X,Y} = (μ_X ⊗ TY) T₂(TX, Y) : T(TX ⊗ Y) ⟶ TX ⊗ TY`.

See more: Bruguières–Lack–Virelizier, Hopf monads on monoidal categories, §2.6 -/
def rightFusion (X Y : C) : T.obj (T.obj X ⊗ Y) ⟶ T.obj X ⊗ T.obj Y :=
  δ T.toFunctor (T.obj X) Y ≫ T.μ.app X ▷ T.obj Y

/-- A **Hopf monad** on a monoidal category: a bimonad whose left and right fusion operators are
invertible.

See more: Bruguières–Lack–Virelizier, Hopf monads on monoidal categories, §2.7
Convention: invertibility of the fusion operators is the definition; no duals are asked of the category, and on a rigid category it is equivalent to the existence of both antipodes. -/
class IsHopfMonad : Prop extends T.IsBimonad where
  /-- The left fusion operators are invertible. -/
  isIso_leftFusion : ∀ X Y : C, IsIso (T.leftFusion X Y)
  /-- The right fusion operators are invertible. -/
  isIso_rightFusion : ∀ X Y : C, IsIso (T.rightFusion X Y)

section Antipodes

/-- A **left antipode** of a bimonad `T` on a category with left duals `∨X`: a natural family
`s_X : T(∨(TX)) ⟶ ∨X` with `T₀ T(ev_X) T(∨η_X ⊗ X) = ev_{TX} (s_{TX} T(∨μ_X) ⊗ TX) T₂(∨TX, X)`
and `(η_X ⊗ ∨X) coev_X T₀ = (μ_X ⊗ s_X) T₂(TX, ∨TX) T(coev_{TX})`.

See more: bruguieres-virelizier-quantum-double-hopf p.11
Convention: the source's left dual `∨X`, with evaluation `∨X ⊗ X ⟶ 𝟙`, is Mathlib's right dual `Xᘁ`; the definition asks for the opmonoidal structure alone, the bimonad laws being `IsBimonad`. -/
structure LeftAntipode [RightRigidCategory C] where
  /-- The component at `X`. -/
  app : ∀ X : C, T.obj (T.obj X)ᘁ ⟶ Xᘁ
  /-- The axiom for the evaluation. -/
  evaluation : ∀ X : C,
    T.map ((rightAdjointMate (T.η.app X)) ▷ X ≫ ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η T.toFunctor =
      δ T.toFunctor (T.obj X)ᘁ X ≫
        (T.map (rightAdjointMate (T.μ.app X)) ≫ app (T.obj X)) ▷ T.obj X ≫ ε_ (T.obj X) (T.obj X)ᘁ
  /-- The axiom for the coevaluation. -/
  coevaluation : ∀ X : C,
    Functor.OplaxMonoidal.η T.toFunctor ≫ η_ X Xᘁ ≫ T.η.app X ▷ Xᘁ =
      T.map (η_ (T.obj X) (T.obj X)ᘁ) ≫ δ T.toFunctor (T.obj X) (T.obj X)ᘁ ≫
        (T.μ.app X ⊗ₘ app X)
  /-- Naturality. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y), T.map (rightAdjointMate (T.map f)) ≫ app X = app Y ≫ rightAdjointMate f

/-- A **right antipode** of a bimonad `T` on a category with right duals `X∨`: a natural family
`s_X : T((TX)∨) ⟶ X∨` with `T₀ T(ev'_X) T(X ⊗ η_X∨) = ev'_{TX} (TX ⊗ s_{TX} T(μ_X∨)) T₂(X, TX∨)`
and `(X∨ ⊗ η_X) coev'_X T₀ = (s_X ⊗ μ_X) T₂(TX∨, TX) T(coev'_{TX})`.

See more: bruguieres-virelizier-quantum-double-hopf p.11
Convention: the source's right dual `X∨`, with evaluation `X ⊗ X∨ ⟶ 𝟙`, is Mathlib's left dual `ᘁX`; the definition asks for the opmonoidal structure alone, the bimonad laws being `IsBimonad`. -/
structure RightAntipode [LeftRigidCategory C] where
  /-- The component at `X`. -/
  app : ∀ X : C, T.obj (ᘁ(T.obj X)) ⟶ (ᘁX)
  /-- The axiom for the evaluation. -/
  evaluation : ∀ X : C,
    T.map (X ◁ (leftAdjointMate (T.η.app X)) ≫ ε_ (ᘁX) X) ≫ Functor.OplaxMonoidal.η T.toFunctor =
      δ T.toFunctor X (ᘁ(T.obj X)) ≫
        T.obj X ◁ (T.map (leftAdjointMate (T.μ.app X)) ≫ app (T.obj X)) ≫ ε_ (ᘁ(T.obj X)) (T.obj X)
  /-- The axiom for the coevaluation. -/
  coevaluation : ∀ X : C,
    Functor.OplaxMonoidal.η T.toFunctor ≫ η_ (ᘁX) X ≫ (ᘁX) ◁ T.η.app X =
      T.map (η_ (ᘁ(T.obj X)) (T.obj X)) ≫ δ T.toFunctor (ᘁ(T.obj X)) (T.obj X) ≫
        (app X ⊗ₘ T.μ.app X)
  /-- Naturality. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y), T.map (leftAdjointMate (T.map f)) ≫ app X = app Y ≫ leftAdjointMate f

end Antipodes

/-- An **R-matrix** of a Hopf monad `T` on a category with duals: a natural family
`R_{X,Y} : X ⊗ Y ⟶ TY ⊗ TX` with
`(μ_Y ⊗ μ_X) R_{TX,TY} T₂(X,Y) = (μ_Y ⊗ μ_X) T₂(TY,TX) T(R_{X,Y})`, the two identities for
`R_{X⊗Y,Z}` and `R_{X,Y⊗Z}`, and `(TX ⊗ T₀) R_{𝟙,X} = η_X = (T₀ ⊗ TX) R_{X,𝟙}`. A Hopf monad
with an R-matrix is quasitriangular; its modules are then braided.

See more: bruguieres-virelizier-quantum-double-hopf p.14
Convention: the five equations of the definition; of the autonomous category only the duals `Xᘁ` are asked, which already make `(s ⊗ r) R_{M,N}` invertible on modules, so no invertibility is part of the definition. -/
structure IsRMatrix [RightRigidCategory C] [T.IsHopfMonad]
    (R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X) : Prop where
  /-- Naturality in both arguments. -/
  natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (f ⊗ₘ g) ≫ R X' Y' = R X Y ≫ (T.map g ⊗ₘ T.map f)
  /-- Compatibility with the comultiplication. -/
  comm_δ : ∀ X Y : C,
    T.map (R X Y) ≫ δ T.toFunctor (T.obj Y) (T.obj X) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
      δ T.toFunctor X Y ≫ R (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X)
  /-- The value at a tensor product in the first argument. -/
  tensor_left : ∀ X Y Z : C,
    R (X ⊗ Y) Z ≫ T.obj Z ◁ δ T.toFunctor X Y =
      (α_ X Y Z).hom ≫ X ◁ R Y Z ≫ (α_ X (T.obj Z) (T.obj Y)).inv ≫
        R X (T.obj Z) ▷ T.obj Y ≫ (T.μ.app Z ▷ T.obj X) ▷ T.obj Y ≫
          (α_ (T.obj Z) (T.obj X) (T.obj Y)).hom
  /-- The value at a tensor product in the second argument. -/
  tensor_right : ∀ X Y Z : C,
    R X (Y ⊗ Z) ≫ δ T.toFunctor Y Z ▷ T.obj X =
      (α_ X Y Z).inv ≫ R X Y ▷ Z ≫ (α_ (T.obj Y) (T.obj X) Z).hom ≫
        T.obj Y ◁ R (T.obj X) Z ≫ T.obj Y ◁ T.obj Z ◁ T.μ.app X ≫
          (α_ (T.obj Y) (T.obj Z) (T.obj X)).inv
  /-- The value at the unit in the first argument. -/
  unit_left : ∀ X : C,
    R (𝟙_ C) X ≫ T.obj X ◁ Functor.OplaxMonoidal.η T.toFunctor ≫ (ρ_ (T.obj X)).hom = (λ_ X).hom ≫ T.η.app X
  /-- The value at the unit in the second argument. -/
  unit_right : ∀ X : C,
    R X (𝟙_ C) ≫ Functor.OplaxMonoidal.η T.toFunctor ▷ T.obj X ≫ (λ_ (T.obj X)).hom = (ρ_ X).hom ≫ T.η.app X

/-- A morphism of monads `f : T ⟶ T'` between opmonoidal monads is a **morphism of bimonads** when
it is opmonoidal: `T'₂(X,Y) f_{X⊗Y} = (f_X ⊗ f_Y) T₂(X,Y)` and `T'₀ f_𝟙 = T₀`.

See more: bruguieres-virelizier-quantum-double-hopf p.15 -/
structure IsBimonadHom {T T' : Monad C} [T.toFunctor.OplaxMonoidal] [T'.toFunctor.OplaxMonoidal]
    (f : T ⟶ T') : Prop where
  /-- Compatibility with the comultiplications. -/
  app_δ : ∀ X Y : C, f.app (X ⊗ Y) ≫ δ T'.toFunctor X Y =
    δ T.toFunctor X Y ≫ (f.app X ⊗ₘ f.app Y)
  /-- Compatibility with the counits. -/
  app_counit : f.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η T'.toFunctor =
    Functor.OplaxMonoidal.η T.toFunctor

end CategoryTheory.Monad

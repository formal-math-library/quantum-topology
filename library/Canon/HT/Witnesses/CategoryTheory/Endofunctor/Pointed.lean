import Canon.CategoryTheory.Endofunctor.Pointed
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.List.Monad

open CategoryTheory Limits

namespace HT.Witnesses.CategoryTheory.Endofunctor.Pointed

/-- The graph factorization `X → X × Y → Y` of functions, functorial in the arrow. -/
def graphFactorization : MorphismProperty.FunctorialFactorizationData
    (MorphismProperty.monomorphisms (Type)) (⊤ : MorphismProperty (Type)) where
  Z :=
    { obj f := f.left × f.right
      map φ := TypeCat.ofHom fun z ↦ (φ.left z.1, φ.right z.2) }
  i :=
    { app f := TypeCat.ofHom fun x ↦ (x, f.hom x)
      naturality _ _ φ := by
        ext x
        exacts [rfl, types_congr_hom φ.w x] }
  p := { app _ := TypeCat.ofHom Prod.snd }
  hi _ := (mono_iff_injective _).2 fun _ _ h ↦ congrArg Prod.fst h
  hp _ := trivial

/-- The arrow `ℤ × ℕ → ℕ`, the second projection. -/
abbrev snd : Arrow (Type) := Arrow.mk (TypeCat.ofHom (Prod.snd : ℤ × ℕ → ℕ))

/-- The arrow `ℕ → ℤ`, the inclusion. -/
abbrev incl : Arrow (Type) := Arrow.mk (TypeCat.ofHom (Nat.cast : ℕ → ℤ))

/-- The maybe functor `X ↦ Option X`, pointed by `some`. -/
abbrev optionPointed : PointedEndofunctor (Type) :=
  PointedEndofunctor.ofMonad.obj (ofTypeMonad Option)

/-- The list functor `X ↦ List X`, pointed by `x ↦ [x]`. -/
abbrev listPointed : PointedEndofunctor (Type) :=
  PointedEndofunctor.ofMonad.obj (ofTypeMonad List)

/-- The algebra `(ℕ, none ↦ 0, some n ↦ n)` of the maybe functor (a pointed set). -/
def natOptionAlgebra : optionPointed.Algebra where
  A := ℕ
  a := TypeCat.ofHom fun o ↦ o.getD 0
  unit := rfl

/-- The right factor functor `R f = (X × Y → Y)` of the graph factorization on `Type`, pointed by
`η_f = (x ↦ (x, f x), 1) : f ⟶ R f`. -/
def inhabitant_PointedEndofunctor : PointedEndofunctor (Arrow (Type)) :=
  graphFactorization.pointedR

/-- The left factor functor `L f = (x ↦ (x, f x) : X → X × Y)` of the graph factorization on
`Type`, copointed by `ε_f = (1, Prod.snd) : L f ⟶ f`. -/
def inhabitant_CopointedEndofunctor : CopointedEndofunctor (Arrow (Type)) :=
  graphFactorization.copointedL

/-- The map of pointed endofunctors `Option ⟶ List`, `Option.toList`: it sends `some x` to `[x]`. -/
def inhabitant_Hom : PointedEndofunctor.Hom optionPointed listPointed where
  τ :=
    { app _ := TypeCat.ofHom Option.toList
      naturality _ _ f := by
        ext o
        cases o <;> rfl }
  comm _ := rfl

/-- The projection `ℤ × ℕ → ℕ` as an algebra for the pointed right factor functor of the graph
factorization: the structure map `(z, n, m) ↦ (z, m)` solves the lifting problem `ε_f : L f ⟶ f`. -/
def inhabitant_Algebra : graphFactorization.pointedR.Algebra where
  A := snd
  a := Arrow.homMk (TypeCat.ofHom fun q : (ℤ × ℕ) × ℕ ↦ (q.1.1, q.2)) (𝟙 _) rfl
  unit := rfl

/-- Doubling `n ↦ 2n`, an endomorphism of the algebra `(ℕ, none ↦ 0, some n ↦ n)` of the maybe
functor. -/
def inhabitant_Algebra_Hom :
    PointedEndofunctor.Algebra.Hom natOptionAlgebra natOptionAlgebra where
  f := TypeCat.ofHom fun n : ℕ ↦ 2 * n
  h := by
    ext o
    cases o <;> rfl

/-- The stage `(X₁, X₂)` of Kelly's construction of the free monad on the maybe functor:
`X₁ = Option`, `X₂` the coequalizer of `Option (some)` and `some_{Option}` on `Option²`. -/
noncomputable def inhabitant_FreeMonadStage : PointedEndofunctor.FreeMonadStage optionPointed :=
  PointedEndofunctor.freeMonadStage optionPointed 1

/-- The inclusion `ℕ → ℤ` as a coalgebra for the copointed left factor functor of the graph
factorization: the structure map `(1, z ↦ (z.toNat, z))` solves `η_f : f ⟶ R f`. -/
def inhabitant_Coalgebra : CopointedEndofunctor.Coalgebra graphFactorization.copointedL where
  A := incl
  a := Arrow.homMk (𝟙 _) (TypeCat.ofHom fun z : ℤ ↦ (z.toNat, z)) (by
    ext n
    exact Prod.ext (Int.toNat_natCast n).symm rfl)
  counit := rfl

end HT.Witnesses.CategoryTheory.Endofunctor.Pointed


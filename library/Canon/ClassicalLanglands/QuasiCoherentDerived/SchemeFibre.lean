import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.DeltaCut
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# The simplices of a family over one scheme

A family of derived infinity-categories of quasi-coherent sheaves is a map `q` to the nerve of
the product of the opposite of a category of schemes over a base `S` and the category of pointed
finite sets.  This file names the projections, vertices and edges of that base, the simplices of
the family over one scheme, the monoidal infinity-category that they give over the simplex
category, and its transport along a morphism of schemes.

## Main definitions

* `AlgebraicGeometry.Scheme.operatorBase.pt`, `operatorBase.edge`: vertices and edges of the base.
* `AlgebraicGeometry.Scheme.schemeFibre`: the simplices over a scheme, with any number of points.
* `AlgebraicGeometry.Scheme.monoidalQCoh`: the monoidal infinity-category over a scheme.
* `AlgebraicGeometry.Scheme.IsMonoidalPullback`: monoidal pullback along a morphism of schemes.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Limits

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- The projection of the base of a family to the nerve of the schemes. -/
noncomputable def operatorBase.toSchemes : operatorBase P ⟶ nerve P.FullSubcategoryᵒᵖ :=
  nerveMap (CategoryTheory.Prod.fst _ _)

/-- The projection of the base of a family to the nerve of pointed finite sets. -/
noncomputable def operatorBase.toFinPointed : operatorBase P ⟶ NFin.{u + 1} where
  app _ := ↾fun x => (x ⋙ CategoryTheory.Prod.snd P.FullSubcategoryᵒᵖ FinPtd.{u + 1} :
    ComposableArrows FinPtd.{u + 1} _)
  naturality _ _ _ := rfl

/-- The vertex of the base given by a scheme and a number of points. -/
noncomputable def operatorBase.pt (X : P.FullSubcategory) (n : ℕ) : (operatorBase P) _⦋0⦌ :=
  nerveEquiv.symm ((op X, FinPtd.of n) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})

/-- The edge of the base given by a morphism of schemes, backwards, and a map of pointed finite
sets. -/
noncomputable def operatorBase.edge {X Y : P.FullSubcategory} (f : Y ⟶ X) {m n : ℕ}
    (α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n) : SSet.Edge (operatorBase.pt X m)
      (operatorBase.pt Y n) :=
  nerve.edgeMk (C := P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) (x := (op X, FinPtd.of m))
    (y := (op Y, FinPtd.of n)) (f.op, α)

variable {E : SSet.{u + 1}} (q : E ⟶ operatorBase P)

/-- The simplices of the family over the scheme `X`, with any number of points.

See more: standard textbooks -/
noncomputable abbrev schemeFibre (X : P.FullSubcategory) : E.Subcomplex :=
  fibre (q ≫ operatorBase.toSchemes) (nerveEquiv.symm (op X))

/-- The monoidal infinity-category `D(X)^⊗` over `N(Δᵒᵖ)` that comes from the symmetric monoidal
one in the family. -/
noncomputable abbrev monoidalQCoh (X : P.FullSubcategory) : SSet.{u + 1} :=
  pullback ((schemeFibre q X).ι ≫ q ≫ operatorBase.toFinPointed) (NDelta.cut.{u + 1} 1)

/-- The projection of `D(X)^⊗` to `N(Δᵒᵖ)`. -/
noncomputable def monoidalQCoh.proj (X : P.FullSubcategory) :
    monoidalQCoh q X ⟶ NDelta.{u + 1} 1 :=
  pullback.snd _ _

/-- The inclusion of `D(X)^⊗` in the family. -/
noncomputable def monoidalQCoh.incl (X : P.FullSubcategory) : monoidalQCoh q X ⟶ E :=
  pullback.fst _ _ ≫ (schemeFibre q X).ι

/-- A map `F : D(X)^⊗ ⟶ D(Y)^⊗` is a *monoidal derived pullback* along `f : Y ⟶ X` if it is over
`N(Δᵒᵖ)` and there is a transformation in the family to it from the inclusion of `D(X)^⊗`, lying
over the edge of schemes given by `f` and fixing the pointed finite sets, all whose components are
coCartesian edges.  Here `D(X)^⊗` carries the associative monoidal structure that underlies the
symmetric one of a family. -/
def IsMonoidalPullback {X Y : P.FullSubcategory} (f : Y ⟶ X)
    (F : monoidalQCoh q X ⟶ monoidalQCoh q Y) : Prop :=
  F ≫ monoidalQCoh.proj q Y = monoidalQCoh.proj q X ∧
    ∃ h : monoidalQCoh q X ⊗ Δ[1] ⟶ E,
      ι₀ ≫ h = monoidalQCoh.incl q X ∧ ι₁ ≫ h = F ≫ monoidalQCoh.incl q Y ∧
      h ≫ q ≫ operatorBase.toSchemes = snd _ _ ≫
        yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge ∧
      h ≫ q ≫ operatorBase.toFinPointed =
        fst _ _ ≫ monoidalQCoh.proj q X ≫ NDelta.cut 1 ∧
      ∀ k, IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))

end AlgebraicGeometry.Scheme

import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.Geometry.RingedSpace.SheafedSpace
import Mathlib.Topology.Category.TopCommRingCat

/-!
# Continuous valuations on ind-topological rings

The category of spaces with a sheaf of ind-topological rings and continuous valuations on the
stalks, used for the adic spectra of Huber pairs that need not be sheafy.

## Main definitions

* `AlgebraicGeometry.IndContinuousValuation`: a continuous valuation on an ind-topological ring.
* `AlgebraicGeometry.IndValuedTopRingedSpace`: the objects, with their category structure.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A continuous valuation on an ind-topological ring `A = ⸢lim⸣ Aᵢ`: for every topological ring
`B` and map `φ : B → A` a continuous valuation `|·|_φ` on `B`, compatible with precomposition
(`|a|_{φ∘g} ≤ |b|_{φ∘g} ↔ |g a|_φ ≤ |g b|_φ`); on `Aᵢ → A` these are the compatible system. -/
@[ext]
structure IndContinuousValuation (A : Ind TopCommRingCat.{u}) where
  /-- The valuation `|·|_φ` on `B`. -/
  rel (B : TopCommRingCat.{u}) : ((Ind.inclusion _).obj A).obj (op B) → ValuativeRel B
  /-- Each `|·|_φ` is continuous. -/
  isContinuous (B : TopCommRingCat.{u}) (φ) : (rel B φ).IsContinuous
  /-- Compatibility with precomposition by `g : B' → B`. -/
  vle_map_iff {B B' : TopCommRingCat.{u}} (g : B' ⟶ B) (φ) (a b : B') :
    (rel B' (((Ind.inclusion _).obj A).map g.op φ)).vle a b ↔ (rel B φ).vle (g a) (g b)

/-- The pullback of a continuous valuation along a map `h : A → A'` of ind-topological rings. -/
def IndContinuousValuation.comap {A A' : Ind TopCommRingCat.{u}} (h : A ⟶ A')
    (v : IndContinuousValuation A') : IndContinuousValuation A where
  rel B φ := v.rel B (((Ind.inclusion _).map h).app (op B) φ)
  isContinuous B _ := v.isContinuous B _
  vle_map_iff g φ a b := by rw [NatTrans.naturality_apply]; exact v.vle_map_iff g _ a b

/-- An object of `(V)_ind`: a space `X` with a sheaf `𝒪_X` of ind-topological rings and, for each
point `x`, a continuous valuation `|·(x)|` on the stalk `𝒪_{X,x}`, recorded by its restrictions to
the `𝒪_X(U)`, `x ∈ U`, compatible with restriction. -/
structure IndValuedTopRingedSpace extends SheafedSpace.{u + 1, u, u} (Ind TopCommRingCat.{u}) where
  /-- The valuation `|·(x)|` restricted to `𝒪_X(U)`. -/
  valuation (x : carrier) (U : Opens carrier) (hx : x ∈ U) :
    IndContinuousValuation (presheaf.obj (op U))
  /-- The restrictions are compatible: `|·(x)|` is a valuation on the stalk. -/
  valuation_map (x : carrier) {U V : Opens carrier} (i : V ⟶ U) (hx : x ∈ V) :
    (valuation x V hx).comap (presheaf.map i.op) = valuation x U (i.le hx)

namespace IndValuedTopRingedSpace

/-- A morphism of `(V)_ind`: a map of ind-topologically ringed spaces `f : X → Y` such that
`|·(x)| ∘ f^♯ = |·(f x)|` on `𝒪_Y(V)` for every open `V ∋ f x`. -/
@[ext]
structure Hom (X Y : IndValuedTopRingedSpace.{u}) where
  /-- The underlying map of ind-topologically ringed spaces. -/
  hom : X.toPresheafedSpace ⟶ Y.toPresheafedSpace
  /-- The valuations match. -/
  valuation_comap (x : X.carrier) (V : Opens Y.carrier) (hx : hom.base x ∈ V) :
    (X.valuation x _ hx).comap (hom.c.app (op V)) = Y.valuation (hom.base x) V hx

/-- The category `(V)_ind`. -/
instance : Category IndValuedTopRingedSpace.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.toPresheafedSpace, fun x V hx => by
    ext B φ : 3
    refine congrArg ((X.valuation x _ hx).rel B) ?_
    show ((Ind.inclusion _).map (𝟙 (X.presheaf.obj (op V)))).app (op B) φ = φ
    erw [CategoryTheory.Functor.map_id]; rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x W hx => by
    refine Eq.trans ?_ ((congrArg (IndContinuousValuation.comap (g.hom.c.app (op W)))
      (f.valuation_comap x ((Opens.map g.hom.base).obj W) hx)).trans
        (g.valuation_comap (f.hom.base x) W hx))
    ext B φ : 3
    refine congrArg ((valuation _ x _ hx).rel B) ?_
    erw [PresheafedSpace.comp_c_app, CategoryTheory.Functor.map_comp]; rfl⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end IndValuedTopRingedSpace

end AlgebraicGeometry

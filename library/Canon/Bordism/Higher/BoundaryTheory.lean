import Canon.Bordism.Higher.ColouredBoundary
import Canon.HigherCat.HomSpace
import Canon.HigherCat.MonoidalFun

/-!
# Boundary theories of a field theory

A field theory `Z` on the bordisms with an `(X, E)`-structure is a symmetric monoidal functor
from their bordism category to a symmetric monoidal higher category.  A boundary theory of `Z`
is an extension of `Z` to the bordisms with coloured boundary: a symmetric monoidal functor on
the bordisms with coloured boundary whose restriction along the inclusion of the bordisms
without coloured boundary is `Z`.  It assigns invariants also to manifolds with boundary, and it
is the form in which a field theory relative to `Z`, living on the boundary of `Z`, is given.

## Main definitions

* `HigherCat.symmMonoidalFun.precomp ι B`: precomposition of symmetric monoidal functors with a
  map `ι` of `Γ`-objects, a map of n-uple simplicial spaces.
* `HigherBord.IsBoundaryTheory Zb Z`: the symmetric monoidal functor `Zb` on the bordisms with
  coloured boundary is a boundary theory of the field theory `Z`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

/-- Precomposition of homotopy coherent transformations with a natural transformation `α` of
the source diagrams, as a map of n-uple simplicial spaces: at a multi-index `k` it precomposes
with `α` times the identity of the walking cell of multi-index `k`. -/
def coherentHom.precomp {n : ℕ} {D : Type} [SmallCategory D]
    (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F)
    (G : D ⥤ SSet.{u}) : coherentHom P F G ⟶ coherentHom P F' G where
  app k := coherentNat.precomp (α ▷ (P ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) G
  naturality _ _ _ :=
    (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (coherentNat.precomp · G) (whisker_exchange _ _).symm).trans
        (coherentNat.precomp_comp _ _ _))

variable {n : ℕ}

/-- Precomposition of symmetric monoidal functors with a map `ι : A ⟶ A'` of functors from
Segal's category `Γ` to n-uple simplicial spaces: the map of n-uple simplicial spaces from
`symmMonoidalFun A' B` to `symmMonoidalFun A B` that sends a homotopy coherent map `Z` of
`Γ`-objects from `A'` to `B`, and likewise a cell between such maps, to its composite with
`ι`.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: defined for all functors from Γ and every map ι between them; at each multi-index k it is the strict composite with ι times the walking k-cell. -/
def symmMonoidalFun.precomp {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (ι : A ⟶ A')
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun A' B ⟶ symmMonoidalFun A B where
  app _ :=
    { app := fun _ => ↾fun Z =>
        ⟨fun m σ => (Functor.uncurry.map ι ▷ _).app σ.left ▷ (Δ[m] ⊗ _) ≫ Z.1 m σ,
          Z.2.precomp (Functor.uncurry.map ι ▷ _)⟩
      naturality := fun _ _ f =>
        (coherentNat.precomp (Functor.uncurry.map ι ▷ _) (Functor.uncurry.obj B)).naturality f }
  naturality _ _ f :=
    (coherentHom.precomp _ (Functor.uncurry.map ι) (Functor.uncurry.obj B)).naturality f

end HigherCat

namespace HigherBord

open HigherCat HigherCat.NUpleSimplicialSpace Bundle

/-- The symmetric monoidal functor `Zb` on the bordisms with coloured boundary is a **boundary
theory** of the field theory `Z`, both with values in `B`: `Zb` is an extension of `Z` along
the inclusion of the bordisms with an `(X, E)`-structure among the bordisms with coloured
boundary, which is spoken of as a boundary condition of `Z`.  That is, the composite of `Zb`
with the inclusion `PBordStrBdryGamma.inclusion`, which regards a bordism as a bordism with
empty coloured boundary, is `Z`: the restriction along the inclusion of the homotopy coherent
map `Zb` of `Γ`-objects is the homotopy coherent map `Z`.

See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: any tangential structure (X, E) in place of BO(n), the coloured boundary having the structure induced from the bulk; any number d of directions and any target B; functors are homotopy coherent maps of Γ-objects, and the extension is on the nose: the restriction along the inclusion is Z. -/
def IsBoundaryTheory {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] {n d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj)
    (Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj) : Prop :=
  objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb = Z

end HigherBord

import Canon.DefectTQFT.Orbifold.Sum
import Canon.DefectTQFT.TrivialRT.PointedTheory
import Canon.DefectTQFT.TuraevViro.OrbifoldDatum
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.DefectTQFT.FusionStateSum.Bordism
import Canon.TensorCat.SemisimpleSpherical

/-!
# The Turaev–Viro theory on the category of surfaces and bordisms

The Turaev–Viro state-sum theory of a spherical fusion category as a property of a symmetric
monoidal functor on closed oriented surfaces and classes of bordisms: its spaces lie in the
functions on the colourings of triangulations as the images of the state sums of cylinders, and
its maps are the state sums.

## Main definitions

* `DefectTQFT.IsTuraevViroTQFT`: the theory is the Turaev–Viro theory.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} (S : Fin N → {Y : C // IsSimpleObject k Y})

/-- The theory `T` is the **Turaev–Viro theory** of the category, a finite semisimple spherical
category of non-zero dimension, computed with the family `S`, one simple object of each
isomorphism class.  This is the theory of the sources: the image of the state sum of a triangulated
cylinder over a surface is the space of the surface, and bordisms act by their state sums.  These
data form a theory, over every field, and the Turaev–Viro theories are the theories isomorphic to it
(`DefectTQFT.exists_range_stateSum_isTuraevViroTQFT`).  The space is also the projective limit of
these state sums (`DefectTQFT.IsTuraevViroTQFT.exists_range_eq_projectiveLimit`).

In the definition the space of a surface is embedded in the functions on the colourings of each of
its triangulations `τ` so that

* the image is that of the state sum of every triangulated cylinder from `τ` to `τ`;
* the map of a bordism is the state sum of each of its triangulations;
* the unit is `1`, and products on disjoint unions are products of functions.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
See more: crs-orbifolds-reshetikhin-turaev p.67
See more: crs-orbifolds-reshetikhin-turaev p.68
Convention: the sources' PL construction on smooth bordisms by C¹ triangulations; a tetrahedron positive in Barrett–Westbury's model is negatively ordered in the manifold; the boundary weights are whole at the incoming end and absent at the outgoing one, as in the CRS linear map, conjugate to half powers at both ends. -/
def IsTuraevViroTQFT (T : BordismB.TQFT 2 (ModuleCat.{u} k)) : Prop :=
  IsFiniteSemisimpleSpherical k C ∧ IsAdditiveSpherical.categoryDim k C ≠ 0 ∧
  (∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C))) ∧
  letI := T.laxBraided
  ∃ ι : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
      T.obj X →ₗ[k] (τ.Colouring k S → k),
    (∀ (X : BordismB.ClosedOrientedManifold 2) (τ : OrderedTriangulation X),
      Function.Injective (ι τ)) ∧
    (∀ (X : BordismB.ClosedOrientedManifold 2) (τ : OrderedTriangulation X) (W : BordismB X X)
      (t : BordismTriangulation W τ τ), BordismB.Hom.mk W = 𝟙 X →
        LinearMap.range (ι τ) = LinearMap.range (Matrix.mulVecLin (t.stateSum S))) ∧
    (∀ (X Y : BordismB.ClosedOrientedManifold 2) (W : BordismB X Y)
      (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y)
      (t : BordismTriangulation W τ₁ τ₂) (y : T.obj X),
        ι τ₂ ((T.map (BordismB.Hom.mk W)).hom y) = Matrix.mulVec (t.stateSum S) (ι τ₁ y)) ∧
    (∀ (τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold 2)))
      (c : τ.Colouring k S), ι τ ((ε T.toFunctor).hom 1) c = 1) ∧
    ∀ (X Y : BordismB.ClosedOrientedManifold 2) (τ₁ : OrderedTriangulation X)
      (τ₂ : OrderedTriangulation Y) (τ : OrderedTriangulation (X ⊗ Y))
      (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
      (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices),
      τ.IsSum τ₁ τ₂ f₁ f₂ →
      ∀ (a : τ₁.Colouring k S) (b : τ₂.Colouring k S) (c : τ.Colouring k S),
        Restricts f₁ c a → Restricts f₂ c b → ∀ (y : T.obj X) (z : T.obj Y),
          ι τ ((μ T.toFunctor X Y).hom (y ⊗ₜ z)) c = ι τ₁ y a * ι τ₂ z b

end DefectTQFT

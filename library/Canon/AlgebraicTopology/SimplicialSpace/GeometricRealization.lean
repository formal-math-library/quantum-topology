import Canon.AlgebraicTopology.Reedy.Latching
import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Canon.AlgebraicTopology.SimplicialObject.Augmentation
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# Geometric realization of simplicial spaces

The geometric realization of a simplicial space is the coend of the products of its spaces with the
standard simplices. It is filtered by skeleta, and there is a fat realization that uses the face
maps alone.

## Main definitions

* `CategoryTheory.SimplicialObject.geometricRealization`,
  `CategoryTheory.SimplicialObject.fatGeometricRealization`
* `CategoryTheory.SimplicialObject.realizationSkeleton`: the skeleta of the realization.
* `CategoryTheory.SimplicialObject.IsReedyCofibrant`: simplicial spaces with latching maps that
  are cofibrations.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace SimplexCategory

/-- For a functor `i : J ⥤ Δ`, the products `X j × Δ^{i j'}` of the spaces of a diagram with
standard simplices. -/
noncomputable def realizationBifunctor {J : Type} [SmallCategory J] (i : J ⥤ SimplexCategory) :
    (Jᵒᵖ ⥤ TopCat.{u}) ⥤ Jᵒᵖ ⥤ J ⥤ TopCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj
    (curriedTensor TopCat.{u} ⋙ (Functor.whiskeringLeft J _ _).obj (i ⋙ toTop.{u}))

end SimplexCategory

namespace CategoryTheory.SimplicialObject

open SimplexCategory

/-- The geometric realization of a simplicial space `X`, the coend of the products `X_n × Δⁿ`. -/
noncomputable def geometricRealization : SimplicialObject TopCat.{u} ⥤ TopCat.{u} :=
  realizationBifunctor (𝟭 SimplexCategory) ⋙ coendFunctor SimplexCategory TopCat.{u}

/-- The `n`-th skeleton of the geometric realization, made of the simplices of dimension at most
`n`. -/
noncomputable def realizationSkeleton (n : ℕ) : SimplicialObject TopCat.{u} ⥤ TopCat.{u} :=
  truncation n ⋙ realizationBifunctor (SimplexCategory.Truncated.inclusion n) ⋙
    coendFunctor (SimplexCategory.Truncated n) TopCat.{u}

/-- The fat geometric realization of a simplicial space, in which simplices are glued along face
maps alone. -/
noncomputable def fatGeometricRealization : SimplicialObject TopCat.{u} ⥤ TopCat.{u} :=
  (Functor.whiskeringLeft _ _ TopCat.{u}).obj SemiSimplexCategory.toSimplexCategory.op ⋙
    realizationBifunctor SemiSimplexCategory.toSimplexCategory ⋙
      coendFunctor SemiSimplexCategory TopCat.{u}

/-- The map from the fat realization to the geometric realization. -/
noncomputable def fatGeometricRealizationι (X : SimplicialObject TopCat.{u}) :
    fatGeometricRealization.obj X ⟶ geometricRealization.obj X :=
  coend.desc (F := (realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
      (SemiSimplexCategory.toSimplexCategory.op ⋙ X))
    (fun j ↦ coend.ι ((realizationBifunctor (𝟭 _)).obj X)
      (SemiSimplexCategory.toSimplexCategory.obj j))
    (fun _ _ g ↦ coend.condition ((realizationBifunctor (𝟭 _)).obj X)
      (SemiSimplexCategory.toSimplexCategory.map g))

variable (n : ℕ) (X : SimplicialObject TopCat.{u})

/-- The map from a skeleton to the geometric realization. -/
noncomputable def realizationSkeletonι :
    (realizationSkeleton n).obj X ⟶ geometricRealization.obj X :=
  coend.desc (F := (realizationBifunctor (SimplexCategory.Truncated.inclusion n)).obj
      ((truncation n).obj X))
    (fun j ↦ coend.ι ((realizationBifunctor (𝟭 _)).obj X)
      ((SimplexCategory.Truncated.inclusion n).obj j))
    (fun _ _ g ↦ coend.condition ((realizationBifunctor (𝟭 _)).obj X)
      ((SimplexCategory.Truncated.inclusion n).map g))

/-- The map from a skeleton to the next one. -/
noncomputable def realizationSkeletonMap :
    (realizationSkeleton n).obj X ⟶ (realizationSkeleton (n + 1)).obj X :=
  coend.desc (F := (realizationBifunctor (SimplexCategory.Truncated.inclusion n)).obj
      ((truncation n).obj X))
    (fun j ↦ coend.ι ((realizationBifunctor (SimplexCategory.Truncated.inclusion (n + 1))).obj
      ((truncation (n + 1)).obj X)) ((SimplexCategory.Truncated.incl n (n + 1)).obj j))
    (fun _ _ g ↦ coend.condition ((realizationBifunctor
      (SimplexCategory.Truncated.inclusion (n + 1))).obj ((truncation (n + 1)).obj X))
      ((SimplexCategory.Truncated.incl n (n + 1)).map g))

/-- All simplices of `X` of dimension at least `q` are degenerate. -/
def IsDegenerateFrom (q : ℕ) : Prop :=
  ∀ k, q ≤ k →
    SSet.degenerate (((SimplicialObject.whiskering _ _).obj (forget TopCat.{u})).obj X) k =
      Set.univ

end CategoryTheory.SimplicialObject

namespace TopCat

/-- The inclusions of the boundaries of the standard simplices. -/
noncomputable def generatingCofibrations : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms fun n : ℕ ↦ SSet.toTop.{u}.map (∂Δ[n].ι)

/-- The cofibrations of Quillen's model structure on topological spaces, generated by the inclusions
of the boundaries of simplices. -/
noncomputable def quillenCofibrations : MorphismProperty TopCat.{u} :=
  generatingCofibrations.rlp.llp

end TopCat

namespace CategoryTheory.SimplicialObject

/-- A simplicial space is *Reedy cofibrant* if its latching maps are cofibrations. -/
def IsReedyCofibrant (X : SimplicialObject TopCat.{u}) : Prop :=
  ∀ n, TopCat.quillenCofibrations (latchingMap n X)

end CategoryTheory.SimplicialObject

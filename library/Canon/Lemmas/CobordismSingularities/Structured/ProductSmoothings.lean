import Canon.CobordismSingularities.Structured.Product
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPaths

/-!
# Products along two smoothings

The products of one bordism with the fibres along two smoothed frames that an edge joins lie in
one component. With a point as link this holds for all smoothed frames, so there the component of
a product does not depend on the smoothing.

## Main results

* `CobordismSingularities.SimpleData.mk_product_eq`: the component of a product with a point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

namespace CobordismSingularities

/-- An edge of smoothed frames gives an edge between the products with a vertex. -/
theorem StructuredSingularityDatum.mk_product_eq_of_edge {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (q : ((cubeProductUnitOnBoundary X.length_eq
      (Functor.uncurry.obj (framedBlockMod (n - (k + 1))) ⋙ Mod.forget _)).obj x) _⦋0⦌)
    (e : X.smoothFrames _⦋1⦌) :
    SSet.π₀.mk ((X.product.1.app x).app (op ⦋0⦌) (q, SimplicialObject.δ X.smoothFrames 1 e)) =
      SSet.π₀.mk ((X.product.1.app x).app (op ⦋0⦌) (q, SimplicialObject.δ X.smoothFrames 0 e)) := by
  let A := (cubeProductUnitOnBoundary X.length_eq
      (Functor.uncurry.obj (framedBlockMod (n - (k + 1))) ⋙ Mod.forget _)).obj x
  let a : A _⦋1⦌ := A.map (SimplexCategory.σ 0).op q
  let p : (A ⊗ X.smoothFrames) _⦋1⦌ := Prod.mk a e
  let E := (X.product.1.app x).app (op ⦋1⦌) p
  have h : ∀ i : Fin 2, SimplicialObject.δ ((X.below.bord.obj x.1).obj x.2) i E =
      (X.product.1.app x).app (op ⦋0⦌) (q, SimplicialObject.δ X.smoothFrames i e) := fun i => by
    refine (ConcreteCategory.congr_hom ((X.product.1.app x).naturality (SimplexCategory.δ i).op)
      p).symm.trans ?_
    refine congrArg ((X.product.1.app x).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
    refine (Functor.map_comp_apply A _ _ q).symm.trans ?_
    rw [show (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.δ i).op = 𝟙 (op ⦋0⦌) from
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    exact Functor.map_id_apply A _ q
  exact SSet.π₀.sound (SSet.Edge.mk E (h 1) (h 0))

namespace SimpleData

/-- **The smoothing is harmless.** With a point as link, the products of one bordism with the
fibres along any two smoothed frames lie in one component. -/
theorem mk_product_eq (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
    (q : ((cubeProductUnitOnBoundary pointDatum.length_eq
      (Functor.uncurry.obj (framedBlockMod (1 - (0 + 1))) ⋙ Mod.forget _)).obj x) _⦋0⦌)
    (s t : pointDatum.smoothFrames _⦋0⦌) :
    SSet.π₀.mk ((pointDatum.product.1.app x).app (op ⦋0⦌) (q, s)) =
      SSet.π₀.mk ((pointDatum.product.1.app x).app (op ⦋0⦌) (q, t)) := by
  obtain ⟨e, h₁, h₀⟩ := exists_edge_smoothFrames s t
  rw [← h₁, ← h₀]
  exact pointDatum.mk_product_eq_of_edge x q e

end SimpleData

end CobordismSingularities

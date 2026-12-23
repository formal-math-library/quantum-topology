/-
The value of a recoloured spine as the value of a figure of its drawing space.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.SpineFrame
import Canon.DGGPR.SpineHandlebody

/-!
# The value of a recolouring

A recoloured spine shows its own ribbons with the new colours and its own coupons with the new
morphisms.  So a local function has there its value on this figure in the drawing space of the
spine.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.recolour_eq`
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}
  (χ : M.graph.diagram.graph.Colouring C)
  (h : ∀ b, M.graph.diagram.graph.IsFree b →
    χ.ribbon b.1 = M.graph.diagram.colouring.ribbon b.1)

/-- The inner figure of a recoloured spine. -/
theorem innerFigure_recolour :
    innerFigure (M.recolour χ h).graph.diagram.figure =
      (shape M.graph.diagram χ.ribbon,
        range fun c => (unitSquare.domRestrict (M.graph.diagram.plaque c),
          Arrow.mk (χ.coupon c))) :=
  Prod.ext (Set.ext fun _ => and_comm) rfl

variable [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {N : Type*} [AddCommGroup N] [Module k N]
  {v : DecoratedCobordism DecoratedSurface.empty S → N}

/-- **The value of a recolouring is that of its figure.** -/
theorem IsLocalFunction.recolour_eq (hv : IsLocalFunction k θ v) :
    v (M.recolour χ h) = figureValue v M (shape M.graph.diagram χ.ribbon,
      range fun c => (unitSquare.domRestrict (M.graph.diagram.plaque c),
        Arrow.mk (χ.coupon c))) := by
  rw [← innerFigure_recolour χ h]
  exact (hv.figureValue_eq (M.recolour χ h).graph.diagram M.graph.support_subset_nhd
    (.refl _) (map_refl _).symm).symm

end SkeinStructure.GraphBasis

end

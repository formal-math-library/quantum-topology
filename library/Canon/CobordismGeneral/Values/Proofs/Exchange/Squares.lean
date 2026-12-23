import Canon.CobordismGeneral.Values.Proofs.Exchange.Composite
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareComponents

/-!
# Images of pinned squares along maps of shapes

A map of shapes takes the cell of a pinned square to the cell of the image square.

## Main results

* `CobordismGeneral.Exchange.imageHom_map_edgeHom`
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {hY : IsSegalFamily Y}

variable {k k' : K} (g : k ⟶ k') {x y : ShapeBicat hY k} {p q : ShapeBicat hY k'}
  (hx : (shapeMap hY g).obj x = p) (hy : (shapeMap hY g).obj y = q)
  (Q : ((pinned (Y.obj k) _⦋1⦌) _⦋1⦌) _⦋0⦌) {f f' : x ⟶ y}
  (hf : edgeSource _ Q = f.edge) (hf' : edgeTarget _ Q = f'.edge)

/-- A map of shapes sends the cell of a square to the cell of the image of the square. -/
theorem imageHom_map_edgeHom :
    ∃ hs ht, (imageHom hY g hx hy).map
        (HoPoint.edgeHom (p := f.point) (q := f'.point) Q hf hf' : f ⟶ f') =
      HoPoint.edgeHom (p := ((imageHom hY g hx hy).obj f).point)
        (q := ((imageHom hY g hx hy).obj f').point) (imageAt (pinnedMap (Y.map g)) Q) hs ht := by
  refine ⟨(edgeSource_map _ Q).trans ((congrArg _ hf).trans (edge_imageHom hY g hx hy f).symm),
    (edgeTarget_map _ Q).trans ((congrArg _ hf').trans (edge_imageHom hY g hx hy f').symm),
    HoPoint.arrow_injective ?_⟩
  refine Eq.trans ?_ (HoPoint.arrow_edgeHom _ _ _).symm
  refine (shapeArrow_imageHom hY g hx hy (f := f) (f' := f') _).trans ?_
  exact (congrArg (HoArrow.map _) (HoPoint.arrow_edgeHom Q hf hf')).trans (HoArrow.map_ofEdge _ Q)

end CobordismGeneral.Exchange

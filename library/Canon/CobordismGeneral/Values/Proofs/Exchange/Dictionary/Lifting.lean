import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Lift

/-!
# Forgetting the paths of the fibres over chains of objects

A point of the fibre over a sequence of objects is a point of the level together with paths from
its vertices to the objects.  Powers by the vertices of a simplex keep trivial fibrations.

## Main definitions and results

* `CobordismGeneral.Exchange.chainForget`: forgetting the paths.
* `CobordismGeneral.Exchange.rlp_vertexPower_map`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismGeneral.Exchange

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

/-- The fibre over a sequence of objects, without the paths. -/
def chainForget (c : ChainShape (Objects W)) : (chainFibre W).obj c ⟶ W.obj (op ⦋c.len⦌) :=
  hoPullbackRows.fst _ _

/-- A power by the vertices of a simplex of a trivial fibration is one. -/
theorem rlp_vertexPower_map (a : SimplexCategoryᵒᵖ) {A B : SSet.{0}} {φ : A ⟶ B}
    (hφ : (MorphismProperty.monomorphisms SSet.{0}).rlp φ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp ((vertexPower.obj a).map φ) := by
  intro K L i hi
  refine ⟨fun {s t} sq => ?_⟩
  have := hφ i hi
  have sq' : ∀ v, CommSq (s ≫ vertexPower.π a A v) i φ (t ≫ vertexPower.π a B v) := fun v =>
    ⟨by rw [Category.assoc, ← vertexPower.map_π, sq.w_assoc]⟩
  refine CommSq.HasLift.mk' ⟨vertexPower.lift a fun v => (sq' v).lift,
    vertexPower.hom_ext fun v => ?_, vertexPower.hom_ext fun v => ?_⟩
  · rw [Category.assoc, vertexPower.lift_π, (sq' v).fac_left]
  · rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, (sq' v).fac_right]

end CobordismGeneral.Exchange

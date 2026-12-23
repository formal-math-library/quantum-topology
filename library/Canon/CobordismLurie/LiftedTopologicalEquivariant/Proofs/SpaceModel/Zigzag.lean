import Canon.CobordismLurie.EquivariantZigzag
import Canon.CobordismLurie.LiftedTopologicalEquivariant
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Model

/-!
# A space and a zigzag to it from a simplicial action

A Kan complex in any universe with an action of the lifted singular group of a small topological
group is joined by a zigzag of equivariant weak equivalences of Kan complexes to the singular
complex of a space with a continuous action.

## Main results

* `CobordismLurie.SpaceModel.exists_equivariantZigzag`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial HigherCat HigherBord

noncomputable section

namespace CobordismLurie.SpaceModel

/-- **A space with a continuous action and a zigzag to a given simplicial action.** The zigzag
has three arrows: restriction to standard simplices, the comparison map of the space model
pointing back, and the projection of the pairs. -/
theorem exists_equivariantZigzag (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (F : SSet.{w}) [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) F]
    [SSet.KanComplex F] :
    ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : MulAction G Y) (_ : ContinuousSMul G Y),
      Nonempty (EquivariantZigzag (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        { X := ContinuousMap.yonedaPresheaf extSimplexTop Y } { X := F }) := by
  obtain ⟨Y, tY, aY, cY, K, hK, mK, a, b, c, hA, hS, ⟨ha, wa⟩, ⟨hb, wb⟩, hc, wc⟩ :=
    exists_model G F
  refine ⟨Y, tY, aY, cY, ⟨?_⟩⟩
  let := singModObj.{w} G Y
  let S : Mod SSet.{w} (extL.{w} G) := { X := sing Y }
  let Q : Mod SSet.{w} (extL.{w} G) := { X := K }
  let fa : ({ X := ContinuousMap.yonedaPresheaf extSimplexTop Y } : Mod SSet.{w} (extL.{w} G)) ⟶
      S := @Mod.Hom.mk _ _ _ _ _ _ _ _ _ _ a ha
  let fb : Q ⟶ S := @Mod.Hom.mk _ _ _ _ _ _ _ _ _ _ b hb
  let fc : Q ⟶ { X := F } := @Mod.Hom.mk _ _ _ _ _ _ _ _ _ _ c hc
  exact .forward hA fa wa (.backward hS fb wb (.forward hK fc wc (.refl _ inferInstance)))

end CobordismLurie.SpaceModel

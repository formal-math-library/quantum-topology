/-
The unknot of the 3-sphere coloured by a module `V_α`, with a class of its complement.
-/
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.RibbonGraph.RoundSphere

/-!
# The coloured unknot of the 3-sphere with a class of its complement

The round annulus `RibbonGraphB.roundGraph X d` is the unknot of the 3-sphere, coloured by `X`.
The class `RibbonGraphB.roundClass X d A a` of the first cohomology of its complement takes the
value `k • a` on a loop winding `k` times around it.

* `RibbonGraphB.exists_mem_strands_roundGraph`: the unknot has a ribbon, coloured by `X`.
* `RibbonGraphB.exists_evalLoop_roundClass_intCast`: an integral class takes integral values.
* `RibbonGraphB.connectedComponent_sphere3`: the 3-sphere is connected.
* `CGP.isCompatible_roundGraph_typicalModule_iff`: the unknot coloured by `V_α` is compatible with
  the class of value `a` exactly when `±a` is the degree of `V_α`.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold

universe v u

namespace RibbonGraphB

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round annulus in the 3-sphere has a ribbon, and its colour is `X`. -/
theorem exists_mem_strands_roundGraph (X : C) (d : Bool) :
    ∃ z ∈ (roundGraph X d).strands, z.2.2.2 = X := by
  obtain ⟨x, hx⟩ := (isEdge_roundGraph X d).nonempty
  obtain ⟨z, hz, -, hX⟩ := (isEdge_roundGraph X d).exists_mem_strands hx
  exact ⟨z, hz, hX⟩

/-- The class of the complement of the round annulus that takes an integer value, modulo `2ℤ`,
on a loop winding once around it takes such a value on every loop. -/
theorem exists_evalLoop_roundClass_intCast (X : C) (d : Bool) (n : ℤ)
    {x : ↥((roundGraph X d).support)ᶜ} (δ : Path x x) :
    ∃ m : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) δ
        (roundClass X d _ (((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) =
      ((m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  refine ⟨Multiplicative.toAdd (Sphere3.groupEquivOfEq (roundGraph_support X d) x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) * n, ?_⟩
  rw [evalLoop_roundClass, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  push_cast
  rfl

/-- The 3-sphere is connected: the connected component of each of its points is the whole
sphere. -/
theorem connectedComponent_sphere3 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    connectedComponent x = univ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  exact PreconnectedSpace.connectedComponent_eq_univ x

end RibbonGraphB

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology RibbonGraphB

/-- The unknot of the 3-sphere coloured by `V_α`, with the class taking the value `a` on a loop
winding once around it in the positive sense, is a compatible triple exactly when `a`, for the
unknot directed as its parametrization, or `-a`, for the unknot directed against it, is the
class of `α + r - 1` modulo `2ℤ`, the degree of `V_α`. -/
theorem isCompatible_roundGraph_typicalModule_iff (r : ℕ) [NeZero r] (α : ℂ) (d : Bool)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsCompatible r (roundGraph (typicalModule r α) d) (roundClass (typicalModule r α) d _ a) ↔
      roundSign d • a = ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := exists_isMeridian_roundGraph (typicalModule r α) d
    have h1 := h _ _ (isEdge_roundGraph _ d) μ hμ
    rw [evalLoop_roundClass_of_isMeridian _ d a _ μ hμ] at h1
    exact (hasDegree_typicalModule_iff r α _).1 h1
  · intro h e X he μ hμ
    obtain ⟨rfl, rfl⟩ := (isEdge_roundGraph_iff _ d).1 he
    rw [evalLoop_roundClass_of_isMeridian _ d a _ μ hμ]
    exact (hasDegree_typicalModule_iff r α _).2 h

end CGP

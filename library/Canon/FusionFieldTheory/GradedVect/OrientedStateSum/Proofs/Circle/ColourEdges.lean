/-
The loops of fixed points with colours along the edges of the colours.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.CircleValues

/-!
# Loops of fixed points with colours

The edge of the universal space of `A × G` from the unit to `(1, a)` lies over the arrow `a⁻¹` of
the nerve and over the unit of `A`, so the loop of a fixed point with colours along it is the
underlying theory along this arrow.

## Main definitions and results

* `HigherCat.colourEdgeOfUniversal`: the edge.
* `HigherCat.loopValue_colouredFixedPoint`: **the loop of a fixed point with colours.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord

noncomputable section

namespace HigherCat

open homotopyFixedPoints (universalSpace familyValue familyValue_app loopValue)

variable {A G : Type} [TopologicalSpace A] [Group A] [IsTopologicalGroup A]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The unit vertex of the universal space. -/
def unitVertexOfUniversal :
    (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0})) _⦋0⦌ :=
  fun _ ↦ ContinuousMap.const (ExtSimplex 0) 1

/-- The vertices of the edge of the universal space from the unit to a colour. -/
def colourEdgeSimplex (a : G) :
    (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0})).obj (op ⦋1⦌) :=
  fun i : Fin 2 ↦ ContinuousMap.const (ExtSimplex 1) ((1 : A), ![1, a] i)

/-- The edge of the universal space from the unit to a colour. -/
def colourEdgeOfUniversal (a : G) :
    Δ[1] ⟶ universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0}) :=
  SSet.yonedaEquiv.symm (colourEdgeSimplex a)

omit [IsTopologicalGroup A] [IsTopologicalGroup G] in
/-- It starts at the unit. -/
theorem intervalVertex_zero_colourEdgeOfUniversal (a : G) :
    intervalVertex 0 ≫ colourEdgeOfUniversal (A := A) a = SSet.const unitVertexOfUniversal := by
  rw [intervalVertex, SSet.const_comp]
  refine congrArg SSet.const ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- It ends at the translate of the unit. -/
theorem intervalVertex_one_colourEdgeOfUniversal (a : G) :
    intervalVertex 1 ≫ colourEdgeOfUniversal (A := A) a = SSet.const
      (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0})
        (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G)))
        (ContinuousMap.const (ExtSimplex 0) ((1 : A), a)) unitVertexOfUniversal) := by
  rw [intervalVertex, SSet.const_comp]
  refine congrArg SSet.const ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ContinuousMap.ext fun _ ↦ (mul_one ((1 : A), a)).symm

variable [DiscreteTopology G] {Y : SSet.{0}}
  [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y]

/-- **The loop of a fixed point with colours** along the edge of a colour is the underlying point
along the inverse arrow. -/
theorem loopValue_colouredFixedPoint (H : nerve (SingleObj G) ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y) (a : G) :
    letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
    loopValue (colouredFixedPoint H) (colourEdgeOfUniversal a) =
      SSet.yonedaEquiv.symm (show (nerve (SingleObj G)).obj (op ⦋1⦌) from
        ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from a⁻¹)) ≫
          H ≫ homotopyFixedPoints.forget _ Y := by
  let _ := extSing.compHom (ContinuousMonoidHom.fst A G) Y
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine (familyValue_app _ _ _ _).trans
    (Eq.trans ?_ (homotopyFixedPoints.forget_app_apply _ Y _ _).symm)
  refine congrArg₂ (fun (q : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A)
      Y).obj (op ⦋1⦌)) r ↦ q.1.app (op ⦋1⦌) (𝟙 _) r) (congrArg (H.app (op ⦋1⦌)) ?_) ?_
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact mul_one a⁻¹
  · funext i
    rfl

end HigherCat

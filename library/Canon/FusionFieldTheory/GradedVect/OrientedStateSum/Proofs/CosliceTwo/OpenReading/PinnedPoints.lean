/-
Points of a pinned bisimplicial space given by a point, marks and paths.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow

/-!
# Points of pinned spaces

A point of a bisimplicial space with, at each vertex, a mark and a path from the vertex to the
degenerate mark is a point of the pinned space, and the operators act on all three.

## Main definitions and results

* `HigherCat.Bridge.pinPoint`: the point.
* `HigherCat.Bridge.levelMap_pinPoint`, `HigherCat.Bridge.rowMap_pinPoint`: the operators.
* `HigherCat.Bridge.markOf_pinPoint`: its mark at length zero.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {N a : SimplexCategoryᵒᵖ}

/-- A vertex of a point. -/
abbrev vertexOf (y : ((Y.obj N).obj a) _⦋0⦌) (v : Fin (N.unop.len + 1)) :
    ((Y _⦋0⦌).obj a) _⦋0⦌ :=
  ((Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a).app (op ⦋0⦌) y

/-- The degenerate point on a mark. -/
abbrev degeneratePoint (a : SimplexCategoryᵒᵖ) (x : levelPoint Y 0) :
    ((Y _⦋0⦌).obj a) _⦋0⦌ :=
  ((Y _⦋0⦌).map (SimplexCategory.const a.unop ⦋0⦌ 0).op).app (op ⦋0⦌) x

/-- Paths from the vertices of a point to degenerate marks. -/
structure VertexPaths (y : ((Y.obj N).obj a) _⦋0⦌) where
  /-- The mark of a vertex. -/
  mark : Fin (N.unop.len + 1) → levelPoint Y 0
  /-- The path at a vertex. -/
  path : Fin (N.unop.len + 1) → (Δ[1] ⟶ (Y _⦋0⦌).obj a)
  path_start : ∀ v, intervalVertex 0 ≫ path v = SSet.const (vertexOf y v)
  path_end : ∀ v, intervalVertex 1 ≫ path v = SSet.const (degeneratePoint a (mark v))

variable {y : ((Y.obj N).obj a) _⦋0⦌}

/-- The point with marks and paths as a map from the point. -/
def pinHom (P : VertexPaths y) : Δ[0] ⟶ ((pinned Y).obj N).obj a :=
  hoPullback.mk (SSet.const y)
    (vertexPower.lift N fun v => (SSet.const (P.mark v) : Δ[0] ⟶ discrete.obj (levelPoint Y 0)))
    (pathSpace.ofHom (vertexPower.lift N P.path))
    (by
      rw [pathSpace.ofHom_ev]
      refine vertexPower.hom_ext fun v => ?_
      exact Eq.trans (SSet.const_comp y ((Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a))
        (P.path_start v).symm)
    (by
      rw [pathSpace.ofHom_ev]
      refine vertexPower.hom_ext fun v => ?_
      refine Eq.trans ?_ (P.path_end v).symm
      change (SSet.const (P.mark v) : Δ[0] ⟶ discrete.obj (levelPoint Y 0)) ≫
        (pointsMap (Y _⦋0⦌)).app a = _
      rw [SSet.const_comp]
      exact congrArg SSet.const (congrArg (((Y _⦋0⦌).map _).app (op ⦋0⦌))
        (discreteVertexMap_app_zero id (P.mark v))))

/-- **The point of the pinned space** given by a point, marks and paths. -/
def pinPoint (P : VertexPaths y) : (((pinned Y).obj N).obj a) _⦋0⦌ :=
  SSet.yonedaEquiv (pinHom P)

/-- A pinned point lies over its point. -/
theorem pinnedι_pinPoint (P : VertexPaths y) :
    (((pinnedι Y).app N).app a).app (op ⦋0⦌) (pinPoint P) = y := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (hoPullback.mk_fst _ _ _ _ _)).trans
      (congrArg (fun t ↦ ((Y.obj N).obj a).map t y) (?_ : _ = 𝟙 (op ⦋0⦌)) |>.trans
        (ConcreteCategory.congr_hom (((Y.obj N).obj a).map_id (op ⦋0⦌)) y)))
  exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- Equal points with equal marks and paths give equal points. -/
theorem pinPoint_congr {y' : ((Y.obj N).obj a) _⦋0⦌} {P : VertexPaths y} {P' : VertexPaths y'}
    (hy : y = y') (hm : P.mark = P'.mark) (hp : P.path = P'.path) : pinPoint P = pinPoint P' := by
  subst hy
  obtain ⟨m, p, h₀, h₁⟩ := P
  obtain ⟨m', p', h₀', h₁'⟩ := P'
  obtain rfl : m = m' := hm
  obtain rfl : p = p' := hp
  rfl

/-- The image of a pinned point along an operator of the first direction. -/
theorem levelMap_pinPoint {M : SimplexCategoryᵒᵖ} (θ : N ⟶ M) (P : VertexPaths y)
    {y' : ((Y.obj M).obj a) _⦋0⦌} (P' : VertexPaths y')
    (hy : ((Y.map θ).app a).app (op ⦋0⦌) y = y')
    (hm : ∀ v, P.mark (θ.unop.toOrderHom v) = P'.mark v)
    (hp : ∀ v, P.path (θ.unop.toOrderHom v) = P'.path v) :
    (((pinned Y).map θ).app a).app (op ⦋0⦌) (pinPoint P) = pinPoint P' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _
    (congrArg (fun t => t.app a) ((vertexLeg Y).naturality θ).symm)
    (congrArg (fun t => t.app a) ((markLeg Y).naturality θ).symm)).trans
      (hoPullback.hom_ext ?_ ?_ ?_) <;>
    simp only [pinHom, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hy)
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun x => (SSet.const x : Δ[0] ⟶ discrete.obj (levelPoint Y 0))) (hm v)
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v => ?_
    exact hp v

/-- The image of a pinned point along an operator of the second direction. -/
theorem rowMap_pinPoint {b : SimplexCategoryᵒᵖ} (t : a ⟶ b) (P : VertexPaths y)
    {y' : ((Y.obj N).obj b) _⦋0⦌} (P' : VertexPaths y')
    (hy : ((Y.obj N).map t).app (op ⦋0⦌) y = y') (hm : P.mark = P'.mark)
    (hp : ∀ v, P.path v ≫ (Y _⦋0⦌).map t = P'.path v) :
    (((pinned Y).obj N).map t).app (op ⦋0⦌) (pinPoint P) = pinPoint P' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _
    (((vertexLeg Y).app N).naturality t).symm (((markLeg Y).app N).naturality t).symm).trans
      (hoPullback.hom_ext ?_ ?_ ?_) <;>
    simp only [pinHom, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hy)
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun x => (SSet.const x : Δ[0] ⟶ discrete.obj (levelPoint Y 0))) (congrFun hm v)
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v => ?_
    exact hp v

/-- The mark of a pinned point of length zero. -/
theorem markOf_pinPoint {y : levelPoint Y 0} (P : VertexPaths (N := op ⦋0⦌) (a := op ⦋0⦌) y) :
    markOf (pinnedMark Y) (pinPoint P) = P.mark 0 := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  exact (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)) (hoPullback.mk_snd _ _ _ _ _)))).trans
    (SSet.yonedaEquiv_const _)

end HigherCat.Bridge

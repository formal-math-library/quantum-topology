/-
Families of points of pinned spaces with constant marks.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedPoints

/-!
# Families of pinned points

A family of points of a bisimplicial space with, at each vertex, one mark and a family of paths
from the vertex to the degenerate mark is a family of points of the pinned space, the operators
act on all three, and its value at a parameter is the point given by the values.

## Main definitions and results

* `HigherCat.Bridge.pinFamily`: the family.
* `HigherCat.Bridge.const_comp_pinFamily`, `HigherCat.Bridge.pinFamily_eq_const`: its values.
* `HigherCat.Bridge.pinFamily_levelMap`, `HigherCat.Bridge.pinFamily_rowMap`: the operators.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {N a : SimplexCategoryᵒᵖ}
  {K : SSet.{u}}

/-- Families of paths from the vertices of a family of points to degenerate marks. -/
structure VertexPathFamily (y : K ⟶ (Y.obj N).obj a) where
  /-- The mark of a vertex. -/
  mark : Fin (N.unop.len + 1) → levelPoint Y 0
  /-- The paths at a vertex. -/
  path : Fin (N.unop.len + 1) → (Δ[1] ⊗ K ⟶ (Y _⦋0⦌).obj a)
  path_start : ∀ v, pathSpace.incl K 0 ≫ path v =
    y ≫ (Y.map (SimplexCategory.const ⦋0⦌ N.unop v).op).app a
  path_end : ∀ v, pathSpace.incl K 1 ≫ path v = SSet.const (degeneratePoint a (mark v))

variable {y : K ⟶ (Y.obj N).obj a}

/-- **The family of pinned points** given by points, marks and paths. -/
def pinFamily (P : VertexPathFamily y) : K ⟶ ((pinned Y).obj N).obj a :=
  hoPullback.mk y
    (vertexPower.lift N fun v => (SSet.const (P.mark v) : K ⟶ discrete.obj (levelPoint Y 0)))
    (curry (vertexPower.lift N P.path))
    (by
      rw [pathSpace.comp_ev, uncurry_curry]
      refine vertexPower.hom_ext fun v => ?_
      exact (P.path_start v).symm)
    (by
      rw [pathSpace.comp_ev, uncurry_curry]
      refine vertexPower.hom_ext fun v => ?_
      refine Eq.trans ?_ (P.path_end v).symm
      change (SSet.const (P.mark v) : K ⟶ discrete.obj (levelPoint Y 0)) ≫
        (pointsMap (Y _⦋0⦌)).app a = _
      rw [SSet.const_comp]
      exact congrArg SSet.const (congrArg (((Y _⦋0⦌).map _).app (op ⦋0⦌))
        (discreteVertexMap_app_zero id (P.mark v))))

/-- Equal families with equal marks and paths give equal families of pinned points. -/
theorem pinFamily_congr {y' : K ⟶ (Y.obj N).obj a} {P : VertexPathFamily y}
    {P' : VertexPathFamily y'} (hy : y = y') (hm : P.mark = P'.mark) (hp : P.path = P'.path) :
    pinFamily P = pinFamily P' := by
  subst hy
  obtain ⟨m, p, h₀, h₁⟩ := P
  obtain ⟨m', p', h₀', h₁'⟩ := P'
  obtain rfl : m = m' := hm
  obtain rfl : p = p' := hp
  rfl

/-- **The values of a family of pinned points.** -/
theorem const_comp_pinFamily (P : VertexPathFamily y) (k : Δ[0] ⟶ K)
    {z : ((Y.obj N).obj a) _⦋0⦌} (Q : VertexPaths z) (hy : k ≫ y = SSet.const z)
    (hm : P.mark = Q.mark) (hp : ∀ v, Δ[1] ◁ k ≫ P.path v = fst Δ[1] Δ[0] ≫ Q.path v) :
    k ≫ pinFamily P = SSet.const (pinPoint Q) := by
  refine Eq.trans ?_ ((eq_const_yonedaEquiv _).trans rfl)
  refine (?_ : k ≫ pinFamily P = _)
  unfold pinFamily pinHom
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    rw [hoPullback.mk_fst, hoPullback.mk_fst]
    exact hy
  · refine (Category.assoc _ _ _).trans ?_
    rw [hoPullback.mk_snd, hoPullback.mk_snd]
    refine vertexPower.hom_ext fun v => ?_
    change k ≫ (SSet.const (P.mark v) : K ⟶ discrete.obj (levelPoint Y 0)) = _
    rw [SSet.comp_const, hm]
    rfl
  · refine (Category.assoc _ _ _).trans ?_
    rw [hoPullback.mk_path, hoPullback.mk_path]
    refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
    refine vertexPower.hom_ext fun v => ?_
    exact hp v

/-- A constant family of points with constant paths gives a constant family of pinned points. -/
theorem pinFamily_eq_const (P : VertexPathFamily y) {z : ((Y.obj N).obj a) _⦋0⦌}
    (Q : VertexPaths z) (hy : y = SSet.const z) (hm : P.mark = Q.mark)
    (hp : ∀ v, P.path v = fst Δ[1] K ≫ Q.path v) : pinFamily P = SSet.const (pinPoint Q) := by
  let u : K ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine Eq.trans ?_ ((congrArg (u ≫ ·) ((eq_const_yonedaEquiv (pinHom Q)).trans rfl)).trans
    (SSet.comp_const u (pinPoint Q)))
  refine (?_ : pinFamily P = u ≫ pinHom Q)
  unfold pinFamily pinHom
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (hoPullback.mk_fst _ _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (u ≫ ·) (hoPullback.mk_fst _ _ _ _ _))).symm)
    exact hy.trans (SSet.comp_const u z).symm
  · refine (hoPullback.mk_snd _ _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (u ≫ ·) (hoPullback.mk_snd _ _ _ _ _))).symm)
    refine vertexPower.hom_ext fun v => ?_
    change (SSet.const (P.mark v) : K ⟶ discrete.obj (levelPoint Y 0)) =
      u ≫ (SSet.const (Q.mark v) : Δ[0] ⟶ discrete.obj (levelPoint Y 0))
    rw [SSet.comp_const, hm]
  · refine (hoPullback.mk_path _ _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (u ≫ ·) (hoPullback.mk_path _ _ _ _ _))).symm)
    refine Eq.trans (congrArg curry ?_) (curry_natural_left _ _)
    refine vertexPower.hom_ext fun v => ?_
    refine (hp v).trans ?_
    exact (congrArg (· ≫ Q.path v) (whiskerLeft_fst _ _).symm).trans (Category.assoc _ _ _)

/-- The image of a family of pinned points along an operator of the first direction. -/
theorem pinFamily_levelMap {M : SimplexCategoryᵒᵖ} (θ : N ⟶ M) (P : VertexPathFamily y)
    {y' : K ⟶ (Y.obj M).obj a} (P' : VertexPathFamily y')
    (hy : y ≫ (Y.map θ).app a = y')
    (hm : ∀ v, P.mark (θ.unop.toOrderHom v) = P'.mark v)
    (hp : ∀ v, P.path (θ.unop.toOrderHom v) = P'.path v) :
    pinFamily P ≫ ((pinned Y).map θ).app a = pinFamily P' := by
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _
    (congrArg (fun t => t.app a) ((vertexLeg Y).naturality θ).symm)
    (congrArg (fun t => t.app a) ((markLeg Y).naturality θ).symm)).trans
      (hoPullback.hom_ext ?_ ?_ ?_) <;>
    simp only [pinFamily, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
  · exact hy
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun x => (SSet.const x : K ⟶ discrete.obj (levelPoint Y 0))) (hm v)
  · refine (curry_natural_right _ _).symm.trans (congrArg curry ?_)
    refine vertexPower.hom_ext fun v => ?_
    exact hp v

/-- The image of a family of pinned points along an operator of the second direction. -/
theorem pinFamily_rowMap {b : SimplexCategoryᵒᵖ} (t : a ⟶ b) (P : VertexPathFamily y)
    {y' : K ⟶ (Y.obj N).obj b} (P' : VertexPathFamily y')
    (hy : y ≫ (Y.obj N).map t = y') (hm : P.mark = P'.mark)
    (hp : ∀ v, P.path v ≫ (Y _⦋0⦌).map t = P'.path v) :
    pinFamily P ≫ ((pinned Y).obj N).map t = pinFamily P' := by
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _
    (((vertexLeg Y).app N).naturality t).symm (((markLeg Y).app N).naturality t).symm).trans
      (hoPullback.hom_ext ?_ ?_ ?_) <;>
    simp only [pinFamily, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
  · exact hy
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun x => (SSet.const x : K ⟶ discrete.obj (levelPoint Y 0))) (congrFun hm v)
  · refine (curry_natural_right _ _).symm.trans (congrArg curry ?_)
    refine vertexPower.hom_ext fun v => ?_
    exact hp v

end HigherCat.Bridge

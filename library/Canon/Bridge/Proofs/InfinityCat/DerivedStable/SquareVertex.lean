import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Colimit
import Canon.Lemmas.InfinityCat.Stable.SquareColimit

/-!
# Squares as vertices of the slim slice under their spans

A simplex of the span and the last corner make a simplex of the square of one dimension more.
So a square is a vertex of the slim slice under its span, and its collapse is the cocone that
decides whether it is a pushout square.

## Main definitions and results

* `InfinityCat.cornerExtend`: the simplices of the square over those of the span.
* `InfinityCat.spanSliceVertex`: the vertex of the slim slice of a square.
* `InfinityCat.isPushoutSquare_iff_spanSliceVertex`: the pushout squares among them.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

open Canon.RelativeJoin

/-- A coordinate of a simplex of the span, continued by `1`. -/
def cornerCoord {a : SimplexCategory} (x : Fin (a.len + 1) →o Fin 2) :
    Fin (a.len + 0 + 1 + 1) →o Fin 2 :=
  ⟨fun i => if h : (i : ℕ) < a.len + 1 then x ⟨i, h⟩ else 1, fun i j hij => by
    dsimp only
    split_ifs with hi hj hj
    · exact x.monotone hij
    · exact Fin.le_last _
    · exact absurd (Nat.lt_of_le_of_lt (Fin.le_def.1 hij) hj) hi
    · exact le_rfl⟩

/-- A continued coordinate on the left. -/
theorem cornerCoord_left {a : SimplexCategory} (x : Fin (a.len + 1) →o Fin 2) (i : Fin (a.len + 1)) :
    cornerCoord x (left (n := 0) i) = x i :=
  dif_pos i.isLt

/-- A continued coordinate on the right. -/
theorem cornerCoord_right {a : SimplexCategory} (x : Fin (a.len + 1) →o Fin 2) (j : Fin (0 + 1)) :
    cornerCoord x (right (n := 0) j) = 1 :=
  dif_neg (by simp [right])

/-- The simplices of the square over those of the span. -/
def cornerExtend :
    (squareSpan : SSet.{u}) ⟶ joinShift 0 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) where
  app d := ↾fun κ =>
    ((stdSimplex.objMk (cornerCoord (stdSimplex.asOrderHom κ.1.1)),
      stdSimplex.objMk (cornerCoord (stdSimplex.asOrderHom κ.1.2))) :
        ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj (op (joinObj 0 d.unop)))
  naturality d e f := ConcreteCategory.hom_ext _ _ fun κ => by
    refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun i => ?_
    all_goals
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := e.unop.len) (n := 0) i
      · exact (cornerCoord_left _ i).trans ((cornerCoord_left _ (f.unop.toOrderHom i)).symm.trans
          (congrArg (cornerCoord _) (joinFun_left f.unop i).symm))
      · exact (cornerCoord_right _ i).trans ((cornerCoord_right _ i).symm.trans
          (congrArg (cornerCoord _) (joinFun_right f.unop i).symm))

variable {Y : SSet.{u}}

/-- A square as a vertex of the slim slice under its span. -/
def spanSliceVertex (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) :
    (slimSlice (squareSpan.ι ≫ z)) _⦋0⦌ :=
  ⟨(cornerExtend ≫ Functor.whiskerLeft (joinFunctor 0).op z, z.app _ (unitSquareVertex 1 1)),
    fun d κ => by
      refine ⟨(NatTrans.naturality_apply z (leftIncl 0 d.unop).op _).symm.trans ?_,
        (NatTrans.naturality_apply z (rightIncl 0 d.unop).op _).symm.trans ?_⟩
      · refine congrArg (z.app d) (Prod.ext ?_ ?_) <;>
          exact SSet.stdSimplex.ext _ _ fun i => cornerCoord_left _ i
      · refine congrArg (z.app (op ⦋0⦌)) (Prod.ext ?_ ?_) <;>
          exact SSet.stdSimplex.ext _ _ fun i => cornerCoord_right _ i⟩

/-- The family of a square. -/
theorem spanSliceVertex_family_app (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (κ : (squareSpan : SSet.{u}).obj d) :
    (slimSlice.family (spanSliceVertex z)).app d κ =
      z.app (op (joinObj 0 d.unop)) (cornerExtend.app d κ) :=
  rfl

/-- **A square is a pushout square exactly when its vertex collapses to a strongly initial one.** -/
theorem isPushoutSquare_iff_spanSliceVertex [Quasicategory Y]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsStronglyInitial ((slimSlice.collapseMap (squareSpan.ι ≫ z)).app _ (spanSliceVertex z)) := by
  have hp : ι₀ ≫ squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z = squareSpan.ι ≫ z := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp]
  have hx : ι₁ ≫ squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z =
      SSet.const (z.app _ (unitSquareVertex 1 1)) := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCollapse, const_comp, comp_const]
  rw [isPushoutSquare_iff_squareSpan,
    isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ hp hx]
  refine iff_of_eq (congrArg _ (altSlice.obj_ext ?_ ?_))
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply z (collapse (n := 0)
      (stdSimplex.objEquiv q.1.2) (stdSimplex.objEquiv q.2)).op (cornerExtend.app d q.1.1))
    refine congrArg (z.app d) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun i => ?_
    all_goals
      show max _ (stdSimplex.asOrderHom q.2 i) = cornerCoord _
        (if (stdSimplex.asOrderHom q.2) i = 0 then left i
          else right ((stdSimplex.objEquiv q.1.2).toOrderHom i))
      split_ifs with h
      · rw [cornerCoord_left, h]
        exact max_eq_left (Fin.zero_le _)
      · rw [cornerCoord_right]
        exact le_antisymm (Fin.le_last _) ((le_max_right _ _).trans' (by
          revert h
          generalize stdSimplex.asOrderHom q.2 i = b
          revert b
          decide))
  · exact (SSet.yonedaEquiv.injective (Eq.trans (SSet.yonedaEquiv_const _)
      (Equiv.apply_symm_apply _ _).symm))

end InfinityCat

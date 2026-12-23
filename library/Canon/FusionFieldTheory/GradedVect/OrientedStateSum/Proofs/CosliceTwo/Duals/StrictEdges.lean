import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.PinnedProducts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsEdges

/-!
# Pinned horizontal edges over the edges of the strict base

Over grids where the strict base is all of the base, a horizontal edge of the levels with base
and first vertex pinned is an edge of the strict base with a pinned first vertex, so it moves
with its edge of the base.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_pinnedHor_base`
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (colLevels colCollapse decalageFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The edges of the strict base. -/
abbrev baseEdges : NUpleSimplicialSpace.{0} 2 :=
  colLevels.op ⋙ gridValue Z rowsConstant (levelEval m ⦋1⦌ ⦋0⦌)

/-- The edge of the strict base below a pinned horizontal edge. -/
abbrev pinnedBaseEdge (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌)).obj q ⟶ (baseEdges Z m).obj q :=
  hoPullback.snd ((projValue Z (levelEval m ⦋1⦌ ⦋0⦌)).app q)
    ((strictValue Z (levelEval m ⦋1⦌ ⦋0⦌)).app q)

/-- Where the collapse is invertible, so is the strict base. -/
theorem isIso_strictValue_app (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0})
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) [IsIso (colCollapse.app q.unop)] :
    IsIso ((strictValue Z E).app q) := by
  change IsIso ((gridValue Z rowsConstant E).map (colCollapse.app q.unop).op)
  infer_instance

/-- The projection to the strict base, where the collapse is invertible. -/
def strictProjection (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0})
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) [IsIso (colCollapse.app q.unop)] :
    (gridValue Z decalageFunctor E).obj q ⟶
      (colLevels.op ⋙ gridValue Z rowsConstant E).obj q :=
  have := isIso_strictValue_app Z E q
  (projValue Z E).app q ≫ inv ((strictValue Z E).app q)

/-- The projection to the strict base lifts the projection to the base. -/
theorem strictProjection_comp (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0})
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) [IsIso (colCollapse.app q.unop)] :
    strictProjection Z E q ≫ (strictValue Z E).app q = (projValue Z E).app q := by
  have := isIso_strictValue_app Z E q
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

/-- The projection to the strict base is natural in the grid. -/
theorem strictProjection_naturality (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0})
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') [IsIso (colCollapse.app q.unop)]
    [IsIso (colCollapse.app q'.unop)] :
    strictProjection Z E q ≫ (colLevels.op ⋙ gridValue Z rowsConstant E).map u =
      (gridValue Z decalageFunctor E).map u ≫ strictProjection Z E q' := by
  have := isIso_strictValue_app Z E q'
  refine (cancel_mono ((strictValue Z E).app q')).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((strictValue Z E).naturality u)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (strictProjection_comp Z E q)).trans ?_)))
  exact ((projValue Z E).naturality u).symm.trans
    ((congrArg (_ ≫ ·) (strictProjection_comp Z E q').symm).trans (Category.assoc _ _ _).symm)

/-- A horizontal edge with its edge of the strict base. -/
def edgeSection (q : (Fin 2 → SimplexCategory)ᵒᵖ) [IsIso (colCollapse.app q.unop)] :
    (gridValue Z decalageFunctor (levelEval m ⦋1⦌ ⦋0⦌)).obj q ⟶
      (pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌)).obj q :=
  hoPullback.lift ((Category.id_comp _).trans
    (strictProjection_comp Z (levelEval m ⦋1⦌ ⦋0⦌) q).symm)

/-- The section keeps the first vertex. -/
theorem edgeSection_pinnedVertex (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    [IsIso (colCollapse.app q.unop)] :
    edgeSection Z m q ≫ (pinnedVertex Z m 0).app q = (gridValueMap Z decalageFunctor
      (levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))).app q :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_fst _)).trans
    (Category.id_comp _))

/-- The section is the edge of the strict base. -/
theorem edgeSection_pinnedBaseEdge (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    [IsIso (colCollapse.app q.unop)] :
    edgeSection Z m q ≫ pinnedBaseEdge Z m q = strictProjection Z (levelEval m ⦋1⦌ ⦋0⦌) q :=
  hoPullback.lift_snd _

/-- The sections are natural in the grid. -/
theorem edgeSection_naturality {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q')
    [IsIso (colCollapse.app q.unop)] [IsIso (colCollapse.app q'.unop)] :
    edgeSection Z m q ≫ (pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌)).map u =
      (gridValue Z decalageFunctor (levelEval m ⦋1⦌ ⦋0⦌)).map u ≫ edgeSection Z m q' := by
  refine (hoPullback.lift_map (γ := (gridValue Z rowsConstant _).map u)
    (hf := ((projValue Z _).naturality u).symm)
    (hg := ((strictValue Z _).naturality u).symm) ..).trans
      (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
  exact hoPullback.lift_congr _ ((Category.id_comp _).trans (Category.comp_id _).symm)
    (strictProjection_naturality Z _ u)

variable {Z} {m} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

omit hZ hZ' in
/-- The section is a weak equivalence. -/
theorem isWeakEquivalence_edgeSection (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    [IsIso (colCollapse.app q.unop)] : IsWeakEquivalence (edgeSection Z m q) := by
  have := isIso_strictValue_app Z (levelEval m ⦋1⦌ ⦋0⦌) q
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _) ?_
  exact (congrArg IsWeakEquivalence (hoPullback.lift_fst _)).mpr (isWeakEquivalence_id _)

include hZ hZ'

/-- A horizontal edge is its first vertex with its edge of the strict base. -/
theorem isHomotopyPullback_strictSource (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    [IsIso (colCollapse.app q.unop)] :
    IsHomotopyPullback
      ((gridValueMap Z decalageFunctor
        (levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))).app q)
      (strictProjection Z (levelEval m ⦋1⦌ ⦋0⦌) q) (strictProjection Z (levelEval m ⦋0⦌ ⦋0⦌) q)
      ((Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant
        (levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)))).app q) := by
  have := isIso_strictValue_app Z (levelEval m ⦋1⦌ ⦋0⦌) q
  have := isIso_strictValue_app Z (levelEval m ⦋0⦌ ⦋0⦌) q
  have hs := NatTrans.congr_app (strictValue_naturality Z (levelEvalMap m
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))) q
  exact (isHomotopyPullback_gridSource hZ hZ' q).of_isIso (𝟙 _) (𝟙 _)
    (inv ((strictValue Z (levelEval m ⦋1⦌ ⦋0⦌)).app q))
    (inv ((strictValue Z (levelEval m ⦋0⦌ ⦋0⦌)).app q))
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    (Category.id_comp _).symm
    ((IsIso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((IsIso.comp_inv_eq _).2 hs)))

/-- **Pinned horizontal edges move with their edges of the strict base.** -/
theorem isHomotopyPullback_pinnedHor_base {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q')
    [IsIso (colCollapse.app q.unop)] [IsIso (colCollapse.app q'.unop)]
    {N : SSet.{0}} [SSet.KanComplex N]
    (z : N ⟶ (gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj q)
    {z' : N ⟶ (gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj q'}
    (hz : z ≫ (gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map u = z') :
    IsHomotopyPullback
      (hoPullback.map (f := (pinnedVertex Z m 0).app q) (g := z)
        (f' := (pinnedVertex Z m 0).app q') (g' := z')
        ((pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌)).map u) (𝟙 N)
        ((gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).map u)
        ((pinnedVertex Z m 0).naturality u).symm (hz.trans (Category.id_comp _).symm))
      (hoPullback.fst ((pinnedVertex Z m 0).app q) z ≫ pinnedBaseEdge Z m q)
      (hoPullback.fst ((pinnedVertex Z m 0).app q') z' ≫ pinnedBaseEdge Z m q')
      ((baseEdges Z m).map u) := by
  let τ : levelEval m ⦋1⦌ ⦋0⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
    levelEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)
  let τD := gridValueMap Z decalageFunctor τ
  have kR (a : SimplexCategory) (x) :
      SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant (levelEval m a ⦋0⦌)).obj x) :=
    kanComplex_levelEval a _ _ (isTarget_rowsConstant hZ hZ' _)
  have kD (a : SimplexCategory) (x) :
      SSet.KanComplex ((gridValue Z decalageFunctor (levelEval m a ⦋0⦌)).obj x) :=
    kanComplex_levelEval a _ _ (isTarget_gridDecalage hZ hZ' x)
  have kP (x) : SSet.KanComplex ((pinnedValue Z (levelEval m ⦋1⦌ ⦋0⦌)).obj x) :=
    kanComplex_pinnedValue hZ hZ' (kanComplex_levelEval _ _) x
  have key := isHomotopyPullback_hoPullback_map_pin (isHomotopyPullback_strictSource hZ hZ' q')
    (isHomotopyPullback_strictSource hZ hZ' q) (τD.naturality u).symm
    (strictProjection_naturality Z _ u) (strictProjection_naturality Z _ u)
    ((Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ)).naturality u).symm
    (isWeakEquivalence_gridRows_map hZ ⦋0⦌ (colLevels.op.map u)) z hz
  have hm (x) [IsIso (colCollapse.app x.unop)]
      {n : N ⟶ (gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj x} :
      IsWeakEquivalence (hoPullback.map (f := τD.app x) (g := n)
        (f' := (pinnedVertex Z m 0).app x) (g' := n) (edgeSection Z m x) (𝟙 N) (𝟙 _)
        ((Category.comp_id _).trans (edgeSection_pinnedVertex Z m x).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_edgeSection x)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  have := kanComplex_hoPullback (τD.app q) z
  have := kanComplex_hoPullback (τD.app q') z'
  have := kanComplex_hoPullback ((pinnedVertex Z m 0).app q) z
  have := kanComplex_hoPullback ((pinnedVertex Z m 0).app q') z'
  have hb (x) [IsIso (colCollapse.app x.unop)]
      {n : N ⟶ (gridValue Z decalageFunctor (levelEval m ⦋0⦌ ⦋0⦌)).obj x} :
      hoPullback.map (f := τD.app x) (g := n)
          (f' := (pinnedVertex Z m 0).app x) (g' := n) (edgeSection Z m x) (𝟙 N) (𝟙 _)
          ((Category.comp_id _).trans (edgeSection_pinnedVertex Z m x).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        hoPullback.fst ((pinnedVertex Z m 0).app x) n ≫ pinnedBaseEdge Z m x =
      hoPullback.fst (τD.app x) n ≫ strictProjection Z (levelEval m ⦋1⦌ ⦋0⦌) x :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_fst ..)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (edgeSection_pinnedBaseEdge Z m x))))
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (hm q) (hm q') (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) ?_ ((Category.comp_id _).trans (hb q).symm)
    ((Category.comp_id _).trans (hb q').symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) key.w ?_).1 key
  · refine (hoPullback.map_comp ..).trans (Eq.trans ?_ (hoPullback.map_comp ..).symm)
    exact hoPullback.map_congr _ _ (edgeSection_naturality Z m u).symm rfl
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_fst ..)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    exact (hoPullbackFunctor.snd (projValue Z (levelEval m ⦋1⦌ ⦋0⦌))
      (strictValue Z (levelEval m ⦋1⦌ ⦋0⦌))).naturality u

end FusionFieldTheory.CosliceTwo

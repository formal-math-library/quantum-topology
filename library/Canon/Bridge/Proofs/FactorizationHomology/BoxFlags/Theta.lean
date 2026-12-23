import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.BijectiveEdges
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Cells
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Crossing
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxTuple
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore

/-!
# The cells of a chain in the classifying diagram of the little cubes

A cell of the forest of a chain `x` of maps of pointed sets, beside a simplex of `Δ[k]`, is a
crossing, so the cells map to the maps from `Δ[k]` to the infinity-operad of little cubes.  The
map lands in the core, since a morphism of little cubes over a bijection is invertible, and it
lies over `x`.

## Main definitions

* `FactorizationHomology.ChainLevels.cellCrossing`: the crossing of a cell.
* `FactorizationHomology.ChainLevels.cellEval`: evaluation of cells at the simplices of `Δ[k]`.
* `FactorizationHomology.ChainLevels.cellsToCore`: the cells in the classifying diagram.

## Main results

* `FactorizationHomology.ChainLevels.cellEval_proj`: the evaluation lies over the chain.
* `FactorizationHomology.ChainLevels.cellsToCore_proj`: so does the map to the core.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FactorizationHomology.ChainLevels

variable {n k : ℕ} (x : ComposableArrows FinPtd.{0} k)

variable (n) in
/-- The crossing of a cell beside a simplex of `Δ[k]`. -/
def cellCrossing {d : SimplexCategoryᵒᵖ} (θ : (Δ[k] : SSet.{0}).obj d)
    (w : ((chainForest x).cells n : SSet.{0}).obj d) : Crossing n x d.unop.len where
  level := (stdSimplex.objEquiv θ).toOrderHom
  tuple := ⟨w.1.1.obj, w.1.1.monotone⟩
  assign := (BoxForest.maps n (ChainIndex x)).toSSetObjEquiv d w.1.2
  carries i t := w.2 i t

/-- Crossings of cells are natural. -/
theorem cellCrossing_map {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (θ : (Δ[k] : SSet.{0}).obj d) (w : ((chainForest x).cells n : SSet.{0}).obj d) :
    cellCrossing n x ((Δ[k] : SSet.{0}).map g θ)
        (((chainForest x).cells n : SSet.{0}).map g w) =
      (cellCrossing n x θ w).comap g.unop.toOrderHom :=
  rfl

variable (n) in
/-- Evaluation of cells at the simplices of `Δ[k]`, in little cubes. -/
def cellEval : (Δ[k] : SSet.{0}) ⊗ ((chainForest x).cells n : SSet.{0}) ⟶ LittleCubesOperad n where
  app d := ↾fun p => (cellCrossing n x p.1 p.2).toSimplex
  naturality d d' g := ConcreteCategory.hom_ext _ _ fun p => by
    refine Eq.trans ?_ ((cellCrossing n x p.1 p.2).toSimplex_comap g.unop)
    exact congrArg Crossing.toSimplex (cellCrossing_map x g p.1 p.2)

/-- The chain seen as a map from the simplex. -/
def shape : (Δ[k] : SSet.{0}) ⟶ NFin.{0} :=
  SSet.yonedaEquiv.symm x

/-- Cells lie over the chain. -/
theorem cellEval_proj :
    cellEval n x ≫ LittleCubesOperad.proj n = fst _ _ ≫ shape x :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    (cellCrossing n x p.1 p.2).proj_toSimplex

/-- An isomorphism of pointed finite sets is a bijection. -/
theorem exists_equiv_of_isIso {a b : FinPtd.{0}} (f : a ⟶ b) [IsIso f] :
    ∃ e : Fin a.card ≃ Fin b.card, ∀ i, f i = some (e i) := by
  have key : ∀ {a b : FinPtd.{0}} (f : a ⟶ b) (g : b ⟶ a), f ≫ g = 𝟙 a →
      ∃ e : Fin a.card → Fin b.card, (∀ i, f i = some (e i)) ∧
        ∀ i, g (e i) = some i := fun {a b} f g h => by
    have hs : ∀ i, ∃ j, f i = some j ∧ g j = some i := fun i =>
      Option.bind_eq_some_iff.1 (congrFun h i)
    choose e he he' using hs
    exact ⟨e, he, he'⟩
  obtain ⟨e, he, he'⟩ := key f (inv f) (IsIso.hom_inv_id f)
  obtain ⟨d, hd, hd'⟩ := key (inv f) f (IsIso.inv_hom_id f)
  refine ⟨⟨e, d, fun i => ?_, fun j => ?_⟩, he⟩
  · exact Option.some_injective _ ((hd (e i)).symm.trans (he' i))
  · exact Option.some_injective _ ((he (d j)).symm.trans (hd' j))

/-- An edge of little cubes over an isomorphism of pointed sets is invertible. -/
theorem isInvertibleEdge_of_isIso_proj (E : (LittleCubesOperad n) _⦋1⦌)
    (h : IsIso (ComposableArrows.map' ((LittleCubesOperad.proj n).app (op ⦋1⦌) E) 0 1)) :
    IsInvertibleEdge (Edge.mk' E) := by
  obtain ⟨a, b, f, rfl⟩ := LittleCubesOperad.exists_eq_edge E
  have hx := CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor n) 1
    (ComposableArrows.mk₁ (X₀ := (a : CubeFam n)) (X₁ := (b : CubeFam n)) f)
  change IsIso (ComposableArrows.map' (CoherentNerve.toNerveApp _ 1 _) 0 1) at h
  rw [show CoherentNerve.toNerveApp _ 1 (LittleCubesOperad.edge f) = _ from hx] at h
  have : IsIso ((CubeFam.indexFunctor n).map (f : @Quiver.Hom (CubeFam n) _ a b)) := h
  obtain ⟨e, he⟩ := exists_equiv_of_isIso ((CubeFam.indexFunctor n).map
    (f : @Quiver.Hom (CubeFam n) _ a b))
  exact LittleCubesOperad.isInvertibleEdge_of_bijective f e he

/-- At a vertex of the simplex, every edge of cells is read as a renumbering. -/
theorem isInvertibleEdge_cellEval (r : (Δ[k] : SSet.{0}).obj (op ⦋0⦌))
    (w : ((chainForest x).cells n : SSet.{0}) _⦋1⦌) :
    IsInvertibleEdge (Edge.mk' ((cellEval n x).app _
      ((Δ[k] : SSet.{0}).σ 0 r, w))) := by
  refine isInvertibleEdge_of_isIso_proj _ ?_
  let S := cellCrossing n x ((Δ[k] : SSet.{0}).σ 0 r) w
  show IsIso (ComposableArrows.map' ((LittleCubesOperad.proj n).app (op ⦋1⦌) S.toSimplex) 0 1)
  rw [show (LittleCubesOperad.proj n).app (op ⦋1⦌) S.toSimplex = _ from S.proj_toSimplex]
  have h : S.level 0 = S.level 1 := rfl
  show IsIso (x.map (homOfLE (S.level.monotone (Fin.zero_le (1 : Fin 2)))))
  rw [Subsingleton.elim (homOfLE (S.level.monotone (Fin.zero_le (1 : Fin 2)))) (eqToHom h)]
  infer_instance

/-- The cells map into the core of the maps from the simplex. -/
theorem range_curry_cellEval_le :
    Subcomplex.range (curry (cellEval n x)) ≤
      InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) := by
  rintro l _ ⟨τ, rfl⟩ e
  rw [isInvertibleEdge_iff_isEquivalenceEdge, isEquivalenceEdge_iff_evalVertex]
  intro r
  rw [← isInvertibleEdge_iff_isEquivalenceEdge, ← NatTrans.naturality_apply]
  refine isInvertibleEdge_of_edge_eq ?_
    (isInvertibleEdge_cellEval x r (((chainForest x).cells n : SSet.{0}).map e.op τ))
  refine Eq.symm ?_
  show ((curry (cellEval n x)) ≫ Canon.evalVertex r _).app _ _ = _
  rw [Canon.comp_evalVertex, uncurry_curry]
  refine congrArg ((cellEval n x).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[k] : SSet.{0}).map g.op r)
    (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (SimplexCategory.σ 0))

variable (n) in
/-- The cells of a chain in the classifying diagram of the little cubes. -/
def cellsToCore : ((chainForest x).cells n : SSet.{0}) ⟶
    (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) : SSet.{0}) :=
  Subcomplex.lift (curry (cellEval n x)) (range_curry_cellEval_le x)

/-- The image of the cells lies over the chain. -/
theorem cellsToCore_proj :
    cellsToCore n x ≫ (InfinityCat.core _).ι ≫
        (ihom (Δ[k] : SSet.{0})).map (LittleCubesOperad.proj n) =
      curry (fst (Δ[k] : SSet.{0}) _ ≫ shape x) := by
  rw [← Category.assoc, cellsToCore, Subcomplex.lift_ι, ← curry_natural_right, cellEval_proj]

end FactorizationHomology.ChainLevels

end

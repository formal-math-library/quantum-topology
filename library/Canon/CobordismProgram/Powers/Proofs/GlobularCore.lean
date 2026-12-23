import Canon.CobordismProgram.Powers.Proofs.ArrowFamilies
import Canon.CobordismProgram.Powers.Proofs.CellMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections

/-!
# Maps out of a walking cell see only the core

A walking cell is degenerate above every vanishing index, so its maps into a diagram land in the
core.  When that diagram is complete in every direction and the edges of its core in the first
direction are invertible, the core is constant along the first direction, hence everywhere, and
restriction along the collapse of a walking cell is a weak equivalence of maps.

## Main results

* `CobordismProgram.Powers.isIso_postcomp_coreι`
* `CobordismProgram.Powers.isWeakEquivalence_map_toZero`
* `CobordismProgram.Powers.isWeakEquivalence_precomp_cellShape_of_isInvertibleEdge`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismProgram.Powers

open Canon CobordismLow.Powers
open Canon.MultiSimplicialSpace (directionFunctor zeroAbove toZeroAbove fromZeroAbove)

variable {n : ℕ}

/-- The cells of a walking cell with a vanishing index are degenerate above it. -/
theorem surjective_cellShape_map_toZeroAbove (k : MultiSimplex n) (i : Fin n)
    (l : MultiSimplex n) (hl : l i = ⦋0⦌) (q : SimplexCategoryᵒᵖ) :
    Function.Surjective (((cellShape k).map (toZeroAbove i l).op).app q) := by
  rintro ⟨x⟩
  induction x using Quot.inductionOn with
  | _ f =>
    refine ⟨ULift.up (Quot.mk _ (fromZeroAbove i l ≫ f)), congrArg ULift.up (Quot.sound ?_)⟩
    have hj : ∀ j, j ≤ i → (toZeroAbove i l ≫ fromZeroAbove i l) j = 𝟙 (l j) := fun j hj => by
      change toZeroAbove i l j ≫ fromZeroAbove i l j = _
      rw [toZeroAbove, fromZeroAbove, dif_neg (not_lt.2 hj), dif_neg (not_lt.2 hj)]
      exact eqToHom_trans _ _
    refine ⟨i, fun j h => ?_, (f i).toOrderHom 0, ?_⟩
    · change toZeroAbove i l j ≫ (fromZeroAbove i l j ≫ f j) = f j
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f j) (hj j h)).trans (Category.id_comp _))
    · change toZeroAbove i l i ≫ (fromZeroAbove i l i ≫ f i) = _
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f i) (hj i le_rfl)).trans ((Category.id_comp _).trans ?_))
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))
      have : Subsingleton (Fin ((l i).len + 1)) := by
        rw [hl]
        exact inferInstanceAs (Subsingleton (Fin 1))
      exact congrArg (f i).toOrderHom (Subsingleton.elim v 0)

/-- Maps out of a diagram that is degenerate above every vanishing index land in the core. -/
theorem isIso_postcomp_coreι {X : MultiSimplicialSpace.{0} n} (U : MultiSimplicialSpace.{0} n)
    (hX : ∀ (i : Fin n) (l : MultiSimplex n), l i = ⦋0⦌ →
      Function.Surjective ((X.map (toZeroAbove i l).op).app (op ⦋0⦌))) :
    IsIso (mapSpace.postcomp X U.coreι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro q
  rw [isIso_iff_bijective]
  refine ⟨fun φ φ' h => (cancel_mono U.coreι).1 h, fun φ => ?_⟩
  refine U.exists_comp_coreι φ fun k z => ?_
  obtain ⟨x, t⟩ := z
  intro i k' θ hk'
  obtain ⟨y, hy⟩ := hX i k' hk' ((X.map θ.op).app (op ⦋0⦌) x)
  let P : ∀ a, (X.obj a) _⦋0⦌ → (U.obj a) _⦋0⦌ := fun a w =>
    (φ.app a).app (op ⦋0⦌) ((w, t) : (X.obj a).obj (op ⦋0⦌) × _)
  have hφ : ∀ {a b : (MultiSimplex n)ᵒᵖ} (g : a ⟶ b) (w : (X.obj a) _⦋0⦌),
      SSet.mapπ₀ (U.map g) (SSet.π₀.mk (P a w)) =
        SSet.π₀.mk (P b ((X.map g).app (op ⦋0⦌) w)) := fun {a b} g w =>
    (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) (op ⦋0⦌))
        ((w, t) : (X.obj a).obj (op ⦋0⦌) × _)).symm)
  exact ⟨SSet.π₀.mk (P _ y), (hφ _ y).trans
    ((congrArg (fun w => SSet.π₀.mk (P _ w)) hy).trans (hφ θ.op x).symm)⟩

variable {N : ℕ}

/-- A complete `n`-fold Segal space whose edges in the first direction are all invertible is
constant. -/
theorem isWeakEquivalence_map_toZero {G : MultiSimplicialSpace.{0} (N + 1)}
    (hG : G.IsCompleteNFoldSegalSpace) (hG' : IsInjectivelyFibrant G)
    (h : ∀ (k : MultiSimplex (N + 1)) (f : ((G.direction 0 k) _⦋1⦌) _⦋0⦌),
      (G.direction 0 k).IsInvertibleEdge f)
    (k : MultiSimplex (N + 1)) : IsWeakEquivalence (G.map (HigherCat.toZero k).op) := by
  obtain ⟨a, k₀, rfl⟩ : ∃ a k₀, k = (directionFunctor 0 k₀).obj a :=
    ⟨k 0, k, funext fun i => by induction i using Fin.cases <;> rfl⟩
  let Y := G.direction 0 k₀
  have hY : Y.IsCompleteSegalSpace := hG.isCompleteSegalSpace_direction hG' 0 k₀
  let g : G.obj (op (HigherCat.zeroIndex (N + 1))) ⟶ Y _⦋0⦌ :=
    G.map (HigherCat.toZero ((directionFunctor 0 k₀).obj ⦋0⦌)).op
  have hg : IsWeakEquivalence g :=
    MultiSimplicialSpace.isWeakEquivalence_map_of_zero hG.toIsNFoldSegalSpace (i := 0) _ rfl rfl
      fun l hl => by
        obtain rfl : l = 0 := le_antisymm hl (Fin.zero_le l)
        exact ⟨rfl, Subsingleton.elim _ _⟩
  have hS : ∀ c : SSet.π₀ (Y.obj (op a)), c ∈ Y.invertibleSimplices a := fun c e => by
    obtain ⟨f, hf⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (Y.map e.op) c)
    exact ⟨f, hf, h k₀ f⟩
  let ι := (componentsSubcomplex (Y.obj (op a)) (Y.invertibleSimplices a)).ι
  have : IsIso ι :=
    ⟨componentsLift _ (𝟙 _) (fun _ => hS _), (cancel_mono ι).1 rfl, componentsLift_ι _ _ _⟩
  have hd : IsWeakEquivalence (componentsLift (Y.invertibleSimplices a) (Y.degeneracy a)
      (Y.π₀_mk_degeneracy_mem a) ≫ ι) :=
    (hY.isWeakEquivalence_componentsLift_degeneracy a).comp (IsWeakEquivalence.of_isIso ι)
  have e : G.map (HigherCat.toZero ((directionFunctor 0 k₀).obj a)).op = g ≫ Y.degeneracy a :=
    (congrArg G.map (show (HigherCat.toZero ((directionFunctor 0 k₀).obj a)).op =
        (HigherCat.toZero ((directionFunctor 0 k₀).obj ⦋0⦌)).op ≫
          ((directionFunctor 0 k₀).map (SimplexCategory.const a ⦋0⦌ 0)).op from
      Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))).trans (G.map_comp _ _)
  rw [e]
  exact hg.comp hd

/-- **Maps out of walking cells.** If a diagram is complete Segal in every direction and the edges
of its core in the first direction are invertible, restriction along the collapse of a walking
cell is a weak equivalence of maps into it. -/
theorem isWeakEquivalence_precomp_cellShape_of_isInvertibleEdge
    {U : MultiSimplicialSpace.{0} (N + 1)}
    (hC : ∀ i k, (U.direction i k).IsCompleteSegalSpace) (hU : IsInjectivelyFibrant U)
    (h : ∀ (k : MultiSimplex (N + 1)) (f : ((U.core.direction 0 k) _⦋1⦌) _⦋0⦌),
      (U.direction 0 k).IsInvertibleEdge
        ((U.coreι.app (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌) f))
    (k : MultiSimplex (N + 1)) :
    IsWeakEquivalence (mapSpace.precomp
      ((HigherCat.NUpleSimplicialSpace.cell.{0} (N + 1)).map (HigherCat.toZero k)) U) := by
  have hcore := MultiSimplicialSpace.isCompleteNFoldSegalSpace_core hC hU
  have hcore' := MultiSimplicialSpace.isInjectivelyFibrant_core hU
  -- invertibility descends to the core
  have hinv : ∀ (k : MultiSimplex (N + 1)) (f : ((U.core.direction 0 k) _⦋1⦌) _⦋0⦌),
      (U.core.direction 0 k).IsInvertibleEdge f := fun k f => by
    let L := U.core.direction 0 k
    let L' := U.direction 0 k
    let ι : L ⟶ L' := Functor.whiskerLeft (directionFunctor 0 k).op U.coreι
    obtain ⟨b, hb⟩ := exists_π₀_eq_degeneracy (hC 0 k) (h k f)
    obtain ⟨z, rfl⟩ := b.mk_surjective
    -- a vertex of the edge is a point of the core
    let δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.δ 1
    have hz : SSet.π₀.mk z = SSet.π₀.mk ((ι.app (op ⦋0⦌)).app (op ⦋0⦌)
        ((L.map δ.op).app (op ⦋0⦌) f)) := by
      have e : L'.degeneracy ⦋1⦌ ≫ L'.map δ.op = 𝟙 _ :=
        (L'.map_comp _ _).symm.trans ((congrArg L'.map
          (show (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ δ.op = 𝟙 (op ⦋0⦌) from
            Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))).trans (L'.map_id _))
      calc SSet.π₀.mk z = SSet.mapπ₀ (L'.degeneracy ⦋1⦌ ≫ L'.map δ.op) (SSet.π₀.mk z) := by
            rw [e, SSet.mapπ₀_id_apply]
        _ = SSet.mapπ₀ (L'.map δ.op) (SSet.mapπ₀ (L'.degeneracy ⦋1⦌) (SSet.π₀.mk z)) :=
            SSet.mapπ₀_comp_apply _ _ _
        _ = SSet.mapπ₀ (L'.map δ.op) (SSet.π₀.mk ((ι.app (op ⦋1⦌)).app (op ⦋0⦌) f)) :=
            congrArg (SSet.mapπ₀ (L'.map δ.op)) hb
        _ = SSet.π₀.mk ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) ((L.map δ.op).app (op ⦋0⦌) f)) :=
            (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
              (ConcreteCategory.congr_hom
                (NatTrans.congr_app (ι.naturality δ.op) (op ⦋0⦌)) f).symm)
    refine isInvertibleEdge_of_π₀_eq_degeneracy (z := (L.map δ.op).app (op ⦋0⦌) f)
      (injective_mapπ₀_componentsSubcomplex_ι (U.coreComponents _) ?_)
    refine (SSet.mapπ₀_mk (ι.app (op ⦋1⦌)) _).trans (Eq.trans ?_
      (SSet.mapπ₀_mk (ι.app (op ⦋1⦌)) _).symm)
    refine Eq.trans ?_ hb
    rw [hz]
    refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
    exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ι.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) (op ⦋0⦌))
        ((L.map δ.op).app (op ⦋0⦌) f))
  let T := (HigherCat.NUpleSimplicialSpace.cell.{0} (N + 1)).map (HigherCat.toZero k)
  have hm : ∀ k, IsWeakEquivalence
      (mapEval (cellShape k) U.core (op k) (cellPoint (𝟙 k))) :=
    isWeakEquivalence_mapEval_cellShape hcore' hcore.toIsNFoldSegalSpace
  have hT : IsWeakEquivalence (mapSpace.precomp T U.core) := by
    refine (IsWeakEquivalence.comp_iff_left (hm k)).1 ?_
    rw [precomp_cellShape_toZero_comp_mapEval]
    exact (hm _).comp (isWeakEquivalence_map_toZero hcore hcore' hinv k)
  have hι : ∀ k, IsIso (mapSpace.postcomp (cellShape k) U.coreι) := fun k =>
    isIso_postcomp_coreι U fun i l hl => surjective_cellShape_map_toZeroAbove k i l hl _
  have := hι k
  have := hι (HigherCat.zeroIndex (N + 1))
  refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
    (mapSpace.postcomp (cellShape (HigherCat.zeroIndex (N + 1))) U.coreι))).1 ?_
  have sq : mapSpace.postcomp (cellShape (HigherCat.zeroIndex (N + 1))) U.coreι ≫
      mapSpace.precomp T U = mapSpace.precomp T U.core ≫ mapSpace.postcomp (cellShape k) U.coreι :=
    SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun φ => rfl
  rw [sq]
  exact hT.comp (IsWeakEquivalence.of_isIso _)

end CobordismProgram.Powers

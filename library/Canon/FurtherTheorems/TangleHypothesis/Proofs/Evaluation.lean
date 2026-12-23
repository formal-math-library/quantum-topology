import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerLines
import Canon.Lemmas.Checks.FunctorSpace.AllDirections
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.FurtherTheorems.TangleHypothesis.Proofs.Crossing

/-!
# Evaluation at a cell with adjoints

Let `Z` be an injectively fibrant multi-simplicial space which is Segal in all directions, complete
in the direction `i` and contractible where an index before `i` vanishes. An `i`-cell of the
exponential of `Z` by `W` is a family of `i`-cells of `Z` with the parameter space `W`. When it has
adjoints, its values at the edges of `W` in the direction `i` are invertible, if `W` does not depend
on the indices before `i`.

## Main results

* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_eval_of_hasAdjointsAt`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory Canon Canon.MultiSimplicialSpace
open Checks.FunctorSpace (plane planeFunctor plane_obj row_plane)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace FurtherTheorems.TangleHypothesis

variable {N : ℕ} {a i : Fin N}

/-- Between equal functors of two simplices which do not depend on the second one, there is a map
which is the identity on the degeneracies of the second simplex. -/
theorem exists_hom_of_eq {F G : SimplexCategory × SimplexCategory ⥤ SimplexCategory} (e : F = G)
    (hG : G = CategoryTheory.Prod.fst _ _ ∨ ∃ c, G = (Functor.const _).obj c) {x : SimplexCategory}
    (h : F.obj (⦋1⦌, ⦋1⦌) = x) (h' : G.obj (⦋1⦌, ⦋0⦌) = x) :
    ∃ v : F ⟶ G, F.map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.σ 0)) ≫ v.app (⦋1⦌, ⦋0⦌) ≫
      eqToHom h' = eqToHom h := by
  subst e
  refine ⟨𝟙 _, ?_⟩
  obtain rfl | ⟨c, rfl⟩ := hG
  · subst h
    exact Category.id_comp _
  · subst h
    exact Category.id_comp _

/-- A map from an index of a plane to the index of the `i`-cells, the identity in the directions
before `i`, is the value of a map from the plane to the two directions of the `i`-cells. -/
theorem exists_planeFunctor_hom (hai : (a : ℕ) + 1 = i) (k : MultiSimplex N)
    (q : (planeFunctor a i k).obj (⦋1⦌, ⦋1⦌) ⟶ MultiSimplex.cell i N)
    (hq : ∀ j < i, ∃ h, q j = eqToHom h) :
    ∃ u : planeFunctor a i k ⟶ cellIndexFunctor i N,
      (planeFunctor a i k).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.σ 0)) ≫
        u.app (⦋1⦌, ⦋0⦌) ≫ cellMor i N = q := by
  suffices ∀ t, ∃ v : planeFunctor a i k ⋙ Pi.eval _ t ⟶ cellIndexFunctor i N ⋙ Pi.eval _ t,
      (planeFunctor a i k ⋙ Pi.eval _ t).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.σ 0)) ≫
        v.app (⦋1⦌, ⦋0⦌) ≫ eqToHom (cell_eq_cellIndex i N t) = q t by
    choose u hu using this
    exact ⟨NatTrans.pi' u, funext hu⟩
  intro t
  have hF : planeFunctor a i k ⋙ Pi.eval _ t = if t = a then CategoryTheory.Prod.fst _ _
      else if t = i then CategoryTheory.Prod.snd _ _ else (Functor.const _).obj (k t) := rfl
  have hG : cellIndexFunctor i N ⋙ Pi.eval _ t =
      if (t : ℕ) + 1 < i then (Functor.const _).obj ⦋1⦌
      else if (t : ℕ) + 1 = i then CategoryTheory.Prod.fst _ _
      else if (t : ℕ) = i then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌ := rfl
  have hl := cell_len i N t
  rcases lt_or_ge t i with ht | ht
  · obtain ⟨h, e⟩ := hq t ht
    rw [e]
    have ht' := Fin.lt_def.1 ht
    rw [if_pos ht'] at hl
    by_cases hta : t = a
    · subst hta
      rw [if_pos rfl] at hF
      rw [if_neg (by omega), if_pos hai] at hG
      exact exists_hom_of_eq (hF.trans hG.symm) (Or.inl hG) h (cell_eq_cellIndex i N t)
    · have hta' : (t : ℕ) ≠ a := fun h => hta (Fin.ext h)
      rw [if_neg hta, if_neg ht.ne] at hF
      rw [if_pos (by omega)] at hG
      have hk : k t = ⦋1⦌ := by
        refine Eq.trans ?_ (h.trans (SimplexCategory.ext hl))
        exact (Functor.congr_obj hF (⦋1⦌, ⦋1⦌)).symm
      rw [hk] at hF
      exact exists_hom_of_eq (hF.trans hG.symm) (Or.inr ⟨_, hG⟩) h (cell_eq_cellIndex i N t)
  · have ht' := Fin.le_def.1 ht
    rw [if_neg (by omega)] at hl
    have hs (x : SimplexCategory) : Subsingleton (x ⟶ MultiSimplex.cell i N t) := by
      rw [show MultiSimplex.cell i N t = ⦋0⦌ from SimplexCategory.ext hl]
      infer_instance
    suffices Nonempty (planeFunctor a i k ⋙ Pi.eval _ t ⟶ cellIndexFunctor i N ⋙ Pi.eval _ t) from
      this.elim fun v => ⟨v, Subsingleton.elim _ _⟩
    rw [if_neg (by omega), if_neg (by omega)] at hG
    rcases ht.eq_or_lt with rfl | ht
    · rw [if_neg (by rintro rfl; omega), if_pos rfl] at hF
      rw [if_pos rfl] at hG
      exact ⟨eqToHom (hF.trans hG.symm)⟩
    · rw [if_neg (by have := Fin.lt_def.1 ht; omega)] at hG
      rw [hG]
      exact ⟨{ app := fun _ => SimplexCategory.isTerminalZero.from _
               naturality := fun _ _ _ => SimplexCategory.isTerminalZero.hom_ext _ _ }⟩

variable {k : MultiSimplex N} {Z W : MultiSimplicialSpace.{0} N}

/-- The evaluation of the exponential in a plane. -/
noncomputable def planeEval (a i : Fin N) (k : MultiSimplex N) (W Z : MultiSimplicialSpace.{0} N) :
    plane W a i k ⊗ plane (diagramExp W Z) a i k ⟶ plane Z a i k :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ ((ihom.ev W).app Z)))

/-- The map from the first row of a plane to the point. -/
noncomputable def planeMark (Z : MultiSimplicialSpace.{0} N) (a i : Fin N) (k : MultiSimplex N) :
    (plane Z a i k) _⦋0⦌ ⟶ discreteSpace PUnit where
  app _ := toUnit _
  naturality _ _ _ := toUnit_unique _ _

/-- A plane is marked by one point when the levels of its first row are contractible. -/
theorem isMarked_planeMark (hai : a < i) (hS : ∀ j l, (Z.direction j l).IsSegalSpace)
    (h0 : ∀ l : MultiSimplex N, l a = ⦋0⦌ →
      Canon.IsWeakEquivalence (toUnit (Z.obj (op l)))) : IsMarked (planeMark Z a i k) where
  row b := by
    rw [show b = op ⦋b.unop.len⦌ from rfl, plane_obj Z hai.ne]
    exact isSegalSpace_of_canon (hS _ _)
  column b := by
    have e := row_plane Z a i k b.unop.len
    have h := isSegalSpace_of_canon (hS a (Function.update k i ⦋b.unop.len⦌))
    exact (congrArg IsSegalSpace e).mpr h
  mark b := (isWeakEquivalence_iff _).1 <| h0 _ <|
    Functor.congr_obj (if_pos rfl : (if a = a then CategoryTheory.Prod.fst _ _ else _) = _)
      (⦋0⦌, b.unop)

/-- The values of an `i`-cell with adjoints of the exponential are invertible, in the plane of the
directions `i - 1` and `i`. -/
theorem isInvertibleEdge_planeEval (hai : (a : ℕ) + 1 = i) (hZ : IsInjectivelyFibrant Z)
    (hS : ∀ j l, (Z.direction j l).IsSegalSpace)
    (hC : ∀ l, (Z.direction i l).IsCompleteSegalSpace)
    (h0 : ∀ l : MultiSimplex N, l a = ⦋0⦌ → Canon.IsWeakEquivalence (toUnit (Z.obj (op l))))
    (q : (planeFunctor a i k).obj (⦋1⦌, ⦋1⦌) ⟶ MultiSimplex.cell i N)
    (hq : ∀ j < i, ∃ h, q j = eqToHom h)
    (hW : ∀ {l l' : MultiSimplex N} (g : l ⟶ l'), (∀ j, i ≤ j → IsIso (g j)) →
      IsIso (W.map g.op))
    (w : (W.obj (op ((planeFunctor a i k).obj (⦋1⦌, ⦋1⦌)))) _⦋0⦌)
    (c : ((diagramExp W Z).obj (op (MultiSimplex.cell i N))) _⦋0⦌)
    (hc : HasAdjointCells (NUpleSimplicialSpace.cells i (diagramExp W Z)) (cellPoint c)) :
    IsInvertible ((plane Z a i k) _⦋1⦌)
      ((((ihom.ev W).app Z).app (op ((planeFunctor a i k).obj (⦋1⦌, ⦋1⦌)))).app (op ⦋0⦌)
        ((w, ((diagramExp W Z).map q.op).app _ c) :
          (W.obj _).obj (op ⦋0⦌) × ((diagramExp W Z).obj _).obj (op ⦋0⦌))) := by
  obtain ⟨ω, hω, e⟩ := hc.1
  obtain ⟨u, rfl⟩ := exists_planeFunctor_hom hai k q hq
  let U : NUpleSimplicialSpace.cells i (diagramExp W Z) ⟶ plane (diagramExp W Z) a i k :=
    Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerRight (NatTrans.op u) _))
  have hω' := UnitCounitCell.map U hω
  have : IsIso (W.map ((planeFunctor a i k).map
      (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).op) := hW _ fun j hj => by
    have key {F G : SimplexCategory × SimplexCategory ⥤ SimplexCategory} (e : F = G)
        {x y : SimplexCategory × SimplexCategory} (f : x ⟶ y) (h : IsIso (G.map f)) :
        IsIso (F.map f) := by
      subst e
      exact h
    have hF : planeFunctor a i k ⋙ Pi.eval _ j = if j = i then CategoryTheory.Prod.snd _ _
        else (Functor.const _).obj (k j) := if_neg fun h => by
      subst h
      exact absurd (Fin.le_def.1 hj) (by omega)
    by_cases h : j = i
    · exact key (hF.trans (if_pos h)) _ (inferInstanceAs (IsIso (𝟙 ⦋1⦌)))
    · exact key (hF.trans (if_neg h)) _ (inferInstanceAs (IsIso (𝟙 (k j))))
  let w₀ := (inv (W.map ((planeFunctor a i k).map
      (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).op)).app (op ⦋0⦌) w
  have hR := HigherFusion.Condensation.isCompleteSegalSpace_direction_exponential hZ hC W
  have h := isInvertible_pairing (isMarked_planeMark (Fin.lt_def.2 (by omega)) hS h0) (fun b => by
      rw [plane_obj _ (by rintro rfl; omega)]
      exact isSegalSpace_of_canon (hR _).toIsSegalSpace) hω' (planeEval a i k W Z) w₀
  refine (isInvertible_congr_of_π₀_mk_eq (fun m => kanComplex_obj hZ _) ?_).1 h
  have hw : ((((plane W a i k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋1⦌)).app
      (op ⦋0⦌)) w₀ = w :=
    congrArg (fun t => t.app (op ⦋0⦌) w) (IsIso.inv_hom_id (W.map ((planeFunctor a i k).map
      (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).op))
  rw [hw]
  let φ : ((plane (diagramExp W Z) a i k) _⦋1⦌) _⦋0⦌ ⟶ ((plane Z a i k) _⦋1⦌) _⦋1⦌ :=
    lift (SSet.const w) (((plane (diagramExp W Z) a i k) _⦋1⦌).σ 0) ≫
      ((planeEval a i k W Z).app (op ⦋1⦌)).app (op ⦋1⦌)
  have hφ (x) : φ.app (op ⦋0⦌) x = (((planeEval a i k W Z).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((w, (((plane (diagramExp W Z) a i k) _⦋1⦌).σ 0).app (op ⦋0⦌) x) :
        (((plane W a i k _⦋1⦌) _⦋1⦌) _⦋0⦌) × (((plane (diagramExp W Z) a i k _⦋1⦌) _⦋1⦌) _⦋0⦌)) :=
    congrArg (fun v => (((planeEval a i k W Z).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((v, _) : (((plane W a i k _⦋1⦌) _⦋1⦌) _⦋0⦌) ×
        (((plane (diagramExp W Z) a i k _⦋1⦌) _⦋1⦌) _⦋0⦌))) (const_app_vertex w x)
  rw [edgeOf_map, ← hφ]
  refine (π₀_mk_app_eq (((U.app (op ⦋1⦌)).app (op ⦋0⦌)) ≫ φ) e).trans (congrArg SSet.π₀.mk ?_)
  refine (hφ _).trans (congrArg (fun v => (((ihom.ev W).app Z).app (op ((planeFunctor a i k).obj
    (⦋1⦌, ⦋1⦌)))).app (op ⦋0⦌) ((w, v) : (W.obj _).obj (op ⦋0⦌) ×
      ((diagramExp W Z).obj _).obj (op ⦋0⦌))) ?_)
  refine (congrArg (((diagramExp W Z).map ((planeFunctor a i k).map
    (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.σ 0))).op).app (op ⦋0⦌))
      (map_map_app (diagramExp W Z) _ (u.app (⦋1⦌, ⦋0⦌)) c)).trans ?_
  exact map_map_app (diagramExp W Z) _ _ c

/-- A direction as part of a plane, with the index one in the other direction. -/
theorem directionFunctor_eq (hai : a < i) (hk : k a = ⦋1⦌) :
    directionFunctor i k = Prod.sectR ⦋1⦌ SimplexCategory ⋙ planeFunctor a i k := by
  refine Functor.pi_ext _ _ fun l => ?_
  change (if l = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k l)) =
    Prod.sectR ⦋1⦌ SimplexCategory ⋙ if l = a then CategoryTheory.Prod.fst _ _
      else if l = i then CategoryTheory.Prod.snd _ _ else (Functor.const _).obj (k l)
  by_cases hl : l = a
  · subst hl
    rw [if_neg hai.ne, if_pos rfl, hk]
    rfl
  · rw [if_neg hl]
    split_ifs <;> rfl

/-- **Evaluation at a cell with adjoints.** The values of an `i`-cell with adjoints of the
exponential of `Z` by `W` at the points of `W` are invertible edges in the direction `i`. -/
theorem isInvertibleEdge_eval_of_hasAdjointsAt (i : Fin N) (hi : 0 < (i : ℕ))
    (hZ : IsInjectivelyFibrant Z) (hS : ∀ j l, (Z.direction j l).IsSegalSpace)
    (hC : ∀ l, (Z.direction i l).IsCompleteSegalSpace)
    (h0 : ∀ (l : MultiSimplex N) (j : Fin N), j < i → l j = ⦋0⦌ →
      Canon.IsWeakEquivalence (toUnit (Z.obj (op l))))
    (k : MultiSimplex N) (q : (directionFunctor i k).obj ⦋1⦌ ⟶ MultiSimplex.cell i N)
    (hq : ∀ j < i, ∃ h, q j = eqToHom h)
    (hW : ∀ {l l' : MultiSimplex N} (g : l ⟶ l'), (∀ j, i ≤ j → IsIso (g j)) →
      IsIso (W.map g.op))
    (w : (W.obj (op ((directionFunctor i k).obj ⦋1⦌))) _⦋0⦌)
    (c : ((diagramExp W Z).obj (op (MultiSimplex.cell i N))) _⦋0⦌)
    (hc : HasAdjointCells (NUpleSimplicialSpace.cells i (diagramExp W Z)) (cellPoint c)) :
    (Z.direction i k).IsInvertibleEdge
      ((((ihom.ev W).app Z).app (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌)
        ((w, ((diagramExp W Z).map q.op).app _ c) :
          (W.obj _).obj (op ⦋0⦌) × ((diagramExp W Z).obj _).obj (op ⦋0⦌))) := by
  let a : Fin N := ⟨i - 1, by omega⟩
  have hai : a < i := Fin.lt_def.2 (Nat.sub_lt hi one_pos)
  have hk : k a = ⦋1⦌ := by
    obtain ⟨h, -⟩ := hq a hai
    rw [directionFunctor_obj_of_ne hai.ne] at h
    refine h.trans (SimplexCategory.ext ?_)
    rw [cell_len, if_pos (Fin.lt_def.1 hai)]
  suffices ∀ (F : SimplexCategory ⥤ MultiSimplex N)
      (_ : F = Prod.sectR ⦋1⦌ SimplexCategory ⋙ planeFunctor a i k)
      (q : F.obj ⦋1⦌ ⟶ MultiSimplex.cell i N) (_ : ∀ j < i, ∃ h, q j = eqToHom h)
      (w : (W.obj (op (F.obj ⦋1⦌))) _⦋0⦌), SimplicialSpace.IsInvertibleEdge (F.op ⋙ Z)
        ((((ihom.ev W).app Z).app (op (F.obj ⦋1⦌))).app (op ⦋0⦌)
          ((w, ((diagramExp W Z).map q.op).app _ c) :
            (W.obj _).obj (op ⦋0⦌) × ((diagramExp W Z).obj _).obj (op ⦋0⦌))) from
    this _ (directionFunctor_eq hai hk) q hq w
  rintro F rfl q hq w
  exact (isInvertibleEdge_iff (fun m => kanComplex_obj hZ _) _).2 <|
    isInvertibleEdge_planeEval (Nat.sub_add_cancel hi) hZ hS hC (fun l hl => h0 l a hai hl) q hq hW
      w c hc

end FurtherTheorems.TangleHypothesis

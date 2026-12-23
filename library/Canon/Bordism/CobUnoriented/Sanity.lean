/-
Tests for the unoriented topological bordism category.
-/
import Canon.Bordism.CobUnoriented
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.KanReplacement
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Tests for the unoriented topological bordism category

A completion of the space of bordisms, where there is one, is a bordism category, and so is one
of any levelwise weakly equivalent replacement; that such a replacement is a Segal space is the
source's theorem and is not proved here. Every bordism category is a complete Segal space with
the empty manifold among its objects and with no further objects up to equivalence, so two
discrete points, of which one is missed, are none, and neither is a space without vertices. The
choices do not matter: two bordism categories are joined by a zigzag of Dwyer–Kan equivalences
under the space of bordisms, they identify the same objects, and a map between them under the
space of bordisms is an equivalence in every degree.
-/

noncomputable section

namespace HigherBord

namespace CobUnorientedSanity

open Set CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace

variable {n : ℕ}

/-- The empty manifold at the level `0`. -/
def emptyPoint (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :
    PreCobPoint V n 0 :=
  ⟨(fun _ => 0, ⟨∅, empty_subset _, by simp, fun _ h => h.elim⟩), monotone_const, by
    have : CompactSpace (PreCobPair.manifold
        ((fun _ => 0, ⟨∅, empty_subset _, by simp, fun _ h => h.elim⟩) : PreCobPair V n 0)) :=
      isCompact_iff_compactSpace.1 isCompact_empty
    exact (continuous_snd.comp continuous_subtype_val).isProperMap, fun _ _ h => h.elim⟩

/-- A vertex of the singular space of objects at the empty manifold. -/
def emptyVertex (n : ℕ) :
    (preCobSing n).Obj :=
  (TopCat.toSSetObjEquiv ((preCobLimit n).obj (op ⦋0⦌)) (op ⦋0⦌)).symm
    (ContinuousMap.const _ (((preCobLimit.incl n
      (⟨⊥, inferInstance⟩ : FiniteSubspace RInfty)).app (op ⦋0⦌)).hom (emptyPoint _ n)))

/-- A completion of a replacement of the space of bordisms is a bordism category. -/
theorem nonempty_iff :
    Nonempty (CobUnoriented n) ↔
      ∃ (P C : NUpleSimplicialSpace.{0} 1) (j : preCobSing n ⟶ P) (c : P ⟶ C),
        (∀ K, IsWeakEquivalence (j.app K)) ∧ IsCompletion c :=
  ⟨fun ⟨B⟩ => let ⟨P, j, c, _, hj, hc⟩ := B.isCompletion
    ⟨P, B.obj, j, c, hj, hc⟩,
    fun ⟨P, C, j, c, hj, hc⟩ => ⟨⟨C, j ≫ c, P, j, c, rfl, hj, hc⟩⟩⟩

/-- A bordism category is a complete Segal space: an `(∞, 1)`-category. -/
theorem isCompleteNFoldSegal_obj (B : CobUnoriented n) : IsCompleteNFoldSegal B.obj := by
  obtain ⟨P, j, c, -, -, hc⟩ := B.isCompletion
  exact hc.2.1

/-- The empty manifold gives an object. -/
theorem nonempty_obj (B : CobUnoriented n) : Nonempty B.obj.Obj :=
  ⟨objMap B.incl (emptyVertex n)⟩

/-- Up to equivalence the objects of a bordism category are those of the space of bordisms. -/
theorem surjective_quot_map (B : CobUnoriented n) :
    Function.Surjective (Quot.map (objMap B.incl) fun _ _ h => IsEquivalentObj.map B.incl h) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  intro q
  obtain ⟨p, rfl⟩ := hc.2.2.surjective_quot_map q
  induction p using Quot.ind with | _ x' => ?_
  obtain ⟨a, ha⟩ := (hj (op (zeroIndex 1))).bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  refine ⟨Quot.mk _ x, ?_⟩
  have h1 : Quot.mk (IsEquivalentObj P) (objMap j x) = Quot.mk _ x' :=
    congrArg (SSet.π₀.lift (fun v => Quot.mk (IsEquivalentObj P) v)
      fun _ _ e => Quot.sound (isEquivalentObj_of_edge _ e)) ha
  exact congrArg (Quot.map (objMap c) fun _ _ h => IsEquivalentObj.map c h) h1

/-- The choice does not matter: any two bordism categories are equivalent, joined by a zigzag of
Dwyer–Kan equivalences that commutes with the maps from the space of bordisms. -/
theorem exists_zigzag_isDwyerKanEquivalence (B B' : CobUnoriented n) :
    ∃ (Q C C' : NUpleSimplicialSpace.{0} 1) (j : preCobSing n ⟶ Q) (a : B.obj ⟶ C) (g : Q ⟶ C)
      (a' : B'.obj ⟶ C') (g' : Q ⟶ C'), B.incl ≫ a = j ≫ g ∧ B'.incl ≫ a' = j ≫ g' ∧
        (∀ K, IsWeakEquivalence (j.app K)) ∧ IsNFoldSegal Q ∧ IsCompleteNFoldSegal C ∧
        IsCompleteNFoldSegal C' ∧ IsDwyerKanEquivalence a ∧ IsDwyerKanEquivalence g ∧
        IsDwyerKanEquivalence a' ∧ IsDwyerKanEquivalence g' := by
  obtain ⟨R, N, hR, hN⟩ := exists_kanReplacement_functor.{0} 1
  have key : ∀ B : CobUnoriented n, B.incl ≫ N.app _ = N.app _ ≫ R.map B.incl ∧
      IsDwyerKanEquivalence (N.app B.obj) ∧ IsCompletion (R.map B.incl) := fun B => by
    obtain ⟨P, j, c, hjc, hj, hc⟩ := B.isCompletion
    exact ⟨N.naturality B.incl, isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun _ => hc.2.1.2.1 _) (hR _) (hN _), hjc ▸ hc.map_kanReplacement hj hR hN⟩
  exact ⟨R.obj (preCobSing n), R.obj B.obj, R.obj B'.obj, N.app _, N.app _, R.map B.incl, N.app _,
    R.map B'.incl, (key B).1, (key B').1, hN _, (key B).2.2.1, (key B).2.2.2.1, (key B').2.2.2.1,
    (key B).2.1, (key B).2.2.2.2, (key B').2.1, (key B').2.2.2.2⟩

/-- Two objects of the space of bordisms are equivalent in one bordism category exactly when
they are in another. -/
theorem isEquivalentObj_incl_iff (B B' : CobUnoriented n) (x x' : (preCobSing n).Obj) :
    IsEquivalentObj B.obj (objMap B.incl x) (objMap B.incl x') ↔
      IsEquivalentObj B'.obj (objMap B'.incl x) (objMap B'.incl x') := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact hc.isEquivalentObj_comp_iff hc' hj hj' x x'

/-- A map of bordism categories under the space of bordisms is an equivalence in every degree. -/
theorem isWeakEquivalence_app_of_incl_comp_eq (B B' : CobUnoriented n) {h : B.obj ⟶ B'.obj}
    (w : B.incl ≫ h = B'.incl) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (h.app K) := by
  obtain ⟨C, i, P, j, c, rfl, hj, hc⟩ := B
  obtain ⟨C', i', P', j', c', rfl, hj', hc'⟩ := B'
  exact hc.isWeakEquivalence_app_of_comp_eq hc' hj hj' w K

/-- Two discrete points are complete and receive the space of bordisms, yet the map to one of
them does not make them a bordism category. -/
theorem not_exists_eq_const_bool :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const 1 (discrete.obj Bool : SSet.{0})) ∧
      ∃ i : preCobSing n ⟶ NUpleSimplicialSpace.const 1 (discrete.obj Bool),
        ¬ ∃ B : CobUnoriented n,
          (⟨B.obj, B.incl⟩ : Σ C : NUpleSimplicialSpace.{0} 1, preCobSing n ⟶ C) = ⟨_, i⟩ := by
  refine ⟨isCompleteNFoldSegal_const_discrete 1 Bool,
    { app := fun _ => SSet.const (false : (discrete.obj Bool : SSet.{0}) _⦋0⦌)
      naturality := fun _ _ _ => by simp }, ?_⟩
  rintro ⟨B, hB⟩
  have h := surjective_quot_map B
  obtain ⟨C, i, hi⟩ := B
  simp only [Sigma.mk.injEq] at hB
  obtain ⟨rfl, hB⟩ := hB
  obtain rfl := eq_of_heq hB
  obtain ⟨q, hq⟩ := h (Quot.mk _ true)
  induction q using Quot.ind with | _ x => ?_
  refine Bool.false_ne_true (Eq.trans ?_ (congrArg
    (Quot.lift (fun y : (const 1 (discrete.obj Bool : SSet.{0})).Obj => y)
      fun _ _ e => eq_of_isEquivalentObj_const_discrete e) hq))
  rfl

/-- A constant space without a vertex is no bordism category. -/
theorem not_exists_obj_eq_const_of_isEmpty (K : SSet.{0}) [IsEmpty (K _⦋0⦌)] :
    ¬ ∃ B : CobUnoriented n, B.obj = NUpleSimplicialSpace.const 1 K := by
  rintro ⟨B, hB⟩
  obtain ⟨x⟩ := nonempty_obj B
  rw [hB] at x
  exact IsEmpty.false (α := K _⦋0⦌) x

end CobUnorientedSanity

end HigherBord

end

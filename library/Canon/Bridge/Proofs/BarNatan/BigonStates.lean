/-
The states at a second move in a hole and the sign of moving the bigon last.
-/
import Canon.Bridge.Proofs.BarNatan.BigonLinks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition

/-!
# States at a second move in a hole

A state of the composite with the bigon goes to a mixed state over a state of the flat composite
exactly when it agrees with it outside the hole and smooths one corner of the bigon with a `1`.
Moving the bigon last then reverses one pair for each such crossing outside the hole.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.straightState`: the state that passes straight through;
* `BarNatan.OrientedPlanarArcCode.image_stateSet_bigon_iff`: the mixed states;
* `BarNatan.OrientedPlanarArcCode.inversionsOn_bigonLast`: the sign.
-/

noncomputable section

namespace Canon.LinkHomology

/-- An inverse renumbering reverses as many pairs as the renumbering. -/
theorem inversionsOn_symm_image {m n : ℕ} (e : Fin m ≃ Fin n) (B : Finset (Fin m)) :
    inversionsOn e.symm (B.image e) = inversionsOn e B := by
  unfold inversionsOn
  rw [Finset.sum_image e.injective.injOn]
  simp_rw [Finset.sum_image e.injective.injOn, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr and_comm rfl rfl

end Canon.LinkHomology

namespace BarNatan.OrientedPlanarArcCode

open Canon.LinkHomology (inversionsOn)

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (OrientedTangleDiagram.bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon a c) T) J')

/-- The place of a crossing kept by the move. -/
theorem val_keptCrossing (x : Fin (D.flatComposite T J ν hJ).numCrossings) :
    (D.keptCrossing T J ν hJ J' ν' hJ' x : ℕ) = 2 + x :=
  D.val_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' x

/-- The corners of the bigon are not kept. -/
theorem keptCrossing_ne_corner (x : Fin (D.flatComposite T J ν hJ).numCrossings) (i : Fin 2) :
    D.keptCrossing T J ν hJ J' ν' hJ' x ≠ D.bigonCorner T J' ν' hJ' i := fun h => by
  have h₁ := D.val_keptCrossing T J ν hJ J' ν' hJ' x
  have h₂ : (D.bigonCorner T J' ν' hJ' i : ℕ) = i := finSigmaFinEquiv_zero_val _
  have h₃ := i.isLt
  omega

/-- The kept crossings are distinct. -/
theorem keptCrossing_injective : Function.Injective (D.keptCrossing T J ν hJ J' ν' hJ') :=
  fun x y h => Fin.ext (by
    have := congrArg Fin.val h
    rw [D.val_keptCrossing, D.val_keptCrossing] at this
    omega)

/-- Every crossing is a corner of the bigon or a kept one. -/
theorem exists_corner_or_kept (x : Fin (D.bigonComposite T J' ν' hJ').numCrossings) :
    (∃ i, D.bigonCorner T J' ν' hJ' i = x) ∨ ∃ y, D.keptCrossing T J ν hJ J' ν' hJ' y = x := by
  obtain ⟨⟨i, e⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  cases i using Fin.cases with
  | zero => exact .inl ⟨e, rfl⟩
  | succ j =>
    exact .inr ⟨finSigmaFinEquiv
      (⟨j.succ, e⟩ : Σ i, Fin (withActive (OrientedTangleDiagram.parallel a c) T i).numCrossings),
      D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j e⟩

/-- The state that passes straight through the bigon over a state of the flat composite. -/
def straightState (t : (D.flatComposite T J ν hJ).State) :
    (D.bigonComposite T J' ν' hJ').State := fun e =>
  decide (e ∈ insert (D.bigonCorner T J' ν' hJ' 1)
    (((D.flatComposite T J ν hJ).stateSet t).image (D.keptCrossing T J ν hJ J' ν' hJ')))

/-- The crossings with `1` in the straight state. -/
theorem stateSet_straightState (t : (D.flatComposite T J ν hJ).State) :
    (D.bigonComposite T J' ν' hJ').stateSet (D.straightState T J ν hJ J' ν' hJ' t) =
      insert (D.bigonCorner T J' ν' hJ' 1)
        (((D.flatComposite T J ν hJ).stateSet t).image (D.keptCrossing T J ν hJ J' ν' hJ')) := by
  ext e
  rw [OrientedTangleDiagram.mem_stateSet]
  exact decide_eq_true_iff

/-- A mixed state agrees outside the hole and has a single `1` in it. -/
theorem stateSet_eq_insert_iff (s : (D.bigonComposite T J' ν' hJ').State)
    (t : (D.flatComposite T J ν hJ).State) (k : Fin 2) :
    (D.bigonComposite T J' ν' hJ').stateSet s =
        insert (D.bigonCorner T J' ν' hJ' k)
          (((D.flatComposite T J ν hJ).stateSet t).image (D.keptCrossing T J ν hJ J' ν' hJ')) ↔
      (∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
        pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ) ∧
      pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
        (fun i => decide (i = k) : Fin 2 → Bool) := by
  set S := insert (D.bigonCorner T J' ν' hJ' k)
    (((D.flatComposite T J ν hJ).stateSet t).image (D.keptCrossing T J ν hJ J' ν' hJ'))
  have hcorner : ∀ i, D.bigonCorner T J' ν' hJ' i ∈ S ↔ i = k := fun i => by
    refine Finset.mem_insert.trans ⟨?_, fun h => .inl (congrArg _ h)⟩
    rintro (h | h)
    · exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
      exact absurd hy (D.keptCrossing_ne_corner T J ν hJ J' ν' hJ' y i)
  have hkept : ∀ y, D.keptCrossing T J ν hJ J' ν' hJ' y ∈ S ↔ t y = true := fun y => by
    refine Finset.mem_insert.trans ⟨?_, fun h => .inr (Finset.mem_image_of_mem _
      (OrientedTangleDiagram.mem_stateSet _ |>.2 h))⟩
    rintro (h | h)
    · exact absurd h (D.keptCrossing_ne_corner T J ν hJ J' ν' hJ' y k)
    · obtain ⟨y', hy', he⟩ := Finset.mem_image.1 h
      obtain rfl := D.keptCrossing_injective T J ν hJ J' ν' hJ' he
      exact (OrientedTangleDiagram.mem_stateSet _).1 hy'
  refine Finset.ext_iff.trans ⟨fun h => ⟨fun j => funext fun e => ?_, funext fun i => ?_⟩,
    fun h x => ?_⟩
  · refine Bool.eq_iff_iff.2 (Iff.trans ?_ (hkept _))
    rw [← h, OrientedTangleDiagram.mem_stateSet,
      show D.keptCrossing T J ν hJ J' ν' hJ' (finSigmaFinEquiv (⟨j.succ, e⟩ :
          Σ i, Fin (withActive (OrientedTangleDiagram.parallel a c) T i).numCrossings)) =
        finSigmaFinEquiv (⟨j.succ, e⟩ :
          Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings) from
        D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j e]
    rfl
  · refine Bool.eq_iff_iff.2 (Iff.trans ?_ (@decide_eq_true_iff _ (instDecidableEqFin 2 i k)).symm)
    exact (OrientedTangleDiagram.mem_stateSet _).symm.trans ((h _).trans (hcorner i))
  · rcases D.exists_corner_or_kept T J ν hJ J' ν' hJ' x with ⟨i, rfl⟩ | ⟨y, rfl⟩
    · rw [hcorner, OrientedTangleDiagram.mem_stateSet]
      refine Iff.trans ?_ (decide_eq_true_iff (p := i = k))
      exact Eq.to_iff (congrArg (· = true) (congrFun h.2 i))
    · rw [hkept, OrientedTangleDiagram.mem_stateSet]
      obtain ⟨⟨i, e⟩, rfl⟩ := finSigmaFinEquiv.surjective y
      cases i using Fin.cases with
      | zero => exact e.elim0
      | succ j =>
        refine Eq.to_iff (congrArg (· = true) ?_)
        refine Eq.trans ?_ (congrFun (h.1 j) e)
        exact congrArg s (D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j e)

/-- Kept crossings of the renumbered code come from kept crossings. -/
theorem insert_image_old (k : Fin 2) (S : Finset (Fin (D.flatComposite T J ν hJ).numCrossings)) :
    insert (D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' k))
        (S.image (D.bigonTwoData T J ν hJ J' ν' hJ').old) =
      (insert (D.bigonCorner T J' ν' hJ' k) (S.image (D.keptCrossing T J ν hJ J' ν' hJ'))).image
        (D.bigonLast T J ν hJ J' ν' hJ') := by
  rw [Finset.image_insert, Finset.image_image]
  refine congrArg (insert _) (Finset.image_congr fun y _ => ?_)
  exact (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' y).symm

/-- The mixed states of the renumbered code. -/
theorem image_stateSet_bigon_iff (s : (D.bigonComposite T J' ν' hJ').State)
    (t : (D.flatComposite T J ν hJ).State) (k : Fin 2) :
    ((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ') =
        insert (D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' k))
          (((D.flatComposite T J ν hJ).stateSet t).image (D.bigonTwoData T J ν hJ J' ν' hJ').old) ↔
      (∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
        pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ) ∧
      pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
        (fun i => decide (i = k) : Fin 2 → Bool) := by
  rw [D.insert_image_old, ← D.stateSet_eq_insert_iff T J ν hJ J' ν' hJ' s t k]
  exact (Finset.image_injective (D.bigonLast T J ν hJ J' ν' hJ').injective).eq_iff

/-- The states over the straight smoothing. -/
theorem image_stateSet_straight_iff (s : (D.bigonComposite T J' ν' hJ').State)
    (t : (D.flatComposite T J ν hJ).State) :
    ((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ') =
        insert (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB
          (((D.flatComposite T J ν hJ).stateSet t).image (D.bigonTwoData T J ν hJ J' ν' hJ').old) ↔
      (∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
        pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ) ∧
      pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
        (![false, true] : Fin 2 → Bool) := by
  rw [← show (fun i => decide (i = 1) : Fin 2 → Bool) = ![false, true] by decide]
  exact (Eq.to_iff (congrArg (fun e => _ = insert e _)
    (D.bigonLast_corner T J ν hJ J' ν' hJ' 1).symm)).trans
      (D.image_stateSet_bigon_iff T J ν hJ J' ν' hJ' s t 1)

/-- The states over the smoothing with the small circle. -/
theorem image_stateSet_small_iff (s : (D.bigonComposite T J' ν' hJ').State)
    (t : (D.flatComposite T J ν hJ).State) :
    ((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ') =
        insert (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA
          (((D.flatComposite T J ν hJ).stateSet t).image (D.bigonTwoData T J ν hJ J' ν' hJ').old) ↔
      (∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
        pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ) ∧
      pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
        (![true, false] : Fin 2 → Bool) := by
  rw [← show (fun i => decide (i = 0) : Fin 2 → Bool) = ![true, false] by decide]
  exact (Eq.to_iff (congrArg (fun e => _ = insert e _)
    (D.bigonLast_corner T J ν hJ J' ν' hJ' 0).symm)).trans
      (D.image_stateSet_bigon_iff T J ν hJ J' ν' hJ' s t 0)

/-- The straight state is the lifted state. -/
theorem image_stateSet_straightState (t : (D.flatComposite T J ν hJ).State) :
    ((D.bigonComposite T J' ν' hJ').stateSet (D.straightState T J ν hJ J' ν' hJ' t)).image
        (D.bigonLast T J ν hJ J' ν' hJ') =
      (D.bigonTwoData T J ν hJ J' ν' hJ').liftState ((D.flatComposite T J ν hJ).stateSet t) := by
  rw [stateSet_straightState, ← D.insert_image_old]
  refine Eq.trans ?_ ((D.bigonTwoData T J ν hJ J' ν' hJ').liftState_eq _).symm
  exact congrArg (fun e => insert e _) (D.bigonLast_corner T J ν hJ J' ν' hJ' 1)

/-- The straight state smooths the bigon as the parallel strands. -/
theorem pieceState_straightState (t : (D.flatComposite T J ν hJ).State) :
    pieceState (withActive (OrientedTangleDiagram.bigon a c) T)
        (D.straightState T J ν hJ J' ν' hJ' t) 0 = (![false, true] : Fin 2 → Bool) :=
  ((D.stateSet_eq_insert_iff T J ν hJ J' ν' hJ' _ t 1).1
    (D.stateSet_straightState T J ν hJ J' ν' hJ' t)).2.trans
      (show (fun i => decide (i = 1) : Fin 2 → Bool) = ![false, true] by decide)

/-- The crossings with `1` outside the hole, counted piece by piece. -/
theorem card_stateSet_flatComposite (t : (D.flatComposite T J ν hJ).State) :
    ((D.flatComposite T J ν hJ).stateSet t).card =
      ∑ j : Fin d, cubeHeight
        (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ) := by
  unfold cubeHeight OrientedTangleDiagram.stateSet
  simp only [Finset.card_filter]
  refine (Equiv.sum_comp (finSigmaFinEquiv (n := fun i =>
    (withActive (OrientedTangleDiagram.parallel a c) T i).numCrossings)) _).symm.trans ?_
  rw [Fintype.sum_sigma, Fin.sum_univ_succ]
  refine (congrArg (· + _) (Finset.sum_eq_zero fun e _ => e.elim0)).trans (zero_add _)

/-- Moving the bigon last carries its single `1` past all those outside the hole. -/
theorem inversionsOn_bigonLast (k : Fin 2)
    (S : Finset (Fin (D.flatComposite T J ν hJ).numCrossings)) :
    inversionsOn (D.bigonLast T J ν hJ J' ν' hJ')
        (insert (D.bigonCorner T J' ν' hJ' k) (S.image (D.keptCrossing T J ν hJ J' ν' hJ'))) =
      S.card := by
  classical
  set σ := D.bigonLast T J ν hJ J' ν' hJ'
  set cr := D.bigonCorner T J' ν' hJ' k
  set kc := D.keptCrossing T J ν hJ J' ν' hJ'
  have hcr : (cr : ℕ) = k := finSigmaFinEquiv_zero_val _
  have hscr : (σ cr : ℕ) = (D.flatComposite T J ν hJ).numCrossings + k :=
    congrArg Fin.val (D.bigonLast_corner T J ν hJ J' ν' hJ' k)
  have hkc : ∀ y, (kc y : ℕ) = 2 + y := D.val_keptCrossing T J ν hJ J' ν' hJ'
  have hskc : ∀ y, (σ (kc y) : ℕ) = y := fun y =>
    congrArg Fin.val (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' y)
  have hk := k.isLt
  have hnot : cr ∉ S.image kc := fun h => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
    exact D.keptCrossing_ne_corner T J ν hJ J' ν' hJ' y k hy
  have h₁ : ∀ y, cr < kc y ∧ σ (kc y) < σ cr := fun y => by
    have hy := y.isLt
    have := hkc y; have := hskc y
    constructor <;> rw [Fin.lt_def] <;> omega
  have h₂ : ∀ y, ¬ (kc y < cr ∧ σ cr < σ (kc y)) := fun y h => (h₁ y).1.asymm h.1
  have h₃ : ∀ y y', ¬ (kc y < kc y' ∧ σ (kc y') < σ (kc y)) := fun y y' h => by
    have := hkc y; have := hkc y'; have := hskc y; have := hskc y'
    rw [Fin.lt_def, Fin.lt_def] at h
    omega
  have hinj : Set.InjOn kc S := (D.keptCrossing_injective T J ν hJ J' ν' hJ').injOn
  unfold inversionsOn
  rw [Finset.sum_insert hnot, Finset.sum_image hinj]
  simp_rw [Finset.sum_insert hnot, Finset.sum_image hinj]
  rw [if_neg fun h => lt_irrefl _ h.1, zero_add,
    Finset.sum_congr rfl (fun y _ => if_pos (h₁ y))]
  rw [Finset.sum_eq_zero (s := S) (f := fun y => (if kc y < cr ∧ σ cr < σ (kc y) then 1 else 0) +
    ∑ y' ∈ S, if kc y < kc y' ∧ σ (kc y') < σ (kc y) then 1 else 0) fun y _ => ?_]
  · simp
  · rw [if_neg (h₂ y), zero_add]
    exact Finset.sum_eq_zero fun y' _ => if_neg (h₃ y y')

end BarNatan.OrientedPlanarArcCode

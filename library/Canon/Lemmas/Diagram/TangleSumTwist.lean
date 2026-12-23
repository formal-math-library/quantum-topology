import Canon.Lemmas.Diagram.TangleSumCycle

/-!
# Horizontal twists of sums of tangle diagrams

A horizontal twist of a sum is the twist of its right summand, and the tangle of horizontal arcs
is a unit on the right as well as on the left.  Hence horizontal twists slide through a sum.

## Main results

* `Diagram.tangleSum_rightUnit`
* `Diagram.hTwist_tangleSum`, `Diagram.tangleSum_hTwist_band`
-/

namespace Diagram

set_option synthInstance.maxSize 1024

variable (S T : TangleB.PD 2 2)

/-- The points of a diagram among those of its sum with the tangle of horizontal arcs. -/
abbrev padRight (m k : ℕ) (z : (Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :=
  if z = Sum.inr endNE then Sum.inr (Sum.inr endNE)
  else if z = Sum.inr endSE then Sum.inr (Sum.inr endSE) else Sum.inl z

/-- The tangle of horizontal arcs is a unit on the right. -/
theorem tangleSum_rightUnit : tangleSum T zeroTangle = T := by
  obtain ⟨he, hl⟩ := tangleSum_eq_cutPairs T zeroTangle
  have h2 : ∀ x, Sum.map T.edge zeroTangle.edge (Sum.map T.edge zeroTangle.edge x) = x := by
    rintro (x | x) <;> simp [T.edge_edge, zeroTangle.edge_edge]
  have h : ∀ x, Sum.map T.edge zeroTangle.edge x ≠ x := by
    rintro (x | x) <;> simp [T.edge_ne, zeroTangle.edge_ne]
  have hN : zeroTangle.edge (Sum.inr endNW) = Sum.inr endNE := by decide
  have hS : zeroTangle.edge (Sum.inr endSW) = Sum.inr endSE := by decide
  have key : ∀ z, cutPairs (Sum.map T.edge zeroTangle.edge) (joinPairs _ _) (padRight _ _ z) =
      padRight _ _ (T.edge z) := fun z => by
    simp only [cutPairs]
    rw [detach_eq_ite (detach_detach h2 _ _) (detach_ne h _ _) Sum.inl_ne_inr]
    simp only [detach_eq_ite h2 h Sum.inl_ne_inr, Sum.map_inl, Sum.map_inr, hN, hS, padRight]
    have h1 := T.edge_edge z
    have h3 := T.edge_ne z
    have h4 := T.edge_edge (Sum.inr endNE)
    have h5 := T.edge_edge (Sum.inr endSE)
    rcases eq_or_ne z (Sum.inr endNE) with rfl | hz
    · simp; grind
    rcases eq_or_ne z (Sum.inr endSE) with rfl | hz'
    · simp; grind
    simp [hz, hz']
    grind
  have hincl : ∀ x, padRight T.numCrossings zeroTangle.numCrossings
      (Sum.map (Prod.map (Fin.cast (Nat.add_zero _)) id) id x) =
      sumIncl T.numCrossings zeroTangle.numCrossings x := by
    rintro (⟨c, i⟩ | k | k)
    · have hc : (c : ℕ) < T.numCrossings := c.isLt
      simp [padRight, sumIncl, hc]
    · fin_cases k <;> simp [padRight, sumIncl]
    · fin_cases k <;> simp [padRight, sumIncl]
  refine TangleB.PD.eq_of_cast (Nat.add_zero _) (fun x => ?_) (fun c => ?_) ?_
  · have hinj : Function.Injective (padRight T.numCrossings zeroTangle.numCrossings) :=
      fun a b hab => by
      simp only [padRight] at hab
      grind
    refine hinj ((hincl _).trans ?_)
    exact (he x).symm.trans ((congrArg _ (hincl x).symm).trans (key _))
  · induction c using Fin.addCases with
    | left c =>
      simp [tangleSum]
      rfl
    | right c => exact c.elim0
  · rw [hl]
    simp only [cutCount, detach_eq_ite h2 h Sum.inl_ne_inr, Sum.map_inl, Sum.map_inr, hN,
      show zeroTangle.loops = 0 from rfl]
    grind

/-- The pairs of points cut out by a horizontal twist. -/
abbrev twistPairs (m : ℕ) :
    List (((Fin (m + 1) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) × ((Fin (m + 1) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)) :=
  [(Sum.inr endNE, Sum.inl (Fin.last m, 3)), (Sum.inr endSE, Sum.inl (Fin.last m, 2))]

/-- A horizontal twist makes no new circle. -/
theorem cutCount_twistPairs :
    cutCount (extendEdge T.edge fun i : ZMod 4 => 3 - i) (twistPairs _) = 0 := by
  have h2 := extendEdge_extendEdge T.edge_edge (κ := fun i : ZMod 4 => 3 - i) (by decide)
  have h := extendEdge_ne T.edge_ne (κ := fun i : ZMod 4 => 3 - i) (by decide)
  have hend : ∀ b, splitLastCrossing (n := T.numCrossings) (Sum.inr b : _ ⊕ Fin 2 ⊕ Fin 2) =
      Sum.inl (Sum.inr b) := fun _ => rfl
  have hne : ∀ b i, extendEdge T.edge (fun i : ZMod 4 => 3 - i) (Sum.inr b) ≠
      Sum.inl (Fin.last _, i) := fun b i hh => by
    have := congrArg splitLastCrossing hh
    rw [extendEdge, splitLastCrossing_joinLastCrossing, hend] at this
    simp [splitLastCrossing] at this
  have hlast : extendEdge T.edge (fun i : ZMod 4 => 3 - i) (Sum.inl (Fin.last _, 3)) =
      Sum.inl (Fin.last _, 0) := by
    simp [extendEdge, splitLastCrossing, joinLastCrossing]
  simp only [cutCount, detach_eq_ite h2 h Sum.inr_ne_inl, hne, if_false]
  grind

/-- A horizontal twist of a sum is the twist of the right summand. -/
theorem hTwist_tangleSum (pos : Bool) :
    hTwist pos (tangleSum S T) = tangleSum S (hTwist pos T) := by
  obtain ⟨he, hl⟩ := tangleSum_eq_cutPairs S T
  obtain ⟨he', hl'⟩ := tangleSum_eq_cutPairs S (hTwist pos T)
  set m := S.numCrossings
  set n := T.numCrossings
  set κ : ZMod 4 → ZMod 4 := fun i => 3 - i with hκdef
  have h2 : ∀ x, Sum.map S.edge (extendEdge T.edge κ) (Sum.map S.edge (extendEdge T.edge κ) x) =
      x := by
    rintro (x | x) <;> simp [S.edge_edge, extendEdge_extendEdge T.edge_edge (κ := κ) (by decide)]
  have h : ∀ x, Sum.map S.edge (extendEdge T.edge κ) x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, extendEdge_ne T.edge_ne (κ := κ) (by decide)]
  have hψ : Function.Injective (Sum.map id (fun y => joinLastCrossing (Sum.inl y)) :
      ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) → _) :=
    Sum.map_injective.2 ⟨Function.injective_id,
      lastCrossingEquiv.injective.comp Sum.inl_injective⟩
  obtain ⟨hj, hjl⟩ := cutPairs_semiconj hψ (joinPairs m n) (e := Sum.map S.edge T.edge)
    (e' := Sum.map S.edge (extendEdge T.edge κ)) (by
      rintro (x | x)
      · rfl
      · simp [extendEdge, splitLastCrossing_joinLastCrossing])
  have hjm : (joinPairs m n).map (Prod.map
      (Sum.map id fun y => joinLastCrossing (Sum.inl y))
      (Sum.map id fun y => joinLastCrossing (Sum.inl y))) = joinPairs m (n + 1) := by
    simp [joinPairs, joinLastCrossing]
  rw [hjm] at hj hjl
  have hincl : ∀ y : (Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
      sumIncl m (n + 1) (joinLastCrossing (Sum.inl y)) =
        Sum.map id (fun y => joinLastCrossing (Sum.inl y)) (sumIncl m n y) := by
    rintro (⟨c, i⟩ | k | k)
    · induction c using Fin.addCases <;> simp [sumIncl, joinLastCrossing, Fin.ext_iff]
    · fin_cases k <;> simp [sumIncl, joinLastCrossing]
    · fin_cases k <;> simp [sumIncl, joinLastCrossing]
  have hlast : ∀ i : ZMod 4, sumIncl m (n + 1) (Sum.inl (Fin.last (m + n), i)) =
      Sum.inr (Sum.inl (Fin.last n, i)) := fun i => by
    simp [sumIncl, Fin.ext_iff]
  have key : ∀ b, cutPairs (Sum.map S.edge (extendEdge T.edge κ)) (joinPairs m (n + 1))
      (sumIncl m (n + 1) b) =
      sumIncl m (n + 1) (extendEdge (tangleSum S T).edge κ b) := by
    intro b
    obtain ⟨y, rfl⟩ : ∃ y, joinLastCrossing y = b :=
      ⟨_, joinLastCrossing_splitLastCrossing b⟩
    show _ = sumIncl m (n + 1) (joinLastCrossing (Sum.map (tangleSum S T).edge κ
      (splitLastCrossing (joinLastCrossing y))))
    erw [splitLastCrossing_joinLastCrossing]
    rcases y with y | i
    · exact (congrArg _ (hincl y)).trans ((hj _).trans
        ((congrArg _ (he y)).trans (hincl _).symm))
    · refine (congrArg _ (hlast i)).trans (Eq.trans ?_ (hlast (κ i)).symm)
      have h0 : Sum.map S.edge (extendEdge T.edge κ) (Sum.inr (Sum.inl (Fin.last n, i))) =
          Sum.inr (Sum.inl (Fin.last n, κ i)) := by
        simp [extendEdge, splitLastCrossing, joinLastCrossing, n]
      exact detach_of_pair (detach_detach h2 _ _) (detach_of_pair h2 h0 (by simp) (by simp)
        (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨htw, htwl⟩ := cutPairs_semiconj (sumIncl_injective m (n + 1)) (twistPairs (m + n)) key
  obtain ⟨hi, hil⟩ := cutPairs_map_inr S.edge (twistPairs n) (extendEdge T.edge κ)
  have htm : (twistPairs (m + n)).map (Prod.map (sumIncl m (n + 1)) (sumIncl m (n + 1))) =
      (twistPairs n).map (Prod.map Sum.inr Sum.inr) := by
    simp only [twistPairs, List.map_cons, List.map_nil, Prod.map_apply, hlast]
    simp [sumIncl]
  rw [htm] at htw htwl
  obtain ⟨hp, hpl⟩ := cutPairs_perm_and (List.perm_append_comm (l₁ := joinPairs m (n + 1))
    (l₂ := (twistPairs n).map (Prod.map Sum.inr Sum.inr))) h2 h
    (by simp [pairPoints, show (3 : ZMod 4) ≠ 2 by decide])
  obtain ⟨ha, hal⟩ := cutPairs_append (Sum.map S.edge (extendEdge T.edge κ)) (joinPairs m (n + 1))
    ((twistPairs n).map (Prod.map Sum.inr Sum.inr))
  obtain ⟨hb, hbl⟩ := cutPairs_append (Sum.map S.edge (extendEdge T.edge κ))
    ((twistPairs n).map (Prod.map Sum.inr Sum.inr)) (joinPairs m (n + 1))
  refine TangleB.PD.eq_of_cast (Nat.add_assoc _ _ _) (fun x => ?_) (fun c => ?_) ?_
  · have hid : ∀ y : (Fin (m + n + 1) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
        Sum.map (Prod.map (Fin.cast (Nat.add_assoc m n 1)) id) id y = y := by
      rintro (⟨c, i⟩ | k) <;> rfl
    refine (hid _).trans (Eq.trans ?_ (congrArg _ (hid x)).symm)
    refine sumIncl_injective m (n + 1) ?_
    refine (htw x).symm.trans ?_
    rw [← ha, hp, hb, hi]
    exact he' x
  · show (hTwist pos (tangleSum S T)).oddOver c = (tangleSum S (hTwist pos T)).oddOver _
    induction c using Fin.lastCases with
    | last => simp [hTwist, addCrossing, tangleSum]
    | cast c =>
      induction c using Fin.addCases <;> simp [hTwist, addCrossing, tangleSum]
      all_goals (intros; exfalso; omega)
  · have h0 : cutCount (cutPairs (Sum.map S.edge (extendEdge T.edge κ)) (joinPairs m (n + 1)))
        ((twistPairs n).map (Prod.map Sum.inr Sum.inr)) = 0 :=
      htwl.trans (cutCount_twistPairs (tangleSum S T))
    have h1 : cutCount (Sum.map S.edge (extendEdge T.edge κ))
        ((twistPairs n).map (Prod.map Sum.inr Sum.inr)) = 0 :=
      hil.trans (cutCount_twistPairs T)
    show (tangleSum S T).loops = (tangleSum S (hTwist pos T)).loops
    have e3 : cutCount (Sum.map S.edge (hTwist pos T).edge)
        (joinPairs m (hTwist pos T).numCrossings) =
        cutCount (cutPairs (Sum.map S.edge (extendEdge T.edge κ))
          ((twistPairs n).map (Prod.map Sum.inr Sum.inr))) (joinPairs m (n + 1)) := by
      rw [hi]
      rfl
    have e4 : (hTwist pos T).loops = T.loops := rfl
    dsimp only [m, n] at *
    omega

/-- A band may be joined to the diagram on its left. -/
theorem iterate_hTwist_tangleSum (pos : Bool) (k : ℕ) :
    (hTwist pos)^[k] (tangleSum S T) = tangleSum S ((hTwist pos)^[k] T) := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hTwist_tangleSum, ih]

/-- One crossing slides from the right end of a diagram into a band of its sign. -/
theorem tangleSum_hTwist_band (pos : Bool) (k : ℕ) :
    tangleSum (hTwist pos T) ((hTwist pos)^[k] zeroTangle) =
      tangleSum T ((hTwist pos)^[k + 1] zeroTangle) := by
  rw [← iterate_hTwist_tangleSum, ← iterate_hTwist_tangleSum, tangleSum_rightUnit,
    tangleSum_rightUnit, Function.iterate_succ_apply]

end Diagram

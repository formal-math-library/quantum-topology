/-
The values of q-tangle diagrams without maxima and minima.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Expansion
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Moves
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Threads
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramValue
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPlaces

/-!
# The value of a braid diagram

A diagram whose slabs are crossings only consists of strands that run from one line to the other.
The value of such a diagram with a pure braid is the value of its braid in the braid
representation of the associator, between the elements that re-bracket its two words, read on
the strands.

## Main definitions

* `FiniteTypeFoundations.IsBraidWord`: the slabs are crossings.
* `FiniteTypeFoundations.wordBraid`: the product of the crossings of a word of slabs in a family.

## Main results

* `FiniteTypeFoundations.prod_stepEl_levels`: the levels of a braid in the braid representation.
* `FiniteTypeFoundations.QTangleDecomposition.exists_strands`: the value on the strands.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence SemidirectProduct
open StrandChord.CompletedChordAlgebra (pull glue)
open Autonomous.WordCat (Slab Gen)
open Braid BraidGroup
open TangleB (RibbonCat)

/-- The slabs of the word are crossings. -/
def IsBraidWord (W : List (Slab RibbonCat.sig)) : Prop :=
  ∀ s ∈ W, ∃ g, s.gen = Gen.box (S := RibbonCat.sig) g

section Group

variable {G : Type*} [Group G]

/-- The member of a family, or its inverse, that belongs to the crossing of a slab. -/
def slabCrossing (f : ℕ → G) (s : Slab RibbonCat.sig) : G :=
  match s.gen with
  | .box g => if g.1 then f s.left.length else (f s.left.length)⁻¹
  | _ => 1

/-- The product of the crossings of a word of slabs, the upper one first. -/
def wordBraid (f : ℕ → G) (W : List (Slab RibbonCat.sig)) : G :=
  (W.map (slabCrossing f)).reverse.prod

theorem wordBraid_nil (f : ℕ → G) : wordBraid f [] = 1 := rfl

theorem wordBraid_append (f : ℕ → G) (W W' : List (Slab RibbonCat.sig)) :
    wordBraid f (W ++ W') = wordBraid f W' * wordBraid f W := by
  simp [wordBraid]

theorem wordBraid_singleton (f : ℕ → G) (s : Slab RibbonCat.sig) :
    wordBraid f [s] = slabCrossing f s := by
  simp [wordBraid]

/-- Passive strands on the left shift the family. -/
theorem wordBraid_map_addLeft (f : ℕ → G) (L : List Bool) (W : List (Slab RibbonCat.sig)) :
    wordBraid f (W.map (Slab.addLeft L)) = wordBraid (fun i => f (i + L.length)) W := by
  rw [wordBraid, wordBraid, List.map_map]
  refine congrArg (fun l => List.prod (List.reverse l)) (List.map_congr_left fun s _ => ?_)
  obtain ⟨l, g, r⟩ := s
  cases g <;> simp [slabCrossing, Slab.addLeft, Nat.add_comm L.length]

end Group

/-- The level of a crossing or of a move has as many points below as above, and none of them
ends. -/
theorem shape_of_isBraidWord {l : Level} (h : IsBraidWord (levelSlab l).toList) :
    (∃ pos t i, ∃ hi : i < t.length, l.shape = .crossing pos t i (hi := hi)) ∨ IsMove l := by
  obtain ⟨sh, top, bot, e1, e2, e3⟩ := l
  cases sh with
  | crossing pos t i => exact Or.inl ⟨_, _, _, _, rfl⟩
  | cap t i => obtain ⟨g, hg⟩ := h _ (by simp [levelSlab]; rfl); simp at hg
  | cup t i => obtain ⟨g, hg⟩ := h _ (by simp [levelSlab]; rfl); simp at hg
  | move rev t i A B C => exact Or.inr ⟨_, _, _, _, _, _, _, rfl⟩

theorem length_below_eq_above {l : Level} (h : IsBraidWord (levelSlab l).toList) :
    l.shape.below.length = l.shape.above.length := by
  rcases shape_of_isBraidWord h with ⟨pos, t, i, hi, e⟩ | ⟨rev, t, i, A, B, C, hi, e⟩ <;> rw [e]
  · obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hi
    omega
  · obtain ⟨e1, e2⟩ := Level.Shape.width_move rev t i A B C hi
    omega

theorem not_isCupEnd {l : Level} (h : IsBraidWord (levelSlab l).toList) (p : ℕ) :
    ¬ l.shape.IsCupEnd p ∧ ¬ l.shape.IsCapEnd p ∧ l.shape.deadBelow 0 = 0 := by
  rcases shape_of_isBraidWord h with ⟨pos, t, i, hi, e⟩ | ⟨rev, t, i, A, B, C, hi, e⟩ <;> rw [e] <;>
    exact ⟨id, id, rfl⟩

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The levels of a braid in the braid representation.** -/
theorem prod_stepEl_levels (hΦ : IsAssociator R Φ) (N : ℕ) {ls : List Level} :
    ∀ {t b : NonAssocWord Bool}, IsChainOf ls t b →
      (∀ l ∈ ls, IsBraidWord (levelSlab l).toList) → (Level.signList t).length ≤ N →
      (ls.map fun l => l.shape.stepEl hΦ N [] [] 0).prod =
        inl (wordComb hΦ N t) *
          braidRep hΦ N (wordBraid (σNat N)
            (ls.map fun l => (levelSlab l).toList).reverse.flatten) *
          (inl (wordComb hΦ N b))⁻¹ := by
  induction ls with
  | nil =>
    rintro t b hc - -
    rw [isChainOf_nil.1 hc]
    simp [wordBraid_nil]
  | cons l ls ih =>
    rintro t b hc hm hN
    obtain ⟨rfl, hc'⟩ := isChainOf_cons.1 hc
    have hl := hm l (List.mem_cons_self ..)
    have hlen : (Level.signList l.top).length = l.shape.above.length := by
      rw [← l.unsigned_top, QTangleDecomposition.length_signList]
    have hlen' : (Level.signList l.bottom).length = l.shape.below.length := by
      rw [← l.unsigned_bottom, QTangleDecomposition.length_signList]
    have hN' : (Level.signList l.bottom).length ≤ N := by
      rw [hlen', length_below_eq_above hl, ← hlen]
      exact hN
    rw [List.map_cons, List.prod_cons, ih hc' (fun l' hl' => hm l' (List.mem_cons_of_mem _ hl'))
      hN',
      List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_singleton,
      wordBraid_append, map_mul]
    have key : l.shape.stepEl hΦ N [] [] 0 * (inl (wordComb hΦ N l.bottom) : Strands R N) =
        inl (wordComb hΦ N l.top) *
          braidRep hΦ N (wordBraid (σNat N) (levelSlab l).toList) := by
      simp only [wordComb, l.unsigned_top, l.unsigned_bottom]
      rcases shape_of_isBraidWord hl with ⟨pos, t, i, hi, e⟩ | hmv
      · have hs : ∃ g : RibbonCat.sig.Box, g.1 = pos ∧ ∃ L Rr, L.length = i ∧
            levelSlab l = some ⟨L, Gen.box g, Rr⟩ := by
          obtain ⟨e1, -⟩ := Level.Shape.width_crossing pos t i hi
          refine ⟨(pos, _, _), rfl, _, _, ?_, by rw [levelSlab, e]⟩
          rw [List.length_take, List.length_map, hlen, e, e1]
          omega
        obtain ⟨g, hg, L, Rr, hL, hs⟩ := hs
        rw [hs, Option.toList_some, wordBraid_singleton]
        simp only [slabCrossing, hg, hL, e, Level.Shape.above, Level.Shape.below]
        have hfit : 2 * 0 + t.length + 1 ≤ N := by
          have := (Level.Shape.width_crossing pos t i hi).1
          rw [hlen, e] at hN
          omega
        have hc := crossing_mul_combWord hΦ i pos 0 0 t hi hfit
        simp only [Nat.mul_zero, Nat.zero_add] at hc
        have hv : eventValue N hΦ (.cross i pos) 0 0 =
            braidRep hΦ N (if pos then σNat N i else (σNat N i)⁻¹) := by
          simp only [eventValue, eventBraid, Nat.mul_zero, Nat.zero_add]
          rw [show keepAbove N 0 = (some : Fin N → Option (Fin N)) from funext fun c => by
            simp [keepAbove], pullU_some, inl_left_mul_inr_right]
          rfl
        rw [hv] at hc
        refine Eq.trans ?_ hc
        simp [crossingEl, Level.Shape.stepEl, Level.Shape.chordsEl, Level.Shape.stepPerm,
          Level.Shape.pair]
      · rw [hmv.levelSlab_eq, Option.toList_none, wordBraid_nil, map_one, mul_one]
        obtain ⟨rev, t, i, A, B, C, hi, e⟩ := hmv
        have hfit : 0 + t.length + (A.length + B.length + C.length) ≤ N + 1 := by
          have := (Level.Shape.width_move rev t i A B C hi).1
          rw [hlen, e] at hN
          omega
        have hcm := combWord_substAt_move hΦ (N := N) 0 t i A B C hi hfit
        rw [Nat.zero_add] at hcm
        simp only [e, Level.Shape.stepEl, Level.Shape.chordsEl, Level.Shape.stepPerm, map_one,
          mul_one, ← map_mul, Level.Shape.above, Level.Shape.below, Level.Shape.rightWord,
          Level.Shape.leftWord, Nat.mul_zero, Nat.zero_add]
        cases rev
        · simp only [Bool.false_eq_true, if_false, hcm]
        · simp only [if_true, hcm, inv_mul_cancel_left]
    simp only [← mul_assoc]
    rw [key]

/-- Levels of crossings have no minimum. -/
theorem cupPoints_eq_nil : ∀ {ls : List Level}, (∀ l ∈ ls, IsBraidWord (levelSlab l).toList) →
    cupPoints ls = []
  | [], _ => rfl
  | l :: ls, h => by
    rcases shape_of_isBraidWord (h l (List.mem_cons_self ..)) with
      ⟨p, q, i, hi, e⟩ | ⟨rev, q, i, A, B, C, hi, e⟩ <;>
      simp [cupPoints, e,
        cupPoints_eq_nil fun x hx => h x (List.mem_cons_of_mem _ hx)]

omit [Algebra ℚ R] in
/-- The left part of a product in the semidirect product: the factors moved by the permutations
before them. -/
theorem left_prod_map_inl_mul_inr {N : ℕ} {T : Type*} (ls : List T)
    (c : T → (CompletedChordAlgebra R (Fin N))ˣ) (τ : T → Equiv.Perm (Fin N)) :
    ((ls.map fun l => (inl (c l) * inr (τ l) : Strands R N)).prod).left =
      (List.ofFn fun j : Fin ls.length =>
        permAut R (Fin N) ((ls.take j).map τ).prod (c ls[j])).prod := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.prod_cons, mul_left, left_inl, right_inl, mul_right, left_inr,
      right_inr, map_one, mul_one, one_mul, ih, List.length_cons, List.ofFn_succ,
      map_list_prod, List.map_ofFn]
    rfl

namespace QTangleDecomposition

variable {X : Type} (D : QTangleDecomposition X)

/-- The strand through a point of a cut, numbered on the top line, when there are crossings
only. -/
def strandNumber (N : ℕ) [NeZero N] (s : ℕ × ℕ) : Fin N :=
  if h : s.2 < N then
    ((D.levels.take s.1).map fun l => l.shape.stepPerm N [] [] 0).prod ⟨s.2, h⟩
  else 0

variable {D}

theorem isBraidWord_levelSlab (hD : IsBraidWord D.slabWord) {l : Level} (hl : l ∈ D.levels) :
    IsBraidWord (levelSlab l).toList := fun _ hs =>
  hD _ (List.mem_flatten.mpr ⟨_, List.mem_reverse.mpr (List.mem_map_of_mem hl), hs⟩)

/-- All cuts of a braid have as many points as the top line. -/
theorem length_dirs_eq (hD : IsBraidWord D.slabWord) : ∀ {j : ℕ}, j ≤ D.levels.length →
    ((QTangle.dirs D.top D.levels).getD j []).length = (Level.signList D.top).length
  | 0, _ => by simp [QTangle.dirs]
  | j + 1, hj => by
    have hlt : j < D.levels.length := hj
    rw [QTangle.getD_dirs_bottom hlt, ← length_dirs_eq hD (Nat.le_of_lt hlt),
      QTangle.getD_dirs_top D.joins hlt, length_signList, length_signList,
      D.levels[j].unsigned_bottom, D.levels[j].unsigned_top]
    exact length_below_eq_above (isBraidWord_levelSlab hD (List.getElem_mem hlt))

variable {N : ℕ} (hD : IsBraidWord D.slabWord) (hN : (Level.signList D.top).length = N)

include hD hN in
theorem mem_points_braid {s : ℕ × ℕ} :
    s ∈ QTangle.points D.top D.levels ↔ s.1 ≤ D.levels.length ∧ s.2 < N := by
  rw [QTangle.mem_points]
  refine and_congr_right fun h => ?_
  rw [length_dirs_eq hD h, hN]

include hD hN in
/-- **A step along a strand of a braid.** -/
theorem strand_step [NeZero N] {j : ℕ} (hj : j < D.levels.length) {p : ℕ} (hp : p < N) :
    D.levels[j].shape.thru p < N ∧
      D.isUp (j + 1, D.levels[j].shape.thru p) = D.isUp (j, p) ∧
      D.strandNumber N (j + 1, D.levels[j].shape.thru p) = D.strandNumber N (j, p) ∧
      (D.isUp (j, p) = false →
        QTangle.next? D.top D.levels (j, p) = some (j + 1, D.levels[j].shape.thru p)) ∧
      (D.isUp (j, p) = true →
        QTangle.next? D.top D.levels (j + 1, D.levels[j].shape.thru p) = some (j, p)) := by
  have hl := isBraidWord_levelSlab hD (List.getElem_mem hj)
  have hw : D.levels[j].shape.above.length = N := by
    rw [← D.levels[j].unsigned_top, ← length_signList, ← QTangle.getD_dirs_top D.joins hj,
      length_dirs_eq hD hj.le, hN]
  obtain ⟨hthru, hlt, -⟩ := Level.Shape.simpleThrough_row (l := D.levels[j].shape)
    (hw.symm ▸ hp) (not_isCupEnd hl p).1
  rw [length_below_eq_above hl, hw] at hlt
  have hx : p < Diagram.simpleEnds D.levels[j].shape.row true := by
    rw [Level.Shape.simpleEnds_row.1, hw]
    exact hp
  obtain ⟨hm, -, hn, hpv⟩ := QTangle.exitPoint_step D.joins hj (x := (true, p)) hx
  have hout := (QTangle.out_of_in D.joins hj (x := (true, p)) hx).2
  rw [hthru] at hn hpv hout
  refine ⟨hlt, by simpa [QTangle.exitPoint, QTangleDecomposition.isUp] using hout, ?_,
    fun hu => by simpa [QTangle.exitPoint, hu, QTangleDecomposition.isUp] using hn hu,
    fun hu => (QTangle.prev?_some D.joins hm (hpv hu)).2⟩
  unfold strandNumber
  rw [dif_pos (by exact hlt), dif_pos (by exact hp)]
  simp only [List.take_succ_eq_append_getElem hj, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_singleton, Equiv.Perm.mul_apply]
  refine congrArg _ (Fin.ext ?_)
  have hd := (not_isCupEnd hl p).2.2
  have := Level.Shape.stepPerm_thru (N := N) (l := D.levels[j].shape) [] [] (d := 0)
    (by omega) (by rw [hd, length_below_eq_above hl]; omega) (hw.symm ▸ hp) (not_isCupEnd hl p).1
    (x := ⟨D.levels[j].shape.thru p, hlt⟩) (by simp [hd])
  simpa using this

include hD hN in
/-- The successor of a point is on its strand, one cut further in its direction. -/
theorem strand_next [NeZero N] {s u : ℕ × ℕ} (hs : s ∈ QTangle.points D.top D.levels)
    (he : QTangle.next? D.top D.levels s = some u) :
    D.strandNumber N u = D.strandNumber N s ∧ D.isUp u = D.isUp s ∧
      (if D.isUp s then u.1 + 1 = s.1 else u.1 = s.1 + 1) := by
  obtain ⟨hk, hi⟩ := (mem_points_braid hD hN).mp hs
  obtain ⟨k, i⟩ := s
  dsimp only at hk hi
  cases hu : D.isUp (k, i)
  · have hlt : k < D.levels.length := by
      by_contra hc
      simp [QTangle.next?, show QTangle.isUp D.top D.levels (k, i) = false from hu, hc] at he
    obtain ⟨-, h1, h2, h3, -⟩ := strand_step hD hN hlt hi
    obtain rfl := Option.some.inj ((h3 hu).symm.trans he)
    exact ⟨h2, h1.trans hu, rfl⟩
  · rcases k with _ | k
    · simp [QTangle.next?, show QTangle.isUp D.top D.levels (0, i) = true from hu] at he
    have hlt : k < D.levels.length := hk
    have hl := isBraidWord_levelSlab hD (List.getElem_mem hlt)
    have hw : D.levels[k].shape.below.length = N := by
      rw [← D.levels[k].unsigned_bottom, ← length_signList, ← QTangle.getD_dirs_bottom hlt,
        length_dirs_eq hD hk, hN]
    obtain ⟨p, hp, -, rfl⟩ := Level.Shape.exists_thru_eq (l := D.levels[k].shape)
      (hw.symm ▸ hi) (not_isCupEnd hl i).2.1
    rw [← length_below_eq_above hl, hw] at hp
    obtain ⟨-, h1, h2, -, h4⟩ := strand_step hD hN hlt hp
    obtain rfl := Option.some.inj ((h4 (h1 ▸ hu)).symm.trans he)
    exact ⟨h2.symm, h1 ▸ hu, rfl⟩

include hD hN in
/-- Along a component the strand and the direction are constant and the cuts are passed in the
direction of the component. -/
theorem strand_walk [NeZero N] (x : X) {i k : ℕ} (hk : k < (D.walk x).length) (hik : i ≤ k) :
    D.strandNumber N (D.walk x)[k] = D.strandNumber N ((D.walk x)[i]'(by omega)) ∧
      D.isUp (D.walk x)[k] = D.isUp ((D.walk x)[i]'(by omega)) ∧
      if D.isUp ((D.walk x)[i]'(by omega)) then
        (D.walk x)[k].1 + (k - i) = ((D.walk x)[i]'(by omega)).1
      else (D.walk x)[k].1 = ((D.walk x)[i]'(by omega)).1 + (k - i) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨g1, g2, g3⟩ := strand_next hD hN ((D.walk_nodup x).2 _ (List.getElem_mem _))
      ((D.isOrbit_walk x).map_getElem k hk)
    refine ⟨g1.trans h1, g2.trans h2, ?_⟩
    rw [h2] at g3
    split_ifs at g3 h3 ⊢ <;> omega

include hD hN in
/-- A strand of a braid has one direction, that of its point on the top line, and is numbered
once on every cut. -/
theorem isUp_strandNumber [NeZero N] : ∀ {j : ℕ}, j ≤ D.levels.length → ∀ {i : ℕ}, i < N →
    D.isUp (j, i) = D.isUp (0, (D.strandNumber N (j, i) : ℕ))
  | 0, _, i, hi => by simp [strandNumber, hi]
  | j + 1, hj, i, hi => by
    have hlt : j < D.levels.length := hj
    have hl := isBraidWord_levelSlab hD (List.getElem_mem hlt)
    have hw : D.levels[j].shape.below.length = N := by
      rw [← D.levels[j].unsigned_bottom, ← length_signList, ← QTangle.getD_dirs_bottom hlt,
        length_dirs_eq hD hj, hN]
    obtain ⟨p, hp, -, rfl⟩ := Level.Shape.exists_thru_eq (l := D.levels[j].shape)
      (hw.symm ▸ hi) (not_isCupEnd hl i).2.1
    rw [← length_below_eq_above hl, hw] at hp
    obtain ⟨-, h1, h2, -, -⟩ := strand_step hD hN hlt hp
    rw [h1, h2]
    exact isUp_strandNumber hlt.le hp

include hD hN in
/-- **The values of the levels of a braid on its strands.** -/
theorem prod_value_strandNumber [NeZero N] (hΦ : IsAssociator R Φ) :
    (List.ofFn fun j => pull R (D.threadPlace (D.strandNumber N) j)
        (D.levels[j].shape.value Φ)).prod =
      ((D.levels.map fun l : Level => l.shape.stepEl hΦ N [] [] 0).prod).left.val := by
  rw [show (D.levels.map fun l : Level => l.shape.stepEl hΦ N [] [] 0) =
      D.levels.map fun l : Level =>
      (inl (l.shape.chordsEl hΦ N 0) * inr (l.shape.stepPerm N [] [] 0) : Strands R N) from rfl,
    left_prod_map_inl_mul_inr]
  rw [← Units.coeHom_apply, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  have hw : D.levels[j].shape.width = N := by
    rw [← width_eq_length_dirs D j, length_dirs_eq hD j.2.le, hN]
  simp only [Function.comp_apply, Units.coeHom_apply, permAut_apply, val_pullU]
  rw [Level.Shape.val_chordsEl hΦ (show 2 * 0 + D.levels[j].shape.above.length ≤ N from
    by have := hw; unfold Level.Shape.width at this; omega), CompletedChordAlgebra.pull_pull]
  refine congrArg (fun f => pull R f _) (funext fun a => ?_)
  set π := ((D.levels.take (j : ℕ)).map fun l => l.shape.stepPerm N [] [] 0).prod with hπ
  have hlt : (π.symm a).val < D.levels[j].shape.width := by rw [hw]; exact (π.symm a).isLt
  have hb : ∀ i : Fin D.levels[j].shape.width,
      D.strandNumber N ((j : ℕ), (i : ℕ)) = a ↔ i = ⟨(π.symm a).val, hlt⟩ := by
    intro i
    have hiN : (i : ℕ) < N := by omega
    simp only [strandNumber, dif_pos hiN, ← hπ]
    rw [← Equiv.eq_symm_apply, Fin.ext_iff, Fin.ext_iff]
  have hf : D.threadPlace (D.strandNumber N) j a = some ⟨(π.symm a).val, hlt⟩ := by
    unfold threadPlace
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := List.finRange D.levels[j].shape.width)
        (p := fun i => D.strandNumber N ((j : ℕ), (i : ℕ)) == a)).mpr
        ⟨_, List.mem_finRange ⟨(π.symm a).val, hlt⟩, by simpa using (hb _).mpr rfl⟩)
    rw [hi, (hb i).mp (by simpa using List.find?_some hi)]
  rw [hf, Option.bind_some, eq_comm, Level.Shape.block_eq_some_iff]
  simp

include hD hN in
/-- **The strands of a braid diagram and its value.** For a pure braid the components are the
strands, each numbered by its point on the top line, and the value is that of the levels on these
strands. -/
theorem exists_strands [DecidableEq X] (hΦ : IsAssociator R Φ) [NeZero N]
    (hpure : (D.levels.map fun l : Level => l.shape.stepPerm N [] [] 0).prod = 1) :
    ∃ e : Fin N ≃ X, (∀ a, D.closed (e a) = false ∧
        D.entryPlace (e a) = (!D.isUp (0, (a : ℕ)), (a : ℕ)) ∧
        D.exitPlace (e a) = (D.isUp (0, (a : ℕ)), (a : ℕ))) ∧
      D.compositeValue Φ = glue R (fun a => (e a, 0)) (fun a => !D.isUp (0, (a : ℕ)))
        ((D.levels.map fun l : Level => l.shape.stepEl hΦ N [] [] 0).prod).left.val := by
  have hmp : ∀ {s}, s ∈ QTangle.points D.top D.levels ↔ s.1 ≤ D.levels.length ∧ s.2 < N :=
    mem_points_braid hD hN
  let c : Fin N → X := fun a => D.componentOf ⟨(0, a), hmp.mpr ⟨Nat.zero_le _, a.isLt⟩⟩
  have h0 : ∀ a : Fin N, D.strandNumber N (0, (a : ℕ)) = a := fun a => by simp [strandNumber]
  have hmem : ∀ j i (hs : (j, i) ∈ QTangle.points D.top D.levels),
      (j, i) ∈ D.walk (c (D.strandNumber N (j, i))) := by
    intro j
    induction j with
    | zero =>
      intro i hs
      have hi := (hmp.mp hs).2
      rw [← D.componentOf_eq_iff ⟨(0, i), hs⟩]
      simp only [c, h0 ⟨i, hi⟩]
    | succ j ih =>
      intro i hs
      obtain ⟨hj, hi⟩ := hmp.mp hs
      have hlt : j < D.levels.length := hj
      have hl := isBraidWord_levelSlab hD (List.getElem_mem hlt)
      have hw : D.levels[j].shape.below.length = N := by
        rw [← D.levels[j].unsigned_bottom, ← length_signList, ← QTangle.getD_dirs_bottom hlt,
          length_dirs_eq hD hj, hN]
      obtain ⟨p, hp, -, rfl⟩ := Level.Shape.exists_thru_eq (l := D.levels[j].shape)
        (hw.symm ▸ hi) (not_isCupEnd hl i).2.1
      rw [← length_below_eq_above hl, hw] at hp
      obtain ⟨-, -, h2, h3, h4⟩ := strand_step hD hN hlt hp
      have hs' : (j, p) ∈ QTangle.points D.top D.levels := hmp.mpr ⟨hlt.le, hp⟩
      rw [h2, ← D.componentOf_eq_iff ⟨_, hs⟩]
      have h5 := (D.componentOf_eq_iff ⟨_, hs'⟩ _).mpr (ih p hs')
      cases hu : D.isUp (j, p)
      · rw [← h5]
        exact D.componentOf_next (a := ⟨_, hs'⟩) (b := ⟨_, hs⟩) (h3 hu)
      · rw [← h5]
        exact (D.componentOf_next (a := ⟨_, hs⟩) (b := ⟨_, hs'⟩) (h4 hu)).symm
  have hsame : ∀ x, ∀ s ∈ D.walk x, ∀ s' ∈ D.walk x,
      D.strandNumber N s = D.strandNumber N s' ∧ D.isUp s = D.isUp s' := by
    intro x s hs s' hs'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs'
    rcases le_total i k with h | h
    · exact ⟨(strand_walk hD hN x hk h).1.symm, (strand_walk hD hN x hk h).2.1.symm⟩
    · exact ⟨(strand_walk hD hN x hi h).1, (strand_walk hD hN x hi h).2.1⟩
  have htop : ∀ a : Fin N, (0, (a : ℕ)) ∈ D.walk (c a) := fun a =>
    (D.componentOf_eq_iff ⟨_, hmp.mpr ⟨Nat.zero_le _, a.isLt⟩⟩ _).mp rfl
  have hinj : Function.Injective c := fun a b hab => by
    rw [← h0 a, ← h0 b]
    exact (hsame _ _ (hab ▸ htop a) _ (htop b)).1
  have hsurj : Function.Surjective c := fun x => by
    obtain ⟨⟨j, i⟩, hs⟩ := List.exists_mem_of_ne_nil _ (D.walk_ne_nil x)
    have hp := (D.walk_nodup x).2 _ hs
    exact ⟨_, (D.covers _ hp).unique (hmem j i hp) hs⟩
  refine ⟨Equiv.ofBijective c ⟨hinj, hsurj⟩, fun a => ?_, ?_⟩
  · show D.closed (c a) = false ∧ D.entryPlace (c a) = _ ∧ D.exitPlace (c a) = _
    have hp : (0, (a : ℕ)) ∈ QTangle.points D.top D.levels := hmp.mpr ⟨Nat.zero_le _, a.isLt⟩
    have hcl : D.closed (c a) = false := by
      cases hu : D.isUp (0, (a : ℕ))
      · obtain ⟨x, hx, hh⟩ := D.exists_arc_of_enters hp (by
          simp [QTangle.enters, show QTangle.isUp D.top D.levels (0, (a : ℕ)) = false from hu])
        rwa [(D.covers _ hp).unique (htop a) (hh ▸ List.head_mem _)]
      · obtain ⟨x, hx, hh⟩ := D.exists_arc_of_next?_eq_none hp (by
          simp [QTangle.next?, show QTangle.isUp D.top D.levels (0, (a : ℕ)) = true from hu])
        rwa [(D.covers _ hp).unique (htop a) (hh ▸ List.getLast_mem _)]
    obtain ⟨hn1, hu1⟩ := hsame _ _ (D.walk_head_mem (c a)) _ (htop a)
    obtain ⟨hn2, hu2⟩ := hsame _ _ (D.walk_last_mem (c a)) _ (htop a)
    have hlast : ∀ i < N, D.strandNumber N (D.levels.length, i) = a → i = a := by
      intro i hi h
      simp only [strandNumber, dif_pos hi, List.take_length, hpure] at h
      exact congrArg Fin.val h
    have hfirst : ∀ i < N, D.strandNumber N (0, i) = a → i = a := by
      intro i hi h
      exact congrArg Fin.val ((h0 ⟨i, hi⟩).symm.trans h)
    have he1 : (D.entryPlace (c a)).1 = !D.isUp (0, (a : ℕ)) := by
      show (!D.isUp _) = _
      rw [hu1]
    have he2 : (D.exitPlace (c a)).1 = D.isUp (0, (a : ℕ)) := hu2
    have hh := D.head_eq_of_entryPlace hcl
    have hl := D.last_eq_of_exitPlace hcl
    have hi1 := ((mem_points_braid hD hN).mp ((D.walk_nodup _).2 _ (D.walk_head_mem (c a)))).2
    have hi2 := ((mem_points_braid hD hN).mp ((D.walk_nodup _).2 _ (D.walk_last_mem (c a)))).2
    rw [hh] at hn1 hi1
    rw [hl] at hn2 hi2
    rw [h0 a] at hn1 hn2
    refine ⟨hcl, Prod.ext he1 ?_, Prod.ext he2 ?_⟩
    · split_ifs at hn1 with h
      · exact hfirst _ hi1 hn1
      · exact hlast _ hi1 hn1
    · split_ifs at hn2 with h
      · exact hfirst _ hi2 hn2
      · exact hlast _ hi2 hn2
  have hP : Function.Injective fun a : Fin N => (c a, 0) := fun a b h => hinj (Prod.mk.inj h).1
  have ht : D.IsThreading (D.strandNumber N) (fun a => (c a, 0))
      (fun a => !D.isUp (0, (a : ℕ))) := by
    refine ⟨?_, fun s hs => hmem s.1 s.2 hs, ?_, fun s hs => ?_⟩
    · rintro ⟨j, i⟩ hs ⟨j', i'⟩ hs' h rfl
      simp only [strandNumber, dif_pos (hmp.mp hs).2, dif_pos (hmp.mp hs').2] at h
      exact congrArg Fin.val (Equiv.injective _ h)
    · intro s hs s' hs' h hlt
      have ht' : D.strandNumber N s = D.strandNumber N s' := hinj h
      refine Or.inr ⟨ht', ?_⟩
      have m1 := hmem s.1 s.2 hs
      have m2 := hmem s'.1 s'.2 hs'
      rw [← ht'] at m2
      obtain ⟨h1, h2, h3⟩ := strand_walk hD hN _ (List.idxOf_lt_length_of_mem m2) hlt.le
      simp only [List.getElem_idxOf] at h2 h3
      rw [← (hsame _ _ m1 _ (htop _)).2]
      change (D.walk (c (D.strandNumber N s))).idxOf s <
        (D.walk (c (D.strandNumber N s))).idxOf s' at hlt
      cases hu : D.isUp s <;> simp [hu] at h3 ⊢ <;> omega
    · rw [← (hsame _ _ (hmem s.1 s.2 hs) _ (htop _)).2]
  rw [ht.compositeValue_eq hP Φ, prod_value_strandNumber hD hN hΦ]
  rfl

end QTangleDecomposition

end FiniteTypeFoundations

end

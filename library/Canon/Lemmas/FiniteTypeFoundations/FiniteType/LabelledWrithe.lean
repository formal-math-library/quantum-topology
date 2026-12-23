/-
Writhes read from a labelled word of slabs.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaCuts
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheParity

/-!
# Writhes read from a labelled word of slabs

A word of slabs is read from the bottom with a label on every strand: a crossing exchanges two
labels and is recorded with its sign, a cup takes the next given label for both of its strands
and a cap needs one label on both of its strands.  If the labels at the two boundary lines of a
diagram without circles name its components, the recorded crossings give the writhes.

## Main definitions

* `FiniteTypeFoundations.readSlab`, `readWord`: the reading.
* `FiniteTypeFoundations.labelPair`, `labelWeight`: the crossings of two labels.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.writhe_eq_labelWeight`.
-/

open Kontsevich Diagram TangleB
open Autonomous.WordCat (Slab Gen)

namespace FiniteTypeFoundations

variable {κ : Type*}

/-- The labels of the strands, the labels left for the cups and the crossings met, one slab
higher. -/
def readSlab [DecidableEq κ] (st : Option (List κ × List κ × List (ℤ × κ × κ)))
    (S : Slab RibbonCat.sig) : Option (List κ × List κ × List (ℤ × κ × κ)) :=
  st.bind fun x =>
    match S.gen, x.1.drop S.left.length, x.2.1 with
    | .box (p, s, t), a :: b :: rest, new =>
      some (x.1.take S.left.length ++ b :: a :: rest, new,
        ((if p then 1 else -1) * (if s = t then 1 else -1), a, b) :: x.2.2)
    | .cup _, rest, c :: new =>
      if S.left.length ≤ x.1.length then
        some (x.1.take S.left.length ++ c :: c :: rest, new, x.2.2)
      else none
    | .cap _, a :: b :: rest, new =>
      if a = b then some (x.1.take S.left.length ++ rest, new, x.2.2) else none
    | _, _, _ => none

/-- The labels and crossings of a word read from the labels `bot` of the bottom line, with the
labels `new` for the cups. -/
def readWord [DecidableEq κ] (W : List (Slab RibbonCat.sig)) (bot new : List κ) :
    Option (List κ × List κ × List (ℤ × κ × κ)) :=
  W.foldl readSlab (some (bot, new, []))

/-- One at an unordered pair of labels. -/
def labelPair [DecidableEq κ] (u v a b : κ) : ℤ :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0

/-- The signed number of recorded crossings of two labels. -/
def labelWeight [DecidableEq κ] (u v : κ) (acc : List (ℤ × κ × κ)) : ℤ :=
  (acc.map fun c => c.1 * labelPair u v c.2.1 c.2.2).sum

theorem readSlab_foldl_none [DecidableEq κ] :
    ∀ W : List (Slab RibbonCat.sig), W.foldl readSlab (none : Option (List κ × _ × _)) = none
  | [] => rfl
  | _ :: W => readSlab_foldl_none W

theorem getElem?_take_append {i p : ℕ} {ns : List κ} (mid : List κ) (hi : i ≤ ns.length) :
    (ns.take i ++ mid)[p]? = if p < i then ns[p]? else mid[p - i]? := by
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using ⟨h, h.trans_le hi⟩), List.getElem?_take, if_pos h]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take, min_eq_left hi]

theorem getElem?_of_drop_eq {i p : ℕ} {ns mid : List κ} (h : ns.drop i = mid) (hp : i ≤ p) :
    ns[p]? = mid[p - i]? := by
  rw [← h, List.getElem?_drop, Nat.add_sub_cancel' hp]

namespace QTangleDecomposition

variable {X : Type} (D : QTangleDecomposition X) [DecidableEq κ] (bot new : List κ)

/-- The reading of the levels below a cut. -/
def readBelow (j : ℕ) : Option (List κ × List κ × List (ℤ × κ × κ)) :=
  readWord (D.slabsBelow j) bot new

/-- The label at a point. -/
def labelAt (s : ℕ × ℕ) : Option κ :=
  (D.readBelow bot new s.1).bind fun x => x.1[s.2]?

theorem readBelow_succ {j : ℕ} (hj : j < D.levels.length) :
    D.readBelow bot new j =
      (levelSlab D.levels[j]).toList.foldl readSlab (D.readBelow bot new (j + 1)) := by
  rw [readBelow, readWord, D.slabsBelow_eq hj, List.foldl_append]
  rfl

variable {bot new} {top new' : List κ} {acc : List (ℤ × κ × κ)}
  (hread : readWord D.slabWord bot new = some (top, new', acc))

include hread

theorem exists_readBelow {j : ℕ} (hj : j ≤ D.levels.length) :
    ∃ x, D.readBelow bot new j = some x := by
  by_contra h
  simp only [← Option.isSome_iff_exists, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  suffices ∀ k ≤ j, D.readBelow bot new k = none by
    have h0 := this 0 (Nat.zero_le _)
    rw [readBelow, slabsBelow_zero, hread] at h0
    cases h0
  intro k hk
  induction hn : j - k generalizing k with
  | zero => obtain rfl : k = j := by omega
            exact h
  | succ n ih =>
    rw [D.readBelow_succ bot new (j := k) (by omega), ih (k + 1) (by omega) (by omega),
      readSlab_foldl_none]

/-- The step of the reading at a level. -/
theorem readBelow_step {j : ℕ} (hj : j < D.levels.length) :
    ∃ ns m a ns' m' a', D.readBelow bot new (j + 1) = some (ns, m, a) ∧
      D.readBelow bot new j = some (ns', m', a') ∧
        match D.levels[j].shape with
        | .crossing pos _ i => ∃ u v rest, ns.drop i = u :: v :: rest ∧ i ≤ ns.length ∧
            ns' = ns.take i ++ v :: u :: rest ∧
            a' = ((if pos then 1 else -1) *
              (if D.isUp (j + 1, i) = D.isUp (j + 1, i + 1) then 1 else -1), u, v) :: a ∧
            m' = m
        | .cap _ i => ∃ u rest, ns.drop i = u :: u :: rest ∧ i ≤ ns.length ∧
            ns' = ns.take i ++ rest ∧ a' = a ∧ m' = m
        | .cup _ i => ∃ u, i ≤ ns.length ∧ ns' = ns.take i ++ u :: u :: ns.drop i ∧ a' = a ∧
            m = u :: m'
        | .move .. => ns' = ns ∧ a' = a ∧ m' = m := by
  obtain ⟨⟨ns, m, a⟩, hx⟩ := D.exists_readBelow hread (j := j + 1) hj
  obtain ⟨⟨ns', m', a'⟩, hy⟩ := D.exists_readBelow hread (j := j) hj.le
  refine ⟨ns, m, a, ns', m', a', hx, hy, ?_⟩
  have h := D.readBelow_succ bot new hj
  rw [hx, hy] at h
  have htop : (boundarySigns D.levels[j].top).length = D.levels[j].shape.above.length := by
    rw [boundarySigns, List.length_map, (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).1]
  have hbot : (boundarySigns D.levels[j].bottom).length = D.levels[j].shape.below.length := by
    rw [boundarySigns, List.length_map, (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).2.1]
  have hdir : ∀ p, p < D.levels[j].shape.below.length →
      (boundarySigns D.levels[j].bottom).getD p true = !D.isUp (j + 1, p) := fun p _ => by
    rw [boundarySigns, show (true : Bool) = !false from rfl, List.getD_map]
    simp [QTangleDecomposition.isUp, QTangle.isUp, -List.getD_eq_getElem?_getD,
      QTangle.getD_dirs_bottom hj]
  induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
  | @crossing pos t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hi
    have hi' : i < t.length := hi
    have hb0 := hdir i (by rw [hsh]; omega)
    have hb1 := hdir (i + 1) (by rw [hsh]; omega)
    have hl : ((boundarySigns D.levels[j].top).take i).length = i := by
      rw [List.length_take, htop, hsh]; omega
    simp only [boundarySigns] at hl hb0 hb1
    simp only [levelSlab, hsh, Option.toList_some, List.foldl_cons, List.foldl_nil, readSlab,
      Option.bind_some, hl, hb0, hb1] at h
    rcases hd : ns.drop i with _ | ⟨u, _ | ⟨v, rest⟩⟩ <;> simp only [hd] at h
    · cases h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_inj_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨u, v, rest, hd, by have := congrArg List.length hd; simp at this; omega, rfl, rfl, rfl⟩
  | @cap t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
    have hi' : i < t.length := hi
    have hl : ((boundarySigns D.levels[j].top).take i).length = i := by
      rw [List.length_take, htop, hsh]; omega
    simp only [boundarySigns] at hl
    simp only [levelSlab, hsh, Option.toList_some, List.foldl_cons, List.foldl_nil, readSlab,
      Option.bind_some, hl] at h
    rcases hd : ns.drop i with _ | ⟨u, _ | ⟨v, rest⟩⟩ <;> simp only [hd] at h
    · cases h
    · cases h
    split_ifs at h with huv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    subst huv
    exact ⟨u, rest, hd, by have := congrArg List.length hd; simp at this; omega, rfl, rfl, rfl⟩
  | @cup t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hi
    have hi' : i < t.length := hi
    have hl : ((boundarySigns D.levels[j].bottom).take i).length = i := by
      rw [List.length_take, hbot, hsh]; omega
    simp only [boundarySigns] at hl
    simp only [levelSlab, hsh, Option.toList_some, List.foldl_cons, List.foldl_nil, readSlab,
      Option.bind_some, hl] at h
    rcases m with _ | ⟨c, m⟩ <;> simp only at h
    · cases h
    split_ifs at h with hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨c, hle, rfl, rfl, rfl⟩
  | @move rev t i A B C hi =>
    simp only [levelSlab, hsh, Option.toList_none, List.foldl_nil, Option.some.injEq,
      Prod.mk.injEq] at h
    exact ⟨h.1, h.2.2, h.2.1⟩

/-- The labels are kept along the strands. -/
theorem labelAt_exitPoint {j : ℕ} (hj : j < D.levels.length) {e : Bool × ℕ}
    (he : e.2 < simpleEnds D.levels[j].shape.row e.1) :
    D.labelAt bot new (QTangle.exitPoint j (simpleThrough D.levels[j].shape.row e)) =
      D.labelAt bot new (QTangle.exitPoint j e) := by
  obtain ⟨ns, m, a, ns', m', a', hx, hy, h⟩ := D.readBelow_step hread hj
  have hlo : ∀ p, D.labelAt bot new (j + 1, p) = ns[p]? := fun p => by simp [labelAt, hx]
  have hup : ∀ p, D.labelAt bot new (j, p) = ns'[p]? := fun p => by simp [labelAt, hy]
  have through : ∀ p < D.levels[j].shape.above.length, ¬D.levels[j].shape.IsCupEnd p →
      D.labelAt bot new (j + 1, D.levels[j].shape.thru p) = D.labelAt bot new (j, p) := by
    intro p _ hc
    rw [hlo, hup]
    revert h hc
    induction D.levels[j].shape using Level.Shape.kind_cases with
    | @crossing pos t i hi =>
      rintro ⟨u, v, rest, hd, hlen, rfl, -⟩ -
      rw [getElem?_take_append _ hlen, Level.Shape.thru]
      rcases lt_trichotomy p i with hp | rfl | hp
      · rw [if_neg hp.ne, if_neg (show ¬p = i + 1 by omega), if_pos hp]
      · simp [getElem?_of_drop_eq hd (Nat.le_succ _)]
      · rw [if_neg hp.ne', if_neg (show ¬p < i by omega)]
        by_cases hp1 : p = i + 1
        · subst hp1
          simp [getElem?_of_drop_eq hd le_rfl]
        · obtain ⟨q, rfl⟩ : ∃ q, p = i + 2 + q := ⟨p - (i + 2), by omega⟩
          rw [if_neg hp1, getElem?_of_drop_eq hd (by omega), show i + 2 + q - i = q + 2 by omega]
          simp
    | @cap t i hi =>
      rintro ⟨u, rest, hd, hlen, rfl, -⟩ -
      rw [getElem?_take_append _ hlen, Level.Shape.thru]
      by_cases hp : p < i
      · rw [if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp, getElem?_of_drop_eq hd (by omega),
          show p + 2 - i = p - i + 2 by omega]
        simp
    | @cup t i hi =>
      rintro ⟨u, hlen, rfl, -⟩ hc
      simp only [Level.Shape.IsCupEnd, not_or] at hc
      rw [getElem?_take_append _ hlen, Level.Shape.thru]
      by_cases hp : p < i
      · rw [if_pos hp, if_pos hp]
      · rw [if_neg hp, if_neg hp]
        obtain ⟨q, rfl⟩ : ∃ q, p = i + 2 + q := ⟨p - (i + 2), by omega⟩
        rw [show i + 2 + q - i = q + 2 by omega, show i + 2 + q - 2 = i + q by omega]
        simp [List.getElem?_drop]
    | @move rev t i A B C hi =>
      rintro ⟨rfl, -⟩ -
      rfl
  obtain ⟨_ | _, p⟩ := e
  · rw [Level.Shape.simpleEnds_row.2] at he
    by_cases hc : D.levels[j].shape.IsCapEnd p
    · revert h hc
      induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
      | @cap t i hi =>
        rintro ⟨u, rest, hd, -, -, -⟩ (rfl | rfl)
        · rw [(Level.Shape.simpleThrough_row_cap t p).1]
          simp [QTangle.exitPoint, hlo, getElem?_of_drop_eq hd le_rfl,
            getElem?_of_drop_eq hd (Nat.le_succ _)]
        · rw [(Level.Shape.simpleThrough_row_cap t i).2]
          simp [QTangle.exitPoint, hlo, getElem?_of_drop_eq hd le_rfl,
            getElem?_of_drop_eq hd (Nat.le_succ _)]
      | crossing | cup | move => simp [Level.Shape.IsCapEnd]
    · obtain ⟨q, hq, hcq, rfl⟩ := Level.Shape.exists_thru_eq he hc
      have e1 := (Level.Shape.simpleThrough_row hq hcq).1
      have e2 := simpleThrough_simpleThrough_of_lt (s := D.levels[j].shape.row) (x := (true, q))
        (by rw [Level.Shape.simpleEnds_row.1]; exact hq)
      rw [e1] at e2
      rw [e2]
      exact (through q hq hcq).symm
  · rw [Level.Shape.simpleEnds_row.1] at he
    by_cases hc : D.levels[j].shape.IsCupEnd p
    · revert h hc
      induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
      | @cup t i hi =>
        rintro ⟨u, hlen, rfl, -⟩ (rfl | rfl)
        · rw [(Level.Shape.simpleThrough_row_cup t p).1]
          simp [QTangle.exitPoint, hup, getElem?_take_append _ hlen]
        · rw [(Level.Shape.simpleThrough_row_cup t i).2]
          simp [QTangle.exitPoint, hup, getElem?_take_append _ hlen]
      | crossing | cap | move => simp [Level.Shape.IsCupEnd]
    · rw [(Level.Shape.simpleThrough_row he hc).1]
      exact through p he hc

variable [Fintype X] [DecidableEq X] (hopen : ∀ x, D.closed x = false) {ν : X → κ}
  (hbot : (D.cutComponents (Fin.last _)).map ν = bot) (htop : (D.cutComponents 0).map ν = top)

omit [Fintype X] [DecidableEq X] in
include hopen hbot htop in
/-- A point is labelled by the name of its component. -/
theorem labelAt_eq {s : ℕ × ℕ} {x : X} (hs : s ∈ D.walk x) :
    D.labelAt bot new s = some (ν x) := by
  obtain ⟨⟨k, p⟩, hm, hk⟩ := D.exists_boundary_of_not_closed (hopen x)
  rw [D.eq_of_mem_walk (D.labelAt bot new)
    (fun j hj e he => D.labelAt_exitPoint hread hj he) hs hm]
  rcases hk with rfl | rfl
  · rw [labelAt, readBelow, slabsBelow_zero, hread, Option.bind_some, ← htop, List.getElem?_map,
      D.getElem?_cutComponents (j := 0) hm]
    rfl
  · rw [labelAt, readBelow, slabsBelow_length, readWord, List.foldl_nil, Option.bind_some,
      ← hbot, List.getElem?_map, D.getElem?_cutComponents (j := Fin.last _) hm]
    rfl

/-- The recorded crossings give the writhes when every point bears the label of its component. -/
theorem writhe_eq_labelWeight_of_labelAt
    (hlab : ∀ {s : ℕ × ℕ} {x : X}, s ∈ D.walk x → D.labelAt bot new s = some (ν x))
    (hν : Function.Injective ν) (x y : X) :
    D.writhe x y = labelWeight (ν x) (ν y) acc := by
  let H : Option X → Option X → ℤ := fun o o' =>
    o.elim 0 fun u => o'.elim 0 fun v => labelPair (ν x) (ν y) (ν u) (ν v)
  have hsym : ∀ u v, labelPair (ν x) (ν y) u v = labelPair (ν x) (ν y) v u := fun u v => by
    simp only [labelPair]
    exact if_congr ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
      rfl rfl
  have hH : ∀ o o', H o o' = H o' o := by
    rintro (_ | u) (_ | v) <;> first | rfl | exact hsym _ _
  have hlabel : ∀ {s : ℕ × ℕ} {u : κ}, s ∈ QTangle.points D.top D.levels →
      D.labelAt bot new s = some u → ∃ z, D.compAt s = some z ∧ ν z = u := fun {s u} hp hu => by
    obtain ⟨z, hz, hzm⟩ := D.exists_compAt hp
    rw [hlab hzm] at hu
    exact ⟨z, hz, Option.some.inj hu⟩
  have key : ∀ j ≤ D.levels.length, ∃ ns m a, D.readBelow bot new j = some (ns, m, a) ∧
      D.weightBelow H j = labelWeight (ν x) (ν y) a := by
    intro j hj
    induction hn : D.levels.length - j generalizing j with
    | zero =>
      obtain rfl : j = D.levels.length := by omega
      refine ⟨bot, new, [], by rw [readBelow, slabsBelow_length]; rfl, ?_⟩
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
    | succ n ih =>
      have hj' : j < D.levels.length := by omega
      obtain ⟨ns, m, a, ns', m', a', hx, hy, h⟩ := D.readBelow_step hread hj'
      obtain ⟨ns₀, m₀, a₀, h₀, hw⟩ := ih (j + 1) hj' (by omega)
      simp only [hx, Option.some.injEq, Prod.mk.injEq] at h₀
      obtain ⟨rfl, -, rfl⟩ := h₀
      refine ⟨ns', m', a', hy, ?_⟩
      rw [D.weightBelow_succ H hj', hw]
      revert h
      induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
      | cap => rintro ⟨u, rest, -, -, -, rfl, -⟩; simp [crossingWeight]
      | cup => rintro ⟨u, -, -, rfl, -⟩; simp [crossingWeight]
      | move => rintro ⟨-, rfl, -⟩; simp [crossingWeight]
      | @crossing pos t i hi =>
        rintro ⟨u, v, rest, hd, hlen, rfl, rfl, -⟩
        have hw' := (Level.Shape.width_crossing pos t i hi).1
        have hi' : i < t.length := hi
        obtain ⟨z, hz, rfl⟩ := hlabel ((mem_cut_above hj').2 (by rw [hsh]; omega))
          (show D.labelAt bot new (j, i + 1) = some u by
            simp [labelAt, hy, getElem?_take_append _ hlen])
        obtain ⟨z', hz', rfl⟩ := hlabel ((mem_cut_above hj').2 (by rw [hsh]; omega))
          (show D.labelAt bot new (j, i) = some v by
            simp [labelAt, hy, getElem?_take_append _ hlen])
        have u0 : D.isUp (j + 1, i) = D.isUp (j, i + 1) := by
          have := isUp_thru hj' (p := i + 1) (by rw [hsh]; omega) (by rw [hsh]; exact id)
          simpa [hsh, Level.Shape.thru] using this
        have u1 : D.isUp (j + 1, i + 1) = D.isUp (j, i) := by
          have := isUp_thru hj' (p := i) (by rw [hsh]; omega) (by rw [hsh]; exact id)
          simpa [hsh, Level.Shape.thru] using this
        simp only [crossingWeight, hz, hz', DeltaTangle.dirWeight, Bool.not_inj_iff, labelWeight,
          List.map_cons, List.sum_cons, u0, u1, H, Option.elim_some]
        split_ifs <;> ring
  obtain ⟨ns, m, a, h₀, hw⟩ := key 0 (Nat.zero_le _)
  rw [readBelow, slabsBelow_zero, hread, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h₀
  obtain ⟨-, -, rfl⟩ := h₀
  have h2 := D.two_mul_weightBelow hH
  rw [hw] at h2
  have hterm : ∀ u v : X, D.writhe u v * H (some u) (some v) * (if u = v then 2 else 1) =
      if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then D.writhe u v * (if u = v then 2 else 1) else 0 :=
    fun u v => by
      simp only [H, Option.elim_some, labelPair, hν.eq_iff]
      split_ifs <;> ring
  simp only [hterm] at h2
  rcases eq_or_ne x y with rfl | hxy
  · simp only [or_self, ite_and] at h2
    simp at h2
    linarith
  · rw [Finset.sum_eq_add x y hxy (fun u _ h => Finset.sum_eq_zero fun v _ => if_neg fun h' =>
        h'.elim (fun e => h.1 e.1) fun e => h.2 e.1) (by simp) (by simp)] at h2
    simp [hxy, hxy.symm, D.writhe_symm y x] at h2
    linarith

include hopen hbot htop in
/-- **The recorded crossings give the writhes.** -/
theorem writhe_eq_labelWeight (hν : Function.Injective ν) (x y : X) :
    D.writhe x y = labelWeight (ν x) (ν y) acc :=
  D.writhe_eq_labelWeight_of_labelAt hread (D.labelAt_eq hread hopen hbot htop) hν x y

end QTangleDecomposition

end FiniteTypeFoundations

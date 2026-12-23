/-
A word which presents a class is read with the names of the components.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordClass
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaClassification
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedSlots
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedWrithe
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StandardEnds

/-!
# Words of classes are readable

The slabs of a diagram are read with the components of the diagram: at every cut the labels are
the components of its points and a cup is labelled by its component.  A word which presents a
class is the word of a diagram with standard ends, so it is read from the names of the bottom arcs
to those of the top arcs.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_readWord_slabWord`.
* `FiniteTypeFoundations.PresentsWord.exists_readWord`.
-/

open TangleB Kontsevich
open Diagram (simpleEnds simpleThrough)
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

namespace QTangleDecomposition

variable {X : Type} (D : QTangleDecomposition X)

/-- The components along a cut are those at its points. -/
theorem getElem?_cutComponents_eq_compAt (j : Fin (D.levels.length + 1)) (p : ℕ) :
    (D.cutComponents j)[p]? = D.compAt (j, p) :=
  Option.ext fun _ =>
    ⟨fun h => D.compAt_eq_some_iff.2 (D.mem_walk_of_getElem?_cutComponents h),
      fun h => D.getElem?_cutComponents (D.compAt_eq_some_iff.1 h)⟩

variable [DecidableEq X]

/-- The levels below a cut are read to the components along the cut. -/
theorem exists_readBelow_cutComponents {j : ℕ} (hj : j ≤ D.levels.length) :
    ∃ (m : List X) (acc : List (ℤ × X × X)), ∀ later,
      D.readBelow (D.cutComponents (Fin.last _)) (m ++ later) j =
        some (D.cutComponents ⟨j, Nat.lt_succ_of_le hj⟩, later, acc) := by
  induction hn : D.levels.length - j generalizing j with
  | zero =>
    obtain rfl : j = D.levels.length := by omega
    exact ⟨[], [], fun later => by
      rw [readBelow, slabsBelow_length, readWord, List.foldl_nil]; rfl⟩
  | succ n ih =>
    have hj' : j < D.levels.length := by omega
    obtain ⟨m, acc, hread⟩ := ih (j := j + 1) hj' (by omega)
    generalize hns : D.cutComponents ⟨j + 1, Nat.lt_succ_of_le hj'⟩ = ns at hread
    generalize hns' : D.cutComponents ⟨j, Nat.lt_succ_of_le hj⟩ = ns'
    have get : ∀ p, ns[p]? = D.compAt (j + 1, p) := fun p =>
      hns ▸ D.getElem?_cutComponents_eq_compAt _ p
    have get' : ∀ p, ns'[p]? = D.compAt (j, p) := fun p =>
      hns' ▸ D.getElem?_cutComponents_eq_compAt _ p
    obtain ⟨htop, hbot, -⟩ := Level.Shape.dirs_of_orientedRow D.levels[j].oriented
    have hlen : ns.length = D.levels[j].shape.below.length := by
      rw [← hns, D.length_cutComponents, QTangle.getD_dirs_bottom hj', hbot]
    have hlen' : ns'.length = D.levels[j].shape.above.length := by
      rw [← hns', D.length_cutComponents, QTangle.getD_dirs_top D.joins hj', htop]
    have hbottom : (boundarySigns D.levels[j].bottom).length =
        D.levels[j].shape.below.length := by
      rw [boundarySigns, List.length_map, hbot]
    have htop' : (boundarySigns D.levels[j].top).length = D.levels[j].shape.above.length := by
      rw [boundarySigns, List.length_map, htop]
    simp only [boundarySigns] at hbottom htop'
    have through : ∀ p < D.levels[j].shape.above.length, ¬D.levels[j].shape.IsCupEnd p →
        ns[D.levels[j].shape.thru p]? = ns'[p]? := fun p hp hc => by
      rw [get, get']
      have h := D.compAt_exitPoint hj' (e := (true, p))
        (by rw [Level.Shape.simpleEnds_row.1]; exact hp)
      rw [(Level.Shape.simpleThrough_row hp hc).1] at h
      simpa [QTangle.exitPoint] using h
    have capEnds : ∀ t i hi, D.levels[j].shape = Level.Shape.cap t i (hi := hi) →
        ns[i + 1]? = ns[i]? := fun t i hi e => by
      rw [get, get]
      have h := D.compAt_exitPoint hj' (e := (false, i)) (by
        rw [Level.Shape.simpleEnds_row.2, e, (Level.Shape.width_cap t i hi).2]
        have : i < t.length := hi
        omega)
      rw [e, (Level.Shape.simpleThrough_row_cap t i).1] at h
      simpa [QTangle.exitPoint] using h
    have cupEnds : ∀ t i hi, D.levels[j].shape = Level.Shape.cup t i (hi := hi) →
        ns'[i + 1]? = ns'[i]? := fun t i hi e => by
      rw [get', get']
      have h := D.compAt_exitPoint hj' (e := (true, i)) (by
        rw [Level.Shape.simpleEnds_row.1, e, (Level.Shape.width_cup t i hi).1]
        have : i < t.length := hi
        omega)
      rw [e, (Level.Shape.simpleThrough_row_cup t i).1] at h
      simpa [QTangle.exitPoint] using h
    suffices step : ∃ (m' : List X) (acc' : List (ℤ × X × X)), ∀ later,
        (levelSlab D.levels[j]).toList.foldl readSlab (some (ns, m' ++ later, acc)) =
          some (ns', later, acc') by
      obtain ⟨m', acc', h⟩ := step
      exact ⟨m ++ m', acc', fun later => by
        rw [D.readBelow_succ _ _ hj', List.append_assoc, hread, h]⟩
    revert through capEnds cupEnds hbottom htop' hlen hlen'
    induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
    | @crossing pos t i hi =>
      intro hlen hlen' hbottom htop' through _ _
      obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hi
      have hi' : i < t.length := hi
      have h₀ : i < ns.length := by omega
      have h₁ : i + 1 < ns.length := by omega
      have hd : ns.drop i = ns[i] :: ns[i + 1] :: ns.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons h₀, List.drop_eq_getElem_cons h₁]
      have hl : (((Level.signList D.levels[j].top).map not).take i).length = i := by
        rw [List.length_take, htop']; omega
      refine ⟨[], ?_⟩
      simp only [levelSlab, hsh, Option.toList_some, List.foldl_cons, List.foldl_nil, readSlab,
        Option.bind_some, hl, hd,
        List.nil_append, Option.some.injEq, Prod.mk.injEq]
      refine ⟨_, fun later => ⟨?_, trivial, rfl⟩⟩
      refine List.ext_getElem? fun p => ?_
      rcases lt_or_ge p ns'.length with hp | hp
      · rw [getElem?_take_append _ h₀.le, ← through p (by omega) id, Level.Shape.thru]
        rcases lt_trichotomy p i with h | rfl | h
        · rw [if_pos h, if_neg h.ne, if_neg (show ¬p = i + 1 by omega)]
        · simp [List.getElem?_eq_getElem h₁]
        · rw [if_neg (show ¬p < i by omega), if_neg h.ne']
          by_cases hp1 : p = i + 1
          · subst hp1
            simp [List.getElem?_eq_getElem h₀]
          · obtain ⟨q, rfl⟩ : ∃ q, p = i + 2 + q := ⟨p - (i + 2), by omega⟩
            rw [if_neg hp1, show i + 2 + q - i = q + 2 by omega]
            simp [List.getElem?_drop]
      · rw [List.getElem?_eq_none hp, List.getElem?_eq_none]
        simp
        omega
    | @cap t i hi =>
      intro hlen hlen' hbottom htop' through capEnds _
      obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
      have hi' : i < t.length := hi
      have h₀ : i < ns.length := by omega
      have h₁ : i + 1 < ns.length := by omega
      have hd : ns.drop i = ns[i] :: ns[i] :: ns.drop (i + 2) := by
        have e := capEnds t i hi rfl
        rw [List.getElem?_eq_getElem h₀, List.getElem?_eq_getElem h₁, Option.some.injEq] at e
        rw [List.drop_eq_getElem_cons h₀, List.drop_eq_getElem_cons h₁, e]
      have hl : (((Level.signList D.levels[j].top).map not).take i).length = i := by
        rw [List.length_take, htop']; omega
      refine ⟨[], ?_⟩
      simp only [levelSlab, hsh, Option.toList_some, List.foldl_cons, List.foldl_nil, readSlab,
        Option.bind_some, hl, hd,
        if_true, List.nil_append, Option.some.injEq, Prod.mk.injEq]
      refine ⟨_, fun later => ⟨?_, trivial, rfl⟩⟩
      refine List.ext_getElem? fun p => ?_
      rcases lt_or_ge p ns'.length with hp | hp
      · rw [getElem?_take_append _ h₀.le, ← through p (by omega) id, Level.Shape.thru]
        by_cases h : p < i
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, List.getElem?_drop]
          congr 1
          omega
      · rw [List.getElem?_eq_none hp, List.getElem?_eq_none]
        simp
        omega
    | @cup t i hi =>
      intro hlen hlen' hbottom htop' through _ cupEnds
      obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hi
      have hi' : i < t.length := hi
      have h₀ : i < ns'.length := by omega
      have h₁ : i ≤ ns.length := by omega
      have hl : (((Level.signList D.levels[j].bottom).map not).take i).length = i := by
        rw [List.length_take, hbottom]; omega
      refine ⟨[ns'[i]], ?_⟩
      simp only [levelSlab, hsh, Option.toList_some, List.foldl_cons, List.foldl_nil, readSlab,
        Option.bind_some, hl,
        List.cons_append, List.nil_append, h₁, if_true, Option.some.injEq, Prod.mk.injEq]
      refine ⟨_, fun later => ⟨?_, trivial, rfl⟩⟩
      refine List.ext_getElem? fun p => ?_
      rcases lt_or_ge p ns'.length with hp | hp
      · rw [getElem?_take_append _ h₁]
        by_cases h : p = i ∨ p = i + 1
        · rw [if_neg (show ¬p < i by omega)]
          rcases h with rfl | rfl
          · simp [List.getElem?_eq_getElem h₀]
          · simp [cupEnds t i hi rfl, List.getElem?_eq_getElem h₀]
        · rw [← through p (by omega) h, Level.Shape.thru]
          by_cases h' : p < i
          · rw [if_pos h', if_pos h']
          · obtain ⟨q, rfl⟩ : ∃ q, p = i + 2 + q := ⟨p - (i + 2), by omega⟩
            rw [if_neg h', if_neg h', show i + 2 + q - i = q + 2 by omega,
              show i + 2 + q - 2 = i + q by omega]
            simp [List.getElem?_drop]
      · rw [List.getElem?_eq_none hp, List.getElem?_eq_none]
        simp
        omega
    | @move rev t i A B C hi =>
      intro hlen hlen' _ _ through _ _
      obtain ⟨e1, e2⟩ := Level.Shape.width_move rev t i A B C hi
      refine ⟨[], acc, fun later => ?_⟩
      simp only [levelSlab, hsh, Option.toList_none, List.foldl_nil, List.nil_append]
      refine congrArg (fun l => some (l, later, acc)) (List.ext_getElem? fun p => ?_)
      rcases lt_or_ge p ns'.length with hp | hp
      · exact through p (by omega) id
      · rw [List.getElem?_eq_none hp, List.getElem?_eq_none (by omega)]

/-- **The slabs of a diagram are read with its components.** -/
theorem exists_readWord_slabWord : ∃ (new : List X) (acc : List (ℤ × X × X)),
    readWord D.slabWord (D.cutComponents (Fin.last _)) new =
      some (D.cutComponents 0, [], acc) := by
  obtain ⟨m, acc, h⟩ := D.exists_readBelow_cutComponents (Nat.zero_le _)
  refine ⟨m ++ [], acc, ?_⟩
  rw [← slabsBelow_zero]
  exact h []

end QTangleDecomposition

variable {g f : ℕ}

/-- The components along a line of pairs are the names of the arcs. -/
theorem HasStandardEnds.cutComponents_eq {k : ℕ} {S : FramedTangleB (g + f) k}
    (hS : HasStandardEnds S) {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S)
    (top : Bool) {n : ℕ} (arc : Fin n → ArcIndex g f)
    (harc : ∀ i r, endPlace (arc i) (if top then r else !r) = (top, 2 * (i : ℕ) + r.toNat))
    (hn : D.cutSigns (D.lineCut top) = pairSigns n) :
    D.cutComponents ⟨D.lineCut top, Nat.lt_succ_of_le (D.lineCut_le top)⟩ =
      ((List.finRange n).flatMap fun i => [arc i, arc i]).map Sum.inl := by
  classical
  have hmem : ∀ (i : Fin n) (r : Bool),
      (D.lineCut top, 2 * (i : ℕ) + r.toNat) ∈ D.walk (.inl (arc i)) := fun i r => by
    have hc : D.closed (.inl (arc i)) = false := hD.closed_eq_isRight _
    obtain ⟨d, hd⟩ : ∃ d, d = if top then r else !r := ⟨_, rfl⟩
    have he := harc i r
    rw [← hd] at he
    cases d
    · rw [← hS.entryPlace_eq hD (x := .inl (arc i)) rfl] at he
      have h := D.walk_head_mem (.inl (arc i))
      rw [D.head_eq_of_entryPlace hc, he] at h
      exact h
    · rw [← hS.exitPlace_eq hD (x := .inl (arc i)) rfl] at he
      have h := D.walk_last_mem (.inl (arc i))
      rw [D.last_eq_of_exitPlace hc, he] at h
      exact h
  have hl : (D.cutComponents ⟨D.lineCut top, Nat.lt_succ_of_le (D.lineCut_le top)⟩).length =
      2 * n := by
    rw [D.length_cutComponents]
    have h := congrArg List.length hn
    rw [QTangleDecomposition.cutSigns, List.length_map] at h
    simpa [pairSigns, Nat.mul_comm] using h
  have e : ∀ (j : ℕ) (r : Bool),
      (((List.finRange n).flatMap fun i => [arc i, arc i]).map Sum.inl)[2 * j + r.toNat]? =
        (List.finRange n)[j]?.map fun i => (Sum.inl (arc i) : ArcIndex g f ⊕ Fin k) := fun j r => by
    have h := congrArg (Option.map Prod.fst)
      (getElem?_pairEnds ((List.finRange n).map fun i => (Sum.inl (arc i) : _ ⊕ Fin k)) j r)
    rw [← List.getElem?_map, map_fst_pairEnds, List.getElem?_map, Option.map_map,
      Option.map_map] at h
    simpa [List.flatMap_map, List.map_flatMap, Function.comp_def] using h
  refine List.ext_getElem? fun p => ?_
  obtain ⟨j, r, rfl⟩ : ∃ (j : ℕ) (r : Bool), p = 2 * j + r.toNat :=
    ⟨p / 2, decide (p % 2 = 1), by
      rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h] <;> omega⟩
  rw [e]
  rcases lt_or_ge j n with hj | hj
  · rw [List.getElem?_eq_getElem (l := List.finRange n) (by simpa using hj), Option.map_some,
      List.getElem_finRange]
    exact D.getElem?_cutComponents (hmem ⟨j, hj⟩ r)
  · rw [List.getElem?_eq_none (l := List.finRange n) (by simpa using hj),
      List.getElem?_eq_none (by omega)]
    rfl

/-- **A word that presents a class is read with the names of the arcs and circles.** -/
theorem PresentsWord.exists_readWord {W : List (Slab RibbonCat.sig)} {x : CobordismClass g f}
    (h : PresentsWord (pairSigns f) (pairSigns g) W x) :
    ∃ (k : ℕ) (new : List (ArcIndex g f ⊕ Fin k))
      (acc : List (ℤ × (ArcIndex g f ⊕ Fin k) × (ArcIndex g f ⊕ Fin k))),
      readWord W (((List.finRange f).flatMap fun i => [Sum.inr i, Sum.inr i]).map Sum.inl) new =
        some (((List.finRange g).flatMap fun i => [Sum.inl i, Sum.inl i]).map Sum.inl,
          [], acc) := by
  obtain ⟨c, S, t, b, ht, hb, hS, hx⟩ :=
    PresentsHom.exists_isClassOf ⟨W, h.isPath, rfl, h⟩
  rw [FramedHom.Stacking.real_ofWord] at hS
  obtain ⟨n, D₀, hW, rfl, rfl⟩ := exists_slabWord_eq (t := t) (b := b) (ht ▸ hb ▸ h.isPath)
  obtain ⟨D, hl, htop, hbot, hD⟩ := QTangleDecomposition.exists_presents_of_isClassOf D₀
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c))) hW hb ht hS
  obtain ⟨B, M, hB, -⟩ := hx
  have hE := hB.hasStandardEnds
  have h0 := hE.cutComponents_eq hD true (n := g) Sum.inl
    (fun i r => by simp [endPlace, pairRank_eq]) (by
      rw [QTangleDecomposition.lineCut, if_pos rfl, D.cutSigns_zero, htop, ht])
  have h1 := hE.cutComponents_eq hD false (n := f) Sum.inr
    (fun i r => by simp [endPlace, pairRank_eq]) (by
      rw [QTangleDecomposition.lineCut, if_neg (by simp), D.cutSigns_length, hbot, hb])
  obtain ⟨new, acc, hread⟩ := D.exists_readWord_slabWord
  refine ⟨c, new, acc, ?_⟩
  have hword : D.slabWord = W := by
    rw [← hW, QTangleDecomposition.slabWord, QTangleDecomposition.slabWord, hl]
  rw [← hword, ← h0, ← h1]
  exact hread

end FiniteTypeFoundations

end

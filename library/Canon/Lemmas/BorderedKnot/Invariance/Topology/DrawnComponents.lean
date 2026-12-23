/-
A tangle drawn by the word of slabs of a marked sliced diagram has one closed curve.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.SlabWord
import Canon.Lemmas.BorderedKnot.StateSum.Knot
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BracketHeights
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.CircleWalk

/-!
# The closed curve of a drawn marked sliced diagram

Regular levels between the nodes cut a tangle that reads as the word of slabs of a marked sliced
diagram into windows with the rows of the diagram.  Its closed curves then follow the strands of
the diagram, which has one component, so there is one of them.

This file contains auxiliary lemmas only.

## Main results

* `BorderedKnot.exists_levels_of_isWordIn`: regular levels between the rows.
* `BorderedKnot.MarkedSlicedDiagram.eq_one_of_isMorseWord`: one closed curve.
-/

namespace BorderedKnot

open Diagram Diagram.Sliced Autonomous.WordCat TangleB
open Kontsevich (Level.cutPoint Level.cutPoints)
open Kontsevich.CutWalk (slabRow IsCutBy)

/-- The row of the slab of a directed row. -/
theorem slabRow_of_rowSlabs {s : List Elementary} {t b : List Bool}
    (hc : s.countP (fun e => e ≠ Elementary.id) = 1) (h : orientedRow s t b = true)
    {x : Slab RibbonCat.sig} (hx : rowSlabs s t b = [x]) : slabRow x = s := by
  obtain ⟨z, hz, hsrc, -, hp⟩ := exists_rowSlab hc h
  obtain rfl : x = z := by rw [hx] at hz; simpa using hz
  obtain ⟨q, hne, hs⟩ := StateSum.exists_eq_replicate hc
  set p := StateSum.turnAt s
  set e := StateSum.turnPiece s
  have hlen : b.length = p + e.ends false + q := by
    rw [(length_of_orientedRow h).2, hs]
    simp [simpleEnds, Elementary.ends, Nat.add_assoc]
  have hk : pieceKind s = e := by
    rw [hs, pieceKind]
    simp [List.find?_append, hne]
  have hi : pieceIndex s = p + 1 := by rw [pieceIndex]; rfl
  have hkind : Kontsevich.CutWalk.piece x.gen = e ∧ x.left.length = p := by
    rw [pieceOfRow, hk, hi] at hp
    obtain ⟨l, g, r⟩ := x
    cases g with
    | box g =>
      obtain ⟨g₁, g₂⟩ := g
      simp only [slabPiece, Piece.crossing, Prod.mk.injEq, Nat.add_right_cancel_iff] at hp
      exact ⟨by simpa [Kontsevich.CutWalk.piece] using hp.1, hp.2.1⟩
    | cup a =>
      simp only [slabPiece, Prod.mk.injEq, Nat.add_right_cancel_iff] at hp
      exact ⟨hp.1, hp.2.1⟩
    | cap a =>
      simp only [slabPiece, Prod.mk.injEq, Nat.add_right_cancel_iff] at hp
      exact ⟨hp.1, hp.2.1⟩
  have hq : x.right.length = q := by
    have h' := congrArg List.length hsrc
    have hd : x.gen.dom.length = e.ends false := by
      rw [← hkind.1, Kontsevich.CutWalk.ends_piece_false]
    simp [Slab.src, hkind.2, hd, hlen] at h'
    omega
  rw [slabRow, hkind.1, hkind.2, hq, hs]
  simp

variable {c : ℕ}

/-- Regular levels between the rows of a directed word that a window reads. -/
theorem exists_levels_of_isWordIn {T : TangleB 0 c} :
    ∀ {w : List (List Elementary)} {o : List (List Bool)} {hi : ℝ},
      (∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) → IsOrientation w o → w ≠ [] →
      0 < hi → hi ≤ T.height → T.IsWordIn 0 T.width 0 hi [] (slabsOf w o) →
      T.IsLevelWord 0 T.width hi ((o.headD []).map not) →
      ∃ z : ℕ → ℝ, z 0 = hi ∧ z w.length = 0 ∧ (∀ j < w.length, z (j + 1) < z j) ∧
        (∀ j < w.length, T.IsLevelWord 0 T.width (z j) ((o.getD j []).map not)) ∧
        ∀ j < w.length, ∃ ζ x, z (j + 1) < ζ ∧ ζ < z j ∧ T.IsLayerAt 0 T.width ζ x ∧
          (∀ y ∈ Set.Icc (z (j + 1)) (z j), y ≠ ζ → ∃ l, T.IsLevelWord 0 T.width y l) ∧
          layer w j = slabRow x
  | [], _, _, _, _, h, _, _, _, _ => absurd rfl h
  | _ :: _, [], _, _, h, _, _, _, _, _ => absurd h (by simp [IsOrientation])
  | _ :: _, [_], _, _, h, _, _, _, _, _ => absurd h (by simp [IsOrientation])
  | s :: w, t :: b :: o, hi, hc, h, _, hpos, hh, hW, hY => by
    obtain ⟨h₁, h₂⟩ := h
    have hcs := hc s List.mem_cons_self
    obtain ⟨x, hx, hsrc, -, -⟩ := exists_rowSlab hcs h₁
    have hrow : layer (s :: w) 0 = slabRow x := (slabRow_of_rowSlabs hcs h₁ hx).symm
    rw [slabsOf, hx] at hW
    rcases eq_or_ne w [] with rfl | hw
    · obtain ⟨ζ, e₁, e₂, e₃, e₄⟩ :=
        (show T.IsWordIn 0 T.width 0 hi [] [x] by
          simpa [slabsOf] using hW).exists_layer_of_singleton
      refine ⟨fun j => if j = 0 then hi else 0, rfl, rfl, fun j hj => ?_, fun j hj => ?_,
        fun j hj => ?_⟩ <;>
        obtain rfl : j = 0 := by simpa using hj
      · simpa using hpos
      · simpa using hY
      · exact ⟨ζ, x, by simpa using e₁, by simpa using e₂, e₃, by simpa using e₄, hrow⟩
    · obtain ⟨ζ, h1, h2, hlow, hupp⟩ := hW.exists_cut_snoc
      obtain ⟨Z, hZ⟩ := hupp.exists_isLevelWord_left h2.le
      have hp := hupp.isPath h2.le h1.le hh hZ hY
      have hZb : Z = b.map not := hp.1.trans hsrc
      obtain ⟨z, hz0, hzn, hlt, hlev, hwin⟩ := exists_levels_of_isWordIn
        (fun r hr => hc r (List.mem_cons_of_mem _ hr)) h₂ hw h1 (h2.le.trans hh) hlow
        (by simpa [← hZb] using hZ)
      obtain ⟨ζ', e₁, e₂, e₃, e₄⟩ := hupp.exists_layer_of_singleton
      refine ⟨fun j => Nat.casesOn j hi z, rfl, hzn, fun j hj => ?_, fun j hj => ?_,
        fun j hj => ?_⟩
      · rcases j with _ | j
        · show z 0 < hi
          rwa [hz0]
        · exact hlt j (Nat.lt_of_succ_lt_succ hj)
      · rcases j with _ | j
        · exact hY
        · simpa using hlev j (Nat.lt_of_succ_lt_succ hj)
      · rcases j with _ | j
        · refine ⟨ζ', x, ?_, e₂, e₃, ?_, hrow⟩
          · show z 0 < ζ'
            rwa [hz0]
          · intro y hy
            exact e₄ y (by simpa [hz0] using hy)
        · simpa [layer] using hwin j (Nat.lt_of_succ_lt_succ hj)

/-- The strand through an entrance meets every entrance that follows it. -/
theorem iterate_next_mem_orbit {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) : ∀ i, (Sliced.next w)^[i] g ∈ orbit w g
  | 0 => (hg.orbit_closed hw).2.2.2.2
  | i + 1 => by
    obtain ⟨-, -, -, hclose, hself⟩ := hg.orbit_closed hw
    rw [Function.iterate_succ_apply']
    obtain ⟨n, hn, hz⟩ := List.mem_iff_getElem.1 (iterate_next_mem_orbit hw hg i)
    rw [← hz]
    by_cases hn' : n + 1 < (orbit w g).length
    · obtain ⟨m, -, -, heq, -, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
      have horb : orbit w g = List.iterate (Sliced.next w) g m := heq
      have e : Sliced.next w (orbit w g)[n] = (orbit w g)[n + 1] := by
        simp only [horb, List.getElem_iterate, Function.iterate_succ_apply']
      exact e ▸ List.getElem_mem hn'
    · rw [List.getLast?_eq_getElem?, show (orbit w g).length - 1 = n by omega,
        List.getElem?_eq_getElem hn, Option.map_some, Option.some.injEq] at hclose
      rwa [hclose]

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- **A drawn diagram of a knot has one closed curve.** -/
theorem eq_one_of_isMorseWord {T : TangleB 0 c} (hW : T.IsMorseWord D.slabWord) : c = 1 := by
  have hd := D.isRowDiagram
  have htop : T.topWord = [] := TangleB.faceWord_of_no_arcs _ true
  obtain ⟨z, hz0, hzn, hlt, hlev, hwin⟩ := exists_levels_of_isWordIn (T := T) hd.one_turn
    hd.oriented hd.ne_nil T.height_pos le_rfl hW
    (by rw [D.dir_boundary.1, List.map_nil, ← htop]; exact hW.isLevelWord_topWord)
  have hlen : ∀ j < D.word.length,
      (D.dir.getD j []).length = simpleEnds (layer D.word j) true := fun j hj =>
    (length_of_orientedRow (StateSum.IsOrientation.orientedRow_layer hd.oriented hj)).1
  have hC : IsCutBy T z D.word D.dir :=
    ⟨hlt, fun p hp => by
      rw [hz0, hzn]
      rcases hp with hp | hp
      · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
        exact i.elim0
      · obtain ⟨κ, t, rfl⟩ := by simpa [Set.mem_iUnion] using hp
        exact TangleB.height_circle_mem_Ioo T κ t, hlev, hlen, fun j hj => Or.inr (hwin j hj)⟩
  obtain ⟨walk, hne, -, hwalk, hperm, -⟩ := hC.exists_walk
  have hpts : ∀ {j a : ℕ}, (j, a) ∈ Level.cutPoints D.dir D.word.length →
      j < D.word.length ∧ a < simpleEnds (layer D.word j) true := by
    intro j a h
    simp only [Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq] at h
    obtain ⟨j', hj', a', ha', rfl, rfl⟩ := h
    exact ⟨hj', hlen j' hj' ▸ ha'⟩
  have hentry : ∀ κ, ∃ g : StateSum.Entering D.word D.dir,
      (orbit D.word g.1).map Level.cutPoint = walk κ := by
    intro κ
    obtain ⟨g, hal, hg⟩ := hwalk κ
    have hp : Level.cutPoint g ∈ Level.cutPoints D.dir D.word.length := by
      have hne' : orbit D.word g ≠ [] := fun e => hne κ (by rw [← hg, e, List.map_nil])
      have hhead : g ∈ orbit D.word g := by
        unfold orbit at hne' ⊢
        cases hN : numEnds D.word with
        | zero => simp [hN, orbitAux] at hne'
        | succ n => simp [orbitAux]
      refine hperm.mem_iff.1 (List.mem_flatten.2 ⟨walk κ, List.mem_ofFn.2 ⟨κ, rfl⟩, ?_⟩)
      rw [← hg]
      exact List.mem_map_of_mem hhead
    obtain ⟨j, side, a⟩ := g
    refine ⟨⟨(j, side, a), ?_, hal⟩, hg⟩
    cases side
    · obtain ⟨hj, ha⟩ := hpts (j := j + 1) (a := a) hp
      rwa [IsEnd, simpleEnds_layer_succ hd.sliced hj]
    · exact (hpts (j := j) (a := a) hp).2
  choose g hg using hentry
  have hnd : (List.ofFn walk).flatten.Nodup := by
    refine hperm.nodup_iff.2 (List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩)
    · exact List.nodup_range.map (fun _ _ e => (Prod.mk.injEq .. ▸ e).2)
    · refine List.pairwise_lt_range.imp fun {j j'} hjj x hx hx' => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a', -, e⟩ := List.mem_map.1 hx'
      exact hjj.ne (congrArg Prod.fst e).symm
  have hle : ∀ κ κ' : Fin c, κ = κ' := by
    intro κ κ'
    by_contra hκ
    obtain ⟨i, hi⟩ := (StateSum.IsRowDiagram.sameCycle_of_leaders hd
      (le_of_eq D.oneComponent) (g κ) (g κ')).exists_nat_pow_eq
    have hi' : (Sliced.next D.word)^[i] (g κ).1 = (g κ').1 := by
      rw [← hi, Equiv.Perm.coe_pow, StateSum.stepPerm_iterate_val,
        show StateSum.stepEnd D.word D.dir ∅ = Sliced.next D.word from
          funext fun z => StateSum.stepEnd_empty z]
    have h₁ : Level.cutPoint (g κ').1 ∈ walk κ := by
      rw [← hg κ, ← hi']
      exact List.mem_map_of_mem (iterate_next_mem_orbit hd.sliced (g κ).2.1 i)
    have h₂ : Level.cutPoint (g κ').1 ∈ walk κ' := by
      rw [← hg κ']
      exact List.mem_map_of_mem (iterate_next_mem_orbit hd.sliced (g κ').2.1 0)
    have hdis := List.pairwise_iff_getElem.1 (List.nodup_flatten.1 hnd).2
    rcases lt_or_gt_of_ne (fun e => hκ (Fin.ext e) : (κ : ℕ) ≠ κ') with h | h
    · exact hdis κ κ' (by simp) (by simp) h (by simpa using h₁) (by simpa using h₂)
    · exact hdis κ' κ (by simp) (by simp) h (by simpa using h₂) (by simpa using h₁)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hn := List.length_pos_iff.2 hd.ne_nil
    obtain ⟨q, hs⟩ := hd.shape (j := D.word.length - 1) (by omega)
    have hbot := hs.bottom
    rw [show D.word.length - 1 + 1 = D.word.length by omega] at hbot
    have hend : simpleEnds (layer D.word D.word.length) true = 0 := by
      simp [layer, List.getD_eq_getElem?_getD, simpleEnds]
    rw [hend] at hbot
    have hmem : (D.word.length - 1, 0) ∈ Level.cutPoints D.dir D.word.length := by
      simp only [Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map,
        Prod.mk.injEq]
      refine ⟨_, by omega, 0, ?_, rfl, rfl⟩
      rw [hlen _ (by omega), hs.top]
      have hne' := hs.ne_id
      revert hne' hbot
      generalize StateSum.turnPiece (layer D.word (D.word.length - 1)) = e
      cases e <;> simp [Elementary.ends]
      omega
    have := hperm.symm.subset hmem
    simp at this
  rcases c with _ | _ | c
  · exact absurd rfl hc0
  · rfl
  · exact absurd (hle ⟨0, by omega⟩ ⟨1, by omega⟩) (by simp)

end MarkedSlicedDiagram

end BorderedKnot

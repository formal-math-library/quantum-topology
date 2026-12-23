import Canon.Lemmas.Kontsevich.Combinatorial.DiagramCaps

/-!
# Minima and maxima of the components of a parenthesised diagram

Each component of a decomposed parenthesised diagram of a link has as many minima as maxima.

## Main results

* `Kontsevich.ParenthesizedDiagram.countP_cup_eq_numMaxima`.
-/

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- **A component has as many minima as maxima.** -/
theorem countP_cup_eq_numMaxima (c : Fin k) :
    (List.finRange D.levels.length).countP (fun j =>
      match D.levels[j] with
      | .cup _ i => decide (((j : ℕ), i) ∈ D.walk c)
      | _ => false) = D.numMaxima c := by
  classical
  choose p hp using fun c : Fin k =>
    show ∃ s : D.Strand, D.componentOf s = c from
      ⟨(D.strandsAlong c).head (by simp [strandsAlong, D.walk_ne_nil c]),
        (D.mem_strandsAlong_iff _ _).1 (List.head_mem _)⟩
  set hf := D.isBase_pairBelow p hp with hhf
  let e : Fin D.maxima → Fin D.maxima := fun m =>
    StrandChord.Plat.slot (D.platPerm (StrandChord.Plat.even m))
  have he : ∀ m, StrandChord.Plat.even (e m) = D.platPerm (StrandChord.Plat.even m) := fun m =>
    StrandChord.Plat.even_slot_apply_even hf.parity m
  have hinj : Function.Injective e := fun a b h =>
    StrandChord.Plat.even_injective (D.platPerm.injective (by rw [← he, ← he, h]))
  let P : ℕ → Bool := fun j => match D.levels[j]? with
    | some (.cup _ i) => decide ((j, i) ∈ D.walk c)
    | _ => false
  have key : ∀ J ≤ D.levels.length, (List.range J).countP P =
      (Finset.univ.filter fun m : Fin D.maxima =>
        hf.comp (StrandChord.Plat.even (e m)) = c ∧ m.val < D.dead J).card := by
    intro J
    induction J with
    | zero =>
      intro _
      rw [List.range_zero, List.countP_nil, eq_comm, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro m _ hm
      have := hm.2
      simp [dead, Level.Shape.deadAt_zero] at this
    | succ J ih =>
      intro hJ
      have hJ' : J < D.levels.length := hJ
      have hw := Level.Shape.cutWidth_eq hJ'
      have hd : D.dead (J + 1) = D.levels[J].deadBelow (D.dead J) :=
        Level.Shape.deadAt_succ D.levels 0 J hJ'
      have hfit := D.chained.fits hJ
      change 2 * D.dead (J + 1) + _ ≤ 2 * D.maxima at hfit
      rw [List.range_succ, List.countP_append, ih hJ'.le, List.countP_singleton]
      have hPJ : P J = match D.levels[J] with
          | .cup _ i => decide ((J, i) ∈ D.walk c)
          | _ => false := by
        simp only [P, List.getElem?_eq_getElem hJ']
        cases D.levels[J] <;> rfl
      cases hl : D.levels[J] with
      | @cup t i hq =>
        rw [hl] at hw hd
        obtain ⟨e1, -⟩ := Level.Shape.width_cup t i hq
        simp only [Level.Shape.deadBelow] at hd
        obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (J, i) :=
          ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hJ', by simp only; omega⟩⟩, rfl⟩
        obtain ⟨⟨y, hy, hye⟩, -⟩ := D.edge_cupEnd (s := s) (by rw [hs]; exact hJ')
          (by simp only [hs, hl]; exact Or.inl rfl)
        obtain ⟨m, hm, hcomp⟩ : ∃ m : Fin D.maxima, m.val = D.dead J ∧
            hf.comp (StrandChord.Plat.even (e m)) = D.componentOf s := by
          refine ⟨D.pairBelow s, ?_, ?_⟩
          · rw [pairBelow, hye, Equiv.symm_apply_apply, StrandChord.Plat.val_slot]
            simp only [hs] at hy
            split_ifs at hy <;> omega
          · obtain ⟨z, hz⟩ := D.exists_edge_eq (D.platPerm (StrandChord.Plat.even (D.pairBelow s)))
            rw [he, ← hz, D.comp_edge p hp]
            refine D.componentOf_eq_of_pairBelow_eq ?_
            rw [pairBelow, hz, Equiv.symm_apply_apply, StrandChord.Plat.slot_even]
        have hset : (Finset.univ.filter fun b : Fin D.maxima =>
            hf.comp (StrandChord.Plat.even (e b)) = c ∧ b.val < D.dead (J + 1)) =
            (Finset.univ.filter fun b : Fin D.maxima =>
              hf.comp (StrandChord.Plat.even (e b)) = c ∧ b.val < D.dead J) ∪
            if D.componentOf s = c then {m} else ∅ := by
          ext b
          by_cases hb : b = m
          · subst hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcomp]
            split_ifs with h
            · (simp [h]; omega)
            · simp [h]
          · have : b.val ≠ D.dead J := fun h => hb (Fin.ext (by omega))
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            split_ifs <;> simp [hb] <;> omega
        have hmem : decide ((J, i) ∈ D.walk c) = decide (D.componentOf s = c) := by
          rw [← hs]
          exact decide_eq_decide.2 (D.componentOf_eq_iff _ _).symm
        rw [hset, hPJ, hl]
        simp only [hmem, decide_eq_true_eq]
        split_ifs with h
        · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
          rw [Finset.disjoint_singleton_right]
          simp [hm]
        · simp
      | @cap t i hq =>
        rw [hl] at hd
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, hd]
      | @crossing pos t i hq =>
        rw [hl] at hd
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, hd]
      | @move rev t i A B C hq =>
        rw [hl] at hd
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, hd]
  calc (List.finRange D.levels.length).countP _
      = (List.range D.levels.length).countP P := by
        rw [← List.map_coe_finRange_eq_range, List.countP_map]
        refine List.countP_congr fun j _ => ?_
        simp only [Function.comp_apply, P, List.getElem?_eq_getElem j.isLt, Fin.getElem_fin]
        cases D.levels[(j : ℕ)] <;> simp
    _ = (Finset.univ.filter fun m : Fin D.maxima =>
          hf.comp (StrandChord.Plat.even (e m)) = c).card := by
        rw [key _ le_rfl, D.dead_length]
        exact congrArg Finset.card (Finset.filter_congr fun m _ =>
          and_iff_left m.isLt)
    _ = (Finset.univ.filter fun b : Fin D.maxima =>
          hf.comp (StrandChord.Plat.even b) = c).card :=
        Finset.card_equiv (Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj))
          (fun m => by simp)
    _ = D.numMaxima c := by
        rw [card_comp_even_eq_period hf c, D.numMaxima_eq_period p hp c]

end Kontsevich.ParenthesizedDiagram

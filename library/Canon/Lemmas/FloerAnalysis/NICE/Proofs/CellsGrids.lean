/-
The grids of the rectangles and folded rectangles of a nice pair, and their cells.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDiscCircle
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CellsFaceDisc

/-!
# Grids from developed rectangles

A developed rectangle of squares is a grid, and so is the image of a rectangle of a double cover
that the deck transformation turns by a half turn.  Cells of a grid that are not marked are discs
with cell maps, as an unmarked region of a nice pair is a closed disc.

## Main results

* `FloerAnalysis.Cells.CurvePair.isGrid_of_rectangle`,
  `FloerAnalysis.Cells.CurvePair.isGrid_of_doubleCover`: the grids.
* `FloerAnalysis.Cells.CurvePair.IsGrid.exists_cells`: the cells.
-/

noncomputable section

open Set Metric Topology

namespace FloerAnalysis.Cells.CurvePair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d}

/-- A developed rectangle is a grid. -/
theorem isGrid_of_rectangle {h : P.Dart} {L n : ℕ} (hR : DartMap.Rectangle P.dartMap h L n) :
    P.IsGrid (P.dartMap.pos h) L n False where
  width_pos := hR.width_pos
  height_pos := hR.height_pos
  east := hR.east_pos
  north j _ s _ := (P.dartMap.pos_succ_right h j s).symm
  injective := hR.injective
  of_rot_rot j j' s s' hj hj' hs hs' e := absurd e (hR.pos_ne_rot_rot j j' s s' hj hj' hs hs')
  opposite ht := ht.elim

/-- A rectangle of a double cover that the half turn folds is a folded grid of the diagram. -/
theorem isGrid_of_doubleCover {h : P.Dart} {c : P.Dart → ZMod 2}
    {hc : ∀ k, c (P.dartMap.flip k) = c k} {L n : ℕ}
    (hR : DartMap.Rectangle (P.dartMap.doubleCover c hc) (h, 0) L n)
    (hfold : ∀ j ≤ L, ∀ s ≤ n, (P.dartMap.doubleCover c hc).pos (h, 1) j s =
      (P.dartMap.doubleCover c hc).rot ((P.dartMap.doubleCover c hc).rot
        ((P.dartMap.doubleCover c hc).pos (h, 0) (L - j) (n - s)))) :
    P.IsGrid (P.dartMap.pos h) L n True := by
  set M' := P.dartMap.doubleCover c hc
  have hfst : ∀ r j s, (M'.pos (h, r) j s).1 = P.dartMap.pos h j s := fun r j s =>
    DartMap.fst_doubleCover_pos _ _ _ (h, r) j s
  have hsheet : ∀ j s, M'.pos (h, 1) j s = ((M'.pos (h, 0) j s).1, (M'.pos (h, 0) j s).2 + 1) :=
    fun j s => by simpa using DartMap.doubleCover_pos_add P.dartMap c hc (h, 0) 1 j s
  have hcases : ∀ {a b : P.Dart × ZMod 2}, a.1 = b.1 → a = b ∨ (a.1, a.2 + 1) = b := by
    rintro ⟨a, r⟩ ⟨b, t⟩ (rfl : a = b)
    have : ∀ r t : ZMod 2, r = t ∨ r + 1 = t := by decide
    rcases this r t with rfl | e
    exacts [Or.inl rfl, Or.inr (congrArg (Prod.mk a) e)]
  refine ⟨hR.width_pos, hR.height_pos, fun j hj s hs => ?_, fun j _ s _ => ?_, ?_, ?_,
    fun _ j hj s hs => ?_⟩
  · rw [← hfst 0 j s, ← hfst 0 (j + 1) s]
    exact congrArg Prod.fst (hR.east_pos j hj s hs)
  · exact (DartMap.pos_succ_right _ _ _ _).symm
  · intro j j' s s' hj hj' hs hs' e
    rcases hcases (a := M'.pos (h, 0) j s) (b := M'.pos (h, 0) j' s') (by rw [hfst, hfst, e])
      with e' | e'
    · exact hR.injective _ _ _ _ hj hj' hs hs' e'
    · rw [← hsheet, hfold j hj s hs] at e'
      exact absurd e'.symm
        (hR.pos_ne_rot_rot _ _ _ _ hj' (Nat.sub_le _ _) hs' (Nat.sub_le _ _))
  · intro j j' s s' hj hj' hs hs' e
    rcases hcases (a := M'.rot (M'.rot (M'.pos (h, 0) j' s'))) (b := M'.pos (h, 0) j s)
      (by
        show P.dartMap.rot (P.dartMap.rot (M'.pos (h, 0) j' s').1) = _
        rw [hfst, hfst, e]) with e' | e'
    · exact absurd e'.symm (hR.pos_ne_rot_rot _ _ _ _ hj hj' hs hs')
    · have e1 : M'.pos (h, 0) j s = M'.rot (M'.rot (M'.pos (h, 1) j' s')) := by
        rw [← e', hsheet]; rfl
      rw [hfold j' hj' s' hs', M'.rot_four] at e1
      obtain ⟨h1, h2⟩ := hR.injective _ _ _ _ hj (Nat.sub_le _ _) hs (Nat.sub_le _ _) e1
      exact ⟨trivial, by omega, by omega⟩
  · have e := hfold (L - j) (Nat.sub_le _ _) (n - s) (Nat.sub_le _ _)
    rw [show L - (L - j) = j by omega, show n - (n - s) = s by omega] at e
    have e' := congrArg Prod.fst e
    rw [hfst] at e'
    rw [e']
    show P.dartMap.rot (P.dartMap.rot (M'.pos (h, 0) j s).1) = _
    rw [hfst]

/-- A function that lifts to the indicator of a rectangle of a double cover is the indicator of
the developed rectangle below. -/
theorem eq_indicator_of_doubleCover {h : P.Dart} {L n : ℕ} {c : P.Dart → ZMod 2}
    {hc : ∀ k, c (P.dartMap.flip k) = c k} {g : P.Dart → ℤ}
    (hg : ∀ a, g a.1 = (P.dartMap.doubleCover c hc).indicator (h, 0) L n a) :
    g = P.dartMap.indicator h L n := by
  set N := P.dartMap.doubleCover c hc with hN
  have hfst : ∀ r j s, (N.pos (h, r) j s).1 = P.dartMap.pos h j s :=
    fun r j s => P.dartMap.fst_doubleCover_pos c hc _ j s
  funext k
  rw [DartMap.indicator]
  split_ifs with hk
  · obtain ⟨j, hj, s, hs, rfl | rfl | rfl | rfl⟩ := hk <;> rw [← hfst 0]
    · exact (hg _).trans (if_pos ⟨j, hj, s, hs, Or.inl rfl⟩)
    · exact (hg (N.rot _)).trans (if_pos ⟨j, hj, s, hs, Or.inr (Or.inl rfl)⟩)
    · exact (hg (N.rot (N.rot _))).trans
        (if_pos ⟨j, hj, s, hs, Or.inr (Or.inr (Or.inl rfl))⟩)
    · exact (hg (N.rot (N.rot (N.rot _)))).trans
        (if_pos ⟨j, hj, s, hs, Or.inr (Or.inr (Or.inr rfl))⟩)
  · refine (hg (k, 0)).trans (if_neg ?_)
    rintro ⟨j, hj, s, hs, e⟩
    refine hk ⟨j, hj, s, hs, ?_⟩
    simpa only [hN, DartMap.doubleCover_rot, DartMap.fst_doubleCover_pos] using
      e.imp (congrArg Prod.fst) (Or.imp (congrArg Prod.fst)
        (Or.imp (congrArg Prod.fst) (congrArg Prod.fst)))

variable {a : ℕ → ℕ → P.Dart} {L n : ℕ} {turn : Prop}

/-- The unmarked cells of a grid of a nice pair are discs and have cell maps. -/
theorem IsGrid.exists_cells [CompactSpace S] [PreconnectedSpace S] {W : Set S}
    (hA : P.IsGrid a L n turn) (hn : P.IsNice W)
    (hm : ∀ j < L, ∀ s < n, ¬ P.IsMarked W (a j s)) :
    (∀ j < L, ∀ s < n, Nonempty (P.cornerRegion (a j s) ≃ₜ ball (0 : ℂ) 1)) ∧
      ∀ j < L, ∀ s < n, ∃ Q, P.IsCellMap (a j s) Q := by
  refine ⟨fun j hj s hs => ?_, fun j hj s hs => ?_⟩
  · obtain ⟨-, -, -, hR, -⟩ := hn.pow_next_iff (hm j hj s hs)
    exact hR
  obtain ⟨m, hm24, hper, hinj⟩ := hA.orbit hj hs
  have hm0 : 0 < m := by omega
  have hmod : ∀ k : ℕ, (⇑P.dartMap.next)^[k % m] (a j s) = (⇑P.dartMap.next)^[k] (a j s) :=
    fun k => by
      conv_rhs => rw [← Nat.mod_add_div k m, Function.iterate_add_apply,
        (hper (m * (k / m))).2 (dvd_mul_right _ _)]
  have hiter : ∀ b ∈ P.face (a j s), ∃ k < m, (⇑P.dartMap.next)^[k] (a j s) = b := by
    intro b hb
    obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hb
    rw [Equiv.Perm.coe_pow] at hk
    exact ⟨k % m, Nat.mod_lt _ hm0, (hmod k).trans hk⟩
  have hface : (P.face (a j s)).InjOn Prod.fst := by
    intro b hb b' hb' e
    obtain ⟨k, hk, rfl⟩ := hiter b hb
    obtain ⟨k', hk', rfl⟩ := hiter b' hb'
    rw [hinj k hk k' hk' e]
  obtain ⟨-, -, -, hR, -⟩ := hn.pow_next_iff (hm j hj s hs)
  obtain ⟨Φ, hΦc, hΦi, hball, hclosed, hsphere⟩ := exists_faceDisc hR hface
  refine P.exists_isCellMap hm24 hper hinj hΦc hΦi hball hclosed fun k t ht => ?_
  rw [hsphere]
  refine mem_iUnion₂.2 ⟨_, ?_, mem_image_of_mem _ ht⟩
  show P.dartMap.next.SameCycle (a j s) ((⇑P.dartMap.next)^[k] (a j s))
  rw [← Equiv.Perm.coe_pow]
  exact ⟨k, by simp⟩

end FloerAnalysis.Cells.CurvePair

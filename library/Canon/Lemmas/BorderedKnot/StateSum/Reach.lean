/-
In a row diagram without crossingless components every strand meets a crossing.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Follow

/-!
# Strands of a row diagram

Following an oriented diagram keeps the direction, and every cycle of the walk passes a maximum,
so every component is that of a leader.  If every leader's strand meets a crossing, so does every
strand.

## Main results

* `BorderedKnot.StateSum.IsRowDiagram.along_next`: the direction is kept.
* `BorderedKnot.StateSum.IsRowDiagram.exists_leader`: every strand is that of a leader.
* `BorderedKnot.StateSum.IsRowDiagram.reach_of_leaders`: every strand meets a crossing.
-/

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced Function

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- A walk without smoothing is the strand. -/
theorem stepEnd_empty (g : ℕ × Bool × ℕ) : stepEnd w o ∅ g = Sliced.next w g := by
  rw [stepEnd, flipEnd_of_not _ (by simp)]

/-- Seen from the neighbouring row an end has the other direction. -/
theorem along_cross {g : ℕ × Bool × ℕ} (hg : Sliced.isOuter w g = false) :
    along o (Sliced.cross g) = !along o g := by
  obtain ⟨j, side, a⟩ := g
  cases side
  · simp [along, Sliced.cross]
  · have hj : j ≠ 0 := by simpa [isOuter] using hg
    simp [along, Sliced.cross, show j - 1 + 1 = j by omega]

/-- **Following a strand keeps its direction.** -/
theorem IsRowDiagram.along_next (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    along o (Sliced.next w g) = along o g := by
  cases h : along o g
  · by_contra hne
    rw [Bool.not_eq_false] at hne
    obtain ⟨g', hg'⟩ := (stepPerm hd ∅).surjective ⟨_, hg.next hd.sliced, hne⟩
    have h₁ : Sliced.next w g'.1 = Sliced.next w g := by
      rw [← stepEnd_empty (o := o), ← stepPerm_val hd, hg']
    have := g'.2.2
    rw [g'.2.1.next_inj hd.sliced hg h₁, h] at this
    simp at this
  · exact (IsEntering.next hd (show IsEntering w o g from ⟨hg, h⟩)).2

/-- An end is entered in the direction opposite to that at the other end of its strand. -/
theorem IsRowDiagram.along_exit (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    along o (exit w g) = !along o g := by
  have h := along_cross (o := o) (hg.exit.isOuter hd.sliced)
  rw [← hd.along_next hg, Sliced.next, h, Bool.not_not]

/-- The strand from `z` meets a crossing. -/
def Reaches (w : List (List Elementary)) (z : ℕ × Bool × ℕ) : Prop :=
  ∃ n, isCrossEnd w ((Sliced.next w)^[n] z) = true

/-- A strand meets a crossing from everywhere along it. -/
theorem Reaches.iterate (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ} (hz : IsEnd w z) (i : ℕ)
    (h : Reaches w z) : Reaches w ((Sliced.next w)^[i] z) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨p, hp, -, hper⟩ := hz.exists_period hw
  have hmul : (Sliced.next w)^[p * i] z = z := by
    rw [iterate_mul]
    exact iterate_fixed hper i
  refine ⟨n + (p * i - i), ?_⟩
  have hle : i ≤ p * i := Nat.le_mul_of_pos_left i hp
  rwa [iterate_add_apply, ← iterate_add_apply _ (p * i - i) i, Nat.sub_add_cancel hle, hmul]

/-- A strand meets a crossing in both directions. -/
theorem Reaches.exit (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ} (hz : IsEnd w z)
    (h : Reaches w z) : Reaches w (Sliced.exit w z) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨p, hp, -, hper⟩ := hz.exists_period hw
  set m := p * (n + 1) with hm
  have hmul : (Sliced.next w)^[m] z = z := by
    rw [hm, iterate_mul]
    exact iterate_fixed hper _
  have hle : n + 1 ≤ m := Nat.le_mul_of_pos_left _ hp
  refine ⟨m - n, ?_⟩
  have h₁ : Sliced.cross ((Sliced.next w)^[m + 1] z) = Sliced.exit w z := by
    rw [iterate_succ_apply', hmul]
    exact hz.exit.cross_cross hw
  rw [← h₁, hz.iterate_next_cross_iterate_next hw (m + 1) (m - n) (by omega),
    show m + 1 - (m - n) = n + 1 by omega, iterate_succ_apply',
    (hz.iterate_next hw n).isCrossEnd_cross_next hw]
  exact hn

/-- The leaders found so far stay leaders. -/
theorem mem_leadersAux (gs : List (ℕ × Bool × ℕ)) : ∀ (acc : List (ℕ × Bool × ℕ)),
    ∀ g ∈ acc, g ∈ leadersAux w gs acc := by
  induction gs with
  | nil => exact fun acc g hg => hg
  | cons g₀ gs ih =>
    intro acc g hg
    rw [leadersAux]
    split_ifs
    · exact ih _ _ hg
    · exact ih _ _ (List.mem_append_left _ hg)

/-- Every listed end lies on the strand of a leader. -/
theorem exists_mem_leadersAux (gs : List (ℕ × Bool × ℕ)) : ∀ (acc : List (ℕ × Bool × ℕ)),
    (∀ g ∈ gs, onOrbit w g g = true) → ∀ g ∈ gs, ∃ g' ∈ leadersAux w gs acc,
      onOrbit w g' g = true := by
  induction gs with
  | nil => simp
  | cons g₀ gs ih =>
    intro acc hself g hg
    have hrest : ∀ g ∈ gs, onOrbit w g g = true := fun g hg =>
      hself g (List.mem_cons_of_mem _ hg)
    rw [leadersAux]
    rcases List.mem_cons.1 hg with rfl | hg
    · split_ifs with h
      · obtain ⟨g', hg', h'⟩ := List.any_eq_true.1 h
        exact ⟨g', mem_leadersAux _ _ _ hg', h'⟩
      · exact ⟨g, mem_leadersAux _ _ _ (List.mem_append_right _ (List.mem_singleton_self g)),
          hself g (List.mem_cons_self ..)⟩
    · split_ifs
      · exact ih _ hrest g hg
      · exact ih _ hrest g hg

/-- A leader is an end of a piece. -/
theorem isEnd_of_mem_leaders {g : ℕ × Bool × ℕ} (hg : g ∈ leaders w) : IsEnd w g := by
  have key : ∀ (gs acc : List (ℕ × Bool × ℕ)), g ∈ leadersAux w gs acc → g ∈ acc ∨ g ∈ gs := by
    intro gs
    induction gs with
    | nil => exact fun acc h => Or.inl h
    | cons g₀ gs ih =>
      intro acc h
      rw [leadersAux] at h
      split_ifs at h
      · exact (ih _ h).imp_right (List.mem_cons_of_mem _)
      · rcases ih _ h with h₁ | h₁
        · rcases List.mem_append.1 h₁ with h₂ | h₂
          · exact Or.inl h₂
          · exact Or.inr (List.mem_singleton.1 h₂ ▸ List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h₁)
  rcases key _ _ hg with h | h
  · simp at h
  · exact mem_allEnds_iff_isEnd.1 (List.mem_of_mem_filter h)

/-- A strand that enters and leaves a row from below passes a maximum. -/
theorem IsRowDiagram.exists_maxEnd (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEnd w g)
    (h₁ : g.2.1 = false) (h₂ : (exit w g).2.1 = false) :
    ∃ gl, IsEnd w gl ∧ isMaxEnd w gl = true ∧ (gl = g ∨ gl = exit w g) ∧
      exit w gl = (gl.1, false, gl.2.2 + 1) := by
  obtain ⟨j, side, a⟩ := g
  obtain rfl : side = false := h₁
  obtain ⟨q, h⟩ := hd.shape (lt_length_of_lt_simpleEnds hg)
  set p := turnAt (layer w j)
  set e := turnPiece (layer w j)
  have hbot : simpleEnds (layer w j) false = p + e.ends false + q := h.bottom_eq.trans h.bottom
  have ha : a < p + e.ends false + q := hbot ▸ (hg : a < simpleEnds (layer w j) false)
  have hin : p ≤ a ∧ a < p + e.ends false := by
    by_contra hne
    rcases lt_or_ge a p with hap | hap
    · rw [(h.exit_side.1 a hap).2] at h₂
      simp at h₂
    · obtain ⟨i, rfl⟩ : ∃ i, a = p + e.ends false + i := ⟨a - (p + e.ends false), by omega⟩
      rw [(h.exit_side.2 i (by omega)).2] at h₂
      simp at h₂
  obtain ⟨i, rfl⟩ : ∃ i, a = p + i := ⟨a - p, by omega⟩
  rw [h.exit_turn (show i < e.ends false by omega)] at h₂
  have hmax : e = Elementary.max := by
    have hne := h.ne_id
    clear_value e
    cases e <;> simp [Elementary.through, Elementary.ends] at h₂ hne hin ⊢
  have hi : i < 2 := by
    rw [hmax] at hin
    simp [Elementary.ends] at hin
    omega
  have hleft := h.exit_turn (side := false) (a := 0) (by rw [hmax]; simp [Elementary.ends])
  refine ⟨(j, false, p), ?_, ?_, ?_, ?_⟩
  · show p < simpleEnds (layer w j) false
    omega
  · have := pieceAt_eq w j _ _ e h.row false 0 (by rw [hmax]; simp [Elementary.ends])
    rw [simpleEnds_replicate, Nat.add_zero] at this
    rw [isMaxEnd, this, hmax]
    rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [h.exit_turn (show 1 < e.ends false by omega), hmax]
      simp [Elementary.through]
  · rw [Nat.add_zero] at hleft
    rw [hleft, hmax]
    simp [Elementary.through]

/-- A strand followed back leads from its other ends to that of any of its ends. -/
theorem exists_iterate_exit (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ} (hz : IsEnd w z) (n : ℕ) :
    ∃ m, (Sliced.next w)^[m] (exit w z) = exit w ((Sliced.next w)^[n] z) := by
  set y := exit w ((Sliced.next w)^[n] z) with hy
  have hye : IsEnd w y := (hz.iterate_next hw n).exit
  have h₁ : Sliced.cross ((Sliced.next w)^[n + 1] z) = y := by
    rw [iterate_succ_apply']
    exact hye.cross_cross hw
  have h₂ : (Sliced.next w)^[n] y = exit w z := by
    rw [← h₁, hz.iterate_next_cross_iterate_next hw (n + 1) n (by omega), Nat.add_sub_cancel_left,
      iterate_one]
    exact hz.exit.cross_cross hw
  obtain ⟨p, hp, -, hper⟩ := hye.exists_period hw
  refine ⟨p * n - n, ?_⟩
  rw [← h₂, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hp), iterate_mul]
  exact iterate_fixed hper n

/-- **Every strand is that of a leader**, followed in one of the two directions. -/
theorem IsRowDiagram.exists_leader (hd : IsRowDiagram w o) (g : ℕ × Bool × ℕ)
    (hg : IsEntering w o g) : ∃ g' ∈ leaders w, ∃ n,
      (Sliced.next w)^[n] g' = g ∨ (Sliced.next w)^[n] g' = exit w g := by
  classical
  have hw := hd.sliced
  set f := stepPerm hd ∅ with hf
  set g₀ : Entering w o := ⟨g, hg⟩
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun h => f.SameCycle g₀ h) (fun h => levelOf h.1)
    ⟨g₀, by simp [Equiv.Perm.SameCycle.refl]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh hmin
  -- the lowest point lies on a maximum
  obtain ⟨z, hz, hz₁, hz₂⟩ : ∃ z : Entering w o, f.SameCycle g₀ z ∧ z.1.2.1 = false ∧
      (exit w z.1).2.1 = false := by
    cases hside : h.1.2.1
    · refine ⟨h, hh, hside, ?_⟩
      have h₁ := hmin (f h) (Equiv.Perm.sameCycle_apply_right.2 hh)
      have hfh : (f h).1 = Sliced.cross (exit w h.1) := by
        rw [hf, stepPerm_val, stepEnd_empty]; rfl
      have hfst : (exit w h.1).1 = h.1.1 := rfl
      have hlev : levelOf h.1 = h.1.1 + 1 := by simp [levelOf, hside]
      rw [hfh, hlev] at h₁
      have hout := h.2.1.exit.isOuter hw
      revert h₁ hout hfst
      generalize exit w h.1 = y
      obtain ⟨i, sd, b⟩ := y
      cases sd <;> simp [levelOf, Sliced.cross, isOuter]
      omega
    · obtain ⟨z, hz⟩ := f.surjective h
      have hzc : f.SameCycle g₀ z := by
        rw [← Equiv.Perm.sameCycle_apply_right, hz]; exact hh
      have hzh : h.1 = Sliced.cross (exit w z.1) := by
        rw [← hz, hf, stepPerm_val, stepEnd_empty]; rfl
      have h₁ := hmin z hzc
      have hfst : (exit w z.1).1 = z.1.1 := rfl
      rw [hzh] at h₁ hside
      refine ⟨z, hzc, ?_⟩
      revert hside h₁ hfst
      generalize exit w z.1 = y
      obtain ⟨i, sd, b⟩ := y
      cases sd <;> simp [levelOf, Sliced.cross]
      intro h₁ hfst
      cases hs : z.1.2.1
      · rfl
      · simp [hs] at h₁
        omega
  obtain ⟨gl, hgl, hmax, hor, hexit⟩ := hd.exists_maxEnd z.2.1 hz₁ hz₂
  have hmem : gl ∈ (allEnds w).filter (isMaxEnd w) :=
    List.mem_filter.2 ⟨mem_allEnds_iff_isEnd.2 hgl, hmax⟩
  obtain ⟨g', hg', hon⟩ := exists_mem_leadersAux _ [] (fun x hx => by
    rw [onOrbit, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ((mem_allEnds_iff_isEnd.1 (List.mem_of_mem_filter hx)).orbit_closed hw).2.2.2.2)
    gl hmem
  have horbit : ∀ y ∈ orbit w g', ∃ k, (Sliced.next w)^[k] g' = y := by
    intro y hy
    obtain ⟨m, -, -, heq, -, -⟩ := exists_orbitAux_eq_iterate w g' (numEnds w) g'
    rw [show orbit w g' = List.iterate (Sliced.next w) g' m from heq] at hy
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hy
    exact ⟨i, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, (Sliced.next w)^[k] g' = z.1 ∨ (Sliced.next w)^[k] g' = exit w z.1 := by
    simp only [onOrbit, Bool.or_eq_true, decide_eq_true_eq] at hon
    rcases hon with hon | hon <;> obtain ⟨k, hk⟩ := horbit _ hon <;> refine ⟨k, ?_⟩
    · rcases hor with h | h
      exacts [Or.inl (hk.trans h), Or.inr (hk.trans h)]
    · rw [← hexit] at hk
      rcases hor with h | h
      · exact Or.inr (hk.trans (congrArg _ h))
      · exact Or.inl (hk.trans (by rw [h, z.2.1.exit_exit]))
  obtain ⟨n, hn⟩ := hz.symm.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  have hval : (Sliced.next w)^[n] z.1 = g := by
    rw [show g = g₀.1 from rfl, ← hn, hf, stepPerm_iterate_val]
    congr 2
  rcases hk with hk | hk
  · exact ⟨g', hg', n + k, Or.inl (by rw [iterate_add_apply, hk, hval])⟩
  · obtain ⟨m, hm⟩ := exists_iterate_exit hw z.2.1 n
    exact ⟨g', hg', m + k, Or.inr (by rw [iterate_add_apply, hk, hm, hval])⟩

/-- **Every strand meets a crossing** if the strand of every leader does. -/
theorem IsRowDiagram.reach_of_leaders (hd : IsRowDiagram w o)
    (hl : ∀ g ∈ leaders w, ∃ x ∈ orbit w g, isCrossEnd w x = true) (g : ℕ × Bool × ℕ)
    (hg : IsEntering w o g) : Reaches w g := by
  obtain ⟨g', hg', n, hn⟩ := hd.exists_leader g hg
  obtain ⟨x, hx, hxc⟩ := hl g' hg'
  obtain ⟨m, -, -, heq, -, -⟩ := exists_orbitAux_eq_iterate w g' (numEnds w) g'
  rw [show orbit w g' = List.iterate (Sliced.next w) g' m from heq] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hx
  have hr := Reaches.iterate hd.sliced (isEnd_of_mem_leaders hg') n ⟨i, hxc⟩
  rcases hn with h | h
  · exact h ▸ hr
  · have := (h ▸ hr).exit hd.sliced hg.1.exit
    rwa [hg.1.exit_exit] at this

end BorderedKnot.StateSum

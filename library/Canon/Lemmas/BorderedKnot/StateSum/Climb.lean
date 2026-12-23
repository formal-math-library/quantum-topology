/-
The state weights of an oriented closed row diagram along a climbing choice.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Row
import Canon.Lemmas.BorderedKnot.StateSum.Steps

/-!
# The state weights of a climbed diagram

The crossings of a closed row diagram are named by their rows.  For a set `S` of smoothed
crossings and a choice `c` of the upper strands at the others, `weights` are the state weights on
the horizontal lines, from the top down, and `value` is the one above the last minimum.  If a
time increases along the smoothed diagram above the row `K` and meets the lower strand first at
every crossing there, the weights are climbed down to that row.

## Main results

* `BorderedKnot.StateSum.climbed_weights`: the weights above the row `K`.
-/

namespace BorderedKnot.StateSum

open Finset Diagram Diagram.Sliced

variable {R : Type*} [CommRing R] {w : List (List Elementary)} {o : List (List Bool)}
variable {S : Finset ℕ} {c : ℕ → Bool}

/-- The end at which the strand from the upper left end of the piece at `p` enters it. -/
def inLeft (o : List (List Bool)) (j p : ℕ) : ℕ × Bool × ℕ :=
  if dir o j p then (j, false, p + 1) else (j, true, p)

/-- The end at which the strand from the upper right end of the piece at `p` enters it. -/
def inRight (o : List (List Bool)) (j p : ℕ) : ℕ × Bool × ℕ :=
  if dir o j (p + 1) then (j, false, p) else (j, true, p + 1)

/-- At a smoothed crossing the two entering ends are exchanged. -/
def flipEnd (w : List (List Elementary)) (o : List (List Bool)) (S : Finset ℕ)
    (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  if g.1 ∈ S ∧ (turnPiece (layer w g.1)).isCross = true then
    Equiv.swap (inLeft o g.1 (turnAt (layer w g.1))) (inRight o g.1 (turnAt (layer w g.1))) g
  else g

/-- Following the smoothed diagram from one entering end to the next. -/
def stepEnd (w : List (List Elementary)) (o : List (List Bool)) (S : Finset ℕ)
    (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  next w (flipEnd w o S g)

/-- The end `g` is one at which a strand enters a piece. -/
def IsEntering (w : List (List Elementary)) (o : List (List Bool)) (g : ℕ × Bool × ℕ) : Prop :=
  IsEnd w g ∧ along o g = true

/-- The state weights below a piece at `p`, with directions `a`, `b` above it. -/
def pieceOp (u : Rˣ) (p : ℕ) (a b : Bool) (e : Elementary) (smooth cp : Bool)
    (G : Finset ℕ → R) : Finset ℕ → R :=
  match e with
  | .id => G
  | .max => maxOp p G
  | .min => minOp p G
  | .crossPos | .crossNeg =>
    if smooth then smoothOp p (a == b) G else crossingOp u (p + 1) a b cp G

/-- The state weights on the horizontal lines. -/
def weights (u : Rˣ) (w : List (List Elementary)) (o : List (List Bool)) (S : Finset ℕ)
    (c : ℕ → Bool) : ℕ → Finset ℕ → R
  | 0 => fun x => if x = ∅ then 1 else 0
  | j + 1 =>
    pieceOp u (turnAt (layer w j)) (dir o j (turnAt (layer w j)))
      (dir o j (turnAt (layer w j) + 1)) (turnPiece (layer w j)) (decide (j ∈ S)) (c j)
      (weights u w o S c j)

/-- The value of the state sum above the last minimum. -/
def value (u : Rˣ) (w : List (List Elementary)) (o : List (List Bool)) (S : Finset ℕ)
    (c : ℕ → Bool) : R :=
  weights u w o S c (w.length - 1) {1}

/-- A line with the times of the entering ends. -/
def lineAt (w : List (List Elementary)) (o : List (List Bool)) (T : ℕ × Bool × ℕ → ℕ) (j : ℕ) :
    Line :=
  ⟨simpleEnds (layer w j) true, dir o j, fun q => T (entry o j q)⟩

variable {j p q : ℕ} {e : Elementary}

/-- The bottom of a row has as many ends as the line below it. -/
theorem RowShape.bottom_eq (h : RowShape w o j p e q) :
    simpleEnds (layer w j) false = simpleEnds (layer w (j + 1)) true := by
  rw [h.bottom, layer_eq_of_getElem? h.row]
  simp [simpleEnds, Elementary.ends, add_assoc]

/-- The two entering ends of a crossing differ from the ends beside it. -/
theorem flipEnd_of_ne (g : ℕ × Bool × ℕ) (hg : g.1 = j) (hl : g ≠ inLeft o j (turnAt (layer w j)))
    (hr : g ≠ inRight o j (turnAt (layer w j))) : flipEnd w o S g = g := by
  subst hg
  rw [flipEnd]
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne hl hr
  · rfl

/-- An end outside a crossing row is not exchanged. -/
theorem flipEnd_of_not (g : ℕ × Bool × ℕ)
    (h : ¬(g.1 ∈ S ∧ (turnPiece (layer w g.1)).isCross = true)) : flipEnd w o S g = g :=
  if_neg h

/-- Where the smoothed diagram goes from the entering end of a strand of a row. -/
theorem flows_of_step {T : ℕ × Bool × ℕ → ℕ}
    (hT : ∀ g, IsEntering w o g → g.1 = j → T g < T (stepEnd w o S g)) {a a' : ℕ}
    (ha : a < simpleEnds (layer w j) true) (ha' : a' < simpleEnds (layer w j) false)
    (hd : dir o (j + 1) a' = dir o j a)
    (hdown : dir o j a = false → stepEnd w o S (j, true, a) = entry o (j + 1) a')
    (hup : dir o j a = true → stepEnd w o S (j, false, a') = entry o j a) :
    Flows (lineAt w o T j) (lineAt w o T (j + 1)) a a' := by
  cases h : dir o j a
  · have hg : IsEntering w o (j, true, a) := ⟨ha, by
      simpa [along, dir] using h⟩
    have := hT _ hg rfl
    rw [hdown h] at this
    simp [Flows, lineAt, h]
    simp [entry, h] at this ⊢
    exact this.le
  · have hg : IsEntering w o (j, false, a') := ⟨ha', by
      show dir o (j + 1) a' = true; exact hd.trans h⟩
    have := hT _ hg rfl
    rw [hup h] at this
    simp [Flows, lineAt, h]
    simp [entry, h, hd] at this ⊢
    exact this.le

/-- The time at which a strand enters a row, as the time of an entering end. -/
theorem inTime_lineAt (T : ℕ × Bool × ℕ → ℕ) (j a a' : ℕ) (hd : dir o (j + 1) a' = dir o j a) :
    inTime (lineAt w o T j) (lineAt w o T (j + 1)) a a' =
      T (if dir o j a then (j, false, a') else (j, true, a)) := by
  cases h : dir o j a <;> simp [inTime, lineAt, entry, h, hd]

/-- One row of a climbed diagram. -/
theorem RowShape.climbed_step (h : RowShape w o j p e q) (u : Rˣ) {T : ℕ × Bool × ℕ → ℕ}
    (hT : ∀ g, IsEntering w o g → g.1 = j → T g < T (stepEnd w o S g))
    (hclimb : e.isCross = true → j ∉ S →
      if c j then T (inLeft o j p) < T (inRight o j p) else T (inRight o j p) < T (inLeft o j p))
    {G : Finset ℕ → R} (hG : Climbed u (lineAt w o T j) G) :
    Climbed u (lineAt w o T (j + 1))
      (pieceOp u p (dir o j p) (dir o j (p + 1)) e (decide (j ∈ S)) (c j) G) := by
  have htop : simpleEnds (layer w j) true = p + e.ends true + q := h.top
  have hbot : simpleEnds (layer w j) false = p + e.ends false + q := h.bottom_eq.trans h.bottom
  have hm : (lineAt w o T j).m = p + e.ends true + q := htop
  have hm' : (lineAt w o T (j + 1)).m = p + e.ends false + q := h.bottom
  -- the strands beside the piece
  have hfix : ∀ side a, (a < p ∨ p + 2 ≤ a ∨ e.isCross = false) →
      flipEnd w o S (j, side, a) = (j, side, a) := by
    intro side a ha
    by_cases hc : e.isCross = true
    · have ha : a < p ∨ p + 2 ≤ a := by simpa [hc] using ha
      refine flipEnd_of_ne _ rfl ?_ ?_ <;>
        · rw [h.turnAt_eq]
          intro h₁
          simp only [inLeft, inRight] at h₁
          split_ifs at h₁ <;>
            · simp only [Prod.mk.injEq] at h₁
              omega
    · exact flipEnd_of_not _ fun hh => hc (h.turnPiece_eq ▸ hh.2)
  have hleft : ∀ i < p, Flows (lineAt w o T j) (lineAt w o T (j + 1)) i i := by
    intro i hi
    refine flows_of_step hT (by omega) (by omega) (h.left i hi) (fun hd => ?_) fun hd => ?_
    · rw [stepEnd, hfix _ _ (Or.inl hi)]
      exact next_entry_down (h.exit_side.1 i hi).1 ((h.left i hi).trans hd)
    · rw [stepEnd, hfix _ _ (Or.inl hi)]
      exact next_entry_up (h.exit_side.1 i hi).2 hd
  have hright : ∀ i < q,
      Flows (lineAt w o T j) (lineAt w o T (j + 1)) (p + e.ends true + i) (p + e.ends false + i) := by
    intro i hi
    have hends : e.isCross = true → e.ends true = 2 ∧ e.ends false = 2 := by
      cases e <;> simp [Elementary.isCross, Elementary.ends]
    have hsep : ∀ side, p + 2 ≤ p + e.ends side + i ∨ e.isCross = false := fun side => by
      cases hc : e.isCross
      · exact Or.inr rfl
      · obtain ⟨h₁, h₂⟩ := hends hc
        cases side <;> omega
    refine flows_of_step hT (by omega) (by omega) (h.right i) (fun hd => ?_) fun hd => ?_
    · rw [stepEnd, hfix _ _ (Or.inr (hsep true))]
      exact next_entry_down (h.exit_side.2 i hi).1 ((h.right i).trans hd)
    · rw [stepEnd, hfix _ _ (Or.inr (hsep false))]
      exact next_entry_up (h.exit_side.2 i hi).2 hd
  by_cases hc : e.isCross = true
  · obtain ⟨het, hef⟩ : e.ends true = 2 ∧ e.ends false = 2 := by
      cases e <;> simp_all [Elementary.isCross, Elementary.ends]
    obtain ⟨hx₀, hx₁⟩ := h.cross hc
    rw [het] at hm htop
    rw [hef] at hm' hbot
    have hexit : ∀ side, exit w (j, side, p) = (j, !side, p + 1) ∧
        exit w (j, side, p + 1) = (j, !side, p) := by
      intro side
      have h₀ := h.exit_turn (side := side) (a := 0) (by cases side <;> omega)
      have h₁ := h.exit_turn (side := side) (a := 1) (by cases side <;> omega)
      cases e <;> simp_all [Elementary.isCross, Elementary.through]
    have hrel : CrossRel (lineAt w o T j) (lineAt w o T (j + 1)) p := by
      refine ⟨by omega, by omega, hx₀, hx₁, fun r hr hr' => ?_⟩
      show dir o (j + 1) r = dir o j r
      rcases lt_or_ge r p with hrp | hrp
      · exact h.left r hrp
      · have := h.right (r - (p + 2))
        rwa [het, hef, show p + 2 + (r - (p + 2)) = r by omega] at this
    have hsides : ∀ r, r ≠ p → r ≠ p + 1 → r < p + 2 + q →
        Flows (lineAt w o T j) (lineAt w o T (j + 1)) r r := by
      intro r hr hr' hr''
      rcases lt_or_ge r p with hrp | hrp
      · exact hleft r hrp
      · have := hright (r - (p + 2)) (by omega)
        rwa [het, hef, show p + 2 + (r - (p + 2)) = r by omega] at this
    rw [show pieceOp u p (dir o j p) (dir o j (p + 1)) e (decide (j ∈ S)) (c j) G =
        if j ∈ S then smoothOp p (dir o j p == dir o j (p + 1)) G
        else crossingOp u (p + 1) (dir o j p) (dir o j (p + 1)) (c j) G by
      cases e <;> simp_all [pieceOp, Elementary.isCross]]
    by_cases hS : j ∈ S
    · rw [if_pos hS]
      have hflip : ∀ g : ℕ × Bool × ℕ, g.1 = j →
          flipEnd w o S g = Equiv.swap (inLeft o j p) (inRight o j p) g := by
        intro g hg
        rw [flipEnd, if_pos (by rw [hg, h.turnPiece_eq]; exact ⟨hS, hc⟩), hg, h.turnAt_eq]
      by_cases hab : dir o j p = dir o j (p + 1)
      · rw [smoothOp, if_pos (by simp [hab])]
        refine hG.smooth_same (by omega) (fun r hr => ?_) fun r hr => ?_
        · show dir o (j + 1) r = dir o j r
          rcases eq_or_ne r p with rfl | hr₀
          · rw [hx₀, hab]
          rcases eq_or_ne r (p + 1) with rfl | hr₁
          · rw [hx₁, hab]
          exact hrel.up_other r hr₀ hr₁
        · rw [hm] at hr
          rcases eq_or_ne r p with rfl | hr₀
          · refine flows_of_step hT (by omega) (by omega) (hx₀.trans hab.symm)
              (fun hd => ?_) fun hd => ?_
            · rw [stepEnd, hflip _ rfl, show (j, true, r) = inLeft o j r by simp [inLeft, hd],
                Equiv.swap_apply_left, inRight, if_neg (by simp [← hab, hd])]
              exact next_entry_down (hexit true).2 (hx₀.trans (hab ▸ hd))
            · rw [stepEnd, hflip _ rfl,
                show (j, false, r) = inRight o j r by simp [inRight, ← hab, hd],
                Equiv.swap_apply_right, inLeft, if_pos hd]
              exact next_entry_up (hexit false).2 hd
          rcases eq_or_ne r (p + 1) with rfl | hr₁
          · refine flows_of_step hT (by omega) (by omega) (hx₁.trans hab)
              (fun hd => ?_) fun hd => ?_
            · rw [stepEnd, hflip _ rfl,
                show (j, true, p + 1) = inRight o j p by simp [inRight, hd],
                Equiv.swap_apply_right, inLeft, if_neg (by simp [hab, hd])]
              exact next_entry_down (hexit true).1 (hx₁.trans (hab.trans hd))
            · rw [stepEnd, hflip _ rfl,
                show (j, false, p + 1) = inLeft o j p by simp [inLeft, hab, hd],
                Equiv.swap_apply_left, inRight, if_pos hd]
              exact next_entry_up (hexit false).1 hd
          exact hsides r hr₀ hr₁ hr
      · rw [smoothOp, if_neg (by simpa using hab)]
        set M : Line := ⟨p + q, fun r => dir o j (skip p r), fun _ => 0⟩
        have hnot : dir o j (p + 1) = !dir o j p := by
          cases h₁ : dir o j p <;> cases h₂ : dir o j (p + 1) <;> simp_all
        have hcap : CapRel M (lineAt w o T j) p := by
          refine ⟨Nat.le_add_right p q, ?_, hnot, fun r _ => rfl⟩
          show simpleEnds (layer w j) true = p + q + 2
          omega
        have hcap' : CapRel M (lineAt w o T (j + 1)) p := by
          refine ⟨Nat.le_add_right p q, ?_, ?_, fun r hr => ?_⟩
          · show simpleEnds (layer w (j + 1)) true = p + q + 2
            rw [h.bottom, hef]
            omega
          · show dir o (j + 1) (p + 1) = !dir o (j + 1) p
            rw [hx₀, hx₁, hnot, Bool.not_not]
          · exact hrel.up_other _ (by unfold skip; split_ifs <;> omega)
              (by unfold skip; split_ifs <;> omega)
        refine hG.smooth_turn hcap hcap' (fun r hr => ?_) ?_ ?_
        · have hr' : r < p + q := hr
          refine hsides _ ?_ ?_ ?_ <;> unfold skip <;> split_ifs <;> omega
        all_goals
          unfold CapRel.dn CapRel.upn
          simp only [lineAt, hx₀]
          rcases (Bool.eq_false_or_eq_true (dir o j p)).symm with ha | ha
          all_goals
            simp only [Bool.false_eq_true, if_false, if_true, hnot, ha, Bool.not_false,
              Bool.not_true]
        -- the upper turn
        · have hg : IsEntering w o (j, true, p) :=
            ⟨show p < simpleEnds (layer w j) true by omega, by simpa [along, dir] using ha⟩
          have := hT _ hg rfl
          rw [stepEnd, hflip _ rfl, show (j, true, p) = inLeft o j p by simp [inLeft, ha],
            Equiv.swap_apply_left, inRight, if_pos (by rw [hnot, ha]; rfl)] at this
          rw [next, show exit w (j, false, p) = (j, true, p + 1) from (hexit false).1]
            at this
          simpa [Sliced.cross, inLeft, entry, ha, hnot] using this
        · have hg : IsEntering w o (j, true, p + 1) :=
            ⟨show p + 1 < simpleEnds (layer w j) true by omega, by
              simpa [along, dir] using show dir o j (p + 1) = false by rw [hnot, ha]; rfl⟩
          have := hT _ hg rfl
          rw [stepEnd, hflip _ rfl,
            show (j, true, p + 1) = inRight o j p by simp [inRight, hnot, ha],
            Equiv.swap_apply_right, inLeft, if_pos ha, next,
            show exit w (j, false, p + 1) = (j, true, p) from (hexit false).2] at this
          simpa [Sliced.cross, inRight, entry, ha, hnot] using this
        -- the lower turn
        · have hd : dir o (j + 1) (p + 1) = false := hx₁.trans ha
          have hu : dir o (j + 1) p = true := by rw [hx₀, hnot, ha]; rfl
          have hg : IsEntering w o (j, false, p) :=
            ⟨show p < simpleEnds (layer w j) false by omega, by simpa [along, dir] using hu⟩
          have := hT _ hg rfl
          rw [stepEnd, hflip _ rfl,
            show (j, false, p) = inRight o j p by simp [inRight, hnot, ha],
            Equiv.swap_apply_right, inLeft, if_neg (by simp [ha]), next,
            show exit w (j, true, p) = (j, false, p + 1) from (hexit true).1] at this
          simp [Sliced.cross, inRight, entry, ha, hnot, hd, hu] at this ⊢
          omega
        · have hu : dir o (j + 1) (p + 1) = true := hx₁.trans ha
          have hd : dir o (j + 1) p = false := by rw [hx₀, hnot, ha]; rfl
          have hg : IsEntering w o (j, false, p + 1) :=
            ⟨show p + 1 < simpleEnds (layer w j) false by omega, by simpa [along, dir] using hu⟩
          have := hT _ hg rfl
          rw [stepEnd, hflip _ rfl,
            show (j, false, p + 1) = inLeft o j p by simp [inLeft, ha],
            Equiv.swap_apply_left, inRight, if_neg (by simp [hnot, ha]), next,
            show exit w (j, true, p + 1) = (j, false, p) from (hexit true).2] at this
          simp [Sliced.cross, inLeft, entry, ha, hd, hu] at this ⊢
          omega
    · rw [if_neg hS]
      have hnoflip : ∀ g : ℕ × Bool × ℕ, g.1 = j → flipEnd w o S g = g := fun g hg =>
        flipEnd_of_not _ fun hh => hS (hg ▸ hh.1)
      refine hG.crossing_step hrel (c j) (fun r hr => ?_) ?_
      · rw [hm] at hr
        rcases eq_or_ne r p with rfl | hr₀
        · rw [Equiv.swap_apply_left]
          refine flows_of_step hT (by omega) (by omega) hx₁ (fun hd => ?_) fun hd => ?_
          · rw [stepEnd, hnoflip _ rfl]
            exact next_entry_down (hexit true).1 (hx₁.trans hd)
          · rw [stepEnd, hnoflip _ rfl]
            exact next_entry_up (hexit false).2 hd
        rcases eq_or_ne r (p + 1) with rfl | hr₁
        · rw [Equiv.swap_apply_right]
          refine flows_of_step hT (by omega) (by omega) hx₀ (fun hd => ?_) fun hd => ?_
          · rw [stepEnd, hnoflip _ rfl]
            exact next_entry_down (hexit true).2 (hx₀.trans hd)
          · rw [stepEnd, hnoflip _ rfl]
            exact next_entry_up (hexit false).1 hd
        rw [Equiv.swap_apply_of_ne_of_ne hr₀ hr₁]
        exact hsides r hr₀ hr₁ hr
      · have hl := inTime_lineAt (w := w) (o := o) T j p (p + 1) hx₁
        have hr := inTime_lineAt (w := w) (o := o) T j (p + 1) p hx₀
        have hcl := hclimb hc hS
        cases hcj : c j <;> simp only [hcj, if_true, if_false, Bool.false_eq_true] at hcl ⊢
        · rw [hl, hr]
          exact hcl
        · rw [hl, hr]
          exact hcl
  · have hflip : ∀ g : ℕ × Bool × ℕ, g.1 = j → flipEnd w o S g = g := fun g hg =>
      flipEnd_of_not _ fun hh => hc (h.turnPiece_eq ▸ hg ▸ hh.2)
    cases e with
    | id => exact absurd rfl h.ne_id
    | crossPos => simp [Elementary.isCross] at hc
    | crossNeg => simp [Elementary.isCross] at hc
    | max =>
      simp only [Elementary.ends, Nat.add_zero] at hm hm' htop hbot hright
      have hrel : CapRel (lineAt w o T j) (lineAt w o T (j + 1)) p := by
        refine ⟨by omega, by omega, h.max_turn rfl, fun r hr => ?_⟩
        show dir o (j + 1) (skip p r) = dir o j r
        unfold skip
        split_ifs with hrp
        · exact h.left r hrp
        · have := h.right (r - p)
          simp only [Elementary.ends, Nat.add_zero] at this
          rwa [show p + 2 + (r - p) = r + 2 by omega, show p + (r - p) = r by omega] at this
      refine hG.max_step hrel (fun r hr => ?_) ?_
      · unfold skip
        split_ifs with hrp
        · exact hleft r hrp
        · have := hright (r - p) (by omega)
          rwa [show p + 2 + (r - p) = r + 2 by omega, show p + (r - p) = r by omega] at this
      · obtain ⟨hd, hu, -, -, h₁, h₂⟩ := hrel.turn
        have hg : IsEntering w o (j, false, hrel.upn) :=
          ⟨show hrel.upn < simpleEnds (layer w j) false by omega, by
            simpa [along, dir, lineAt] using hu⟩
        have := hT _ hg rfl
        have hexit : exit w (j, false, hrel.upn) = (j, false, hrel.dn) := by
          have hpu : hrel.upn = p + (hrel.upn - p) := by omega
          conv_lhs => rw [hpu, h.exit_turn (by simp [Elementary.ends]; omega)]
          have hne : hrel.dn ≠ hrel.upn := fun e => by rw [e, hu] at hd; simp at hd
          simp [Elementary.through]
          omega
        rw [stepEnd, hflip _ rfl, next, hexit] at this
        have hd' : dir o (j + 1) hrel.dn = false := hd
        have hu' : dir o (j + 1) hrel.upn = true := hu
        show T (entry o (j + 1) hrel.upn) ≤ T (entry o (j + 1) hrel.dn)
        simpa [Sliced.cross, entry, hd', hu'] using this.le
    | min =>
      simp only [Elementary.ends, Nat.add_zero] at hm hm' htop hbot hright
      have hrel : CapRel (lineAt w o T (j + 1)) (lineAt w o T j) p := by
        refine ⟨by omega, by omega, h.min_turn rfl, fun r hr => ?_⟩
        show dir o j (skip p r) = dir o (j + 1) r
        unfold skip
        split_ifs with hrp
        · exact (h.left r hrp).symm
        · have := h.right (r - p)
          simp only [Elementary.ends, Nat.add_zero] at this
          rw [show p + (r - p) = r by omega, show p + 2 + (r - p) = r + 2 by omega] at this
          exact this.symm
      refine hG.min_step hrel (fun r hr => ?_) ?_
      · unfold skip
        split_ifs with hrp
        · exact hleft r hrp
        · have := hright (r - p) (by omega)
          rwa [show p + 2 + (r - p) = r + 2 by omega, show p + (r - p) = r by omega] at this
      · obtain ⟨hd, hu, -, -, h₁, h₂⟩ := hrel.turn
        have hg : IsEntering w o (j, true, hrel.dn) :=
          ⟨show hrel.dn < simpleEnds (layer w j) true by omega, by
            simpa [along, dir, lineAt] using hd⟩
        have := hT _ hg rfl
        have hexit : exit w (j, true, hrel.dn) = (j, true, hrel.upn) := by
          have hpd : hrel.dn = p + (hrel.dn - p) := by omega
          conv_lhs => rw [hpd, h.exit_turn (by simp [Elementary.ends]; omega)]
          have hne : hrel.dn ≠ hrel.upn := fun e => by rw [e, hu] at hd; simp at hd
          simp [Elementary.through]
          omega
        rw [stepEnd, hflip _ rfl, next, hexit] at this
        have hd' : dir o j hrel.dn = false := hd
        have hu' : dir o j hrel.upn = true := hu
        show T (entry o j hrel.dn) < T (entry o j hrel.upn)
        simpa [Sliced.cross, entry, hd', hu'] using this

/-- **The state weights of a climbed diagram.** -/
theorem climbed_weights (hw : IsSliced w 0 0)
    (hrow : ∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) (ho : IsOrientation w o) (u : Rˣ)
    {T : ℕ × Bool × ℕ → ℕ} {K : ℕ} (hK : K ≤ w.length)
    (hT : ∀ g, IsEntering w o g → g.1 < K → T g < T (stepEnd w o S g))
    (hclimb : ∀ i < K, (turnPiece (layer w i)).isCross = true → i ∉ S →
      if c i then T (inLeft o i (turnAt (layer w i))) < T (inRight o i (turnAt (layer w i)))
      else T (inRight o i (turnAt (layer w i))) < T (inLeft o i (turnAt (layer w i))))
    {j : ℕ} (hj : j ≤ K) : Climbed u (lineAt w o T j) (weights u w o S c j) := by
  induction j with
  | zero =>
    exact Climbed.nil (simpleEnds_layer_zero hw) (by simp [weights]) (by simp [weights])
  | succ j ih =>
    obtain ⟨q, hshape⟩ := RowShape.exists hw hrow ho (show j < w.length by omega)
    exact hshape.climbed_step u (fun g hg hgj => hT g hg (by omega)) (hclimb j (by omega))
      (ih (by omega))

end BorderedKnot.StateSum

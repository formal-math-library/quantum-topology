/-
A corner of a box.
-/
import Canon.Lemmas.FerromagneticPoint.LongWalls

/-!
# A corner of a box

Suppose that a wide box tells its lower side from its upper side, and a narrow one does not.  Then a
box between them tells its right side from a piece of the upper side that does not come near to the
corner, and the lower side and the left side need not be told.

For the proof the box is made narrower step by step.  At the last moment at which the lower side is
known from the upper one, it is known from one half of the upper side, and when the column at the
next step is told, this half must be known from the column.

## Main results

* `ComparisonTheorems.RandomBond.exists_tells_or_corner`: the corner lemma.
* `ComparisonTheorems.RandomBond.exists_corners`: the four corners at a column that cuts a box in two.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

/-- **One step.** If the lower side of a box is known from the upper one, then this remains so when
the box is cut off at a column, or one half of the upper side is known from this column. -/
theorem exists_tells_or_corner_step {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (L : ℕ) [NeZero L] (h l c : ℕ), 0 < h → l + 2 ≤ L → h + 2 ≤ L → c ≤ l → l / 2 < c →
      Tells (edgeFaces L) (fun _ => p) (box L 0 l 0 h) (box L 0 l 0 0) (box L 0 l h h) ε →
      Tells (edgeFaces L) (fun _ => q) (box L 0 c 0 h) (box L 0 c 0 0) (box L 0 c h h) δ ∨
        Tells (edgeFaces L) (fun _ => q) (box L 0 c 0 h) (box L 0 (l / 2) h h) (box L c c 0 h)
          δ := by
  obtain ⟨r, hqr, hrp⟩ := exists_between hqp
  obtain ⟨ε₁, hε₁, key⟩ := exists_box_tells_or_tells hq hqr (hrp.trans hp) hδ
  obtain ⟨ε, hε, half⟩ := exists_half (hq.trans hqr) hrp hp hε₁
  refine ⟨ε, hε, fun L _ h l c hh hl hhL hcl hc h₁ => ?_⟩
  have h2 : ((h : ZMod L)).val = h := ZMod.val_natCast_of_lt (by omega)
  have h3 : ((c : ZMod L)).val = c := ZMod.val_natCast_of_lt (by omega)
  have h4 : ((0 : ZMod L)).val = 0 := ZMod.val_zero
  -- the upper side of the box that is cut off
  have h₂ : Tells (edgeFaces L) (fun _ => r) (box L 0 c 0 h) (box L 0 (l / 2) h h)
      (box L c c 0 h ∪ box L 0 (c - 1) 0 0) ε₁ := by
    refine (half L h l hh (by omega) hl hhL h₁).symm.shorten
      (fun _ => ⟨hq.trans hqr, by linarith⟩) (fun e he he' => ?_) (fun v hv => ?_)
      fun v hv hv' => ?_
    · have := val_of_mem_inside hl hhL he
      simp only [inside, Set.mem_ofPred_eq, mem_box, Set.mem_union] at *
      omega
    · rw [mem_box] at *; omega
    · simp only [mem_box, Set.mem_union] at *; omega
  have hlt : ∀ (u v : ZMod L × ZMod L),
      (u ∈ box L c c 0 h ∧ v ∈ box L 0 (l / 2) h h ∨
        u ∈ box L 0 (l / 2) h h ∧ v ∈ box L 0 (c - 1) 0 0) →
      rimPlace c h (h + c) u < rimPlace c h (h + c) v := fun u v huv => by
    simp only [mem_box] at huv
    obtain ⟨i, h5, hi⟩ := exists_rimPlace_eq (x := c) (y := h) (h + c) u
    obtain ⟨j, h6, hj⟩ := exists_rimPlace_eq (x := c) (y := h) (h + c) v
    rw [h5, h6]
    clear h5 h6
    split_ifs <;> omega
  have hA : box L 0 (l / 2) h h ⊆ rim L c h := fun v hv => by
    rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
  have hS : box L c c 0 h ⊆ rim L c h := fun v hv => by
    rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
  have hT : box L 0 (c - 1) 0 0 ⊆ rim L c h := fun v hv => by
    rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
  rcases key L c h (box L 0 (l / 2) h h) (box L c c 0 h) (box L 0 (c - 1) 0 0) (h + c) (by omega)
    hh (by omega) hhL hA hS hT ⟨(0, h), by rw [mem_box]; dsimp only; omega⟩
    ⟨((c : ZMod L), 0), by rw [mem_box]; dsimp only; omega⟩
    (fun u hu v hv => linked_box (by omega) subset_rfl (fun v hv => (hA hv).1) hu hv)
    (fun u hu v hv => hlt u v (.inl ⟨hu, hv⟩)) (fun u hu v hv => hlt u v (.inr ⟨hu, hv⟩)) h₂
    with h₃ | h₃
  · exact .inr h₃
  · refine .inl (h₃.symm.mono subset_rfl (fun v hv => ?_) (fun v hv => ?_) le_rfl) <;>
    · rw [mem_box] at *; omega

/-- **The corner lemma.** If a wide box tells its lower side from its upper side, then with less
noise so does the box of width `w`, or a box between them tells its right side from the beginning of
its upper side, up to the middle or a little further. -/
theorem exists_tells_or_corner {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    ∃ ε > 0, ∀ (L : ℕ) [NeZero L] (h l w d : ℕ), 0 < h → l + 2 ≤ L → h + 2 ≤ L → 2 * d < w →
      l ≤ w + N * d →
      Tells (edgeFaces L) (fun _ => p) (box L 0 l 0 h) (box L 0 l 0 0) (box L 0 l h h) ε →
      Tells (edgeFaces L) (fun _ => q) (box L 0 w 0 h) (box L 0 w 0 0) (box L 0 w h h) δ ∨
        ∃ a c, w ≤ c ∧ c ≤ l ∧ 2 * a ≤ c + d ∧
          Tells (edgeFaces L) (fun _ => q) (box L 0 c 0 h) (box L 0 a h h) (box L c c 0 h) δ := by
  induction N generalizing p with
  | zero => exact ⟨δ, hδ, fun L _ h l w d _ _ _ _ hl h₁ =>
      .inl (h₁.wider hqp.le hp.le (by omega) le_rfl)⟩
  | succ N ih =>
    obtain ⟨r, hqr, hrp⟩ := exists_between hqp
    obtain ⟨ε₁, hε₁, ih⟩ := ih hqr (hrp.trans hp)
    obtain ⟨ε, hε, step⟩ := exists_tells_or_corner_step (hq.trans hqr) hrp hp (lt_min hδ hε₁)
    refine ⟨min δ ε, lt_min hδ hε, fun L _ h l w d hh hl hhL hd hlw h₁ => ?_⟩
    rw [add_mul, one_mul] at hlw
    rcases le_or_gt l w with hw | hw
    · exact .inl (h₁.wider hqp.le hp.le hw (min_le_left _ _))
    rcases step L h l (max w (l - d)) hh hl hhL (by omega) (by omega)
      (h₁.mono subset_rfl subset_rfl subset_rfl (min_le_right _ _)) with h₂ | h₂
    · rcases ih L h (max w (l - d)) w d hh (by omega) hhL hd (by omega)
        (h₂.mono subset_rfl subset_rfl subset_rfl (min_le_right _ _)) with h₃ | ⟨a, c, h₃⟩
      · exact .inl h₃
      · exact .inr ⟨a, c, h₃.1, by omega, h₃.2.2⟩
    · exact .inr ⟨l / 2, max w (l - d), by omega, by omega, by omega,
        (h₂.mono subset_rfl subset_rfl subset_rfl (min_le_left _ _)).of_noise_le (fun _ => hqr.le)
          fun _ => (hrp.trans hp).le⟩

/-- The torus can be turned upside down. -/
theorem Tells.upsideDown {L : ℕ} [NeZero L] {q ε : ℝ} {W W' A A' B B' : Set (ZMod L × ZMod L)}
    (h : Tells (edgeFaces L) (fun _ => q) W A B ε) (s : ZMod L)
    (hW : Set.MapsTo (fun v => (v.1, s - v.2)) W W')
    (hA : Set.MapsTo (fun v => (v.1, s - v.2)) A A')
    (hB : Set.MapsTo (fun v => (v.1, s - v.2)) B B') :
    Tells (edgeFaces L) (fun _ => q) W' A' B' ε :=
  ((h.swap (W' := {v | (v.2, s - v.1) ∈ W'}) (A' := {v | (v.2, s - v.1) ∈ A'})
    (B' := {v | (v.2, s - v.1) ∈ B'}) hW hA hB).reflect s (W' := {v | v.swap ∈ W'})
    (A' := {v | v.swap ∈ A'}) (B' := {v | v.swap ∈ B'}) (fun _ hv => hv) (fun _ hv => hv)
    fun _ hv => hv).swap (fun _ hv => hv) (fun _ hv => hv) fun _ hv => hv

/-- **The four corners at a column.** If boxes of height `16 * u` tell their lower side from their
upper side when they are wide, and not when they are narrow, then with less noise the ends of a
column are known from the sides on which it stands, even if only the faces of these sides that are
not near to the column are told. -/
theorem exists_corners {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (N : ℕ) : ∃ ε > 0, ∀ (L : ℕ) [NeZero L] (u l i x₁ x₂ y₁ y₂ : ℕ), 0 < u → l ≤ N * u →
      x₂ + 2 ≤ L → y₂ + 2 ≤ L → x₁ + l ≤ i → i + l ≤ x₂ → y₁ + 16 * u ≤ y₂ →
      ¬RectTells L q (2 * (8 * u)) (8 * u) (1 / 4000) → RectTells L p (16 * u) l ε →
      Tells (edgeFaces L) (fun _ => q) (box L x₁ i (y₂ - 16 * u) y₂) (box L i i (y₂ - 16 * u) y₂)
        (box L x₁ (i - 3 * u) y₂ y₂) δ ∧
      Tells (edgeFaces L) (fun _ => q) (box L i x₂ (y₂ - 16 * u) y₂) (box L i i (y₂ - 16 * u) y₂)
        (box L (i + 3 * u) x₂ y₂ y₂) δ ∧
      Tells (edgeFaces L) (fun _ => q) (box L x₁ i y₁ (y₁ + 16 * u)) (box L i i y₁ (y₁ + 16 * u))
        (box L x₁ (i - 3 * u) y₁ y₁) δ ∧
      Tells (edgeFaces L) (fun _ => q) (box L i x₂ y₁ (y₁ + 16 * u)) (box L i i y₁ (y₁ + 16 * u))
        (box L (i + 3 * u) x₂ y₁ y₁) δ := by
  obtain ⟨ε, hε, key⟩ := exists_tells_or_corner hq hqp hp
    (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 4000)) N
  refine ⟨ε, hε, fun L _ u l i x₁ x₂ y₁ y₂ hu hl hx₂ hy₂ hi hi' hy hn h₁ => ?_⟩
  -- one corner
  obtain ⟨a, c, hc, hcl, hac, h₂⟩ := (key L (16 * u) l (8 * u) u (by omega) (by omega) (by omega)
    (by omega) (by omega) (h₁.column (zero_add _) (zero_add _) (by omega) (by omega))).resolve_left
      fun h => hn (((h.mono subset_rfl subset_rfl subset_rfl (min_le_right _ _)).swap
        (fun _ hv => hv.symm) (fun _ hv => hv.symm) fun _ hv => hv.symm).mono (by rw [← mul_assoc])
          subset_rfl (by rw [← mul_assoc]) le_rfl)
  have h₃ : ∀ x ≤ i - l, Tells (edgeFaces L) (fun _ => q) (box L x i (y₂ - 16 * u) y₂)
      (box L i i (y₂ - 16 * u) y₂) (box L x (i - 3 * u) y₂ y₂) δ := fun x hx => by
    refine (h₂.symm.mono subset_rfl subset_rfl subset_rfl (min_le_left _ _)).add
      (((i - c : ℕ) : ZMod L), ((y₂ - 16 * u : ℕ) : ZMod L)) (fun v hv => ?_) (fun v hv => ?_)
      fun v hv => ?_
    all_goals
      rw [mem_box] at *
      rw [Prod.fst_add, Prod.snd_add, val_add_natCast (a := c) (by omega) (by omega),
        val_add_natCast (a := 16 * u) (by omega) (by omega)]
      omega
  have hr : ∀ (v : ZMod L) (s : ℕ), v.val ≤ s → s < v.val + L →
      ((s : ZMod L) - v).val = s - v.val := fun v s hv hs => by
      rw [← ZMod.natCast_zmod_val v, ← Nat.cast_sub hv, ZMod.natCast_zmod_val,
        ZMod.val_natCast_of_lt (by omega)]
  have h₄ : Tells (edgeFaces L) (fun _ => q) (box L i x₂ (y₂ - 16 * u) y₂)
      (box L i i (y₂ - 16 * u) y₂) (box L (i + 3 * u) x₂ y₂ y₂) δ := by
    refine (h₃ (i - l) le_rfl).reflect ((2 * i : ℕ) : ZMod L) (fun v hv => ?_) (fun v hv => ?_)
      fun v hv => ?_
    all_goals
      rw [mem_box] at *
      dsimp only
      rw [hr _ _ (by omega) (by omega)]
      omega
  refine ⟨h₃ x₁ (by omega), h₄, (h₃ x₁ (by omega)).upsideDown ((y₁ + y₂ : ℕ) : ZMod L)
    (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_, h₄.upsideDown ((y₁ + y₂ : ℕ) : ZMod L)
    (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_⟩
  all_goals
    rw [mem_box] at *
    dsimp only
    rw [hr _ _ (by omega) (by omega)]
    omega

end ComparisonTheorems.RandomBond

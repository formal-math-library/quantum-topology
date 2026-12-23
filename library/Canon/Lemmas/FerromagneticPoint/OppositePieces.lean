/-
Opposite pieces of the long sides of a box.
-/
import Canon.Lemmas.FerromagneticPoint.MiddleGap

/-!
# Opposite pieces of the long sides

If a long box tells its lower side from its upper side, then with less noise it suffices to look at
short pieces of the two sides that lie opposite to each other, and these may be anywhere.

For the proof a short piece of the upper side is chosen that is known from a short piece of the
lower side.  If the two do not lie opposite to each other, then they cross their mirror images.

## Main results

* `ComparisonTheorems.RandomBond.exists_tells_opposite`: opposite pieces.
-/

open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

/-- A box can be turned upside down. -/
theorem Tells.flip {L h l a₁ a₂ b₁ b₂ : ℕ} [NeZero L] {q ε : ℝ} (hhL : h < L)
    (h₁ : Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (box L a₁ a₂ 0 0) (box L b₁ b₂ h h) ε) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (box L b₁ b₂ 0 0) (box L a₁ a₂ h h) ε := by
  have h2 : ∀ v : ZMod L, v.val ≤ h → ((h : ZMod L) - v).val = h - v.val := fun v hv => by
    rw [ZMod.val_sub (by rwa [ZMod.val_natCast_of_lt hhL]), ZMod.val_natCast_of_lt hhL]
  refine ((h₁.swap (W' := box L 0 h 0 l) (A' := box L 0 0 a₁ a₂) (B' := box L h h b₁ b₂)
    (fun _ hv => hv.symm) (fun _ hv => hv.symm) fun _ hv => hv.symm).reflect h
    (W' := box L 0 h 0 l) (A' := box L h h a₁ a₂) (B' := box L 0 0 b₁ b₂) (fun v hv => ?_)
    (fun v hv => ?_) fun v hv => ?_).symm.swap (fun _ hv => hv.symm) (fun _ hv => hv.symm)
    fun _ hv => hv.symm
  all_goals
    rw [mem_box] at *
    dsimp only
    rw [h2 _ (by omega)]
    omega

/-- **Opposite pieces.** If a long box tells its lower side from its upper side, then with less
noise short opposite pieces of the two sides are known from each other, wherever they are. -/
theorem exists_tells_opposite {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    ∃ ε > 0, ∀ (L : ℕ) [NeZero L] (h l d a b x₁ x₂ y₁ y₂ : ℕ), 0 < h → l < N * d → x₂ + 2 ≤ L →
      y₂ + 2 ≤ L → x₁ + l ≤ a → a + 2 * d ≤ b → b + l ≤ x₂ → y₁ + h = y₂ → RectTells L p h l ε →
      Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y₁ y₂) (box L a b y₁ y₁) (box L a b y₂ y₂)
        δ := by
  obtain ⟨r, hqr, hrp⟩ := exists_between hqp
  obtain ⟨ε₁, hε₁, key₁⟩ := exists_tells_part hq hqr (hrp.trans hp) (by positivity : 0 < δ / 6) N
  obtain ⟨ε, hε, key⟩ := exists_tells_part (hq.trans hqr) hrp hp hε₁ N
  refine ⟨ε, hε, fun L _ h l d a b x₁ x₂ y₁ y₂ hh hl hx₂ hy₂ ha hab hb hy h₁ => ?_⟩
  have hhL : h + 2 ≤ L := by omega
  have hN : N * d ≤ 2 ^ N * d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hd : 0 < d := Nat.pos_of_ne_zero fun h4 => by rw [h4, mul_zero] at hl; omega
  -- a short piece of each side
  obtain ⟨a₁, a₂, -, i₂, i₃, i₄, h₂⟩ := key L h l 0 l 0 0 l d hh (by omega) hhL hd (by omega) le_rfl
    (by omega) le_rfl (.inl rfl) (by omega)
    (h₁.column (x₁ := 0) (y₁ := 0) (zero_add _) (zero_add _) (by omega) (by omega))
  obtain ⟨b₁, b₂, -, k₂, k₃, k₄, h₃⟩ := key₁ L h l a₁ a₂ 0 0 l d hh (by omega) hhL hd i₂ i₃
    (by omega) le_rfl (.inl rfl) (by omega) (h₂.flip (by omega))
  clear h₂
  wlog hab : a₁ ≤ b₁ generalizing a₁ a₂ b₁ b₂
  · exact this b₁ b₂ k₂ k₃ k₄ a₁ a₂ i₂ i₃ i₄ (h₃.flip (by omega)) (by omega)
  -- pieces that lie opposite to each other
  obtain ⟨n, hn, hn', h₄⟩ : ∃ n, n ≤ l ∧ n ≤ a₁ + 2 * d ∧
      Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (box L a₁ n 0 0) (box L a₁ n h h) δ := by
    rcases lt_or_ge b₁ (a₁ + d) with h₅ | h₅
    · refine ⟨max a₂ b₂, by omega, by omega, h₃.mono subset_rfl (fun v hv => ?_) (fun v hv => ?_)
        (by linarith)⟩ <;>
      · rw [mem_box] at *; omega
    · have hR : ∀ x₁ x₂ y, x₂ ≤ l → y = 0 ∨ y = h → box L x₁ x₂ y y ⊆ rim L l h :=
        fun x₁ x₂ y hx hy v hv => by
          rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
      have hlt : ∀ u v : ZMod L × ZMod L, (u ∈ box L a₁ a₂ 0 0 ∧ v ∈ box L b₁ b₂ 0 0 ∨
          u ∈ box L b₁ b₂ 0 0 ∧ v ∈ box L b₁ b₂ h h ∨
            u ∈ box L b₁ b₂ h h ∧ v ∈ box L a₁ a₂ h h) →
          rimPlace l h 0 u < rimPlace l h 0 v := fun u v huv => by
        simp only [mem_box] at huv
        obtain ⟨i, h5, hi⟩ := exists_rimPlace_eq (x := l) (y := h) 0 u
        obtain ⟨j, h6, hj⟩ := exists_rimPlace_eq (x := l) (y := h) 0 v
        rw [h5, h6]
        clear h5 h6
        split_ifs <;> omega
      exact ⟨a₂, i₃, by omega, (Tells.cross (by omega) hh (by omega) hhL ⟨hq, by linarith⟩ 0
        (hR _ _ _ i₃ (.inl rfl)) (hR _ _ _ k₃ (.inl rfl)) (hR _ _ _ k₃ (.inr rfl))
        (hR _ _ _ i₃ (.inr rfl)) (fun u hu v hv => hlt u v (.inl ⟨hu, hv⟩))
        (fun u hu v hv => hlt u v (.inr (.inl ⟨hu, hv⟩)))
        (fun u hu v hv => hlt u v (.inr (.inr ⟨hu, hv⟩))) h₃ (h₃.flip (by omega))).mono subset_rfl
          subset_rfl subset_rfl (by linarith)⟩
  -- the pieces may be anywhere
  refine h₄.add (((a - a₁ : ℕ) : ZMod L), (y₁ : ZMod L)) (fun v hv => ?_) (fun v hv => ?_)
    fun v hv => ?_
  all_goals
    rw [mem_box] at *
    rw [Prod.fst_add, Prod.snd_add, val_add_natCast (a := l) (by omega) (by omega),
      val_add_natCast (a := h) (by omega) (by omega)]
    omega

end ComparisonTheorems.RandomBond

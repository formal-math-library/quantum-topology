/-
Short pieces of a side of a box.
-/
import Canon.Lemmas.FerromagneticPoint.LongWalls

/-!
# Short pieces of a side

Two pieces of the long sides of a box are known from each other.  Then with less noise a short part
of one of them is known from the other.

## Main results

* `ComparisonTheorems.RandomBond.exists_tells_part`: short parts of the pieces.
-/

open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

/-- **A short part is enough.** A piece of the lower or of the upper side of a box that is known
from another piece of the upper side is with less noise known from a short part of it. -/
theorem exists_tells_part {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ} (hδ : 0 < δ)
    (J : ℕ) :
    ∃ ε > 0, ∀ (L : ℕ) [NeZero L] (h l a₁ a₂ y b₁ b₂ d : ℕ), 0 < h → l + 2 ≤ L → h + 2 ≤ L →
      0 < d → a₁ ≤ a₂ → a₂ ≤ l → b₁ ≤ b₂ → b₂ ≤ l → y = 0 ∨ y = h ∧ (a₂ < b₁ ∨ b₂ < a₁) →
      b₂ < b₁ + 2 ^ J * d →
      Tells (edgeFaces L) (fun _ => p) (box L 0 l 0 h) (box L a₁ a₂ y y) (box L b₁ b₂ h h) ε →
      ∃ c₁ c₂, b₁ ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b₂ ∧ c₂ < c₁ + d ∧
        Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (box L a₁ a₂ y y) (box L c₁ c₂ h h) δ := by
  induction J generalizing p with
  | zero =>
    exact ⟨δ, hδ, fun L _ h l a₁ a₂ y b₁ b₂ d _ _ _ _ _ _ hb _ _ hd h₁ => ⟨b₁, b₂, le_rfl, hb,
      le_rfl, by omega, h₁.of_noise_le (fun _ => hqp.le) fun _ => hp.le⟩⟩
  | succ J ih =>
    obtain ⟨q', hqq', hq'p⟩ := exists_between hqp
    obtain ⟨ε₁, hε₁, ih⟩ := ih hqq' (hq'p.trans hp)
    obtain ⟨ε, hε, key⟩ := exists_box_tells_or_tells (hq.trans hqq') hq'p hp hε₁
    refine ⟨min ε₁ ε, lt_min hε₁ hε, fun L _ h l a₁ a₂ y b₁ b₂ d hh hl hhL hd' ha ha₂ hb hb₂ hab hd
      h₁ => ?_⟩
    have hJ : 2 ^ (J + 1) * d = 2 ^ J * d + 2 ^ J * d := by ring
    have hJ' : 0 < 2 ^ J * d := by positivity
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = b₁ + 2 ^ J * d := ⟨_, Nat.sub_add_cancel (by omega)⟩
    rcases le_or_gt b₂ m with hbm | hbm
    · exact ih L h l a₁ a₂ y b₁ b₂ d hh hl hhL hd' ha ha₂ hb hb₂ hab (by omega)
        ((h₁.of_noise_le (fun _ => hq'p.le) fun _ => hp.le).mono subset_rfl subset_rfl subset_rfl
          (min_le_left _ _))
    have h2 : ((h : ZMod L)).val = h := ZMod.val_natCast_of_lt (by omega)
    have hlt : ∀ (u v : ZMod L × ZMod L), (u ∈ box L b₁ m h h ∧ v ∈ box L a₁ a₂ y y ∨
        u ∈ box L a₁ a₂ y y ∧ v ∈ box L (m + 1) b₂ h h) →
        rimPlace l h (2 * h + l + (l - m)) u < rimPlace l h (2 * h + l + (l - m)) v :=
          fun u v huv => by
      simp only [mem_box] at huv
      obtain ⟨i, h5, hi⟩ := exists_rimPlace_eq (x := l) (y := h) (2 * h + l + (l - m)) u
      obtain ⟨j, h6, hj⟩ := exists_rimPlace_eq (x := l) (y := h) (2 * h + l + (l - m)) v
      rw [h5, h6]
      clear h5 h6
      split_ifs <;> omega
    have hR : ∀ x₁ x₂, x₂ ≤ l → box L x₁ x₂ h h ⊆ rim L l h := fun x₁ x₂ hx v hv => by
      rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
    have hA : box L a₁ a₂ y y ⊆ rim L l h := fun v hv => by
      rw [mem_box] at hv; simp only [rim, Set.mem_ofPred_eq, mem_box]; omega
    have hS : box L b₁ b₂ h h ⊆ box L b₁ m h h ∪ box L (m + 1) b₂ h h := fun v hv => by
      simp only [Set.mem_union, mem_box] at *; omega
    have hne : ∀ x₁ x₂ z, x₁ ≤ x₂ → x₂ ≤ l → z ≤ h → (box L x₁ x₂ z z).Nonempty :=
      fun x₁ x₂ z hx hx' hz => by
        have h3 : ((x₁ : ZMod L)).val = x₁ := ZMod.val_natCast_of_lt (by omega)
        have h4 : ((z : ZMod L)).val = z := ZMod.val_natCast_of_lt (by omega)
        exact ⟨(x₁, z), by rw [mem_box]; dsimp only; omega⟩
    rcases key L l h (box L a₁ a₂ y y) (box L b₁ m h h) (box L (m + 1) b₂ h h)
      (2 * h + l + (l - m)) (by omega) hh hl hhL hA (hR _ _ (by omega)) (hR _ _ hb₂)
      (hne _ _ _ ha ha₂ (by omega)) (hne _ _ _ (by omega) (by omega) le_rfl)
      (fun u hu v hv => linked_box (by omega) subset_rfl (fun v hv => (hA hv).1) hu hv)
      (fun u hu v hv => hlt u v (.inl ⟨hu, hv⟩)) (fun u hu v hv => hlt u v (.inr ⟨hu, hv⟩))
      (h₁.mono subset_rfl subset_rfl hS (min_le_right _ _)) with h₃ | h₃
    · obtain ⟨c₁, c₂, k₁, k₂, k₃, k₄, h₄⟩ := ih L h l a₁ a₂ y b₁ m d hh hl hhL hd' ha ha₂ (by omega)
        (by omega) (by omega) (by omega) h₃
      exact ⟨c₁, c₂, k₁, k₂, by omega, k₄, h₄⟩
    · obtain ⟨c₁, c₂, k₁, k₂, k₃, k₄, h₄⟩ := ih L h l a₁ a₂ y (m + 1) b₂ d hh hl hhL hd' ha ha₂
        (by omega) hb₂ (by omega) (by omega) h₃
      exact ⟨c₁, c₂, by omega, k₂, k₃, k₄, h₄⟩

end ComparisonTheorems.RandomBond

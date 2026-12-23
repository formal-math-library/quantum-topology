/-
Rings of rectangles around the torus.
-/
import Canon.Lemmas.FerromagneticPoint.Rectangles
import Canon.Lemmas.FerromagneticPoint.TorusClasses

/-!
# Rings of rectangles around the torus

Two rectangles that overlap in two squares form a ring around the torus.  If both tell their left
side from their right side, and the squares tell their lower side from their upper side, then the
ring tells periodic from antiperiodic boundary conditions.

## Main results

* `ComparisonTheorems.RandomBond.exists_ring_rule`: a ring sees the boundary conditions.
* `ComparisonTheorems.RandomBond.wallError_le_of_rectTells`: two rings see all of them.
* `ComparisonTheorems.RandomBond.tendsto_wallError`: the finite-size criterion for the walls.
-/

open Filter Finset
open ToricCode (edgeFaces)
open scoped Classical Function Topology

namespace ComparisonTheorems.RandomBond

variable {L : ℕ} [NeZero L] {q ε : ℝ} {a m n y : ℕ}

/-- Coordinates after a translation, over the seam or not. -/
theorem val_add_natCast_cases (v : ZMod L) {x : ℕ} (hx : x < L) :
    v.val + x < L ∧ (v + (x : ZMod L)).val = v.val + x ∨
      L ≤ v.val + x ∧ (v + (x : ZMod L)).val + L = v.val + x := by
  have hv := v.val_lt
  have := ZMod.val_natCast_of_lt (n := L) hx
  rcases lt_or_ge (v.val + x) L with h | h
  · exact .inl ⟨h, by rw [ZMod.val_add, this, Nat.mod_eq_of_lt h]⟩
  · refine .inr ⟨h, ?_⟩
    rw [ZMod.val_add, this, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A rectangle that runs over the seam of the torus. -/
theorem RectTells.seam (h : RectTells L q a n ε) (ha : m + a = L + n) (hm : m < L)
    (hy : y + n < L) : Tells (edgeFaces L) (fun _ => q)
      {v | (m ≤ v.1.val ∨ v.1.val ≤ n) ∧ y ≤ v.2.val ∧ v.2.val ≤ y + n} (box L m m y (y + n))
      (box L n n y (y + n)) ε := by
  refine Tells.add h ((m : ZMod L), (y : ZMod L)) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  all_goals
    rw [mem_box] at hv
    have h1 := val_add_natCast_cases v.1 hm
    have h2 := val_add_natCast hv.2.2 hy
    simp only [mem_box, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    omega

/-- The coordinates of the two faces at an edge. -/
theorem val_edgeFaces (hL : 1 < L) (e : ZMod L × ZMod L × Fin 2) :
    e.2.2 = 0 ∧ (edgeFaces L e).2.1.val = (edgeFaces L e).1.1.val ∧
        ((edgeFaces L e).2.2.val + 1 = (edgeFaces L e).1.2.val ∨
          (edgeFaces L e).1.2.val = 0 ∧ (edgeFaces L e).2.2.val + 1 = L) ∨
      e.2.2 = 1 ∧ (edgeFaces L e).2.2.val = (edgeFaces L e).1.2.val ∧
        ((edgeFaces L e).2.1.val + 1 = (edgeFaces L e).1.1.val ∨
          (edgeFaces L e).1.1.val = 0 ∧ (edgeFaces L e).2.1.val + 1 = L) := by
  have key : ∀ x : ZMod L, (x - 1).val + 1 = x.val ∨ x.val = 0 ∧ (x - 1).val + 1 = L := fun x => by
    have h := val_add_natCast_cases (x - 1) hL
    have := (x - 1).val_lt
    rw [Nat.cast_one, sub_add_cancel] at h
    omega
  obtain ⟨x, y, i⟩ := e
  fin_cases i
  · exact .inl ⟨rfl, rfl, key y⟩
  · exact .inr ⟨rfl, rfl, key x⟩

omit [NeZero L] in
/-- The bonds where antiperiodic boundary conditions are felt. -/
theorem seamBonds_eq {k : Fin 2 → ZMod 2} {e : ZMod L × ZMod L × Fin 2}
    (he : 1 ≤ (edgeFaces L e).1.2.val) :
    seamBonds L k e = if e.2.2 = 1 ∧ (edgeFaces L e).1.1.val = 0 then k 1 else 0 := by
  obtain ⟨x, y, i⟩ := e
  fin_cases i
  · have he' : 1 ≤ y.val := he
    have hy : y ≠ 0 := fun h => by simp [h] at he'
    simp [seamBonds, hy]
  · simp [seamBonds, edgeFaces, ZMod.val_eq_zero]

/-- **A ring.** Two rectangles and two squares around the torus tell periodic from antiperiodic
boundary conditions. -/
theorem exists_ring_rule (hq : 0 < q ∧ q < 1) (hn : 1 ≤ n) (hnm : n + 1 < m)
    (hmL : m + n + 3 ≤ L) (h₁ : RectTells L q (m + n) n ε) (h₂ : RectTells L q (L - m + n) n ε)
    (h : RectTells L q n n ε) : ∃ F : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ, (∀ c, 0 ≤ F c) ∧
      (∀ c x k, k 1 ≠ 0 → 1 ≤ F c + F (c + (cut (edgeFaces L) x + seamBonds L k))) ∧
      noiseMean (fun _ => q) F ≤ 6 * ε := by
  obtain ⟨F₁, h₁0, h₁1, h₁2, h₁3⟩ := h₁.row (x₁ := 0) (y₁ := 1) (zero_add _) rfl (by omega)
    (by omega)
  obtain ⟨F₂, h₂0, h₂1, h₂2, h₂3⟩ := h₂.seam (m := m) (y := 1) (by omega) (by omega)
    (by omega)
  -- the sides of the two squares
  set A : Bool → Bool → Set (ZMod L × ZMod L) := fun j k => cond j
    (cond k (box L m m 1 (1 + n)) (box L n n 1 (1 + n)))
    (cond k (box L (m + n) (m + n) 1 (1 + n)) (box L 0 0 1 (1 + n))) with hA
  have hw : Disjoint (box L m (m + n) 1 (1 + n)) (box L 0 n 1 (1 + n)) :=
    Set.disjoint_left.2 fun v hv hv' => by rw [mem_box] at hv hv'; omega
  have key := exists_rule_of_barriers (ends := edgeFaces L) (p := fun _ => q) (J := Bool)
    (K := Bool) (F := fun j => cond j F₁ F₂)
    (Q := fun j => cond j (inside (edgeFaces L) (box L 0 (m + n) 1 (1 + n))) (inside (edgeFaces L)
      {v | (m ≤ v.1.val ∨ v.1.val ≤ n) ∧ 1 ≤ v.2.val ∧ v.2.val ≤ 1 + n}))
    (W := fun k => cond k (box L m (m + n) 1 (1 + n)) (box L 0 n 1 (1 + n))) (A := A)
    (B := fun j k => A (!j) k)
    (X := {z | ∃ k : Fin 2 → ZMod 2, k 1 ≠ 0 ∧ z.1 = cut (edgeFaces L) z.2 + seamBonds L k})
    (fun _ => hq)
    (Bool.forall_bool.2 ⟨h₂0, h₁0⟩) (Bool.forall_bool.2 ⟨h₂1, h₁1⟩) (fun i j hij => ?_)
    (fun j k v hv => ?_) (fun j k e he he' => ?_) (fun z hz k e he => ?_) ?_
  · obtain ⟨F, h0, -, h2, h3⟩ := key
    refine ⟨F, h0, fun c x k hk => ?_, h3.trans ?_⟩
    · exact h2 (cut (edgeFaces L) x + seamBonds L k, x) ⟨k, hk, rfl⟩ c
    · -- barriers in the two squares
      have h4 := (h.column (x₁ := 0) (y₁ := 1) (zero_add _) rfl (by omega)
        (by omega)).witnessMean_le (fun _ => hq) (fun v hv => ?_)
        (Set.subset_iUnion (fun k => inside (edgeFaces L)
          (cond k (box L m (m + n) 1 (1 + n)) (box L 0 n 1 (1 + n)))) false) fun e he he' => ?_
      have h5 := (h.column (x₁ := m) (y₁ := 1) rfl rfl (by omega)
        (by omega)).witnessMean_le (fun _ => hq) (fun v hv => ?_)
        (Set.subset_iUnion (fun k => inside (edgeFaces L)
          (cond k (box L m (m + n) 1 (1 + n)) (box L 0 n 1 (1 + n)))) true) fun e he he' => ?_
      · have h6 := add_le_add h4 h5
        rw [← witnessMean_add] at h6
        rw [Fintype.sum_bool]
        refine (add_le_add (add_le_add h₁3 h₂3) ((witnessMean_mono (fun _ => hq)
          fun _ τ => ?_).trans h6)).trans_eq (by ring)
        refine ite_le_add fun h7 h8 => Bool.forall_bool.2 ⟨?_, ?_⟩
        · obtain ⟨a, u', hu', v', hv', h'⟩ := h7
          have := not_linked_of_linked (by omega) (by omega) (by omega) (by omega) hu' hv' h'
          exact ⟨a, Bool.forall_bool.2 this⟩
        · obtain ⟨a, u', hu', v', hv', h'⟩ := h8
          have := not_linked_of_linked (by omega) (by omega) (by omega) (by omega) hu' hv' h'
          exact ⟨a, Bool.forall_bool.2 this.symm⟩
      · rw [mem_box] at *; omega
      · obtain ⟨k | k, hk⟩ := Set.mem_iUnion.1 he
        · exact ⟨Set.disjoint_right.1 hw hk.1, Set.disjoint_right.1 hw hk.2⟩
        · exact absurd hk he'
      · rw [mem_box] at *; omega
      · obtain ⟨k | k, hk⟩ := Set.mem_iUnion.1 he
        · exact absurd hk he'
        · exact ⟨Set.disjoint_left.1 hw hk.1, Set.disjoint_left.1 hw hk.2⟩
  · cases i <;> cases j
    exacts [absurd rfl hij, hw.symm, hw, absurd rfl hij]
  · cases j <;> cases k <;> simp only [hA, cond_true, cond_false, Bool.not_true, Bool.not_false,
      mem_box] at hv ⊢ <;> omega
  · have := val_edgeFaces (by omega) e
    cases j <;> cases k <;> simp only [hA, cond_true, cond_false, inside, mem_box,
      Set.mem_ofPred_eq] at he he' ⊢ <;> omega
  · have h6 := val_edgeFaces (by omega) e
    obtain ⟨k', -, hk⟩ := hz
    have h7 : seamBonds L k' e = 0 := by
      cases k <;> simp only [cond_true, cond_false, inside, mem_box, Set.mem_ofPred_eq] at he <;>
        rw [seamBonds_eq (by omega), if_neg (by omega)]
    rw [hk, Pi.add_apply, h7, add_zero]
  · rintro ⟨g, σ⟩ ⟨k, hk, hg⟩ s
    obtain rfl : g = cut (edgeFaces L) σ + seamBonds L k := hg
    have h4 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    have hk1 : k 1 = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hk
    by_cases hs : s false = s true
    · -- the rectangle over the seam sees the boundary conditions
      set ρ : ZMod L × ZMod L → ZMod 2 := fun v => if v.1.val ≤ n then 1 else 0 with hρ
      refine ⟨false, fun χ hχ hχ' c => ?_⟩
      have h5 : F₂ (c + (cut (edgeFaces L) σ + seamBonds L k) + cut (edgeFaces L) χ) =
          F₂ (c + cut (edgeFaces L) (σ + χ + ρ)) := h₂1 fun e he => by
        have h6 := val_edgeFaces (by omega) e
        have h7 : seamBonds L k e = cut (edgeFaces L) ρ e := by
          simp only [inside, Set.mem_ofPred_eq] at he
          rw [seamBonds_eq (by omega), cut_apply, hk1]
          simp only [hρ]
          split_ifs <;> first | rfl | (exfalso; omega)
        simp only [Pi.add_apply, map_add, h7]
        ring
      refine le_of_le_of_eq (h₂2 c (σ + χ + ρ) (s true) (s false + 1) (by simp [hs])
        (fun v hv => ?_) fun v hv => ?_) (congrArg (F₂ c + ·) h5.symm)
      · rw [Pi.add_apply, Pi.add_apply, hχ true v hv, h4, hρ]
        rw [mem_box] at hv
        simp only [if_neg (show ¬v.1.val ≤ n by omega), add_zero]
      · rw [Pi.add_apply, Pi.add_apply, hχ false v hv, h4, hρ]
        rw [mem_box] at hv
        simp only [if_pos (show v.1.val ≤ n by omega)]
    · refine ⟨true, fun χ hχ hχ' c => ?_⟩
      have h5 : F₁ (c + (cut (edgeFaces L) σ + seamBonds L k) + cut (edgeFaces L) χ) =
          F₁ (c + cut (edgeFaces L) (σ + χ)) := h₁1 fun e he => by
        have h6 := val_edgeFaces (by omega) e
        have h7 : seamBonds L k e = 0 := by
          simp only [inside, mem_box, Set.mem_ofPred_eq] at he
          rw [seamBonds_eq (by omega), if_neg (by omega)]
        simp only [Pi.add_apply, map_add, h7, add_zero]
        ring
      refine le_of_le_of_eq (h₁2 c (σ + χ) _ _ hs (fun v hv => ?_) fun v hv => ?_)
        (congrArg (F₁ c + ·) h5.symm)
      · rw [Pi.add_apply, hχ false v hv, h4]
      · rw [Pi.add_apply, hχ true v hv, h4]

/-- **Two rings.** They tell all boundary conditions. -/
theorem wallError_le_of_rectTells (hq : 0 < q ∧ q < 1) (hn : 1 ≤ n) (hnm : n + 1 < m)
    (hmL : m + n + 3 ≤ L) (h₁ : RectTells L q (m + n) n ε) (h₂ : RectTells L q (L - m + n) n ε)
    (h : RectTells L q n n ε) : wallError L q ≤ 36 * ε := by
  obtain ⟨F, h0, h1, h2⟩ := exists_ring_rule hq hn hnm hmL h₁ h₂ h
  -- the other ring
  have h3 := noiseMean_comp (p := fun _ => q) (p' := fun _ => q) (swapBonds L) (fun _ => rfl) F
  refine (wallError_le_sum hq.1.le hq.2.le
    (F := fun k c => if k 1 ≠ 0 then F c else F (c ∘ swapBonds L)) (fun k c => ?_)
    fun k hk c x => ?_).trans ?_
  · split_ifs
    exacts [h0 _, h0 _]
  · by_cases hk1 : k 1 = 0
    · have hk0 : k 0 ≠ 0 := fun hk0 => hk (funext fun i => by fin_cases i <;> assumption)
      have h4 := h1 (c ∘ swapBonds L) (x ∘ Prod.swap) (k ∘ Fin.rev) hk0
      simp only [hk1, ne_eq, not_true_eq_false, if_false]
      convert h4 using 3
      ext ⟨x, y, i⟩
      fin_cases i <;> rfl
    · simpa only [ne_eq, hk1, not_false_eq_true, if_true] using h1 c x k hk1
  · refine (sum_le_card_nsmul _ _ (2 * (6 * ε)) fun k _ => mul_le_mul_of_nonneg_left ?_
      zero_le_two).trans_eq ?_
    · split_ifs
      exacts [h2, h3.trans_le h2]
    · rw [show #{k : Fin 2 → ZMod 2 | k ≠ 0} = 3 by decide, nsmul_eq_mul]
      push_cast
      ring

omit [NeZero L] in
/-- **The finite-size criterion for the walls.** If the bonds in one rectangle twice as long as high
tell its left side from its right side well enough, then the walls around large tori are seen. -/
theorem tendsto_wallError (hq : 0 < q ∧ q < 1) {b : ℕ} (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) :
    Tendsto (fun n : ℕ => wallError (n + 2) q) atTop (𝓝 0) := by
  refine (tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le ?_, fun δ hδ => ?_⟩)
  · exact pairProb_nonneg (noise_nonneg (fun _ => hq.1.le) fun _ => hq.2.le) _
  · obtain ⟨N, hN⟩ := exists_rectTells hq hb h (show 0 < δ / 72 by positivity)
    filter_upwards [eventually_ge_atTop (8 * N + 100)] with n hn
    have h1 (a : ℕ) (ha : 8 * a ≤ 6 * n) := hN ((n + 2) / 8) (by omega) (n + 2) a (by omega)
      (by omega) (by omega)
    refine (wallError_le_of_rectTells hq (n := (n + 2) / 8) (m := (n + 2) / 2) (by omega) (by omega)
      (by omega) (h1 _ (by omega)) (h1 _ (by omega)) (h1 _ (by omega))).trans_lt ?_
    have h2 : (1 : ℝ) ≤ ((n + 2) / 8 : ℕ) := Nat.one_le_cast.2 (by omega)
    have h3 := div_le_self (show 0 ≤ δ / 72 by positivity) h2
    linarith

end ComparisonTheorems.RandomBond

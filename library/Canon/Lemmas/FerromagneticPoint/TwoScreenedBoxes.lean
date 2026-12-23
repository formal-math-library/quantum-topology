/-
Two boxes that are screened with the same constant.
-/
import Canon.Lemmas.FerromagneticPoint.Segments
import Canon.Lemmas.FerromagneticPoint.ToldRegions
import Canon.Lemmas.FerromagneticPoint.TorusLayers

/-!
# Two boxes that are screened with the same constant

If the difference of the truth and a sample of the posterior is screened from each of two boxes, then
it is constant on both after a turn.  The two constants agree with high probability if the bonds tell
the relative sign of the two boxes.  On the torus boxes at any distance are compared by a chain of
boxes in between.

## Main results

* `AdditionalLemmas.RandomBond.pairProb_ne_le`: two constants that are told to agree.
* `AdditionalLemmas.RandomBond.pairProb_not_isScreened_union_le`: a chain of regions.
* `AdditionalLemmas.RandomBond.exists_pairProb_not_isScreened_le`: two boxes on the torus.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond
open ToricCode (edgeFaces)

namespace AdditionalLemmas.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ}

/-- The probability of an event for the difference of the truth and the sample. -/
theorem pairProb_eq_witnessMean (D : Set (V → ZMod 2)) :
    pairProb (noise p) (cut ends) (fun x s => x + s ∈ D) =
      witnessMean ends p Set.univ fun _ τ => if τ ∈ D then 1 else 0 := by
  have h : seen p Set.univ = p := funext fun e => if_pos (Set.mem_univ e)
  rw [pairProb, pairMean_eq_sum fun x s g => ?_, witnessMean, h]
  · simp only [zero_add]
    rfl
  · rw [add_add_add_comm, add_self, add_zero]

/-- **Told constants.** If the bonds tell the relative sign of `A` and `B`, then the difference of
the truth and the sample can rarely be turned, along bonds at which it changes, such that it has
different constants on `A` and `B`. -/
theorem pairProb_ne_le (h : ∀ e, 0 < p e ∧ p e < 1) {A B : Set V} {ε : ℝ}
    (hT : Tells ends p Set.univ A B ε) :
    pairProb (noise p) (cut ends) (fun x s => x + s ∈ {τ | ∃ χ : V → ZMod 2,
      (∀ e, cut ends χ e = 0 ∨ cut ends χ e = cut ends τ e) ∧
        ∃ a b, a ≠ b ∧ (∀ v ∈ A, χ v = a) ∧ ∀ v ∈ B, χ v = b}) ≤ 2 * ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := hT
  rw [pairProb_eq_witnessMean]
  set D : Set (V → ZMod 2) := {τ | ∃ χ : V → ZMod 2,
      (∀ e, cut ends χ e = 0 ∨ cut ends χ e = cut ends τ e) ∧
        ∃ a b, a ≠ b ∧ (∀ v ∈ A, χ v = a) ∧ ∀ v ∈ B, χ v = b} with hD
  have h4 : ∀ τ, ∃ χ : V → ZMod 2, τ ∈ D → (∀ e, cut ends χ e = 0 ∨ cut ends χ e = cut ends τ e) ∧
        ∃ a b, a ≠ b ∧ (∀ v ∈ A, χ v = a) ∧ ∀ v ∈ B, χ v = b := fun τ => by
    by_cases hτ : τ ∈ D
    · exact hτ.imp fun χ hχ _ => hχ
    · exact ⟨0, fun h => absurd h hτ⟩
  choose χ hχ using h4
  refine (witnessMean_le_two_mul h h0 h1 (χ := χ) (fun τ hτ e _ => (hχ τ hτ).1 e)
    (fun τ _ e _ he => absurd (Set.mem_univ e) he) fun τ hτ c => ?_).trans (by linarith)
  obtain ⟨a, b, hab, ha, hb⟩ := (hχ τ hτ).2
  exact h2 c _ a b hab ha hb

/-- **A chain of regions.** If neighbours in a chain of regions are told to have the same sign, and
the difference of the truth and the sample is screened from each region, then it is screened from
the union of the first and the last one. -/
theorem pairProb_not_isScreened_union_le (h : ∀ e, 0 < p e ∧ p e < 1) {U U' : ℕ → Set V} {k : ℕ}
    {ε η : ℝ} (hT : ∀ i < k, Tells ends p Set.univ (U i) (U (i + 1)) ε)
    (hU : ∀ i < k, Disjoint (U' i) (U (i + 1)) ∧ Disjoint (U' (i + 1)) (U i))
    (hU' : Disjoint (U' 0) (U k) ∧ Disjoint (U' k) (U 0))
    (hη : ∀ i ≤ k, pairProb (noise p) (cut ends)
      (fun x s => ¬IsScreened ends (U i) (U' i) (x + s)) ≤ η) :
    pairProb (noise p) (cut ends)
        (fun x s => ¬IsScreened ends (U 0 ∪ U k) (U' 0 ∪ U' k) (x + s)) ≤
      (k + 1) * η + k * (2 * ε) := by
  set D : ℕ → Set (V → ZMod 2) := fun i => {τ | ∃ χ : V → ZMod 2,
    (∀ e, cut ends χ e = 0 ∨ cut ends χ e = cut ends τ e) ∧
      ∃ a b, a ≠ b ∧ (∀ v ∈ U i, χ v = a) ∧ ∀ v ∈ U (i + 1), χ v = b} with hD
  have h01 : ∀ a b c : ZMod 2, (a ≠ 0 → c ≠ 0) → (b ≠ 0 → c ≠ 0) →
      c + (a + b) = 0 ∨ c + (a + b) = c := by decide
  refine (pairProb_le_sum (fun c => (noise_pos h c).le) (J := (range (k + 1)).disjSum (range k))
    (R := Sum.elim (fun i x s => ¬IsScreened ends (U i) (U' i) (x + s))
      fun i x s => x + s ∈ D i) fun x s hxs => ?_).trans ?_
  · by_contra! hc
    have hc₁ : ∀ i ≤ k, IsScreened ends (U i) (U' i) (x + s) := fun i hi =>
      not_not.1 (hc (.inl i) (inl_mem_disjSum.2 (mem_range.2 (by omega))))
    have hc₂ : ∀ i < k, x + s ∉ D i := fun i hi =>
      hc (.inr i) (inr_mem_disjSum.2 (mem_range.2 hi))
    generalize x + s = τ at hxs hc₁ hc₂
    choose! σ hσ hσ' a ha using hc₁
    -- all constants agree
    have hstep : ∀ i < k, a i = a (i + 1) := fun i hi => by
      by_contra hne
      refine hc₂ i hi ⟨τ + (σ i + σ (i + 1)), fun e => ?_, a i, a (i + 1), hne, fun v hv => ?_,
        fun v hv => ?_⟩
      · rw [map_add, map_add, Pi.add_apply, Pi.add_apply]
        exact h01 _ _ _ (hσ' i hi.le e) (hσ' (i + 1) hi e)
      · rw [Pi.add_apply, Pi.add_apply, hσ (i + 1) hi v fun h' =>
          Set.disjoint_left.1 (hU i hi).2 h' hv, add_zero, ha i hi.le v hv]
      · rw [Pi.add_apply, Pi.add_apply, hσ i hi.le v fun h' =>
          Set.disjoint_left.1 (hU i hi).1 h' hv, zero_add, ha (i + 1) hi v hv]
    have hall : ∀ i ≤ k, a i = a 0 := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih => exact fun hi => (hstep i hi).symm.trans (ih (by omega))
    refine hxs ⟨σ 0 + σ k, fun v hv => ?_, fun e he => ?_, a 0, fun v hv => ?_⟩
    · rw [Set.mem_union, not_or] at hv
      rw [Pi.add_apply, hσ 0 (Nat.zero_le k) v hv.1, hσ k le_rfl v hv.2, add_zero]
    · rw [map_add, Pi.add_apply] at he
      by_cases h0 : cut ends (σ 0) e = 0
      · exact hσ' k le_rfl e (by rwa [h0, zero_add] at he)
      · exact hσ' 0 (Nat.zero_le k) e h0
    · rcases hv with hv | hv
      · rw [Pi.add_apply, hσ k le_rfl v fun h' => Set.disjoint_left.1 hU'.2 h' hv, add_zero,
          ha 0 (Nat.zero_le k) v hv]
      · rw [Pi.add_apply, hσ 0 (Nat.zero_le k) v fun h' => Set.disjoint_left.1 hU'.1 h' hv,
          zero_add, ha k le_rfl v hv, hall k le_rfl]
  · rw [sum_disjSum]
    refine add_le_add ((sum_le_sum fun i hi => hη i (by rw [mem_range] at hi; omega)).trans_eq ?_)
      ((sum_le_sum fun i hi => pairProb_ne_le h (hT i (mem_range.1 hi))).trans_eq ?_)
    · rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      rfl
    · rw [sum_const, card_range, nsmul_eq_mul]

end Network

section Torus

variable {L : ℕ} [NeZero L] {q : ℝ}

omit [NeZero L] in
/-- The triangle inequality on the torus. -/
theorem radius_sub_le (u v w : ZMod L × ZMod L) :
    radius (u - v) ≤ radius (w - u) + radius (w - v) := by
  have h : ∀ a b c : ZMod L, (a - b).valMinAbs.natAbs ≤
      (c - a).valMinAbs.natAbs + (c - b).valMinAbs.natAbs := fun a b c => by
    have := (ZMod.natAbs_valMinAbs_add_le (-(c - a)) (c - b)).trans (Int.natAbs_add_le _ _)
    rwa [ZMod.natAbs_valMinAbs_neg, show -(c - a) + (c - b) = a - b by ring] at this
  exact max_le ((h _ _ w.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h _ _ w.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The distance of a face with small coordinates. -/
theorem radius_intCast {c d : ℤ} (hc : 2 * c.natAbs < L) (hd : 2 * d.natAbs < L) :
    radius ((c : ZMod L), (d : ZMod L)) = max c.natAbs d.natAbs := by
  rw [radius, (ZMod.valMinAbs_spec (c : ZMod L) c).2 ⟨rfl, by constructor <;> omega⟩,
    (ZMod.valMinAbs_spec (d : ZMod L) d).2 ⟨rfl, by constructor <;> omega⟩]

/-- A segment is near its end. -/
theorem radius_le_of_mem_box {x y b : ℕ} {w : ZMod L × ZMod L} (hw : w ∈ box L x x y (y + b)) :
    radius (w - ((x : ZMod L), (y : ZMod L))) ≤ b := by
  rw [mem_box] at hw
  have h1 : w.1 - x = (0 : ℕ) := by
    rw [← ZMod.natCast_zmod_val w.1, show w.1.val = x by omega, sub_self, Nat.cast_zero]
  have h2 : w.2 - y = (w.2.val - y : ℕ) := by
    rw [Nat.cast_sub hw.2.1, ZMod.natCast_zmod_val]
  have h3 : ∀ j : ℕ, (j : ZMod L).valMinAbs.natAbs ≤ j := fun j => by
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  rw [radius, Prod.fst_sub, Prod.snd_sub, h1, h2]
  exact max_le ((h3 0).trans (Nat.zero_le b)) ((h3 _).trans (by omega))

/-- **Two boxes.** If the errors of all long rectangles are small, then the bonds tell the relative
sign of two boxes that are not too far from each other. -/
theorem tells_boxes (hq : 0 < q ∧ q < 1) {b k m R : ℕ} {δ : ℝ} (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (h : ∀ n ≥ b, ∀ a ≤ 16 * n, a + 2 ≤ L → 2 * n + 2 ≤ L → RectTells L q a n (δ / n))
    (hm : m = 4 ^ k * b) (hL : 3 * m + 2 ≤ L) (hR : b ≤ R) (u : ZMod L × ZMod L) {c d : ℤ}
    (hc : c.natAbs ≤ m) (hd : d.natAbs ≤ m) :
    Tells (edgeFaces L) (fun _ => q) Set.univ {w | radius (w - u) ≤ R}
      {w | radius (w - (u + ((c : ZMod L), (d : ZMod L)))) ≤ R} (22 * (δ / b)) := by
  have hcast : ∀ c : ℤ, (((-c).toNat : ℕ) : ZMod L) + c = (c.toNat : ℕ) := fun c => by
    have : (((-c).toNat : ℕ) : ℤ) + c = (c.toNat : ℕ) := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod L) this
  refine (tells_segments hq hb hδ h k hm hL (x := (-c).toNat) (y := (-d).toNat) (x' := c.toNat)
    (y' := d.toNat) (by omega) (by omega) (by omega) (by omega)).add
      (u - (((-c).toNat : ZMod L), ((-d).toNat : ZMod L))) (Set.mapsTo_univ _ _) (fun w hw => ?_)
      fun w hw => ?_
  · have := radius_le_of_mem_box hw
    rw [Set.mem_ofPred_eq, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg]
    exact this.trans hR
  · have := radius_le_of_mem_box hw
    rw [Set.mem_ofPred_eq, show w + (u - (((-c).toNat : ZMod L), ((-d).toNat : ZMod L))) -
      (u + ((c : ZMod L), (d : ZMod L))) = w - ((c.toNat : ZMod L), (d.toNat : ZMod L)) by
        rw [← hcast c, ← hcast d, ← Prod.mk_add_mk]
        abel]
    exact this.trans hR

omit [NeZero L] in
/-- **Two boxes on the torus.** Suppose that the bonds in one rectangle twice as long as high tell
its left side from its right side well enough.  Then the difference of the truth and the sample is
screened from two large boxes that are far from each other, with the same constant, up to the
probability that it is not screened from one box. -/
theorem exists_pairProb_not_isScreened_le (hq : 0 < q ∧ q < 1) {b : ℕ} (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ R₀, ∀ R ≥ R₀, ∀ R', ∃ L₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ η : ℝ,
      (∀ u, pairProb (noise fun _ => q) (cut (edgeFaces L)) (fun x s => ¬IsScreened (edgeFaces L)
        {w | radius (w - u) ≤ R} {w | radius (w - u) ≤ R'} (x + s)) ≤ η) →
      ∀ v, 8 * (R + R' + 2) ≤ radius v →
        pairProb (noise fun _ => q) (cut (edgeFaces L)) (fun x s => ¬IsScreened (edgeFaces L)
          ({w | radius w ≤ R} ∪ {w | radius (w - v) ≤ R})
          ({w | radius w ≤ R'} ∪ {w | radius (w - v) ≤ R'}) (x + s)) ≤ 9 * η + δ := by
  obtain ⟨N, hN⟩ := exists_rectTells hq hb h (show 0 < δ / 352 by positivity)
  refine ⟨N + 5, fun R hR R' => ⟨12 * (N + 5), fun L _ hL η hη v hv => ?_⟩⟩
  -- the largest scale
  obtain ⟨k, hk, hk'⟩ : ∃ k, 3 * (4 ^ k * (N + 5)) + 2 ≤ L ∧ L < 12 * (4 ^ k * (N + 5)) + 2 := by
    have hd0 : 0 < 3 * (N + 5) := by omega
    have h1 := Nat.pow_log_le_self 4 (Nat.div_pos (show 3 * (N + 5) ≤ L - 2 by omega) hd0).ne'
    have h2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) ((L - 2) / (3 * (N + 5)))
    rw [Nat.le_div_iff_mul_le hd0] at h1
    rw [Nat.div_lt_iff_lt_mul hd0, pow_succ] at h2
    exact ⟨Nat.log 4 ((L - 2) / (3 * (N + 5))), by
      have : 3 * (4 ^ Nat.log 4 ((L - 2) / (3 * (N + 5))) * (N + 5)) =
        4 ^ Nat.log 4 ((L - 2) / (3 * (N + 5))) * (3 * (N + 5)) := by ring
      omega, by
      have : 12 * (4 ^ Nat.log 4 ((L - 2) / (3 * (N + 5))) * (N + 5)) =
        4 ^ Nat.log 4 ((L - 2) / (3 * (N + 5))) * 4 * (3 * (N + 5)) := by ring
      omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 4 ^ k * (N + 5) := ⟨_, rfl⟩
  have hm5 : 1 * (N + 5) ≤ 4 ^ k * (N + 5) :=
    Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  rw [← hm] at hk hk' hm5
  -- eight steps from `0` to `v`
  have hv1 := ZMod.natAbs_valMinAbs_le v.1
  have hv2 := ZMod.natAbs_valMinAbs_le v.2
  have hv' : 8 * (R + R' + 2) ≤ max v.1.valMinAbs.natAbs v.2.valMinAbs.natAbs := hv
  have hvc : ((v.1.valMinAbs : ZMod L), (v.2.valMinAbs : ZMod L)) = v :=
    Prod.ext (ZMod.coe_valMinAbs v.1) (ZMod.coe_valMinAbs v.2)
  generalize v.1.valMinAbs = c at hv1 hv' hvc
  generalize v.2.valMinAbs = d at hv2 hv' hvc
  set u : ℕ → ZMod L × ZMod L := fun i => ((i * c / 8 : ℤ), (i * d / 8 : ℤ)) with hu
  set e : ℕ → ℤ → ℤ := fun i c => (i * c + c) / 8 - i * c / 8 with he
  have hstep : ∀ i, u (i + 1) = u i + ((e i c : ZMod L), (e i d : ZMod L)) := fun i => by
    have : ∀ c : ℤ, ((i + 1 : ℕ) * c / 8 : ℤ) = i * c / 8 + e i c := fun c => by
      rw [he, Nat.cast_succ, add_one_mul]
      exact (add_sub_cancel _ _).symm
    simp only [hu, this, Int.cast_add, Prod.mk_add_mk]
  have he' : ∀ i (c : ℤ), (e i c).natAbs ≤ c.natAbs / 8 + 1 ∧ c.natAbs / 8 ≤ (e i c).natAbs + 1 :=
    fun i c => by
      simp only [he]
      omega
  have hu0 : u 0 = 0 := by simp [hu]
  have hu8 : u 8 = v := by
    rw [← hvc]
    simp only [hu]
    norm_num
  have hdisj : ∀ (r r' : ℕ) (x y : ZMod L × ZMod L), r + r' < radius (x - y) →
      Disjoint {w | radius (w - x) ≤ r} {w | radius (w - y) ≤ r'} := fun r r' x y hxy =>
    Set.disjoint_left.2 fun w hw hw' => by
      rw [Set.mem_ofPred_eq] at hw hw'
      have := radius_sub_le x y w
      omega
  have hrad : ∀ i, R + R' < radius (u (i + 1) - u i) := fun i => by
    have h1 := he' i c
    have h2 := he' i d
    rw [hstep, add_sub_cancel_left, radius_intCast (by omega) (by omega)]
    omega
  have hneg : ∀ x y : ZMod L × ZMod L, radius (x - y) = radius (y - x) := fun x y => by
    rw [← neg_sub y x, radius, radius, Prod.fst_neg, Prod.snd_neg, ZMod.natAbs_valMinAbs_neg,
      ZMod.natAbs_valMinAbs_neg]
  have key := pairProb_not_isScreened_union_le (ends := edgeFaces L) (p := fun _ => q)
    (fun _ => hq) (k := 8) (U := fun i => {w | radius (w - u i) ≤ R})
    (U' := fun i => {w | radius (w - u i) ≤ R'}) (ε := 22 * (δ / 352 / (N + 5 : ℕ))) (η := η)
    (fun i _ => ?_) (fun i _ => ⟨hdisj _ _ _ _ ?_, hdisj _ _ _ _ ?_⟩)
    ⟨hdisj _ _ _ _ ?_, hdisj _ _ _ _ ?_⟩ fun i _ => hη (u i)
  · simp only [hu0, hu8, sub_zero] at key
    refine key.trans ?_
    have : δ / 352 / (N + 5 : ℕ) ≤ δ / 352 :=
      div_le_self (by positivity) (Nat.one_le_cast.2 (by omega))
    push_cast at this ⊢
    linarith
  · have h1 := he' i c
    have h2 := he' i d
    rw [hstep]
    exact tells_boxes hq (by omega) (by positivity) (fun n hn a ha h1 h2 =>
      hN n (by omega) L a ha h1 h2) hm hk hR (u i) (by omega) (by omega)
  · have := hrad i
    rw [hneg]
    omega
  · have := hrad i
    omega
  · rw [hneg, hu0, hu8, sub_zero]
    omega
  · rw [hu0, hu8, sub_zero]
    omega

end Torus

end AdditionalLemmas.RandomBond

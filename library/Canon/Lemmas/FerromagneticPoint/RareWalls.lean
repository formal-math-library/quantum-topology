/-
Walls with ends are rare.
-/
import Canon.Lemmas.FerromagneticPoint.RimOrder
import Canon.Lemmas.FerromagneticPoint.Tells

/-!
# Walls with ends are rare

The truth and a sample of the posterior differ along walls.  If the bonds in a box tell its left
side from its right side well enough, then a wall rarely separates these sides: it enters and leaves
the box at one of few pairs of places, and turning over the bonds along it exchanges the sides.

## Main results

* `AdditionalLemmas.RandomBond.pairProb_le_of_exchange`: exchange along a wall with ends.
* `AdditionalLemmas.RandomBond.exists_wall`: a box without a constant crossing has a wall.
* `AdditionalLemmas.RandomBond.pairProb_not_linked_le`: most boxes have a constant crossing.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond
open ToricCode (edgeFaces)

namespace AdditionalLemmas.RandomBond

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ}

omit [DecidableEq E] in
/-- The weight of what is seen, when the wrong bonds are those of `c`, does not depend on the
truth. -/
theorem sum_noise_add_cut (c : E → ZMod 2) (y : V → ZMod 2) :
    ∑ τ, noise p (c + cut ends y + cut ends τ) = ∑ τ, noise p (c + cut ends τ) :=
  Fintype.sum_equiv (Equiv.addLeft y) _ _ fun τ => by
    rw [Equiv.coe_addLeft, map_add, add_assoc]

/-- The mean of the quotient of the weights of what is seen and of the same with the bonds of `κ`
turned over is one. -/
theorem noiseMean_div (h : ∀ e, 0 < p e ∧ p e < 1) (κ : E → ZMod 2) :
    noiseMean p (fun c => (∑ τ, noise p (c + κ + cut ends τ)) / ∑ τ, noise p (c + cut ends τ)) =
      1 := by
  have hZ : ∀ c, 0 < ∑ τ, noise p (c + cut ends τ) := fun c =>
    sum_pos (fun _ _ => noise_pos h _) univ_nonempty
  have hV : (Fintype.card (V → ZMod 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ y : V → ZMod 2, noiseMean p (fun c => (∑ τ, noise p (c + κ + cut ends τ)) /
      ∑ τ, noise p (c + cut ends τ)) = ∑ c, noise p (c + cut ends y) *
        ((∑ τ, noise p (c + κ + cut ends τ)) / ∑ τ, noise p (c + cut ends τ)) := fun y => by
    refine (Fintype.sum_equiv (Equiv.addRight (cut ends y)) _ _ fun c => ?_).symm
    rw [Equiv.coe_addRight]
    dsimp only
    rw [sum_noise_add_cut, add_right_comm c (cut ends y), sum_noise_add_cut]
  have h2 : ∑ _y : V → ZMod 2, noiseMean p (fun c => (∑ τ, noise p (c + κ + cut ends τ)) /
      ∑ τ, noise p (c + cut ends τ)) = Fintype.card (V → ZMod 2) := by
    rw [sum_congr rfl fun y _ => h1 y, sum_comm]
    have h3 : ∀ c : E → ZMod 2, ∑ y : V → ZMod 2, noise p (c + cut ends y) *
        ((∑ τ, noise p (c + κ + cut ends τ)) / ∑ τ, noise p (c + cut ends τ)) =
          ∑ τ, noise p (c + κ + cut ends τ) := fun c => by
      rw [← sum_mul, mul_div_cancel₀ _ (hZ c).ne']
    rw [sum_congr rfl fun c _ => h3 c, sum_comm]
    have h4 : ∀ τ : V → ZMod 2, ∑ c, noise p (c + κ + cut ends τ) = 1 := fun τ => by
      rw [← sum_noise p]
      exact Fintype.sum_equiv (Equiv.addRight (κ + cut ends τ)) _ _ fun c => by
        rw [Equiv.coe_addRight, add_assoc]
    simp [h4]
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  exact mul_left_cancel₀ hV (h2.trans (mul_one _).symm)

/-- **Exchange along a wall with ends.**  Let `N` be a set of differences `τ` between the truth and
a sample of the posterior, and `g τ` a set of bonds along which `τ` changes.  If a rule with the
error `F` tells `c` from `c + g τ` for `τ` in `N`, and up to cuts the sets `g τ` are the sets `κ i`
with `i` in `K`, then the difference lies in `N` with a probability of at most
`(1 + M) F + K.card / M`, for every positive number `M`. -/
theorem pairProb_le_of_exchange (h : ∀ e, 0 < p e ∧ p e < 1) {F : (E → ZMod 2) → ℝ}
    (hF : ∀ c, 0 ≤ F c) {N : Set (V → ZMod 2)} {g : (V → ZMod 2) → E → ZMod 2}
    (hg : ∀ τ ∈ N, ∀ e, g τ e = 0 ∨ g τ e = cut ends τ e)
    (hFg : ∀ τ ∈ N, ∀ c, 1 ≤ F c + F (c + g τ)) {ι : Type*} (K : Finset ι) (κ : ι → E → ZMod 2)
    (hκ : ∀ τ ∈ N, ∃ i ∈ K, ∃ y, g τ = κ i + cut ends y) {M : ℝ} (hM : 0 < M) :
    pairProb (noise p) (cut ends) (fun x s => x + s ∈ N) ≤
      (1 + M) * noiseMean p F + K.card / M := by
  set Z : (E → ZMod 2) → ℝ := fun c => ∑ τ, noise p (c + cut ends τ) with hZdef
  have hZ : ∀ c, 0 < Z c := fun c => sum_pos (fun _ _ => noise_pos h _) univ_nonempty
  have h0 : pairProb (noise p) (cut ends) (fun x s => x + s ∈ N) =
      ∑ c, ∑ τ, noise p c * noise p (c + cut ends τ) * (if τ ∈ N then (Z c)⁻¹ else 0) := by
    rw [pairProb, pairMean_eq_sum]
    · refine sum_congr rfl fun c _ => ?_
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [zero_add]
      split_ifs <;> simp [hZdef, div_eq_mul_inv, mul_assoc]
    · intro x s y
      have : x + y + (s + y) = x + s := by
        ext v
        simp only [Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (y v)
      simp only [this]
  -- the three parts
  have h1 : ∀ c, ∀ τ, (if τ ∈ N then (Z c)⁻¹ else 0) ≤
      (∑ i ∈ K, Z (c + κ i) / (M * Z c)) * (Z c)⁻¹ + F c * (Z c)⁻¹ +
        M * (if τ ∈ N then F (c + g τ) * (Z (c + g τ))⁻¹ else 0) := fun c τ => by
    have hS : ∀ i ∈ K, 0 ≤ Z (c + κ i) / (M * Z c) := fun i _ =>
      div_nonneg (hZ _).le (mul_pos hM (hZ _)).le
    have hS' := sum_nonneg hS
    have hZc := inv_pos.2 (hZ c)
    have hF1 := hF c
    split_ifs with hτ
    · obtain ⟨i, hi, y, hy⟩ := hκ τ hτ
      have hZg : Z (c + g τ) = Z (c + κ i) := by
        rw [hy, ← add_assoc]
        exact sum_noise_add_cut _ _
      have hF2 := hF (c + g τ)
      have hF3 := hFg τ hτ c
      have hZg' := inv_pos.2 (hZ (c + g τ))
      rcases le_or_gt (Z (c + g τ)) (M * Z c) with hle | hlt
      · have h2 : (Z c)⁻¹ ≤ M * (Z (c + g τ))⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (hZ c), ← div_eq_mul_inv, div_mul_eq_mul_div,
            one_le_div (hZ _)]
          exact hle
        have h3 := mul_le_mul_of_nonneg_left h2 hF2
        have h4 := mul_le_mul_of_nonneg_right hF3 hZc.le
        have h5 := mul_nonneg hS' hZc.le
        linarith
      · have h2 : 1 ≤ ∑ i ∈ K, Z (c + κ i) / (M * Z c) := by
          refine le_trans ?_ (single_le_sum hS hi)
          rw [one_le_div (mul_pos hM (hZ c)), ← hZg]
          exact hlt.le
        have h3 := mul_le_mul_of_nonneg_right h2 hZc.le
        have h4 := mul_nonneg hF1 hZc.le
        have h5 := mul_nonneg hM.le (mul_nonneg hF2 hZg'.le)
        linarith
    · have h3 := mul_nonneg hS' hZc.le
      have h4 := mul_nonneg hF1 hZc.le
      simp only [mul_zero, add_zero]
      linarith
  have hw : ∀ c τ, 0 ≤ noise p c * noise p (c + cut ends τ) := fun c τ =>
    (mul_pos (noise_pos h _) (noise_pos h _)).le
  have hsum : ∀ f : (E → ZMod 2) → ℝ, ∑ c, ∑ τ, noise p c * noise p (c + cut ends τ) *
      (f c * (Z c)⁻¹) = noiseMean p f := fun f => by
    refine sum_congr rfl fun c _ => ?_
    have : ∀ τ : V → ZMod 2, noise p c * noise p (c + cut ends τ) * (f c * (Z c)⁻¹) =
        noise p (c + cut ends τ) * (noise p c * f c * (Z c)⁻¹) := fun τ => by ring
    rw [sum_congr rfl fun τ _ => this τ, ← sum_mul]
    change Z c * _ = _
    field_simp [(hZ c).ne']
  rw [h0]
  calc _ ≤ ∑ c, ∑ τ, noise p c * noise p (c + cut ends τ) *
          ((∑ i ∈ K, Z (c + κ i) / (M * Z c)) * (Z c)⁻¹ + F c * (Z c)⁻¹ +
            M * (if τ ∈ N then F (c + g τ) * (Z (c + g τ))⁻¹ else 0)) :=
        sum_le_sum fun c _ => sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h1 c τ) (hw c τ)
    _ = noiseMean p (fun c => ∑ i ∈ K, Z (c + κ i) / (M * Z c)) + noiseMean p F +
          M * ∑ c, ∑ τ, noise p c * noise p (c + cut ends τ) *
            (if τ ∈ N then F (c + g τ) * (Z (c + g τ))⁻¹ else 0) := by
        simp only [← hsum, mul_add, sum_add_distrib, mul_sum]
        congr 1
        refine sum_congr rfl fun c _ => sum_congr rfl fun τ _ => by ring
    _ ≤ K.card / M + noiseMean p F + M * noiseMean p F := by
        refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) (mul_le_mul_of_nonneg_left ?_ hM.le)
        · have h2 : noiseMean p (fun c => ∑ i ∈ K, Z (c + κ i) / (M * Z c)) =
              ∑ i ∈ K, noiseMean p (fun c => Z (c + κ i) / Z c) / M := by
            simp only [noiseMean, mul_sum, sum_div]
            rw [sum_comm]
            refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
            field_simp
          rw [h2, sum_congr rfl fun i _ => congrArg (· / M) (noiseMean_div h (κ i)), sum_const,
            nsmul_eq_mul, mul_one_div]
        · rw [← hsum F, sum_comm, sum_comm (γ := E → ZMod 2)]
          refine sum_le_sum fun τ _ => ?_
          by_cases hτ : τ ∈ N
          · refine le_of_eq (Fintype.sum_equiv (Equiv.addRight (g τ)) _ _ fun c => ?_)
            have h2 := noise_mul_seen (ends := ends) (p := p) (H := Set.univ) (g := g τ) τ
              (fun e _ => hg τ hτ e) (fun e he => absurd (Set.mem_univ e) he) c
            have h3 : seen p Set.univ = p := funext fun e => if_pos (Set.mem_univ e)
            rw [h3] at h2
            rw [if_pos hτ, Equiv.coe_addRight, ← h2]
          · simp only [if_neg hτ, mul_zero, sum_const_zero]
            exact sum_nonneg fun c _ => mul_nonneg (hw c τ)
              (mul_nonneg (hF c) (inv_pos.2 (hZ c)).le)
    _ = _ := by ring

end Network

variable {L x₁ x₂ y₁ y₂ : ℕ} [NeZero L]

/-- A bond that leaves a box has its end on the rim. -/
theorem mem_boxRim_of_notMem_inside (hx₂ : x₂ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L)
    {e : ZMod L × ZMod L × Fin 2} (he : e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂))
    {v : ZMod L × ZMod L} (hv : v = (edgeFaces L e).1 ∨ v = (edgeFaces L e).2)
    (hv' : v ∈ box L x₁ x₂ y₁ y₂) : v ∈ boxRim L x₁ x₂ y₁ y₂ := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have h2 : ∀ x : ZMod L, 1 ≤ x.val → (x - 1).val = x.val - 1 := fun x hx => by
    rw [ZMod.val_sub (by omega), h1]
  obtain ⟨x, y, i⟩ := e
  refine ⟨hv', ?_⟩
  by_contra! hc
  refine he ?_
  rw [mem_box] at hv'
  simp only [inside, Set.mem_ofPred_eq, mem_box]
  fin_cases i
  · rcases hv with rfl | rfl
    · have h3 := h2 y
      change (x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂ at hv'
      change x.val ≠ x₁ ∧ x.val ≠ x₂ ∧ y.val ≠ y₁ ∧ y.val ≠ y₂ at hc
      change ((x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂) ∧
        (x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ (y - 1).val ∧ (y - 1).val ≤ y₂
      omega
    · change (x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ (y - 1).val ∧ (y - 1).val ≤ y₂ at hv'
      have h3 := val_sub_one_add_one (L := L) (x := y) (by omega)
      change x.val ≠ x₁ ∧ x.val ≠ x₂ ∧ (y - 1).val ≠ y₁ ∧ (y - 1).val ≠ y₂ at hc
      change ((x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂) ∧
        (x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ (y - 1).val ∧ (y - 1).val ≤ y₂
      omega
  · rcases hv with rfl | rfl
    · have h3 := h2 x
      change (x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂ at hv'
      change x.val ≠ x₁ ∧ x.val ≠ x₂ ∧ y.val ≠ y₁ ∧ y.val ≠ y₂ at hc
      change ((x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂) ∧
        (x₁ ≤ (x - 1).val ∧ (x - 1).val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂
      omega
    · change (x₁ ≤ (x - 1).val ∧ (x - 1).val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂ at hv'
      have h3 := val_sub_one_add_one (L := L) (x := x) (by omega)
      change (x - 1).val ≠ x₁ ∧ (x - 1).val ≠ x₂ ∧ y.val ≠ y₁ ∧ y.val ≠ y₂ at hc
      change ((x₁ ≤ x.val ∧ x.val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂) ∧
        (x₁ ≤ (x - 1).val ∧ (x - 1).val ≤ x₂) ∧ y₁ ≤ y.val ∧ y.val ≤ y₂
      omega

/-- **Walls.**  If no constant path leads from the left to the right side of a box, then a wall,
along which the configuration changes, cuts the box in two parts, and what lies before the wall is
an initial part of the upper and of the lower side. -/
theorem exists_wall (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₂ : x₂ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L)
    {τ : ZMod L × ZMod L → ZMod 2}
    (hτ : ¬∃ a, ∃ u ∈ box L x₁ x₁ y₁ y₂, ∃ v ∈ box L x₂ x₂ y₁ y₂,
      Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun w => τ w = a) u v) :
    ∃ χ : ZMod L × ZMod L → ZMod 2, (∀ v ∈ box L x₁ x₁ y₁ y₂, χ v = 1) ∧
      (∀ v ∈ box L x₂ x₂ y₁ y₂, χ v = 0) ∧ (∀ v ∉ box L x₁ x₂ y₁ y₂, χ v = 0) ∧
      (∀ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂),
        cut (edgeFaces L) χ e = 0 ∨ cut (edgeFaces L) χ e = cut (edgeFaces L) τ e) ∧
      ∀ y, y = y₁ ∨ y = y₂ → ∃ i ∈ Ioc x₁ x₂, ∀ v ∈ box L x₁ x₂ y y,
        χ v = if v.1.val < i then 1 else 0 := by
  set p : ZMod L × ZMod L × Fin 2 → ℝ := fun e =>
    if e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) then 0 else 1 / 2 with hp
  have hp0 : ∀ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), p e ≠ 1 / 2 := fun e he => by
    rw [hp]
    dsimp only
    rw [if_pos he]
    norm_num
  -- the faces that are linked to the left side by a constant path
  set σ : ZMod L × ZMod L → ZMod 2 := fun v =>
    if ∃ u ∈ box L x₁ x₁ y₁ y₂, Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun w => τ w = τ v) u v
      then 1 else 0 with hσ
  have h1 : ∀ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂),
      τ (edgeFaces L e).1 = τ (edgeFaces L e).2 →
        σ (edgeFaces L e).1 = σ (edgeFaces L e).2 := fun e he h => by
    refine if_congr ⟨fun ⟨u, hu, h'⟩ => ⟨u, hu, ?_⟩, fun ⟨u, hu, h'⟩ => ⟨u, hu, ?_⟩⟩ rfl rfl
    · rw [h] at h'
      exact h'.tail ⟨⟨h, rfl⟩, e, he, .inl rfl⟩
    · rw [← h] at h'
      exact h'.tail ⟨⟨h.symm, rfl⟩, e, he, .inr rfl⟩
  have hA : ∀ u ∈ box L x₁ x₁ y₁ y₂, σ u = 1 := fun u hu => if_pos ⟨u, hu, .refl⟩
  have hB : ∀ v ∈ box L x₂ x₂ y₁ y₂, σ v = 0 := fun v hv =>
    if_neg fun ⟨u, hu, h⟩ => hτ ⟨_, u, hu, v, hv, h⟩
  have hjoin : ∀ w, σ w ≠ 0 → ∃ u ∈ box L x₁ x₁ y₁ y₂, Joined (edgeFaces L) p σ u w := by
    intro w hw
    by_cases h : ∃ u ∈ box L x₁ x₁ y₁ y₂,
        Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun z => τ z = τ w) u w
    · obtain ⟨u, hu, h⟩ := h
      refine ⟨u, hu, Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h⟩
      obtain ⟨hab', e, he, hab⟩ := hab
      refine ⟨?_, e, hp0 e he, hab⟩
      rcases hab with hab | hab
      · have := h1 e he
        rw [hab] at this
        exact this (hab'.1.trans hab'.2.symm)
      · have := h1 e he
        rw [hab] at this
        exact (this (hab'.2.trans hab'.1.symm)).symm
    · exact absurd (if_neg h) hw
  refine ⟨fun v => if v ∈ box L x₁ x₂ y₁ y₂ ∧
    ¬∃ b ∈ box L x₂ x₂ y₁ y₂, Joined (edgeFaces L) p σ b v then 1 else 0,
    fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun e he => ?_, fun y hy' => ?_⟩
  · refine if_pos ⟨by rw [mem_box] at hv ⊢; omega, ?_⟩
    rintro ⟨b, hb, h⟩
    have := h.eq
    rw [hA v hv, hB b hb] at this
    exact zero_ne_one this
  · exact if_neg fun h => h.2 ⟨v, hv, .refl⟩
  · exact if_neg fun h => hv h.1
  · -- along the wall the configuration changes
    have key : ∀ {u v : ZMod L × ZMod L}, (edgeFaces L e = (u, v) ∨ edgeFaces L e = (v, u)) →
        (∃ b ∈ box L x₂ x₂ y₁ y₂, Joined (edgeFaces L) p σ b u) →
        (¬∃ b ∈ box L x₂ x₂ y₁ y₂, Joined (edgeFaces L) p σ b v) →
          τ (edgeFaces L e).1 ≠ τ (edgeFaces L e).2 := by
      rintro u v huv ⟨b, hb, hbu⟩ hv h
      refine hv ⟨b, hb, hbu.tail ⟨?_, e, hp0 e he, huv⟩⟩
      have := h1 e he h
      rcases huv with huv | huv <;> rw [huv] at this
      exacts [this, this.symm]
    have h2 : ∀ a b : ZMod 2, a ≠ b → 1 = a + b := by decide
    simp only [cut_apply, he.1, he.2, true_and]
    by_cases hu : ∃ b ∈ box L x₂ x₂ y₁ y₂, Joined (edgeFaces L) p σ b (edgeFaces L e).1 <;>
      by_cases hv : ∃ b ∈ box L x₂ x₂ y₁ y₂, Joined (edgeFaces L) p σ b (edgeFaces L e).2
    · exact .inl (by simp [hu, hv])
    · exact .inr (by simpa [hu, hv] using h2 _ _ (key (.inl rfl) hu hv))
    · exact .inr (by simpa [hu, hv] using h2 _ _ (key (.inr rfl) hv hu))
    · exact .inl (by simp only [hu, hv, not_false_eq_true, if_true]; decide)
  · -- the upper and the lower side
    have hyy : y ≤ y₂ ∧ y₁ ≤ y := by omega
    have hval : ∀ n ≤ x₂, ((n : ZMod L)).val = n := fun n hn => ZMod.val_natCast_of_lt (by omega)
    have hvaly : ((y : ZMod L)).val = y := ZMod.val_natCast_of_lt (by omega)
    have hmem : ∀ n, x₁ ≤ n → n ≤ x₂ → ((n : ZMod L), (y : ZMod L)) ∈ box L x₁ x₂ y₁ y₂ :=
      fun n hn hn' => by rw [mem_box, hval n hn', hvaly]; omega
    set Q : ℕ → Prop := fun n =>
      ∃ b ∈ box L x₂ x₂ y₁ y₂, Joined (edgeFaces L) p σ b ((n : ZMod L), (y : ZMod L)) with hQ
    have hQ₂ : Q x₂ := ⟨_, by rw [mem_box, hval x₂ le_rfl, hvaly]; omega, .refl⟩
    have hQσ : ∀ n, Q n → σ ((n : ZMod L), (y : ZMod L)) = 0 := fun n ⟨b, hb, h⟩ =>
      h.eq.symm.trans (hB b hb)
    have hQ₁ : ¬Q x₁ := fun h => by
      have h2 := hQσ _ h
      rw [hA _ (by rw [mem_box, hval x₁ hx.le, hvaly]; omega)] at h2
      exact one_ne_zero h2
    have hstep : ∀ n, x₁ < n → n < x₂ → Q n → Q (n + 1) := fun n hn hn' hQn => by
      rcases eq_or_lt_of_le (show n + 1 ≤ x₂ from hn') with h | h
      · rw [h]
        exact hQ₂
      have hw : σ ((n + 1 : ℕ), (y : ZMod L)) = 0 := by
        by_contra hc
        obtain ⟨a, ha, haw⟩ := hjoin _ hc
        obtain ⟨b, hb, hbv⟩ := hQn
        have hrim := (isRimOrder_boxPlace hx hy hx₂ hy₂ (2 * ((x₂ - x₁) + (y₂ - y₁)))
          (p := p) fun e he => if_neg he).2 σ
        have ha' : a ∈ boxRim L x₁ x₂ y₁ y₂ := by
          rw [mem_box] at ha
          exact ⟨by rw [mem_box]; omega, by omega⟩
        have hb' : b ∈ boxRim L x₁ x₂ y₁ y₂ := by
          rw [mem_box] at hb
          exact ⟨by rw [mem_box]; omega, by omega⟩
        have hv' : ((n : ZMod L), (y : ZMod L)) ∈ boxRim L x₁ x₂ y₁ y₂ :=
          ⟨hmem n hn.le hn'.le, by rw [hvaly]; omega⟩
        have hw' : (((n + 1 : ℕ) : ZMod L), (y : ZMod L)) ∈ boxRim L x₁ x₂ y₁ y₂ :=
          ⟨hmem _ (by omega) h.le, by rw [hvaly]; omega⟩
        obtain ⟨ia, ea, ia'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * ((x₂ - x₁) + (y₂ - y₁))) a
        obtain ⟨ib, eb, ib'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * ((x₂ - x₁) + (y₂ - y₁))) b
        obtain ⟨iv, ev, iv'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * ((x₂ - x₁) + (y₂ - y₁)))
          ((n : ZMod L), (y : ZMod L))
        obtain ⟨iw, ew, iw'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * ((x₂ - x₁) + (y₂ - y₁)))
          (((n + 1 : ℕ) : ZMod L), (y : ZMod L))
        rw [mem_box] at ha hb
        simp only [hval n hn'.le, hval _ h.le, hvaly] at iv' iw'
        have hab : σ a = 1 := hA a (by rw [mem_box]; exact ha)
        have hbb : σ b = 0 := hB b (by rw [mem_box]; exact hb)
        rcases hy' with rfl | rfl
        · have h3 := hrim a ha' _ hv' _ hw' b hb'
            (by rw [ea, ev]; split_ifs <;> omega) (by rw [ev, ew]; split_ifs <;> omega)
            (by rw [ew, eb]; split_ifs <;> omega) haw hbv.symm
          have h4 := h3.eq
          rw [hab, ← hbv.eq, hbb] at h4
          exact one_ne_zero h4
        · have h3 := hrim a ha' b hb' _ hw' _ hv'
            (by rw [ea, eb]; split_ifs <;> omega) (by rw [eb, ew]; split_ifs <;> omega)
            (by rw [ew, ev]; split_ifs <;> omega) haw hbv
          have h4 := h3.eq
          rw [hab, hbb] at h4
          exact one_ne_zero h4
      obtain ⟨b, hb, hbv⟩ := id hQn
      refine ⟨b, hb, hbv.tail ⟨(hQσ n hQn).trans hw.symm, (((n + 1 : ℕ) : ZMod L), y, 1),
        hp0 _ ⟨hmem _ (by omega) h.le, ?_⟩, .inr ?_⟩⟩
      · have := hmem n hn.le hn'.le
        simpa [edgeFaces] using this
      · simp [edgeFaces]
    have hex : ∃ n, x₁ ≤ n ∧ Q n := ⟨x₂, hx.le, hQ₂⟩
    have hi := Nat.find_spec hex
    have hi' : Nat.find hex ≤ x₂ := Nat.find_min' hex ⟨hx.le, hQ₂⟩
    have hi'' : x₁ < Nat.find hex := lt_of_le_of_ne hi.1 fun h => hQ₁ (h ▸ hi.2)
    refine ⟨Nat.find hex, mem_Ioc.2 ⟨hi'', hi'⟩, fun v hv => ?_⟩
    have hup : ∀ n, Nat.find hex ≤ n → n ≤ x₂ → Q n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => hi.2
      | succ n hn ih => exact fun h => hstep n (by omega) (by omega) (ih (by omega))
    rw [mem_box] at hv
    have hv1 : v = (((v.1.val : ℕ) : ZMod L), (y : ZMod L)) :=
      Prod.ext (ZMod.natCast_zmod_val _).symm
        ((ZMod.natCast_zmod_val v.2).symm.trans (by rw [show v.2.val = y by omega]))
    have hv2 : v ∈ box L x₁ x₂ y₁ y₂ := by rw [mem_box]; omega
    have hv3 : (∃ b ∈ box L x₂ x₂ y₁ y₂, Joined (edgeFaces L) p σ b v) ↔ Q v.1.val := by
      rw [hQ]
      dsimp only
      rw [← hv1]
    simp only [hv2, true_and, hv3]
    by_cases h : v.1.val < Nat.find hex
    · rw [if_pos h, if_pos fun hQv => Nat.find_min hex h ⟨hv.1.1, hQv⟩]
    · rw [if_neg h, if_neg (not_not.2 (hup _ (not_lt.1 h) hv.1.2))]

/-- **Walls with ends are rare.**  All bonds of the torus have been seen.  If the bonds in a box
tell its left side from its right side with the error `ε`, then the truth and a sample of the
posterior differ by a constant along a path from the left to the right side of the box, but for a
probability of at most `(1 + M) ε + (x₂ - x₁)² / M`, for every positive number `M`. -/
theorem pairProb_not_linked_le {q ε M : ℝ} (hq : 0 < q ∧ q < 1) (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hx₂ : x₂ + 2 ≤ L) (hy₂ : y₂ + 2 ≤ L)
    (h : Tells (edgeFaces L) (fun _ => q) (box L x₁ x₂ y₁ y₂) (box L x₁ x₁ y₁ y₂)
      (box L x₂ x₂ y₁ y₂) ε) (hM : 0 < M) :
    pairProb (noise fun _ => q) (cut (edgeFaces L)) (fun x s =>
      ¬∃ a, ∃ u ∈ box L x₁ x₁ y₁ y₂, ∃ v ∈ box L x₂ x₂ y₁ y₂,
        Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun w => (x + s) w = a) u v) ≤
      (1 + M) * ε + ((x₂ : ℝ) - x₁) ^ 2 / M := by
  obtain ⟨F, h0, h1, h2, h3⟩ := h
  set N : Set (ZMod L × ZMod L → ZMod 2) := {τ | ¬∃ a, ∃ u ∈ box L x₁ x₁ y₁ y₂,
    ∃ v ∈ box L x₂ x₂ y₁ y₂, Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂) (fun w => τ w = a) u v}
    with hN
  have hw := fun τ (hτ : τ ∈ N) => exists_wall hx hy hx₂ hy₂ hτ
  choose! χ hA hB hW hcut hrow using hw
  -- the wall, and the bonds by which it leaves the box
  set g : (ZMod L × ZMod L → ZMod 2) → ZMod L × ZMod L × Fin 2 → ZMod 2 := fun τ e =>
    if e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) then cut (edgeFaces L) (χ τ) e else 0 with hg
  set T : ℕ × ℕ → ZMod L × ZMod L → ZMod 2 := fun i v =>
    if v ∈ box L x₁ x₂ y₂ y₂ then (if v.1.val < i.1 then 1 else 0)
    else if v ∈ box L x₁ x₂ y₁ y₁ then (if v.1.val < i.2 then 1 else 0)
    else if v ∈ box L x₁ x₁ y₁ y₂ then 1 else 0 with hT
  have h4 := pairProb_le_of_exchange (ends := edgeFaces L) (p := fun _ => q) (fun _ => hq) h0
    (N := N) (g := g) (fun τ hτ e => ?_) (fun τ hτ c => ?_) (Ioc x₁ x₂ ×ˢ Ioc x₁ x₂)
    (fun i e => if e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) then 0
      else cut (edgeFaces L) (T i) e) (fun τ hτ => ?_) hM
  · refine h4.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by linarith)) (le_of_eq ?_))
    rw [card_product, Nat.card_Ioc, ← pow_two, Nat.cast_pow, Nat.cast_sub hx.le]
  · by_cases he : e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂)
    · simpa only [hg, if_pos he] using hcut τ hτ e he
    · exact .inl (if_neg he)
  · have h5 := h2 c (χ τ) 1 0 one_ne_zero (hA τ hτ) (hB τ hτ)
    rwa [h1 (x := c + cut (edgeFaces L) (χ τ)) (y := c + g τ) fun e he => by
      simp only [Pi.add_apply, hg, if_pos he]] at h5
  · obtain ⟨i, hi, hi'⟩ := hrow τ hτ y₂ (.inr rfl)
    obtain ⟨j, hj, hj'⟩ := hrow τ hτ y₁ (.inl rfl)
    refine ⟨(i, j), mem_product.2 ⟨hi, hj⟩, χ τ, funext fun e => ?_⟩
    have hTχ : ∀ v, (v = (edgeFaces L e).1 ∨ v = (edgeFaces L e).2) →
        e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂) → T (i, j) v = χ τ v := fun v hv he => by
      rw [mem_Ioc] at hi hj
      by_cases hv' : v ∈ box L x₁ x₂ y₁ y₂
      · obtain ⟨-, h6⟩ := mem_boxRim_of_notMem_inside hx₂ hy₂ he hv hv'
        rw [hT]
        dsimp only
        split_ifs with h7 h8 h9 h10 h11
        · rw [hi' v h7, if_pos h8]
        · rw [hi' v h7, if_neg h8]
        · rw [hj' v h9, if_pos h10]
        · rw [hj' v h9, if_neg h10]
        · exact (hA τ hτ v h11).symm
        · refine (hB τ hτ v ?_).symm
          rw [mem_box] at *
          omega
      · rw [hW τ hτ v hv', hT]
        dsimp only
        rw [mem_box] at hv'
        simp only [mem_box]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases he : e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂)
    · simp only [hg, Pi.add_apply, if_pos he, zero_add]
    · simp only [hg, Pi.add_apply, if_neg he, cut_apply, hTχ _ (.inl rfl) he, hTχ _ (.inr rfl) he]
      exact (CharTwo.add_self_eq_zero _).symm

end AdditionalLemmas.RandomBond

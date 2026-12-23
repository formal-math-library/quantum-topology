/-
Networks in series.
-/
import Canon.Lemmas.FerromagneticPoint.FiniteEnergy
import Canon.Lemmas.FerromagneticPoint.Tells
import Mathlib.Algebra.BigOperators.Pi

/-!
# Networks in series

If a relative sign is the product of the relative signs of several steps that use different bonds,
then it is known at most as well as all the steps together.  So long range order forces the layers
between two far vertices to tell the relative sign of their two sides.

## Main definitions

* `ComparisonTheorems.RandomBond.posteriorMean`: the posterior mean of a function of the truth.
* `ComparisonTheorems.RandomBond.relativeSign`: the relative sign of two spins.
* `ComparisonTheorems.RandomBond.acrossLayer`: configurations that are constant on both sides of a layer.

## Main results

* `ComparisonTheorems.RandomBond.pairMean_mul_self_le_comp`: it helps to know the truth up to a subgroup.
* `ComparisonTheorems.RandomBond.one_sub_signError_le_pow`: a relative sign across many layers that do not
  tell the relative sign of their two sides.
-/

open Finset
open scoped Classical Function

namespace ComparisonTheorems.RandomBond

section Posterior

variable {A G H : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H] [Fintype A] [Fintype G]
  [Fintype H] {ω : A → ℝ} {d : G →+ A}

/-- The mean square of a posterior mean. -/
theorem pairMean_mul_self (ω : A → ℝ) (d : G →+ A) (f : G → ℝ) :
    pairMean ω d (fun x s => f x * f s) =
      (∑ t, (∑ x, ω (t + d x) * f x) ^ 2 / ∑ x, ω (t + d x)) / Fintype.card G := by
  refine congrArg (· / _) (sum_congr rfl fun t _ => congrArg (· / _) ?_)
  rw [pow_two, sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring

/-- **Telling.** If the truth is told up to the subgroup that is the image of `θ`, then the sign `f`
is known better. -/
theorem pairMean_mul_self_le_comp (hω : ∀ a, 0 ≤ ω a) (θ : H →+ G) {f : G → ℝ}
    (hf : ∀ x g, f (x + g) = f x * f g) (hf' : ∀ x, f x ^ 2 = 1) :
    pairMean ω d (fun x s => f x * f s) ≤
      pairMean ω (d.comp θ) fun x s => f (θ x) * f (θ s) := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  -- weights and signed weights
  set w : A → ℝ := fun t => ∑ h, ω (t + d (θ h)) with hw
  set v : A → ℝ := fun t => ∑ h, ω (t + d (θ h)) * f (θ h) with hv
  have hw₀ : ∀ t, 0 ≤ w t := fun t => sum_nonneg fun h _ => hω _
  have hvw : ∀ t, v t ^ 2 = w t * (v t ^ 2 / w t) := fun t => by
    rcases (hw₀ t).eq_or_lt with h₀ | h₀
    · have h₁ := (sum_eq_zero_iff_of_nonneg fun h _ => hω _).1 h₀.symm
      have h₂ : v t = 0 := sum_eq_zero fun h hh => by rw [h₁ h hh, zero_mul]
      simp [h₂]
    · field_simp
  have hsum : ∀ F : G → ℝ, Fintype.card H * ∑ x, F x = ∑ x, ∑ h, F (x + θ h) := fun F => by
    have h₀ : ∀ h, ∑ x, F (x + θ h) = ∑ x, F x := fun h =>
      Equiv.sum_comp (Equiv.addRight (θ h)) F
    rw [sum_comm, sum_congr rfl fun h _ => h₀ h, sum_const, card_univ, nsmul_eq_mul]
  have h₁ : ∀ t, Fintype.card H * ∑ x, ω (t + d x) = ∑ x, w (t + d x) := fun t => by
    simp only [hsum, hw, map_add, add_assoc]
  have h₂ : ∀ t, Fintype.card H * ∑ x, ω (t + d x) * f x = ∑ x, f x * v (t + d x) := fun t => by
    simp only [hsum, hv, map_add, add_assoc, hf, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun h _ => by ring
  have h₃ : ∀ t, (∑ x, ω (t + d x) * f x) ^ 2 / ∑ x, ω (t + d x) ≤
      (∑ x, v (t + d x) ^ 2 / w (t + d x)) / Fintype.card H := fun t => by
    have hS : 0 ≤ ∑ x, v (t + d x) ^ 2 / w (t + d x) :=
      sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hw₀ _)
    refine div_le_of_le_mul₀ (sum_nonneg fun x _ => hω _) (div_nonneg hS hH.le) ?_
    have h₄ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun x => f x * v (t + d x))
      (f := fun x => w (t + d x)) (g := fun x => v (t + d x) ^ 2 / w (t + d x))
      (fun x _ => hw₀ _) (fun x _ => div_nonneg (sq_nonneg _) (hw₀ _)) fun x _ => by
        rw [mul_pow, hf', one_mul, ← hvw]
    rw [← h₁, ← h₂, mul_pow, pow_two (Fintype.card H : ℝ)] at h₄
    rw [div_mul_eq_mul_div, le_div_iff₀ hH]
    refine le_of_mul_le_mul_left ?_ hH
    linarith
  rw [pairMean_mul_self, pairMean_mul_self, div_le_div_iff₀ hG hH]
  refine (mul_le_mul_of_nonneg_right (sum_le_sum fun t _ => h₃ t) hH.le).trans_eq ?_
  have h₅ : ∀ x, ∑ t, v (t + d x) ^ 2 / w (t + d x) = ∑ t, v t ^ 2 / w t := fun x =>
    Equiv.sum_comp (Equiv.addRight (d x)) fun t => v t ^ 2 / w t
  rw [← sum_div, div_mul_cancel₀ _ hH.ne', sum_comm, sum_congr rfl fun x _ => h₅ x, sum_const,
    card_univ, nsmul_eq_mul, mul_comm]
  rfl

/-- The posterior mean of `f` when the errors `z` belong to the truth `0`. -/
noncomputable def posteriorMean (ω : A → ℝ) (d : G →+ A) (f : G → ℝ) (z : A) : ℝ :=
  (∑ s, ω (z + d s) * f s) / ∑ s, ω (z + d s)

/-- **Nishimori's identity.** The mean square of the posterior mean of a sign is the mean of the
posterior mean. -/
theorem pairMean_mul_self_eq_sum {f : G → ℝ} (hf : ∀ x g, f (x + g) = f x * f g)
    (hf' : ∀ x, f x ^ 2 = 1) :
    pairMean ω d (fun x s => f x * f s) = ∑ z, ω z * posteriorMean ω d f z := by
  have h0 : f 0 = 1 := by
    have h₁ := hf 0 0
    have h₂ := hf' 0
    rw [add_zero] at h₁
    rw [h₁, ← pow_two, h₂]
  rw [pairMean_eq_sum fun x s g => by rw [hf, hf, mul_mul_mul_comm, ← pow_two (f g), hf', mul_one]]
  simp only [h0, one_mul, posteriorMean]

omit [Fintype A] in
/-- The posterior mean of a sign turns over with the truth. -/
theorem posteriorMean_add {f : G → ℝ} (hf : ∀ x g, f (x + g) = f x * f g) (hf' : ∀ x, f x ^ 2 = 1)
    (z : A) (g : G) : posteriorMean ω d f (z + d g) = f g * posteriorMean ω d f z := by
  have h₁ : ∀ F : G → ℝ, ∑ s, ω (z + d g + d s) * F (s + g) = ∑ s, ω (z + d s) * F s := fun F =>
    Fintype.sum_equiv (Equiv.addRight g) _ _ fun s => by
      rw [Equiv.coe_addRight, map_add, add_comm (d s), add_assoc]
  have h₂ := h₁ fun _ => 1
  simp only [mul_one] at h₂
  rw [posteriorMean, posteriorMean, h₂, mul_div_assoc', ← h₁, mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun s _ => ?_)
  rw [hf]
  linear_combination (-(ω (z + d g + d s) * f s)) * hf' g

omit [Fintype A] in
/-- The posterior mean of a sign is at most one. -/
theorem posteriorMean_le_one (hω : ∀ a, 0 ≤ ω a) {f : G → ℝ} (hf : ∀ x, f x ^ 2 = 1) (z : A) :
    posteriorMean ω d f z ≤ 1 :=
  div_le_one_of_le₀ (sum_le_sum fun s _ => mul_le_of_le_one_right (hω _)
    (by nlinarith [hf s, sq_nonneg (f s - 1)])) (sum_nonneg fun s _ => hω _)

end Posterior

section Noise

variable {E ι : Type*} [Fintype E] [Fintype ι] {p : E → ℝ}

/-- Errors of different bonds are independent. -/
theorem noise_add_sum (h : ∀ e, 0 < p e ∧ p e < 1) (z : E → ZMod 2) {a : ι → E → ZMod 2}
    (ha : ∀ e i j, i ≠ j → a i e = 0 ∨ a j e = 0) :
    noise p (z + ∑ i, a i) = noise p z * ∏ i, (noise p (z + a i) / noise p z) := by
  simp only [noise, ← prod_div_distrib]
  rw [prod_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have hb : (if z e = 0 then 1 - p e else p e) ≠ 0 := by split_ifs <;> linarith [h e]
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hi : ∃ i, a i e ≠ 0
  · obtain ⟨i, hi⟩ := hi
    have h0 : ∀ j ≠ i, a j e = 0 := fun j hj => (ha e j i hj).resolve_right hi
    rw [sum_eq_single i (fun j _ hj => h0 j hj) (by simp),
      prod_eq_single i (fun j _ hj => by simp only [h0 j hj, add_zero, div_self hb]) (by simp),
      mul_div_cancel₀ _ hb]
  · push Not at hi
    simp only [hi, sum_const_zero, add_zero, div_self hb, prod_const_one, mul_one]

/-- The posterior mean depends only on the bonds that the truth can change. -/
theorem dependsOn_posteriorMean (h : ∀ e, 0 < p e ∧ p e < 1) {H : Type*} [AddCommGroup H]
    [Fintype H] {d : H →+ (E → ZMod 2)} {S : Set E} (hd : ∀ g, ∀ e ∉ S, d g e = 0) (f : H → ℝ) :
    DependsOn (posteriorMean (noise p) d f) S := fun z z' hz => by
  have h₁ : ∀ g, noise p (z + d g) = noise p z / noise p z' * noise p (z' + d g) := fun g => by
    rw [div_mul_eq_mul_div, eq_div_iff (noise_pos h z').ne']
    simp only [noise, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ S
    · simp only [Pi.add_apply, hz e he]
      ring
    · simp only [Pi.add_apply, hd g e he, add_zero]
  simp only [posteriorMean, h₁, mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _ (div_pos (noise_pos h z) (noise_pos h z')).ne'

omit [Fintype ι] in
/-- Functions of different bonds are independent. -/
theorem noiseMean_prod {S : ι → Set E} (hS : Pairwise (Disjoint on S)) {F : ι → (E → ZMod 2) → ℝ}
    (hF : ∀ i, DependsOn (F i) (S i)) (J : Finset ι) :
    noiseMean p (fun c => ∏ i ∈ J, F i c) = ∏ i ∈ J, noiseMean p (F i) := by
  induction J using Finset.induction_on with
  | empty => simp [noiseMean, sum_noise]
  | insert j J hj ih =>
    simp only [prod_insert hj]
    rw [noiseMean_mul (T := ⋃ i ∈ J, S i) _ (hF j), ih]
    · exact fun c c' hc => prod_congr rfl fun i hi => hF i fun e he => hc e (by
        simp only [Set.mem_iUnion]
        exact ⟨i, hi, he⟩)
    · simp only [Set.disjoint_iUnion_right]
      exact fun i hi => hS fun h => hj (h ▸ hi)

/-- The posterior mean of a product of signs, for steps that use different bonds. -/
theorem posteriorMean_pi (h : ∀ e, 0 < p e ∧ p e < 1) {H : ι → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Fintype (H i)] (d : ∀ i, H i →+ (E → ZMod 2)) (f : ∀ i, H i → ℝ)
    (hd : ∀ e i j, i ≠ j → (∀ g, d i g e = 0) ∨ ∀ g, d j g e = 0)
    {d' : (∀ i, H i) →+ (E → ZMod 2)} (hd' : ∀ g, d' g = ∑ i, d i (g i)) (z : E → ZMod 2) :
    posteriorMean (noise p) d' (fun g => ∏ i, f i (g i)) z =
      ∏ i, posteriorMean (noise p) (d i) (f i) z := by
  have h0 := (noise_pos h z).ne'
  have h₁ : ∀ f : ∀ i, H i → ℝ, ∑ g, noise p (z + d' g) * ∏ i, f i (g i) =
      noise p z * ∏ i, ((∑ g, noise p (z + d i g) * f i g) / noise p z) := fun f => by
    simp only [sum_div]
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [hd', noise_add_sum h z fun e i j hij => (hd e i j hij).imp (· _) (· _), mul_assoc,
      ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => (div_mul_eq_mul_div _ _ _))
  have h₂ := h₁ fun _ _ => 1
  simp only [prod_const_one, mul_one] at h₂
  rw [posteriorMean, h₁, h₂, mul_div_mul_left _ _ h0, ← prod_div_distrib]
  exact prod_congr rfl fun i _ => div_div_div_cancel_right₀ h0 _ _

end Noise

section Layers

variable {V E ι : Type*} [Fintype V] [Fintype E] [Fintype ι] {ends : E → V × V} {p : E → ℝ}

/-- The configuration `σ`, made constant where `N` is at most `r` and where `N` is at least `R`,
with the values at `u` and `v`. -/
def acrossLayer (N : V → ℕ) (r R : ℕ) (u v : V) : (V → ZMod 2) →+ (V → ZMod 2) where
  toFun σ w := if N w ≤ r then σ u else if R ≤ N w then σ v else σ w
  map_zero' := by ext w; simp
  map_add' σ τ := by
    ext w
    simp only [Pi.add_apply]
    split_ifs <;> rfl

omit [Fintype V] [Fintype E] in
/-- Only bonds in the layer are changed. -/
theorem cut_acrossLayer {N : V → ℕ} {r R : ℕ} (hr : r < R) (u v : V) (σ : V → ZMod 2) {e : E}
    (he : (N (ends e).1 ≤ r ∧ N (ends e).2 ≤ r) ∨ (R ≤ N (ends e).1 ∧ R ≤ N (ends e).2)) :
    cut ends (acrossLayer N r R u v σ) e = 0 := by
  have h : acrossLayer N r R u v σ (ends e).1 = acrossLayer N r R u v σ (ends e).2 := by
    simp only [acrossLayer, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rcases he with h₁ | h₁
    · rw [if_pos h₁.1, if_pos h₁.2]
    · have h₂ : ¬N (ends e).1 ≤ r ∧ ¬N (ends e).2 ≤ r := by omega
      rw [if_neg h₂.1, if_neg h₂.2, if_pos h₁.1, if_pos h₁.2]
  rw [cut_apply, h, CharTwo.add_self_eq_zero]

/-- The relative sign of two spins. -/
def relativeSign (u v : V) (σ : V → ZMod 2) : ℝ := if σ u = σ v then 1 else -1

omit [Fintype V] in
/-- The relative sign is multiplicative. -/
theorem relativeSign_add (u v : V) (σ τ : V → ZMod 2) :
    relativeSign u v (σ + τ) = relativeSign u v σ * relativeSign u v τ := by
  have key : ∀ a b c d : ZMod 2, (a + c = b + d ↔ (a = b ↔ c = d)) := by decide
  simp only [relativeSign, Pi.add_apply, key]
  by_cases h₁ : σ u = σ v <;> by_cases h₂ : τ u = τ v <;> simp [h₁, h₂]

omit [Fintype V] in
/-- The relative sign is a sign. -/
theorem relativeSign_sq (u v : V) (σ : V → ZMod 2) : relativeSign u v σ ^ 2 = 1 := by
  unfold relativeSign
  split_ifs <;> norm_num

omit [Fintype V] in
/-- Tossing a coin is a rule. -/
theorem tells_of_half_le [DecidableEq E] (W A B : Set V) {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    Tells ends p W A B ε := by
  refine ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => by norm_num,
    ?_⟩
  rwa [noiseMean, ← sum_mul, sum_noise, one_mul]

/-- If the posterior mean of the relative sign of the two sides of a layer is large, then the layer
tells this sign. -/
theorem tells_of_le (h : ∀ e, 0 < p e ∧ p e < 1) {N : V → ℕ}
    (hN : ∀ e, N (ends e).1 ≤ N (ends e).2 + 1 ∧ N (ends e).2 ≤ N (ends e).1 + 1) {r R : ℕ}
    (hr : r < R) {u v : V} (hu : N u ≤ r) (hv : R ≤ N v) {ε : ℝ}
    (hε : 1 - 2 * ε ≤ noiseMean p (posteriorMean (noise p)
      ((cut ends).comp (acrossLayer N r R u v)) (relativeSign u v))) :
    Tells ends p {w | r ≤ N w ∧ N w ≤ R} {w | N w = r} {w | N w = R} ε := by
  set θ := acrossLayer N r R u v with hθ
  set m := posteriorMean (noise p) ((cut ends).comp θ) (relativeSign u v) with hm
  have hω : ∀ c, 0 ≤ noise p c := fun c => (noise_pos h c).le
  have hdep : DependsOn m (inside ends {w | r ≤ N w ∧ N w ≤ R}) :=
    dependsOn_posteriorMean h (fun σ e he => ?_) _
  · refine ⟨fun c => (1 - m c) / 2, fun c => ?_, fun c c' hc => ?_, fun c σ a b hab ha hb => ?_, ?_⟩
    · have : m c ≤ 1 := posteriorMean_le_one hω (relativeSign_sq u v) c
      linarith
    · simp only [hdep hc]
    · -- the configuration is constant on both sides
      set τ : V → ZMod 2 := fun w => if N w ≤ r then a else if R ≤ N w then b else σ w with hτ
      have h₁ : m (c + cut ends σ) = m (c + cut ends (θ τ)) := hdep fun e he => ?_
      · have h₂ : relativeSign u v τ = -1 := by
          have : ¬N v ≤ r := by omega
          simp only [relativeSign, hτ, if_pos hu, if_neg this, if_pos hv, if_neg hab]
        have h₃ := posteriorMean_add (ω := noise p) (d := (cut ends).comp θ) (relativeSign_add u v)
          (relativeSign_sq u v) c τ
        rw [h₂] at h₃
        have h₄ : m (c + cut ends (θ τ)) = -1 * m c := h₃
        simp only [h₁, h₄]
        linarith
      · have h₂ : ∀ w, r ≤ N w ∧ N w ≤ R → σ w = θ τ w := fun w hw => by
          have h₃ : ¬N v ≤ r := by omega
          simp only [hθ, hτ, acrossLayer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hu, if_neg h₃,
            if_pos hv]
          split_ifs with h₄ h₅
          exacts [ha w (le_antisymm h₄ hw.1), hb w (le_antisymm hw.2 h₅), rfl]
        simp only [Pi.add_apply, cut_apply, h₂ _ he.1, h₂ _ he.2]
    · have h₁ : noiseMean p (fun c => (1 - m c) / 2) = (∑ c, noise p c - noiseMean p m) / 2 := by
        rw [noiseMean, noiseMean, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun c _ => by ring
      rw [h₁, sum_noise]
      linarith
  · refine cut_acrossLayer hr u v σ ?_
    by_contra h₁
    refine he ⟨?_, ?_⟩ <;> rw [Set.mem_ofPred_eq] <;> have := hN e <;> omega

/-- **Layers.** The vertices `u` and `v` are on different sides of several layers `r i ≤ N ≤ R i`
that use different bonds.  If no layer tells the relative sign of its two sides with error `ε`, then
the relative sign of `u` and `v` is known badly. -/
theorem one_sub_signError_le_pow [hV : DecidableEq V] [hE : DecidableEq E]
    (h : ∀ e, 0 < p e ∧ p e < 1) {N : V → ℕ}
    (hN : ∀ e, N (ends e).1 ≤ N (ends e).2 + 1 ∧ N (ends e).2 ≤ N (ends e).1 + 1) {r R : ι → ℕ}
    (hr : ∀ i, r i < R i) (hrR : ∀ i j, i ≠ j → R i ≤ r j ∨ R j ≤ r i) {u v : V}
    (hu : ∀ i, N u ≤ r i) (hv : ∀ i, R i ≤ N v) {ε : ℝ}
    (hT : ∀ i, ¬Tells ends p {w | r i ≤ N w ∧ N w ≤ R i} {w | N w = r i} {w | N w = R i} ε) :
    1 - 2 * signError ends p u v ≤ (1 - 2 * ε) ^ Fintype.card ι := by
  obtain rfl : hV = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : hE = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  set θ := fun i => acrossLayer N (r i) (R i) u v with hθ
  set m := fun i => posteriorMean (noise p) ((cut ends).comp (θ i)) (relativeSign u v) with hm
  have hω : ∀ c, 0 ≤ noise p c := fun c => (noise_pos h c).le
  have hfθ : ∀ i σ, relativeSign u v (θ i σ) = relativeSign u v σ := fun i σ => by
    have h₁ : ¬N v ≤ r i := by have := hr i; have := hv i; omega
    simp only [relativeSign, hθ, acrossLayer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos (hu i),
      if_neg h₁, if_pos (hv i)]
  -- the bonds of a layer
  set S : ι → Set E := fun i => {e | ¬(N (ends e).1 ≤ r i ∧ N (ends e).2 ≤ r i) ∧
    ¬(R i ≤ N (ends e).1 ∧ R i ≤ N (ends e).2)} with hS
  have hdisj : Pairwise (Disjoint on S) := fun i j hij => Set.disjoint_left.2 fun e he he' => by
    have := hN e
    have := hr i
    have := hr j
    simp only [hS, Set.mem_ofPred_eq] at he he'
    rcases hrR i j hij with h₁ | h₁ <;> omega
  have hcut : ∀ i σ, ∀ e ∉ S i, cut ends (θ i σ) e = 0 := fun i σ e he =>
    cut_acrossLayer (hr i) u v σ (by
      by_contra h₁
      exact he (not_or.1 h₁))
  -- the sum of the configurations of all layers
  set Θ : (ι → V → ZMod 2) →+ (V → ZMod 2) :=
    ∑ i, (θ i).comp (Pi.evalAddMonoidHom (fun _ => V → ZMod 2) i) with hΘ
  have hΘ' : ∀ g, Θ g = ∑ i, θ i (g i) := fun g => by
    simp [hΘ, AddMonoidHom.finsetSum_apply]
  have h0 : relativeSign u v 0 = 1 := if_pos rfl
  have hprod : ∀ g, relativeSign u v (Θ g) = ∏ i, relativeSign u v (g i) := fun g => by
    rw [hΘ']
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp [h0]
    | insert j J hj ih => rw [sum_insert hj, prod_insert hj, relativeSign_add, ih, hfθ]
  have h₁ : 1 - 2 * signError ends p u v ≤ ∏ i, noiseMean p (m i) := by
    rw [← noiseMean_prod hdisj fun i => dependsOn_posteriorMean h (hcut i) _, ← pairMean_sign]
    refine (pairMean_mul_self_le_comp hω Θ (relativeSign_add u v) (relativeSign_sq u v)).trans_eq ?_
    rw [pairMean_mul_self_eq_sum (f := fun g => relativeSign u v (Θ g))]
    · refine sum_congr rfl fun z _ => congrArg _ ?_
      simp only [hprod]
      refine posteriorMean_pi h (fun i => (cut ends).comp (θ i)) (fun _ => relativeSign u v)
        (fun e i j hij => ?_) (fun g => by rw [AddMonoidHom.comp_apply, hΘ', map_sum]; rfl) z
      by_cases he : e ∈ S i
      · exact .inr fun g => hcut j g e (Set.disjoint_left.1 (hdisj hij) he)
      · exact .inl fun g => hcut i g e he
    · exact fun x g => by rw [map_add, relativeSign_add]
    · exact fun x => relativeSign_sq u v _
  refine h₁.trans ((prod_le_prod (fun i _ => ?_) fun i _ => ?_).trans_eq (prod_const (1 - 2 * ε)))
  · have h₂ := pairMean_mul_self_eq_sum (ω := noise p) (d := (cut ends).comp (θ i))
      (relativeSign_add u v) (relativeSign_sq u v)
    exact (pairMean_mul_self_nonneg hω _).trans_eq h₂
  · by_contra h₂
    exact hT i (tells_of_le h hN (hr i) (hu i) (hv i) (not_le.1 h₂).le)

end Layers

end ComparisonTheorems.RandomBond

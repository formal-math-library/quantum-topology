/-
The truth outside a region.
-/
import Canon.Lemmas.FerromagneticPoint.Degradation
import Canon.Lemmas.FerromagneticPoint.Series

/-!
# Regions outside of which the truth is told

The bonds are observed, and a sample of the posterior is compared with the truth.  The correlation
of two spins is then the mean square of what would be known about their relative sign if all other
relative signs were told outside two regions around them, less the disagreement of the truth and the
sample about it.  This disagreement is small if larger regions tell nearly the same and if the
difference of the truth and the sample is screened: then both can be turned on a set of vertices
around each region, which changes nothing on average, and afterwards they agree on the regions.

## Main definitions

* `AdditionalLemmas.RandomBond.toldMean`: what is known if the truth is told up to a subgroup.
* `AdditionalLemmas.RandomBond.IsScreened`: a difference that is screened from a region.
* `AdditionalLemmas.RandomBond.toldSign`: how well a relative sign is known if the others are told.

## Main results

* `AdditionalLemmas.RandomBond.fullMean_switch`: switching.
* `AdditionalLemmas.RandomBond.abs_one_sub_signError_sub_le`: the correlation of two spins.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

section Group

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]

/-- The mean of `F t x s` over the observation `t`, the truth `x` and a sample `s` of its
posterior. -/
noncomputable def fullMean (ω : A → ℝ) (d : G →+ A) (F : A → G → G → ℝ) : ℝ :=
  (∑ t, (∑ x, ∑ s, ω (t + d x) * ω (t + d s) * F t x s) / ∑ x, ω (t + d x)) / Fintype.card G

/-- The mean of `χ` at the truth `x`, if the observation `t` is known and the truth is told up to a
shift in the subgroup `H`. -/
noncomputable def toldMean (ω : A → ℝ) (d : G →+ A) (H : AddSubgroup G) (χ : G → ℝ) (t : A)
    (x : G) : ℝ :=
  (∑ h : H, ω (t + d (x + h)) * χ (x + h)) / ∑ h : H, ω (t + d (x + h))

variable {ω : A → ℝ} {d : G →+ A} {H H' : AddSubgroup G} {χ : G → ℝ}

/-- The mean is monotone. -/
theorem fullMean_mono (hω : ∀ a, 0 < ω a) {F F' : A → G → G → ℝ} (h : ∀ t x s, F t x s ≤ F' t x s) :
    fullMean ω d F ≤ fullMean ω d F' := by
  unfold fullMean
  gcongr with t _ x _ s _
  · exact sum_nonneg fun x _ => (hω _).le
  · exact mul_nonneg (hω _).le (hω _).le
  · exact h t x s

/-- The mean is additive. -/
theorem fullMean_add (F F' : A → G → G → ℝ) :
    fullMean ω d (fun t x s => F t x s + F' t x s) = fullMean ω d F + fullMean ω d F' := by
  simp only [fullMean, mul_add, sum_add_distrib, add_div]

/-- Constant factors. -/
theorem fullMean_const_mul (a : ℝ) (F : A → G → G → ℝ) :
    fullMean ω d (fun t x s => a * F t x s) = a * fullMean ω d F := by
  simp only [fullMean, mul_left_comm _ a, ← mul_sum, mul_div_assoc]

omit [Fintype A] in
/-- What is told does not change under a shift in `H`. -/
theorem toldMean_add {h : G} (hh : h ∈ H) (t : A) (x : G) :
    toldMean ω d H χ t (x + h) = toldMean ω d H χ t x := by
  have key : ∀ f : G → ℝ, ∑ k : H, f (x + h + k) = ∑ k : H, f (x + k) := fun f => by
    rw [← Equiv.sum_comp (Equiv.addLeft (⟨h, hh⟩ : H)) fun k : H => f (x + k)]
    exact sum_congr rfl fun k _ => congrArg f (add_assoc x h k)
  exact congrArg₂ (· / ·) (key fun y => ω (t + d y) * χ y) (key fun y => ω (t + d y))

omit [Fintype A] in
/-- What is told is a mean value. -/
theorem abs_toldMean_le (hω : ∀ a, 0 < ω a) (hχ : ∀ x, |χ x| ≤ 1) (t : A) (x : G) :
    |toldMean ω d H χ t x| ≤ 1 := by
  have h : 0 < ∑ h : H, ω (t + d (x + h)) := sum_pos (fun h _ => hω _) univ_nonempty
  rw [toldMean, abs_div, abs_of_pos h, div_le_one h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_pos (hω _)]
  exact mul_le_of_le_one_right (hω _).le (hχ _)

/-- A sum over the group is a sum over cosets. -/
theorem card_mul_sum (F : G → ℝ) :
    Fintype.card H * ∑ x, F x = ∑ x, ∑ h : H, F (x + h) := by
  rw [sum_comm]
  have : ∀ h : H, ∑ x, F (x + h) = ∑ x, F x := fun h => Equiv.sum_comp (Equiv.addRight (h : G)) F
  simp [this]

omit [Fintype A] in
/-- The told mean is a projection. -/
theorem sum_toldMean_mul (hω : ∀ a, 0 < ω a) (t : A) {g : G → ℝ}
    (hg : ∀ h ∈ H, ∀ x, g (x + h) = g x) :
    ∑ x, ω (t + d x) * (toldMean ω d H χ t x * g x) = ∑ x, ω (t + d x) * (χ x * g x) := by
  have hH : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine mul_left_cancel₀ hH ?_
  rw [card_mul_sum, card_mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ∀ h : H, toldMean ω d H χ t (x + h) = toldMean ω d H χ t x := fun h =>
    toldMean_add h.2 t x
  have h2 : ∀ h : H, g (x + h) = g x := fun h => hg h h.2 x
  have h3 : ∑ h : H, ω (t + d (x + h)) ≠ 0 :=
    (sum_pos (fun h _ => hω _) univ_nonempty).ne'
  simp only [h1, h2, ← mul_assoc, ← sum_mul]
  rw [toldMean, mul_div_cancel₀ _ h3]

/-- The mean square of what is told about `χ`. -/
noncomputable def toldSquare (ω : A → ℝ) (d : G →+ A) (H : AddSubgroup G) (χ : G → ℝ) : ℝ :=
  (∑ t, ∑ x, ω (t + d x) * toldMean ω d H χ t x ^ 2) / Fintype.card G

/-- A function of the observation and the truth. -/
theorem fullMean_fst (hω : ∀ a, 0 < ω a) (F : A → G → ℝ) :
    fullMean ω d (fun t x _ => F t x) = (∑ t, ∑ x, ω (t + d x) * F t x) / Fintype.card G := by
  refine congrArg (· / _) (sum_congr rfl fun t _ => ?_)
  have h : ∑ x, ω (t + d x) ≠ 0 := (sum_pos (fun x _ => hω _) univ_nonempty).ne'
  rw [div_eq_iff h, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- The part of the knowledge that is lost when the truth is told up to a larger group. -/
theorem sum_sub_sq (hω : ∀ a, 0 < ω a) (hH : H ≤ H') :
    (∑ t, ∑ x, ω (t + d x) * (toldMean ω d H χ t x - toldMean ω d H' χ t x) ^ 2) /
      Fintype.card G = toldSquare ω d H χ - toldSquare ω d H' χ := by
  rw [toldSquare, toldSquare, ← sub_div, ← sum_sub_distrib]
  refine congrArg (· / _) (sum_congr rfl fun t _ => ?_)
  have h1 := sum_toldMean_mul (H := H) (χ := χ) (d := d) hω t (g := toldMean ω d H' χ t)
    fun h hh x => toldMean_add (hH hh) t x
  have h2 := sum_toldMean_mul (H := H') (χ := χ) (d := d) hω t (g := toldMean ω d H' χ t)
    fun h hh x => toldMean_add hh t x
  have h3 := h1.trans h2.symm
  have : ∀ x, ω (t + d x) * (toldMean ω d H χ t x - toldMean ω d H' χ t x) ^ 2 =
      ω (t + d x) * toldMean ω d H χ t x ^ 2 + ω (t + d x) * toldMean ω d H' χ t x ^ 2 -
        2 * (ω (t + d x) * (toldMean ω d H χ t x * toldMean ω d H' χ t x)) := fun x => by ring
  rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, sum_add_distrib, ← mul_sum, h3]
  simp only [← sq]
  ring

/-- **The correlation of the truth and the sample** differs from the mean square of what is told by
the disagreement of the two about what is told. -/
theorem pairMean_eq_toldSquare_sub (hω : ∀ a, 0 < ω a) :
    pairMean ω d (fun x s => χ x * χ s) = toldSquare ω d H χ -
      fullMean ω d (fun t x s => (toldMean ω d H χ t x - toldMean ω d H χ t s) ^ 2) / 2 := by
  rw [toldSquare, fullMean, div_right_comm, ← sub_div, sum_div, ← sum_sub_distrib]
  refine congrArg (· / _) (sum_congr rfl fun t _ => ?_)
  have h : ∑ x, ω (t + d x) ≠ 0 := (sum_pos (fun x _ => hω _) univ_nonempty).ne'
  have h1 := sum_toldMean_mul (H := H) (χ := χ) (d := d) hω t (g := 1) fun _ _ _ => rfl
  simp only [Pi.one_apply, mul_one] at h1
  have h2 : ∀ f g : G → ℝ, ∑ x, ∑ s, ω (t + d x) * ω (t + d s) * (f x * g s) =
      (∑ x, ω (t + d x) * f x) * ∑ s, ω (t + d s) * g s := fun f g => by
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
  have h3 : ∀ x s, ω (t + d x) * ω (t + d s) *
      (toldMean ω d H χ t x - toldMean ω d H χ t s) ^ 2 =
        ω (t + d x) * ω (t + d s) * (toldMean ω d H χ t x ^ 2 * 1) +
          ω (t + d x) * ω (t + d s) * (1 * toldMean ω d H χ t s ^ 2) -
            2 * (ω (t + d x) * ω (t + d s) *
              (toldMean ω d H χ t x * toldMean ω d H χ t s)) := fun x s => by ring
  rw [h2, sum_congr rfl fun x _ => sum_congr rfl fun s _ => h3 x s]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, h2 _ fun _ => (1 : ℝ)]
  rw [h2 _ fun x => toldMean ω d H χ t x ^ 2, ← h1, h2]
  simp only [mul_one]
  field_simp
  ring

end Group

section Network

variable {V E : Type*} [Fintype V] [Fintype E] {ends : E → V × V} {p : E → ℝ}

omit [Fintype V] in
/-- Spins are counted modulo two. -/
theorem add_self (σ : V → ZMod 2) : σ + σ = 0 :=
  funext fun v => CharTwo.add_self_eq_zero (σ v)

/-- **Switching.** If the truth and the sample are both turned on a set of vertices that is bounded
by bonds at which their difference changes, then nothing changes on average. -/
theorem fullMean_switch (σ : (V → ZMod 2) → V → ZMod 2)
    (hσ : ∀ τ e, cut ends (σ τ) e ≠ 0 → cut ends τ e ≠ 0)
    (F : (E → ZMod 2) → (V → ZMod 2) → (V → ZMod 2) → ℝ) :
    fullMean (noise p) (cut ends) (fun t x s => F t (x + σ (x + s)) (s + σ (x + s))) =
      fullMean (noise p) (cut ends) F := by
  have h2 : ∀ a b : V → ZMod 2, a + b + b = a := fun a b => by
    rw [add_assoc, add_self, add_zero]
  have h3 : ∀ x s c : V → ZMod 2, x + c + (s + c) = x + s := fun x s c => by
    rw [add_add_add_comm, add_self, add_zero]
  have hφ : Function.Involutive fun z : (V → ZMod 2) × (V → ZMod 2) =>
      (z.1 + σ (z.1 + z.2), z.2 + σ (z.1 + z.2)) := fun z => by
    simp only [h3, h2]
  refine congrArg (· / _) (sum_congr rfl fun t _ => congrArg (· / _) ?_)
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (hφ.toPerm _) _ _ fun z => congrArg (· * _) ?_
  refine (noise_add_cut_mul ends p t z.1 z.2 _ fun e _ => ?_).symm
  have h := hσ (z.1 + z.2) e
  simp only [cut_apply, Ne, CharTwo.add_eq_zero] at h
  exact or_iff_not_imp_left.2 h

/-- **What the sample knows of a correlation.** -/
theorem abs_pairMean_sub_le (hp : ∀ e, 0 < p e ∧ p e < 1) {H H' : AddSubgroup (V → ZMod 2)}
    (hH : H ≤ H') {χ : (V → ZMod 2) → ℝ} (hχ : ∀ x, |χ x| ≤ 1) {D : (V → ZMod 2) → Prop}
    (hD : ∀ τ, D τ → ∃ σ ∈ H', (∀ e, cut ends σ e ≠ 0 → cut ends τ e ≠ 0) ∧
      ∀ t x, toldMean (noise p) (cut ends) H χ t (x + (τ + σ)) =
        toldMean (noise p) (cut ends) H χ t x) :
    |pairMean (noise p) (cut ends) (fun x s => χ x * χ s) -
        toldSquare (noise p) (cut ends) H χ| ≤
      2 * (toldSquare (noise p) (cut ends) H χ - toldSquare (noise p) (cut ends) H' χ) +
        2 * pairProb (noise p) (cut ends) fun x s => ¬D (x + s) := by
  have hω : ∀ c, 0 < noise p c := noise_pos hp
  choose! σ h1 h2 h3 using hD
  set K := toldMean (noise p) (cut ends) H χ with hK
  set K' := toldMean (noise p) (cut ends) H' χ with hK'
  set τ' : (V → ZMod 2) → V → ZMod 2 := fun τ => if D τ then σ τ else 0 with hτ'
  -- the disagreement of the truth and the sample
  have key : ∀ t x s, (K t x - K t s) ^ 2 ≤ 2 * (K t x - K' t x) ^ 2 +
      2 * (K t (x + τ' (x + s)) - K' t (x + τ' (x + s))) ^ 2 +
        4 * if ¬D (x + s) then 1 else 0 := fun t x s => by
    by_cases h : D (x + s)
    · have h4 : K t (x + σ (x + s)) = K t s := by
        rw [← h3 _ h, add_add_add_comm, ← add_assoc x x s, add_self, zero_add, add_self, add_zero]
      have h5 : K' t (x + σ (x + s)) = K' t x := toldMean_add (h1 _ h) t x
      simp only [hτ', if_pos h, if_neg (not_not.2 h), h4, h5]
      nlinarith [sq_nonneg (K t x - K' t x + (K t s - K' t x))]
    · simp only [hτ', if_neg h, if_pos (show ¬D (x + s) from h), add_zero]
      have h4 := abs_le.1 (abs_toldMean_le hω hχ (H := H) (d := cut ends) t x)
      have h5 := abs_le.1 (abs_toldMean_le hω hχ (H := H) (d := cut ends) t s)
      rw [← hK] at h4 h5
      nlinarith [sq_nonneg (K t x - K' t x)]
  have h4 := fullMean_mono (d := cut ends) hω key
  rw [fullMean_add, fullMean_add, fullMean_const_mul, fullMean_const_mul, fullMean_const_mul,
    fullMean_switch τ' (fun τ e => ?_) (fun t x _ => (K t x - K' t x) ^ 2), fullMean_fst hω,
    sum_sub_sq hω hH] at h4
  · have h5 : 0 ≤ fullMean (noise p) (cut ends) fun t x s => (K t x - K t s) ^ 2 :=
      div_nonneg (sum_nonneg fun t _ => div_nonneg (sum_nonneg fun x _ => sum_nonneg fun s _ =>
        mul_nonneg (mul_nonneg (hω _).le (hω _).le) (sq_nonneg _))
          (sum_nonneg fun x _ => (hω _).le)) (Nat.cast_nonneg _)
    have h6 : fullMean (noise p) (cut ends) (fun _ x s => if ¬D (x + s) then (1 : ℝ) else 0) =
        pairProb (noise p) (cut ends) fun x s => ¬D (x + s) := by
      unfold fullMean pairProb pairMean
      congr!
    rw [pairMean_eq_toldSquare_sub (H := H) hω, sub_sub_cancel_left, abs_neg, abs_of_nonneg
      (by positivity)]
    linarith
  · simp only [hτ']
    split_ifs with h
    · exact h2 τ h e
    · exact fun h' => (h' (by simp)).elim

/-- If the truth is turned on a set of vertices and no bond that the told group can change leaves
this set, then the told mean does not change. -/
theorem toldMean_add_of_cut (hp : ∀ e, 0 < p e ∧ p e < 1) {H : AddSubgroup (V → ZMod 2)}
    {χ : (V → ZMod 2) → ℝ} {ρ : V → ZMod 2}
    (h : ∀ e, cut ends ρ e = 0 ∨ ∀ σ ∈ H, cut ends σ e = 0) (hχ : ∀ x, χ (x + ρ) = χ x)
    (t : E → ZMod 2) (x : V → ZMod 2) :
    toldMean (noise p) (cut ends) H χ t (x + ρ) = toldMean (noise p) (cut ends) H χ t x := by
  have h1 : ∀ k : H, noise p (t + cut ends (x + ρ + k)) =
      noise p (t + cut ends (x + ρ)) / noise p (t + cut ends x) *
        noise p (t + cut ends (x + k)) := fun k => by
    rw [div_mul_eq_mul_div, eq_div_iff (noise_pos hp _).ne']
    simp only [noise, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    simp only [map_add, Pi.add_apply]
    rcases h e with h | h
    · simp only [h, add_zero]
      ring
    · simp only [h k k.2, add_zero]
  have h2 : ∀ k : H, χ (x + ρ + k) = χ (x + k) := fun k => by rw [add_right_comm, hχ]
  simp only [toldMean, h1, h2, mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _ (div_pos (noise_pos hp _) (noise_pos hp _)).ne'

/-- The configurations that are zero outside `U`. -/
def supportedIn (U : Set V) : AddSubgroup (V → ZMod 2) where
  carrier := {σ | ∀ v ∉ U, σ v = 0}
  add_mem' hσ hτ v hv := by rw [Pi.add_apply, hσ v hv, hτ v hv, add_zero]
  zero_mem' _ _ := rfl
  neg_mem' hσ v hv := by rw [Pi.neg_apply, hσ v hv, neg_zero]

/-- The configuration `τ` is **screened** between `U` and the complement of `U'`: it can be turned
on a part of `U'` that is bounded by bonds at which `τ` changes, such that it is then constant on
`U`. -/
def IsScreened (ends : E → V × V) (U U' : Set V) (τ : V → ZMod 2) : Prop :=
  ∃ σ : V → ZMod 2, (∀ v ∉ U', σ v = 0) ∧ (∀ e, cut ends σ e ≠ 0 → cut ends τ e ≠ 0) ∧
    ∃ a, ∀ v ∈ U, τ v + σ v = a

/-- How well the relative sign of `u` and `v` is known, when all other relative signs are told
outside `U`: the mean square of its posterior mean. -/
noncomputable def toldSign (ends : E → V × V) (p : E → ℝ) (U : Set V) (u v : V) : ℝ :=
  toldSquare (noise p) (cut ends) (supportedIn U) (relativeSign u v)

/-- **The relative sign of two spins is known as well as if everything outside `U` was told**, up to
the probability that the difference of the truth and the sample is not screened. -/
theorem abs_one_sub_signError_sub_le [hV : DecidableEq V] [hE : DecidableEq E]
    (hp : ∀ e, 0 < p e ∧ p e < 1) {U U₁ U' : Set V} (hU : U ⊆ U')
    (hU₁ : ∀ e, (ends e).1 ∈ U ∨ (ends e).2 ∈ U → (ends e).1 ∈ U₁ ∧ (ends e).2 ∈ U₁) {u v : V}
    (hu : u ∈ U₁) (hv : v ∈ U₁) :
    |1 - 2 * signError ends p u v - toldSign ends p U u v| ≤
      2 * (toldSign ends p U u v - toldSign ends p U' u v) +
        2 * pairProb (noise p) (cut ends) fun x s => ¬IsScreened ends U₁ U' (x + s) := by
  obtain rfl : hV = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : hE = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  have h := abs_pairMean_sub_le (ends := ends) hp (H := supportedIn U) (H' := supportedIn U')
    (fun σ hσ w hw => hσ w fun h => hw (hU h)) (χ := relativeSign u v) (fun x => ?_)
    (D := IsScreened ends U₁ U') fun τ ⟨σ, h1, h2, a, h3⟩ => ⟨σ, h1, h2, fun t x =>
      toldMean_add_of_cut hp (fun e => ?_) (fun x => ?_) t x⟩
  · rw [← pairMean_sign]
    exact h
  · rw [← sq_le_one_iff_abs_le_one, relativeSign_sq]
  · by_cases he : (ends e).1 ∈ U ∨ (ends e).2 ∈ U
    · refine .inl ?_
      rw [cut_apply, Pi.add_apply, Pi.add_apply, h3 _ (hU₁ e he).1, h3 _ (hU₁ e he).2,
        CharTwo.add_self_eq_zero]
    · push Not at he
      refine .inr fun σ hσ => ?_
      rw [cut_apply, hσ _ he.1, hσ _ he.2, add_zero]
  · rw [relativeSign_add, relativeSign, relativeSign, Pi.add_apply, Pi.add_apply, h3 u hu, h3 v hv,
      if_pos rfl, mul_one]

end Network

end AdditionalLemmas.RandomBond

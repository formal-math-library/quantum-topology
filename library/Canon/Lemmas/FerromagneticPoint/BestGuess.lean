/-
The best guess of a relative sign from the bonds in a window.
-/
import Canon.Lemmas.FerromagneticPoint.Smoothing
import Canon.Lemmas.FerromagneticPoint.Tells

/-!
# The best guess of a relative sign

The spins in two sets `A` and `S` are told up to a common sign each.  What the bonds in a window say
about the relative sign is contained in two likelihoods, those of the wrong bonds `c` and of the
wrong bonds for the other sign.  The best rule follows the larger one, and a sample of the posterior
errs at most twice as often.

## Main definitions

* `ComparisonTheorems.RandomBond.toldWeight`: the likelihood when the spins in a set are told.
* `ComparisonTheorems.RandomBond.setError`: the error of the best guess, given the wrong bonds.

## Main results

* `ComparisonTheorems.RandomBond.tells_posterior`: a sample of the posterior is a rule.
* `ComparisonTheorems.RandomBond.Tells.noiseMean_setError_le`: no rule is better than the best guess.
-/

open Finset
open scoped Classical

namespace ComparisonTheorems.RandomBond

variable {V E : Type*}

/-- The configurations that vanish on `K`. -/
def vanishing (K : Set V) : AddSubgroup (V → ZMod 2) where
  carrier := {σ | ∀ v ∈ K, σ v = 0}
  add_mem' hσ hτ v hv := by rw [Pi.add_apply, hσ v hv, hτ v hv, add_zero]
  zero_mem' _ _ := rfl
  neg_mem' hσ v hv := by rw [Pi.neg_apply, hσ v hv, neg_zero]

variable [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {p : E → ℝ}
  {K A S T W : Set V} {ε : ℝ}

/-- The likelihood of the wrong bonds `c` when the spins in `K` are told. -/
noncomputable def toldWeight (ends : E → V × V) (p : E → ℝ) (K : Set V) (c : E → ZMod 2) : ℝ :=
  likelihood (noise p) ((cut ends).comp (vanishing K).subtype) c

/-- Spins that are not told do not matter. -/
theorem toldWeight_add {σ : V → ZMod 2} (hσ : ∀ v ∈ K, σ v = 0) (c : E → ZMod 2) :
    toldWeight ends p K (c + cut ends σ) = toldWeight ends p K c :=
  likelihood_add (noise p) ((cut ends).comp (vanishing K).subtype) c ⟨σ, hσ⟩

/-- The likelihood as a sum over configurations. -/
theorem toldWeight_eq_sum (c : E → ZMod 2) :
    toldWeight ends p K c = ∑ σ with ∀ v ∈ K, σ v = 0, noise p (c + cut ends σ) := by
  rw [toldWeight, likelihood]
  exact (sum_subtype _ (fun σ => by simp [vanishing]) fun σ => noise p (c + cut ends σ)).symm

/-- The likelihood is positive. -/
theorem toldWeight_pos (h : ∀ e, 0 < p e ∧ p e < 1) (c : E → ZMod 2) : 0 < toldWeight ends p K c :=
  sum_pos (fun _ _ => noise_pos h _) univ_nonempty

/-- The bonds with exactly one end in `A`. -/
noncomputable def border (ends : E → V × V) (A : Set V) : E → ZMod 2 :=
  cut ends (A.indicator 1)

/-- The error of the best guess of the relative sign of `A` and `S`, when the spins of both sets are
told up to this sign. -/
noncomputable def setError (ends : E → V × V) (p : E → ℝ) (A S : Set V) (c : E → ZMod 2) : ℝ :=
  min (toldWeight ends p (A ∪ S) c) (toldWeight ends p (A ∪ S) (c + border ends A)) /
    (toldWeight ends p (A ∪ S) c + toldWeight ends p (A ∪ S) (c + border ends A))

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Turning `A` twice. -/
theorem border_add_border (c : E → ZMod 2) : c + border ends A + border ends A = c := by
  rw [add_assoc, show border ends A + border ends A = 0 from
    funext fun e => CharTwo.add_self_eq_zero _, add_zero]

section Window

variable [DecidableEq E] {ends : E → V × V} {p : E → ℝ} {A S T W : Set V} {ε : ℝ}

omit [DecidableEq E] in
/-- The weights depend on the bonds in the window only. -/
theorem dependsOn_toldWeight (H : Set E) (K : Set V) :
    DependsOn (toldWeight ends (seen p H) K) H := fun c c' hc => by
  rw [toldWeight_eq_sum, toldWeight_eq_sum]
  refine sum_congr rfl fun σ _ => prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ H
  · simp only [Pi.add_apply, hc e he]
  · simp only [seen, if_neg he]
    norm_num

/-- **The posterior rule.** The window tells the relative sign of `A` and `S` with the error of a
sample of the posterior. -/
theorem tells_posterior (h : ∀ e, 0 < p e ∧ p e < 1) :
    Tells ends p W A S (noiseMean (seen p (inside ends W)) fun c =>
      toldWeight ends (seen p (inside ends W)) (A ∪ S) (c + border ends A) /
        (toldWeight ends (seen p (inside ends W)) (A ∪ S) c +
          toldWeight ends (seen p (inside ends W)) (A ∪ S) (c + border ends A))) := by
  set w := toldWeight ends (seen p (inside ends W)) (A ∪ S) with hw
  have hw0 : ∀ c, 0 < w c := toldWeight_pos (seen_mem h _)
  have hF : DependsOn (fun c => w (c + border ends A) / (w c + w (c + border ends A)))
      (inside ends W) := fun c c' hc => by
    have h1 : w c = w c' := dependsOn_toldWeight _ _ hc
    have h2 : w (c + border ends A) = w (c' + border ends A) :=
      dependsOn_toldWeight _ _ fun e he => by rw [Pi.add_apply, Pi.add_apply, hc e he]
    simp only [h1, h2]
  refine ⟨_, fun c => (div_pos (hw0 _) (add_pos (hw0 _) (hw0 _))).le, hF,
    fun c σ a b hab ha hb => ?_, (noiseMean_congr hF fun e he => ?_).le⟩
  · -- the configuration is that of `A`, but for a sign and for spins that are not told
    obtain ⟨τ, hτ⟩ : ∃ τ : V → ZMod 2, ∀ v, τ v = σ v + A.indicator 1 v + b := ⟨_, fun _ => rfl⟩
    have h1 : ∀ v ∈ A ∪ S, τ v = 0 := fun v hv => by
      rw [hτ]
      by_cases hvA : v ∈ A
      · have h2 : ∀ a b : ZMod 2, a ≠ b → a + 1 + b = 0 := by decide
        rw [ha v hvA, Set.indicator_of_mem hvA, Pi.one_apply, h2 a b hab]
      · rw [hb v (hv.resolve_left hvA), Set.indicator_of_notMem hvA, add_zero,
          CharTwo.add_self_eq_zero]
    have h2 : cut ends σ = border ends A + cut ends τ := funext fun e => by
      simp only [border, Pi.add_apply, cut_apply, hτ]
      grind
    have h3 : w (c + cut ends σ) = w (c + border ends A) := by
      rw [h2, ← add_assoc, hw, toldWeight_add h1]
    have h4 : w (c + cut ends σ + border ends A) = w c := by
      rw [h2, ← add_assoc, add_right_comm, border_add_border, hw, toldWeight_add h1]
    rw [h3, h4, add_comm (w (c + border ends A)), ← add_div, add_comm (w (c + border ends A)),
      div_self (add_pos (hw0 _) (hw0 _)).ne']
  · exact (if_pos he).symm

/-- A rule that decides between two groups of alternatives is wrong for one of them. -/
theorem min_sum_le {ι κ : Type*} {s : Finset ι} {t : Finset κ} {w F : ι → ℝ} {w' F' : κ → ℝ}
    (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ j ∈ t, 0 ≤ w' j) (hF : ∀ i ∈ s, 0 ≤ F i)
    (hF' : ∀ j ∈ t, 0 ≤ F' j) (h : ∀ i ∈ s, ∀ j ∈ t, 1 ≤ F i + F' j) :
    min (∑ i ∈ s, w i) (∑ j ∈ t, w' j) ≤ ∑ i ∈ s, w i * F i + ∑ j ∈ t, w' j * F' j := by
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image F hs
  have h1 : (∑ i ∈ s, w i) * F k ≤ ∑ i ∈ s, w i * F i := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hw i hi)
  have h2 : (∑ j ∈ t, w' j) * (1 - F k) ≤ ∑ j ∈ t, w' j * F' j := by
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (by linarith [h k hk j hj]) (hw' j hj)
  have h3 : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hw
  have h4 : 0 ≤ ∑ j ∈ t, w' j * F' j := sum_nonneg fun j hj => mul_nonneg (hw' j hj) (hF' j hj)
  rcases le_total 1 (F k) with h5 | h5
  · linarith [min_le_left (∑ i ∈ s, w i) (∑ j ∈ t, w' j), le_mul_of_one_le_right h3 h5]
  · have h6 := mul_le_mul_of_nonneg_right (min_le_left (∑ i ∈ s, w i) (∑ j ∈ t, w' j)) (hF k hk)
    have h7 := mul_le_mul_of_nonneg_right (min_le_right (∑ i ∈ s, w i) (∑ j ∈ t, w' j))
      (sub_nonneg.2 h5)
    linarith

omit [DecidableEq E] in
/-- The error of the guess does not depend on the sign of `A`. -/
theorem setError_add_border (c : E → ZMod 2) :
    setError ends p A S (c + border ends A) = setError ends p A S c := by
  rw [setError, setError, border_add_border, min_comm, add_comm (toldWeight ends p (A ∪ S) (c + _))]

omit [DecidableEq E] in
/-- Spins that are not told do not matter. -/
theorem setError_add {σ : V → ZMod 2} (hσ : ∀ v ∈ A ∪ S, σ v = 0) (c : E → ZMod 2) :
    setError ends p A S (c + cut ends σ) = setError ends p A S c := by
  rw [setError, setError, add_right_comm, toldWeight_add hσ, toldWeight_add hσ]

/-- The mean error of the best guess. -/
theorem noiseMean_setError (h : ∀ e, 0 < p e ∧ p e < 1) :
    noiseMean p (setError ends p A S) =
      (∑ c, min (toldWeight ends p (A ∪ S) c) (toldWeight ends p (A ∪ S) (c + border ends A))) /
        (2 * Fintype.card (vanishing (A ∪ S))) := by
  have h0 := sum_mul_eq_sum_likelihood (d := (cut ends).comp (vanishing (A ∪ S)).subtype) (noise p)
    (f := setError ends p A S) fun c σ => setError_add σ.2 c
  have h1 : ∑ c, toldWeight ends p (A ∪ S) (c + border ends A) * setError ends p A S c =
      ∑ c, toldWeight ends p (A ∪ S) c * setError ends p A S c :=
    Fintype.sum_equiv (Equiv.addRight (border ends A)) _ _ fun c => by
      rw [Equiv.coe_addRight, setError_add_border]
  have h2 : 2 * ∑ c, toldWeight ends p (A ∪ S) c * setError ends p A S c =
      ∑ c, min (toldWeight ends p (A ∪ S) c) (toldWeight ends p (A ∪ S) (c + border ends A)) := by
    rw [two_mul]
    nth_rw 2 [← h1]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← add_mul, setError, mul_div_cancel₀]
    exact (add_pos (toldWeight_pos h _) (toldWeight_pos h _)).ne'
  rw [noiseMean, h0, ← h2]
  exact (mul_div_mul_left _ _ two_ne_zero).symm

/-- The best guess errs at most as often as any rule. -/
theorem Tells.noiseMean_setError_le (h : ∀ e, 0 < p e ∧ p e < 1) (hF : Tells ends p W A S ε)
    (hAS : Disjoint A S) :
    noiseMean (seen p (inside ends W)) (setError ends (seen p (inside ends W)) A S) ≤ ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := hF
  have hP := seen_mem h (inside ends W)
  rw [noiseMean_congr h1 fun e he => (if_pos he).symm] at h3
  change noiseMean (seen p (inside ends W)) F ≤ ε at h3
  generalize seen p (inside ends W) = P at *
  refine le_trans ?_ h3
  rw [noiseMean_setError hP, div_le_iff₀ (mul_pos two_pos (Nat.cast_pos.2 Fintype.card_pos))]
  -- the configurations that are not told
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (V → ZMod 2), ∀ τ, τ ∈ Z ↔ ∀ v ∈ A ∪ S, τ v = 0 :=
    ⟨({τ | ∀ v ∈ A ∪ S, τ v = 0} : Finset _), fun τ => by simp⟩
  have hcard : Fintype.card (vanishing (A ∪ S)) = Z.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun τ => (hZ τ).symm)
  have hw : ∀ c, toldWeight ends P (A ∪ S) c = ∑ τ ∈ Z, noise P (c + cut ends τ) := fun c => by
    rw [toldWeight_eq_sum]
    exact sum_congr (Finset.ext fun τ => by simp [hZ]) fun _ _ => rfl
  have h5 : ∀ g : E → ZMod 2, ∑ c, ∑ τ ∈ Z, noise P (c + g + cut ends τ) *
      F (c + g + cut ends τ) = Z.card * noiseMean P F := fun g => by
    rw [sum_comm]
    have h6 : ∀ τ : V → ZMod 2, ∑ c, noise P (c + g + cut ends τ) * F (c + g + cut ends τ) =
        noiseMean P F := fun τ =>
      Fintype.sum_equiv (Equiv.addRight (g + cut ends τ)) _ _ fun c => by
        rw [Equiv.coe_addRight, add_assoc]
    rw [sum_congr rfl fun τ _ => h6 τ, sum_const, nsmul_eq_mul]
  have h8 : ∀ c, min (toldWeight ends P (A ∪ S) c) (toldWeight ends P (A ∪ S) (c + border ends A)) ≤
      ∑ τ ∈ Z, noise P (c + 0 + cut ends τ) * F (c + 0 + cut ends τ) +
        ∑ τ ∈ Z, noise P (c + border ends A + cut ends τ) * F (c + border ends A + cut ends τ) :=
    fun c => by
    rw [hw, hw, add_zero]
    refine min_sum_le ⟨0, (hZ 0).2 fun _ _ => rfl⟩ (fun τ _ => (noise_pos hP _).le)
      (fun τ _ => (noise_pos hP _).le) (fun τ _ => h0 _) (fun τ _ => h0 _) fun τ hτ τ' hτ' => ?_
    rw [hZ] at hτ hτ'
    have h9 := h2 (c + cut ends τ) (A.indicator 1 + τ + τ') 1 0 one_ne_zero (fun v hv => ?_)
      fun v hv => ?_
    · have h10 : c + cut ends τ + cut ends (A.indicator 1 + τ + τ') =
          c + border ends A + cut ends τ' := funext fun e => by
        simp only [border, map_add, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (cut ends τ e)
      rwa [h10] at h9
    · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hv, hτ v (.inl hv), hτ' v (.inl hv),
        add_zero, add_zero, Pi.one_apply]
    · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_notMem (Set.disjoint_right.1 hAS hv),
        hτ v (.inr hv), hτ' v (.inr hv), add_zero, add_zero]
  refine (sum_le_sum fun c _ => h8 c).trans_eq ?_
  rw [sum_add_distrib, h5, h5, hcard]
  ring

end Window

end ComparisonTheorems.RandomBond

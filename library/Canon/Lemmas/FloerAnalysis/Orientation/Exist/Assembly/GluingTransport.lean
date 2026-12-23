/-
Transport of orientations of glued borders along two paths of operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Transport of glued borders

Two norm continuous paths of realised Fredholm maps have a common subdivision on whose parts one
border frames each.  If along a third path a product of borders frames and multiplies relative
signs with the sign of reordering, then the product of the ends is transported by the product of
the transported signs with the sign of reordering the two ends.

## Main definitions

* `FloerAnalysis.Orientation.uniformNode`: the nodes of a uniform subdivision.

## Main results

* `FloerAnalysis.Orientation.Realisation.exists_common_subdivision`: common subdivisions.
* `FloerAnalysis.Orientation.Realisation.transportSign_of_uniform`: the sign of a subdivision.
* `FloerAnalysis.Orientation.prod_sign_reorder`: the signs of reordering telescope.
-/

open Set SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

/-- The node `k / (N + 1)` of the uniform subdivision. -/
def uniformNode (N : ℕ) (k : Fin (N + 2)) : ℝ :=
  (k : ℝ) / (N + 1)

/-- The nodes of the uniform subdivision lie in the interval, in order. -/
theorem uniformNode_spec (N : ℕ) :
    uniformNode N 0 = 0 ∧ uniformNode N (Fin.last (N + 1)) = 1 ∧ StrictMono (uniformNode N) ∧
      ∀ k, uniformNode N k ∈ Icc (0 : ℝ) 1 := by
  have h1 : uniformNode N (Fin.last (N + 1)) = 1 := by
    simp [uniformNode, div_self (show ((N : ℝ) + 1) ≠ 0 by positivity)]
  have hm : StrictMono (uniformNode N) := fun i j hij =>
    div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (by positivity)
  exact ⟨by simp [uniformNode], h1, hm, fun k =>
    ⟨by unfold uniformNode; positivity, h1 ▸ hm.monotone (Fin.le_last k)⟩⟩

/-- The part `i` of the uniform subdivision. -/
abbrev uniformPart (N : ℕ) (i : Fin (N + 1)) : Set ℝ :=
  Icc (uniformNode N i.castSucc) (uniformNode N i.succ)

/-- The parts lie in the interval. -/
theorem uniformPart_subset (N : ℕ) (i : Fin (N + 1)) : uniformPart N i ⊆ Icc 0 1 :=
  Icc_subset_Icc ((uniformNode_spec N).2.2.2 _).1 ((uniformNode_spec N).2.2.2 _).2

namespace Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] (R : Realisation U0 T0 Q0 W E)
  {D D' : ℝ → U → T} {L L' : ℝ → W →L[ℝ] E}

/-- **A common subdivision** with one framing on each part for each of two paths. -/
theorem exists_common_subdivision (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1))
    (hR' : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D' τ) (L' τ))
    (hL' : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L' τ)) (hc' : ContinuousOn L' (Icc 0 1)) :
    ∃ (N : ℕ) (g g' : Fin (N + 1) → Border U T), ∀ i, ∀ τ ∈ uniformPart N i,
      (g i).IsFraming (D τ) U0 T0 Q0 ∧ (g' i).IsFraming (D' τ) U0 T0 Q0 := by
  obtain ⟨N, hN⟩ := R.exists_subdivision hR hL hc
  obtain ⟨N', hN'⟩ := R.exists_subdivision hR' hL' hc'
  -- every part of the product subdivision is in a part of each
  have key : ∀ (A B : ℕ) (i : Fin ((A + 1) * (B + 1))), ∃ j : Fin (A + 1),
      Icc ((i : ℝ) / ((A + 1) * (B + 1) : ℕ)) (((i : ℝ) + 1) / ((A + 1) * (B + 1) : ℕ)) ⊆
        Icc ((j : ℝ) / (A + 1)) (((j : ℝ) + 1) / (A + 1)) := by
    intro A B i
    refine ⟨⟨(i : ℕ) / (B + 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))⟩,
      Icc_subset_Icc ?_ ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := Nat.mul_le_mul_right (A + 1) (Nat.div_mul_le_self (i : ℕ) (B + 1))
      exact_mod_cast (show (i : ℕ) / (B + 1) * ((A + 1) * (B + 1)) ≤ (i : ℕ) * (A + 1) by linarith)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := Nat.lt_mul_div_succ (i : ℕ) (show 0 < B + 1 by omega)
      exact_mod_cast (show ((i : ℕ) + 1) * (A + 1) ≤
        ((i : ℕ) / (B + 1) + 1) * ((A + 1) * (B + 1)) by nlinarith)
  obtain ⟨M, hM⟩ : ∃ M, (N + 1) * (N' + 1) = M + 1 := ⟨_, (Nat.succ_pred (by simp)).symm⟩
  have hp : ∀ i : Fin (M + 1), uniformPart M i =
      Icc ((i : ℝ) / ((M + 1 : ℕ) : ℝ)) (((i : ℝ) + 1) / ((M + 1 : ℕ) : ℝ)) := fun i => by
    simp [uniformPart, uniformNode]
  have h1 : ∀ i : Fin (M + 1), ∃ g : Border U T, ∀ τ ∈ uniformPart M i,
      g.IsFraming (D τ) U0 T0 Q0 := fun i => by
    obtain ⟨j, hj⟩ := key N N' (i.cast hM.symm)
    obtain ⟨g, hg⟩ := hN j
    exact ⟨g, fun τ hτ => hg τ (hj (by simpa [hp, hM] using hτ))⟩
  have h2 : ∀ i : Fin (M + 1), ∃ g : Border U T, ∀ τ ∈ uniformPart M i,
      g.IsFraming (D' τ) U0 T0 Q0 := fun i => by
    obtain ⟨j, hj⟩ := key N' N (i.cast (hM.symm.trans (mul_comm _ _)))
    obtain ⟨g, hg⟩ := hN' j
    exact ⟨g, fun τ hτ => hg τ (hj (by simpa [hp, mul_comm (N' + 1), hM] using hτ))⟩
  choose g hg using h1
  choose g' hg' using h2
  exact ⟨M, g, g', fun i τ hτ => ⟨hg i τ hτ, hg' i τ hτ⟩⟩

/-- **The sign of a subdivision** with one framing on each part. -/
theorem transportSign_of_uniform (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1)) {N : ℕ}
    {g : Fin (N + 1) → Border U T}
    (hg : ∀ i, ∀ τ ∈ uniformPart N i, (g i).IsFraming (D τ) U0 T0 Q0) (f₀ f₁ : Border U T) :
    TransportSign D (U0 : Set U) T0 Q0 f₀ f₁
      (relSign (D 0) (U0 : Set U) T0 Q0 f₀ (g 0) *
        (∏ i : Fin N, relSign (D (uniformNode N i.succ.castSucc)) (U0 : Set U) T0 Q0
          (g i.castSucc) (g i.succ)) *
        relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) f₁) :=
  ⟨fun τ hτ => R.isLinearOn (hR τ hτ), N, uniformNode N, g, (uniformNode_spec N).1,
    (uniformNode_spec N).2.1, (uniformNode_spec N).2.2.1, hg, fun i f hf y =>
      R.continuousOn_solve (fun τ hτ => hR τ (uniformPart_subset N i hτ))
        (fun τ hτ => hL τ (uniformPart_subset N i hτ)) (hc.mono (uniformPart_subset N i))
        (hg i) f hf y, rfl⟩

end Realisation

/-- **Signs of reordering telescope.** -/
theorem prod_sign_reorder {N : ℕ} (a b : ℕ) (m p : Fin (N + 1) → ℕ) (r r' : Fin N → ℤ)
    (r₀ r₁ r₀' r₁' : ℤ) {q : ℕ} (hp : ∀ i, (-1 : ℤ) ^ p i = (-1) ^ q) {p₀ : ℕ}
    (hp₀ : (-1 : ℤ) ^ p₀ = (-1) ^ q) :
    ((-1) ^ ((a + m 0) * p₀) * r₀ * r₀') *
        (∏ i : Fin N, (-1 : ℤ) ^ ((m i.castSucc + m i.succ) * p i.castSucc) * r i * r' i) *
        ((-1) ^ ((m (Fin.last N) + b) * p (Fin.last N)) * r₁ * r₁') =
      (-1) ^ ((a + b) * q) * (r₀ * (∏ i, r i) * r₁) * (r₀' * (∏ i, r' i) * r₁') := by
  have hpow : ∀ (k l : ℕ), (-1 : ℤ) ^ l = (-1) ^ q → (-1 : ℤ) ^ (k * l) = (-1) ^ (k * q) :=
    fun k l h => by rw [mul_comm k l, mul_comm k q, pow_mul, pow_mul, h]
  rw [hpow _ _ hp₀, hpow _ _ (hp (Fin.last N)), Finset.prod_congr rfl fun i _ =>
    show (-1 : ℤ) ^ ((m i.castSucc + m i.succ) * p i.castSucc) * r i * r' i =
      (-1) ^ (m i.castSucc * q) * (-1) ^ (m i.succ * q) * r i * r' i by
    rw [hpow _ _ (hp _), add_mul, pow_add]]
  simp only [Finset.prod_mul_distrib, add_mul, pow_add]
  set c : Fin (N + 1) → ℤ := fun i => (-1) ^ (m i * q)
  have e : c 0 * (∏ i : Fin N, c i.castSucc) * ((∏ i : Fin N, c i.succ) * c (Fin.last N)) = 1 := by
    have e1 := Fin.prod_univ_succ c
    have e2 := Fin.prod_univ_castSucc c
    calc _ = (c 0 * ∏ i : Fin N, c i.succ) * ((∏ i : Fin N, c i.castSucc) * c (Fin.last N)) := by
          ring
      _ = 1 := by
        rw [← e1, ← e2, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by
          rcases neg_one_pow_eq_or ℤ (m i * q) with h | h <;> simp [c, h]
  linear_combination ((-1 : ℤ) ^ (a * q) * (-1) ^ (b * q) * (r₀ * (∏ i, r i) * r₁) *
    (r₀' * (∏ i, r' i) * r₁')) * e

end FloerAnalysis.Orientation

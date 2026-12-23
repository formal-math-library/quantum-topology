/-
The four-term relation of a planar network.
-/
import Canon.Lemmas.FerromagneticPoint.Network

/-!
# The four-term relation of a planar network

For a fixed observation the configurations of a network have weights, which are products over the
bonds.  The weights of two configurations, whose sum is `σ`, can be multiplied and both be turned on
a union of clusters of `σ`, without a change of the product.  When the network is planar, this gives
a relation between the total weights of the patterns on its boundary.

## Main definitions

* `ComparisonTheorems.RandomBond.IsTurnable`: the property of the weights that is used.
* `ComparisonTheorems.RandomBond.patternSum`: the total weight of a pattern.

## Main results

* `ComparisonTheorems.RandomBond.isTurnable_noise`: the weights of a network have the property.
* `ComparisonTheorems.RandomBond.IsTurnable.planar_relation`: the four-term relation.
-/

open Finset

namespace ComparisonTheorems.RandomBond

variable {V E ι : Type*} {ends : E → V × V} {p : E → ℝ}

/-- Weights of configurations that are not negative, and such that the product of the weights of two
configurations, whose sum is `σ`, does not change when both are turned on a union of clusters of
`σ`. -/
structure IsTurnable (ends : E → V × V) (p : E → ℝ) (W : (V → ZMod 2) → ℝ) : Prop where
  nonneg (x : V → ZMod 2) : 0 ≤ W x
  turn {σ χ : V → ZMod 2} (h : ∀ v w, Joined ends p σ v w → χ v = χ w) (x : V → ZMod 2) :
    W (x + χ) * W (x + χ + σ) = W x * W (x + σ)

/-- The weights of the configurations for the observation `t`. -/
theorem isTurnable_noise [Fintype E] (ends : E → V × V) (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1)
    (t : E → ZMod 2) : IsTurnable ends p fun x => noise p (t + cut ends x) where
  nonneg x := noise_nonneg h₀ h₁ _
  turn {σ χ} h x := by
    have hσ : x + (x + σ) = σ := by
      rw [← add_assoc, show x + x = 0 from funext fun v => CharTwo.add_self_eq_zero (x v), zero_add]
    rw [add_right_comm x χ σ]
    refine noise_add_cut_mul ends p t x (x + σ) χ fun e he => ?_
    rw [hσ]
    by_cases h' : σ (ends e).1 = σ (ends e).2
    · exact .inl (h _ _ (.single ⟨h', e, he, .inl rfl⟩))
    · exact .inr h'

variable {W : (V → ZMod 2) → ℝ}

/-- Turning all spins does not change the weight. -/
theorem IsTurnable.flip (hW : IsTurnable ends p W) (x : V → ZMod 2) : W (x + 1) = W x := by
  have h := hW.turn (σ := 0) (χ := 1) (fun _ _ _ => rfl) x
  simp only [add_zero] at h
  exact (mul_self_inj (hW.nonneg _) (hW.nonneg _)).1 h

open scoped Classical in
/-- The union of the clusters of `σ` that contain one of the vertices in `A`. -/
noncomputable def clusters (ends : E → V × V) (p : E → ℝ) (σ : V → ZMod 2) (A : Set V) (v : V) :
    ZMod 2 :=
  if ∃ a ∈ A, Joined ends p σ a v then 1 else 0

open scoped Classical in
/-- A union of clusters takes the same value at all vertices of a cluster. -/
theorem clusters_eq (σ : V → ZMod 2) (A : Set V) (v w : V) (h : Joined ends p σ v w) :
    clusters ends p σ A v = clusters ends p σ A w :=
  if_congr (exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩) rfl rfl

/-- The labels with the property `P`, as a pattern. -/
def mark (P : ι → Prop) [DecidablePred P] (i : ι) : ZMod 2 :=
  if P i then 1 else 0

open scoped Classical in
/-- The clusters that meet the labels in `P`, if they meet no others. -/
theorem clusters_apply {b : ι → V} {I : Finset ι} {σ : V → ZMod 2} {P : ι → Prop} [DecidablePred P]
    (h : ∀ i ∈ I, ∀ j ∈ I, P i → Joined ends p σ (b i) (b j) → P j) :
    ∀ i ∈ I, clusters ends p σ (b '' {i | i ∈ I ∧ P i}) (b i) = mark P i := fun i hi => by
  refine if_congr ⟨?_, fun h => ⟨_, ⟨i, ⟨hi, h⟩, rfl⟩, .refl⟩⟩ rfl rfl
  rintro ⟨-, ⟨j, hj, rfl⟩, hji⟩
  exact h j hj.1 i hi hj.2 hji

variable [Fintype V] [DecidableEq V]

/-- The sum of `f` over the configurations whose values at the labels in `I` are those of `φ`. -/
def patternSum (b : ι → V) (f : (V → ZMod 2) → ℝ) (I : Finset ι) (φ : ι → ZMod 2) : ℝ :=
  ∑ x with ∀ i ∈ I, x (b i) = φ i, f x

variable {b : ι → V} {f g : (V → ZMod 2) → ℝ} {I : Finset ι} {φ ψ χ : ι → ZMod 2}

/-- The total weight of a pattern depends only on its values at the labels in `I`. -/
theorem patternSum_congr (h : ∀ i ∈ I, φ i = ψ i) : patternSum b f I φ = patternSum b f I ψ := by
  refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
  exact forall₂_congr fun i hi => by rw [h i hi]

/-- A larger function has a larger sum over each pattern. -/
theorem patternSum_mono (h : ∀ x, f x ≤ g x) : patternSum b f I φ ≤ patternSum b g I φ :=
  sum_le_sum fun x _ => h x

/-- The total weight of a pattern is not negative if no weight is. -/
theorem patternSum_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ patternSum b f I φ :=
  sum_nonneg fun x _ => h x

/-- Turning a set of spins. -/
theorem patternSum_add {U : V → ZMod 2} (h : ∀ i ∈ I, U (b i) = χ i) :
    patternSum b f I (φ + χ) = patternSum b (fun x => f (x + U)) I φ := by
  refine (sum_equiv (Equiv.addRight U) (fun x => ?_) fun _ _ => rfl).symm
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, Pi.add_apply]
  exact forall₂_congr fun i hi => by rw [h i hi, add_left_inj]

/-- Products of pattern sums, sorted by the sum `σ` of the two configurations. -/
theorem patternSum_mul_patternSum :
    patternSum b f I φ * patternSum b g I (φ + χ) =
      ∑ σ with ∀ i ∈ I, σ (b i) = χ i, patternSum b (fun x => f x * g (x + σ)) I φ := by
  unfold patternSum
  rw [sum_mul_sum, sum_comm (s := {σ : V → ZMod 2 | ∀ i ∈ I, σ (b i) = χ i})]
  refine sum_congr rfl fun x hx => ?_
  refine (sum_equiv (Equiv.addLeft x) (fun σ => ?_) fun _ _ => rfl).symm
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addLeft, Pi.add_apply] at hx ⊢
  exact forall₂_congr fun i hi => by rw [hx i hi, add_right_inj]

/-- **The four-term relation** of a planar network.  Let the labels in `I` be split into four arcs
`P`, `Q`, `R` and the rest, such that clusters that join opposite arcs are the same. -/
theorem IsTurnable.planar_relation (hW : IsTurnable ends p W) (P Q R : ι → Prop) [DecidablePred P]
    [DecidablePred Q] [DecidablePred R] (hPQ : ∀ i, P i → ¬Q i) (hQR : ∀ i, Q i → ¬R i)
    (hPR : ∀ i, P i → ¬R i)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I, P i → Q j → R k → ¬P l → ¬Q l → ¬R l → ∀ σ,
      Joined ends p σ (b i) (b k) → Joined ends p σ (b j) (b l) → Joined ends p σ (b i) (b j))
    (φ : ι → ZMod 2) :
    patternSum b W I φ * patternSum b W I (φ + mark P + mark R) +
        patternSum b W I (φ + mark P + mark Q) * patternSum b W I (φ + mark Q + mark R) =
      patternSum b W I (φ + mark P) * patternSum b W I (φ + mark R) +
        patternSum b W I (φ + mark Q) * patternSum b W I (φ + mark P + mark Q + mark R) := by
  have e₁ : φ + mark P + mark R = φ + (mark P + mark R) := add_assoc _ _ _
  have e₂ : φ + mark Q + mark R = φ + mark P + mark Q + (mark P + mark R) := by
    funext i; simp only [Pi.add_apply]; grind
  have e₃ : φ + mark R = φ + mark P + (mark P + mark R) := by
    funext i; simp only [Pi.add_apply]; grind
  have e₄ : φ + mark P + mark Q + mark R = φ + mark Q + (mark P + mark R) := by
    funext i; simp only [Pi.add_apply]; grind
  rw [e₁, e₂, e₃, e₄]
  simp only [patternSum_mul_patternSum, ← sum_add_distrib]
  refine sum_congr rfl fun σ hσ => ?_
  replace hσ : ∀ i ∈ I, σ (b i) = mark P i + mark R i := (mem_filter.1 hσ).2
  have key : ∀ (S : ι → Prop) [DecidablePred S],
      (∀ i ∈ I, ∀ j ∈ I, S i → Joined ends p σ (b i) (b j) → S j) → ∀ ψ,
      patternSum b (fun x => W x * W (x + σ)) I (ψ + mark S) =
        patternSum b (fun x => W x * W (x + σ)) I ψ := fun S _ hS ψ => by
    rw [patternSum_add (clusters_apply hS)]
    exact congrArg (patternSum b · I ψ) (funext fun x => hW.turn (clusters_eq σ _) x)
  by_cases hP : ∀ i ∈ I, ∀ j ∈ I, P i → Joined ends p σ (b i) (b j) → P j
  · rw [key P hP, add_right_comm φ, key P hP]
  · have hQ : ∀ i ∈ I, ∀ j ∈ I, Q i → Joined ends p σ (b i) (b j) → Q j := by
      push Not at hP
      obtain ⟨i, hi, k, hk, hPi, hik, hPk⟩ := hP
      intro j hj l hl hQj hjl
      by_contra hQl
      have hPj : ¬P j := fun h => hPQ j h hQj
      have hσi : σ (b i) = 1 := by simp [hσ i hi, mark, hPi, hPR i hPi]
      have hσj : σ (b j) = 0 := by simp [hσ j hj, mark, hQR j hQj, hPj]
      have hRk : R k := by
        by_contra hRk
        exact one_ne_zero (hσi.symm.trans (hik.eq.trans (by simp [hσ k hk, mark, hPk, hRk])))
      have hl' : ¬P l ∧ ¬R l := by
        have h₁ := hσj.symm.trans (hjl.eq.trans (hσ l hl))
        constructor <;> intro h₂
        · simp [mark, h₂, hPR l h₂] at h₁
        · have hPl : ¬P l := fun h => hPR l h h₂
          simp [mark, h₂, hPl] at h₁
      exact one_ne_zero (hσi.symm.trans
        ((h i hi j hj k hk l hl hPi hQj hRk hl'.1 hQl hl'.2 σ hik hjl).eq.trans hσj))
    rw [key Q hQ, key Q hQ, add_comm]

end ComparisonTheorems.RandomBond

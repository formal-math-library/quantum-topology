/-
Knowledge in a planar network comes from one side.
-/
import Canon.Lemmas.FerromagneticPoint.PlanarRelation
import Canon.Lemmas.FerromagneticPoint.TwoBits

/-!
# Knowledge in a planar network comes from one side

The vertices `b i`, for `-n ≤ i ≤ m`, lie in this order on the boundary of a planar network, and the
observation is fixed.  If the spin at `b 0` can be read off from all the other spins on this rim,
then for most configurations it can be read off from those on the right, `0 < i`, or from those on
the left, `i < 0`.

The spins on the left are shown one after the other, starting next to `b 0`.  As long as their
relative sign to `b 0` is open, they do not change the law of the relative sign of the right: the
two signs are nearly independent at every moment, because in the end their product is known.  So if
the right alone leaves the spin at `b 0` open, there is a moment at which it is known from the left
and still open from the right.  Then a second sample that agrees with the truth on the left can not
differ from it at `b 0`: both could be turned at `b 0` and on a piece of the right, which would turn
the truth into a surprise.

## Main definitions

* `ComparisonTheorems.RandomBond.IsPlanarRim`: vertices in this order on the boundary.
* `ComparisonTheorems.RandomBond.guessError`: the error of the best guess of the spin at `b 0`.

## Main results

* `ComparisonTheorems.RandomBond.sum_isOpenRight_le`: the lemma with all constants.
* `ComparisonTheorems.RandomBond.sum_guessError_mul_le`: the planar lemma.
-/

open Finset

namespace ComparisonTheorems.RandomBond

section Patterns

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {b : ι → V}
  {f g : (V → ZMod 2) → ℝ} {I : Finset ι} {φ χ : ι → ZMod 2}

omit [DecidableEq ι] in
/-- A pattern that is added twice cancels. -/
theorem add_add_self (φ χ : ι → ZMod 2) : φ + χ + χ = φ := by
  rw [add_assoc, show χ + χ = 0 from funext fun i => CharTwo.add_self_eq_zero (χ i), add_zero]

/-- One more spin is seen. -/
theorem patternSum_insert {j : ι} (hj : j ∉ I) (φ : ι → ZMod 2) :
    patternSum b f I φ =
      patternSum b f (insert j I) φ + patternSum b f (insert j I) (φ + mark (· = j)) := by
  unfold patternSum
  rw [← sum_filter_add_sum_filter_not _ fun x => x (b j) = φ j, filter_filter, filter_filter]
  congr 1
  · refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [forall_mem_insert, and_comm]
  · refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    have key : ∀ a b : ZMod 2, ¬a = b ↔ a = b + 1 := by decide
    rw [forall_mem_insert, and_comm, key, Pi.add_apply, show mark (· = j) j = 1 from if_pos rfl]
    refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
    rw [Pi.add_apply, show mark (· = j) i = 0 from if_neg (by rintro rfl; exact hj hi), add_zero]

omit [DecidableEq ι] in
/-- The weight of a pattern as a sum over the differences from one configuration. -/
theorem patternSum_comp_add (x : V → ZMod 2) (χ : ι → ZMod 2) :
    patternSum b f I (x ∘ b + χ) = ∑ σ with ∀ i ∈ I, σ (b i) = χ i, f (x + σ) := by
  refine (sum_equiv (Equiv.addLeft x) (fun σ => ?_) fun _ _ => rfl).symm
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addLeft, Pi.add_apply, Function.comp_apply,
    add_right_inj]

omit [DecidableEq ι] in
/-- **Exchange.** Let `A x` be bounded by `f x` and the value of `g` at the configuration where `x`
and a second sample are turned together.  Then the mean of `A` times the probability that the second
sample, which has seen the pattern at the labels in `I` up to the turn `χ`, is turned is bounded by
the means of `f` and `g`. -/
theorem sum_mul_le_of_turn {E : Type*} {ends : E → V × V} {p : E → ℝ} {W : (V → ZMod 2) → ℝ}
    (hW : IsTurnable ends p W) {A g : (V → ZMod 2) → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ σ : V → ZMod 2, (∀ i ∈ I, σ (b i) = χ i) → ∃ U : V → ZMod 2,
      (∀ v w, Joined ends p σ v w → U v = U w) ∧ (∀ i ∈ I, U (b i) = χ i) ∧
        ∀ x, W x ≠ 0 → A x ≤ f x + g (x + U)) :
    ∑ x, W x * A x * (patternSum b W I (x ∘ b + χ) /
        (patternSum b W I (x ∘ b) + patternSum b W I (x ∘ b + χ))) ≤
      ∑ x, W x * f x + ∑ x, W x * g x := by
  set c : (V → ZMod 2) → ℝ := fun x => patternSum b W I (x ∘ b) + patternSum b W I (x ∘ b + χ)
    with hc
  have hp : ∀ φ, 0 ≤ patternSum b W I φ := fun φ => patternSum_nonneg hW.nonneg
  have hc₀ : ∀ x, 0 ≤ c x := fun x => add_nonneg (hp _) (hp _)
  have key : ∀ F : (V → ZMod 2) → ℝ, ∑ σ with ∀ i ∈ I, σ (b i) = χ i,
      ∑ x, W x * W (x + σ) / c x * F x =
        ∑ x, W x * F x * (patternSum b W I (x ∘ b + χ) / c x) := fun F => by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [patternSum_comp_add, sum_div, mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  have key' : ∀ F : (V → ZMod 2) → ℝ, (∀ x, 0 ≤ F x) → ∑ σ with ∀ i ∈ I, σ (b i) = χ i,
      ∑ x, W x * W (x + σ) / c x * F x ≤ ∑ x, W x * F x := fun F hF => by
    rw [key]
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (hW.nonneg x) (hF x))
      (div_le_one_of_le₀ (le_add_of_nonneg_left (hp _)) (hc₀ x))
  rw [← key A]
  refine le_trans ?_ (add_le_add (key' f hf) (key' g hg))
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ hσ => ?_
  obtain ⟨U, h₁, h₂, h₃⟩ := h σ (mem_filter.1 hσ).2
  have h₄ : ∀ x, c (x + U) = c x := fun x => by
    have h₅ : ∀ i ∈ I, ((x + U) ∘ b) i = (x ∘ b + χ) i := fun i hi =>
      congrArg (x (b i) + ·) (h₂ i hi)
    have h₆ : ∀ i ∈ I, ((x + U) ∘ b + χ) i = (x ∘ b) i := fun i hi => by
      rw [Pi.add_apply, h₅ i hi, ← Pi.add_apply, add_add_self]
    exact (congrArg₂ (· + ·) (patternSum_congr h₅) (patternSum_congr h₆)).trans (add_comm _ _)
  rw [← Equiv.sum_comp (Equiv.addRight U) fun x => W x * W (x + σ) / c x * g x, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [Equiv.coe_addRight, hW.turn h₁, h₄, ← mul_add]
  rcases eq_or_ne (W x) 0 with h₅ | h₅
  · simp [h₅]
  · exact mul_le_mul_of_nonneg_left (h₃ x h₅)
      (div_nonneg (mul_nonneg (hW.nonneg _) (hW.nonneg _)) (hc₀ x))

omit [DecidableEq ι] in
/-- Sums over all configurations can be compared pattern by pattern. -/
theorem sum_le_sum_of_patternSum {κ : Type*} [Fintype κ] {χ : κ → ι → ZMod 2} {k : κ}
    (hk : χ k = 0) (h : ∀ φ, ∑ k, patternSum b f I (φ + χ k) ≤ ∑ k, patternSum b g I (φ + χ k)) :
    ∑ x, f x ≤ ∑ x, g x := by
  have key : ∀ f : (V → ZMod 2) → ℝ, ∑ x : V → ZMod 2, ∑ k, patternSum b f I (x ∘ b + χ k) =
      (∑ k, (#{σ : V → ZMod 2 | ∀ i ∈ I, σ (b i) = χ k i} : ℝ)) * ∑ x, f x := fun f => by
    have h₂ : ∀ a b c : ZMod 2, a = a + b + c ↔ b = c := by decide
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    simp only [patternSum, sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft y), ← sum_filter, sum_const, nsmul_eq_mul]
    simp only [Equiv.coe_addLeft, Pi.add_apply, Function.comp_apply, h₂]
  have h₁ := sum_le_sum fun (x : V → ZMod 2) (_ : x ∈ univ) => h (x ∘ b)
  rw [key, key] at h₁
  refine le_of_mul_le_mul_left h₁ (sum_pos' (fun k _ => Nat.cast_nonneg _) ⟨k, mem_univ k, ?_⟩)
  exact Nat.cast_pos.2 (card_pos.2 ⟨0, by simp [hk]⟩)

end Patterns

section Relations

variable {V E : Type*} [Fintype V] [DecidableEq V] {ends : E → V × V} {p : E → ℝ} {b : ℤ → V}
  {W : (V → ZMod 2) → ℝ} {m n : ℤ} {φ : ℤ → ZMod 2}

/-- The vertices `b i`, for `-n ≤ i ≤ m`, lie in this order on the boundary of a planar network:
clusters that join two pairs of them, which alternate, are the same. -/
def IsPlanarRim (ends : E → V × V) (p : E → ℝ) (b : ℤ → V) (n m : ℤ) : Prop :=
  ∀ i j k l, -n ≤ i → i < j → j < k → k < l → l ≤ m → ∀ σ,
    Joined ends p σ (b i) (b k) → Joined ends p σ (b j) (b l) → Joined ends p σ (b i) (b j)

/-- The relation between the two parts of a node when one more spin is seen on the left. -/
theorem IsTurnable.split_relation (hW : IsTurnable ends p W) (hb : IsPlanarRim ends p b n m) {l : ℤ}
    (hl : 0 < l) (hn : l < n) (φ : ℤ → ZMod 2) :
    patternSum b W (Icc (-(l + 1)) m) φ * patternSum b W (Icc (-(l + 1)) m)
        (φ + mark (· = -(l + 1)) + mark (· < 0) + mark (0 < ·)) +
      patternSum b W (Icc (-(l + 1)) m) (φ + mark (· < 0)) * patternSum b W (Icc (-(l + 1)) m)
        (φ + mark (· = -(l + 1)) + mark (0 < ·)) =
    patternSum b W (Icc (-(l + 1)) m) (φ + mark (· = -(l + 1))) * patternSum b W (Icc (-(l + 1)) m)
        (φ + mark (· < 0) + mark (0 < ·)) +
      patternSum b W (Icc (-(l + 1)) m) (φ + mark (· = -(l + 1)) + mark (· < 0)) *
        patternSum b W (Icc (-(l + 1)) m) (φ + mark (0 < ·)) := by
  have h := hW.planar_relation (I := Icc (-(l + 1)) m) (b := b) (0 < ·) (· = -(l + 1))
    (fun i => -l ≤ i ∧ i < 0) (by omega) (by omega) (by omega) ?_ φ
  · have e₁ : ∀ i ∈ Icc (-(l + 1)) m, (mark (· < 0) i : ZMod 2) =
        mark (· = -(l + 1)) i + mark (fun i => -l ≤ i ∧ i < 0) i := fun i hi => by
      rw [mem_Icc] at hi
      unfold mark
      split_ifs <;> first | omega | rfl
    rw [patternSum_congr (φ := φ + mark (0 < ·) + mark fun i => -l ≤ i ∧ i < 0)
        (ψ := φ + mark (· = -(l + 1)) + mark (· < 0) + mark (0 < ·)),
      patternSum_congr (φ := φ + mark (0 < ·) + mark (· = -(l + 1)))
        (ψ := φ + mark (· = -(l + 1)) + mark (0 < ·)),
      patternSum_congr (φ := φ + mark (· = -(l + 1)) + mark fun i => -l ≤ i ∧ i < 0)
        (ψ := φ + mark (· < 0)),
      patternSum_congr (φ := φ + mark fun i => -l ≤ i ∧ i < 0)
        (ψ := φ + mark (· = -(l + 1)) + mark (· < 0)),
      patternSum_congr (φ := φ + mark (0 < ·) + mark (· = -(l + 1)) +
          mark fun i => -l ≤ i ∧ i < 0) (ψ := φ + mark (· < 0) + mark (0 < ·))] at h
    · linarith
    all_goals
      intro i hi
      simp only [Pi.add_apply, e₁ i hi]
      grind
  · intro i hi j hj k hk l' hl' h₁ h₂ h₃ h₄ h₅ h₆ σ hik hjl
    simp only [mem_Icc] at hi hj hk hl'
    have hl₀ : l' = 0 := by omega
    subst hl₀
    have := hb j k 0 i (by omega) (by omega) (by omega) (by omega) (by omega) σ hjl hik.symm
    exact hik.trans this.symm

/-- Opposite patterns have the same weight. -/
theorem IsTurnable.patternSum_flip (hW : IsTurnable ends p W) {I : Finset ℤ} {ψ : ℤ → ZMod 2}
    (h : ∀ i ∈ I, φ i = ψ i + 1) : patternSum b W I φ = patternSum b W I ψ := by
  rw [patternSum_congr (ψ := ψ + 1) h]
  exact (patternSum_add (U := 1) fun _ _ => rfl).trans
    (congrArg (patternSum b · I ψ) (funext hW.flip))

/-- The relation between a pattern and the pattern with the spins at `0, …, j` turned. -/
theorem IsTurnable.turn_relation (hW : IsTurnable ends p W) (hb : IsPlanarRim ends p b n m)
    {l j : ℤ} (hn : l ≤ n) (hj : 0 ≤ j) {φ φ' : ℤ → ZMod 2}
    (h : ∀ i ∈ Icc (-l) m, φ' i = φ i + mark (fun i => 0 ≤ i ∧ i ≤ j) i) :
    patternSum b W (Icc (-l) m) φ * patternSum b W (Icc (-l) m) (φ' + mark (0 < ·)) +
      patternSum b W (Icc (-l) m) (φ + mark (0 < ·)) * patternSum b W (Icc (-l) m) φ' =
    patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·)) *
        patternSum b W (Icc (-l) m) (φ' + mark (· < 0)) +
      patternSum b W (Icc (-l) m) (φ + mark (· < 0)) *
        patternSum b W (Icc (-l) m) (φ' + mark (· < 0) + mark (0 < ·)) := by
  have h' := hW.planar_relation (I := Icc (-l) m) (b := b) (fun i => 0 < i ∧ i ≤ j) (j < ·)
    (· < 0) (by omega) (by omega) (by omega) ?_ φ
  · have e₁ : (mark (0 < ·) : ℤ → ZMod 2) = mark (fun i => 0 < i ∧ i ≤ j) + mark (j < ·) := by
      funext i
      simp only [Pi.add_apply, mark]
      split_ifs <;> first | omega | rfl
    have e₂ : (mark (fun i => 0 ≤ i ∧ i ≤ j) : ℤ → ZMod 2) = 1 + mark (· < 0) + mark (j < ·) := by
      funext i
      simp only [Pi.add_apply, mark]
      split_ifs <;> first | omega | rfl
    rw [e₂] at h
    rw [e₁, hW.patternSum_flip (φ := φ' + (mark (fun i => 0 < i ∧ i ≤ j) + mark (j < ·)))
        (ψ := φ + mark (fun i => 0 < i ∧ i ≤ j) + mark (· < 0)),
      hW.patternSum_flip (φ := φ') (ψ := φ + mark (j < ·) + mark (· < 0)),
      hW.patternSum_flip (φ := φ' + mark (· < 0)) (ψ := φ + mark (j < ·)),
      hW.patternSum_flip (φ := φ' + mark (· < 0) + _) (ψ := φ + mark fun i => 0 < i ∧ i ≤ j),
      add_right_comm φ (mark (· < 0)), ← add_assoc φ]
    · linarith
    all_goals
      intro i hi
      simp only [Pi.add_apply, h i hi, Pi.one_apply]
      grind
  · intro i hi j hj k hk l' hl' h₁ h₂ h₃ h₄ h₅ h₆ σ hik hjl
    simp only [mem_Icc] at hi hj hk hl'
    have hl₀ : l' = 0 := by omega
    subst hl₀
    have := hb k 0 i j (by omega) (by omega) (by omega) (by omega) (by omega) σ hik.symm hjl.symm
    exact (hik.trans this).trans hjl.symm

end Relations

section Quad

variable {F G : (ℤ → ZMod 2) → ℝ} {κ η : ℝ} {φ χ : ℤ → ZMod 2}

/-- The sum over the four patterns that arise from `φ` by turning the labels on the left or on the
right of `0`. -/
def quad (F : (ℤ → ZMod 2) → ℝ) (φ : ℤ → ZMod 2) : ℝ :=
  F φ + F (φ + mark (· < 0)) + F (φ + mark (0 < ·)) + F (φ + mark (· < 0) + mark (0 < ·))

/-- The sum over the four patterns, written out. -/
theorem quad_eq : quad F φ =
    F φ + F (φ + mark (· < 0)) + F (φ + mark (0 < ·)) + F (φ + mark (· < 0) + mark (0 < ·)) :=
  rfl

/-- The labels on the left are known to be those of `φ`, up to the error `κ`, and the labels on the
right are open. -/
def IsKnownLeft (κ η : ℝ) (F : (ℤ → ZMod 2) → ℝ) (φ : ℤ → ZMod 2) : Prop :=
  F (φ + mark (· < 0)) + F (φ + mark (· < 0) + mark (0 < ·)) ≤ κ * quad F φ ∧
    η / 2 * quad F φ ≤ F (φ + mark (0 < ·)) + F (φ + mark (· < 0) + mark (0 < ·)) ∧
    η / 2 * quad F φ ≤ F φ + F (φ + mark (· < 0))

/-- Turning the left permutes the four patterns. -/
theorem quad_add_left : quad F (φ + mark (· < 0)) = quad F φ := by
  simp only [quad, add_add_self]
  ring

/-- Turning the right permutes the four patterns. -/
theorem quad_add_right : quad F (φ + mark (0 < ·)) = quad F φ := by
  simp only [quad, add_right_comm φ (mark (0 < ·)), add_add_self]
  ring

/-- A larger function has a larger sum over the four patterns. -/
theorem quad_mono (h : ∀ ψ, F ψ ≤ G ψ) (φ : ℤ → ZMod 2) : quad F φ ≤ quad G φ := by
  unfold quad
  linarith [h φ, h (φ + mark (· < 0)), h (φ + mark (0 < ·)), h (φ + mark (· < 0) + mark (0 < ·))]

/-- Turning the right does not change whether the left is known. -/
theorem IsKnownLeft.add_right (h : IsKnownLeft κ η F φ) : IsKnownLeft κ η F (φ + mark (0 < ·)) := by
  unfold IsKnownLeft at h ⊢
  rw [quad_add_right]
  simp only [add_right_comm φ (mark (0 < ·)), add_add_self]
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sums over all configurations can be compared for four patterns at a time. -/
theorem sum_le_sum_of_quad {V : Type*} [Fintype V] [DecidableEq V] {b : ℤ → V}
    {f g : (V → ZMod 2) → ℝ} {I : Finset ℤ}
    (h : ∀ φ, quad (patternSum b f I) φ ≤ quad (patternSum b g I) φ) : ∑ x, f x ≤ ∑ x, g x := by
  refine sum_le_sum_of_patternSum (b := b) (I := I)
    (χ := ![0, mark (· < 0), mark (0 < ·), mark (· < 0) + mark (0 < ·)]) (k := 0) rfl fun φ => ?_
  simpa [Fin.sum_univ_four, quad, add_assoc] using h φ

end Quad

section Chain

variable {V E : Type*} [Fintype V] [DecidableEq V] {ends : E → V × V} {p : E → ℝ} {b : ℤ → V}
  {f W : (V → ZMod 2) → ℝ} {l m n : ℤ} {κ δ η ρ : ℝ} {φ ψ : ℤ → ZMod 2}

/-- One more spin is seen on the left. -/
theorem patternSum_Icc (hl : 0 ≤ l) (hm : 0 ≤ m) (φ : ℤ → ZMod 2) :
    patternSum b f (Icc (-l) m) φ = patternSum b f (Icc (-(l + 1)) m) φ +
      patternSum b f (Icc (-(l + 1)) m) (φ + mark (· = -(l + 1))) := by
  have h : Icc (-(l + 1)) m = insert (-(l + 1)) (Icc (-l) m) := by
    ext i
    rw [mem_insert, mem_Icc, mem_Icc]
    omega
  rw [h]
  exact patternSum_insert (by rw [mem_Icc]; omega) φ

/-- When one more spin is seen on the left, the sum over the four patterns splits into two. -/
theorem quad_Icc (hl : 0 ≤ l) (hm : 0 ≤ m) (φ : ℤ → ZMod 2) :
    quad (patternSum b f (Icc (-l) m)) φ = quad (patternSum b f (Icc (-(l + 1)) m)) φ +
      quad (patternSum b f (Icc (-(l + 1)) m)) (φ + mark (· = -(l + 1))) := by
  simp only [quad, patternSum_Icc hl hm, add_right_comm _ _ (mark (· = -(l + 1)))]
  ring

/-- What is known depends on the pattern that is seen. -/
theorem isKnownLeft_congr {I : Finset ℤ} (h : ∀ i ∈ I, φ i = ψ i) :
    IsKnownLeft κ η (patternSum b W I) φ ↔ IsKnownLeft κ η (patternSum b W I) ψ := by
  have h₁ : ∀ χ : ℤ → ZMod 2, patternSum b W I (φ + χ) = patternSum b W I (ψ + χ) := fun χ =>
    patternSum_congr fun i hi => by rw [Pi.add_apply, Pi.add_apply, h i hi]
  simp only [IsKnownLeft, quad, add_assoc φ, add_assoc ψ, h₁, patternSum_congr h]

/-- The configurations for which the left is never known while the right is open, when more and more
spins are seen on the left, from the place `-l` on. -/
def neverKnown (b : ℤ → V) (W : (V → ZMod 2) → ℝ) (κ η : ℝ) (m n l : ℤ) : Set (V → ZMod 2) :=
  {x | ∀ k, l ≤ k → k ≤ n → ¬IsKnownLeft κ η (patternSum b W (Icc (-k) m)) (x ∘ b)}

/-- A pattern whose left is known while the right is open has no weight in `neverKnown`. -/
theorem patternSum_neverKnown (hn : l ≤ n)
    (h : IsKnownLeft κ η (patternSum b W (Icc (-l) m)) φ) :
    patternSum b ((neverKnown b W κ η m n l).indicator W) (Icc (-l) m) φ = 0 := by
  refine sum_eq_zero fun x hx => Set.indicator_of_notMem
    (fun hx' : x ∈ neverKnown b W κ η m n l => hx' l le_rfl hn ?_) W
  exact (isKnownLeft_congr (mem_filter.1 hx).2).2 h

/-- If the left is known up to the error `κ` while the right is open, `neverKnown` has at most the
share `κ` of the weight of the four patterns. -/
theorem quad_neverKnown_le (hW : IsTurnable ends p W) (hn : l ≤ n)
    (h : IsHalfKnown κ η (patternSum b W (Icc (-l) m) φ)
      (patternSum b W (Icc (-l) m) (φ + mark (· < 0)))
      (patternSum b W (Icc (-l) m) (φ + mark (0 < ·)))
      (patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·)))) :
    quad (patternSum b ((neverKnown b W κ η m n l).indicator W) (Icc (-l) m)) φ ≤
      κ * quad (patternSum b W (Icc (-l) m)) φ := by
  have hle : ∀ ψ, patternSum b ((neverKnown b W κ η m n l).indicator W) (Icc (-l) m) ψ ≤
      patternSum b W (Icc (-l) m) ψ := fun ψ =>
    patternSum_mono fun x => Set.indicator_le_self' (fun _ _ => hW.nonneg _) x
  obtain ⟨h₁ | h₁, h₂, h₃⟩ := h
  · have h₄ : IsKnownLeft κ η (patternSum b W (Icc (-l) m)) φ := ⟨h₁, h₂, h₃⟩
    rw [quad, patternSum_neverKnown hn h₄, patternSum_neverKnown hn h₄.add_right]
    linarith [hle (φ + mark (· < 0)), hle (φ + mark (· < 0) + mark (0 < ·)), h₄.1]
  · have h₄ : IsKnownLeft κ η (patternSum b W (Icc (-l) m)) (φ + mark (· < 0)) := by
      unfold IsKnownLeft
      rw [quad_add_left, add_add_self]
      exact ⟨h₁, by unfold quad; linarith, by unfold quad; linarith⟩
    rw [← quad_add_left, quad, patternSum_neverKnown hn h₄, patternSum_neverKnown hn h₄.add_right,
      add_add_self]
    unfold quad
    linarith [hle φ, hle (φ + mark (0 < ·))]

/-- The dependence that is left when all spins are seen. -/
noncomputable def leafWeight (b : ℤ → V) (W : (V → ZMod 2) → ℝ) (m n : ℤ) (x : V → ZMod 2) : ℝ :=
  W x * √(patternSum b W (Icc (-n) m) (x ∘ b + mark (· < 0) + mark (0 < ·)) /
    patternSum b W (Icc (-n) m) (x ∘ b))

/-- The sum of `leafWeight` over a pattern is the geometric mean of the weights of this pattern and
of the one where the left and the right are turned. -/
theorem patternSum_leafWeight (hW : IsTurnable ends p W) (φ : ℤ → ZMod 2) :
    patternSum b (leafWeight b W m n) (Icc (-n) m) φ =
      √(patternSum b W (Icc (-n) m) φ *
        patternSum b W (Icc (-n) m) (φ + mark (· < 0) + mark (0 < ·))) := by
  have h₀ : 0 ≤ patternSum b W (Icc (-n) m) φ := patternSum_nonneg hW.nonneg
  have h₁ : patternSum b (leafWeight b W m n) (Icc (-n) m) φ = patternSum b W (Icc (-n) m) φ *
      √(patternSum b W (Icc (-n) m) (φ + mark (· < 0) + mark (0 < ·)) /
        patternSum b W (Icc (-n) m) φ) := by
    rw [patternSum, patternSum, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have hx' : ∀ i ∈ Icc (-n) m, (x ∘ b) i = φ i := (mem_filter.1 hx).2
    rw [leafWeight, patternSum_congr hx', patternSum_congr
      (ψ := φ + mark (· < 0) + mark (0 < ·)) fun i hi => by
        rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hx' i hi]]
    rfl
  rcases h₀.eq_or_lt with h | h
  · rw [h₁, ← h, zero_mul, zero_mul, Real.sqrt_zero]
  · rw [h₁, ← Real.sqrt_sq h₀, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₀]
    congr 1
    field_simp

/-- **The planar lemma, first part.** -/
theorem quad_neverKnown_le_openBound (hW : IsTurnable ends p W) (hb : IsPlanarRim ends p b n m)
    (hm : 0 ≤ m) (hκ : 0 < κ) (hδ : 0 < δ) (hη : 0 < η) (hδ' : 4 * δ ≤ 1) (hδκ : 4 * δ ≤ κ ^ 2)
    (hδη : 4 * δ ≤ η * κ) (hρ : η ≤ ρ) (hρ' : ρ ≤ 1 - η) (k : ℕ) :
    ∀ l, 0 < l → l + k = n → ∀ φ,
      2 * defect (patternSum b W (Icc (-l) m) φ) (patternSum b W (Icc (-l) m) (φ + mark (· < 0)))
        (patternSum b W (Icc (-l) m) (φ + mark (0 < ·)))
        (patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·))) ≤
          quad (patternSum b (leafWeight b W m n) (Icc (-l) m)) φ ∧
      quad (patternSum b ((neverKnown b W κ η m n l).indicator W) (Icc (-l) m)) φ ≤
        openBound κ δ η ρ (patternSum b W (Icc (-l) m) φ)
          (patternSum b W (Icc (-l) m) (φ + mark (· < 0)))
          (patternSum b W (Icc (-l) m) (φ + mark (0 < ·)))
          (patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·)))
          (quad (patternSum b (leafWeight b W m n) (Icc (-l) m)) φ) := by
  have h₀ : ∀ l φ, 0 ≤ patternSum b W (Icc (-l) m) φ := fun l φ => patternSum_nonneg hW.nonneg
  have hle : ∀ l φ, quad (patternSum b ((neverKnown b W κ η m n l).indicator W) (Icc (-l) m)) φ ≤
      quad (patternSum b W (Icc (-l) m)) φ := fun l => quad_mono fun ψ =>
    patternSum_mono fun x => Set.indicator_le_self' (fun _ _ => hW.nonneg _) x
  induction k with
  | zero =>
    intro l hl hln φ
    obtain rfl : l = n := by omega
    have hω : quad (patternSum b (leafWeight b W m l) (Icc (-l) m)) φ =
        2 * (√(patternSum b W (Icc (-l) m) φ *
            patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·))) +
          √(patternSum b W (Icc (-l) m) (φ + mark (· < 0)) *
            patternSum b W (Icc (-l) m) (φ + mark (0 < ·)))) := by
      simp only [quad, patternSum_leafWeight hW, add_right_comm φ (mark (0 < ·)), add_add_self,
        add_right_comm (φ + mark (· < 0)) (mark (0 < ·))]
      rw [mul_comm (patternSum b W (Icc (-l) m) (φ + mark (0 < ·))),
        mul_comm (patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·)))]
      ring
    refine ⟨?_, le_openBound_leaf (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) hκ hδ hη hρ hρ' hδ' hδη hω
      (hle l φ) (quad_neverKnown_le hW le_rfl)⟩
    rw [hω]
    exact mul_le_mul_of_nonneg_left (defect_le (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _)) zero_le_two
  | succ k ih =>
    intro l hl hln φ
    push_cast at hln
    obtain ⟨h₁, h₂⟩ := ih (l + 1) (by omega) (by omega) φ
    obtain ⟨h₃, h₄⟩ := ih (l + 1) (by omega) (by omega) (φ + mark (· = -(l + 1)))
    have hrel := hW.split_relation hb hl (by omega) φ
    have hβ : quad (patternSum b ((neverKnown b W κ η m n l).indicator W) (Icc (-l) m)) φ ≤
        quad (patternSum b ((neverKnown b W κ η m n (l + 1)).indicator W) (Icc (-(l + 1)) m)) φ +
          quad (patternSum b ((neverKnown b W κ η m n (l + 1)).indicator W) (Icc (-(l + 1)) m))
            (φ + mark (· = -(l + 1))) := by
      rw [← quad_Icc hl.le hm]
      refine quad_mono (fun ψ => patternSum_mono fun x => ?_) φ
      have hsub : neverKnown b W κ η m n l ⊆ neverKnown b W κ η m n (l + 1) :=
        fun x hx k hk => hx k (by omega)
      exact Set.indicator_le_indicator_of_subset hsub hW.nonneg x
    have hk := quad_neverKnown_le (φ := φ) (κ := κ) (η := η) (b := b) (m := m) hW
      (show l ≤ n by omega)
    have hle' := hle l φ
    rw [quad_Icc hl.le hm (f := leafWeight b W m n)]
    rw [quad_eq (F := patternSum b W (Icc (-l) m))] at hk hle'
    simp only [patternSum_Icc (f := W) hl.le hm, add_right_comm _ _ (mark (· = -(l + 1)))]
      at hk hle' ⊢
    refine ⟨?_, le_openBound_add (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _)
      (h₀ _ _) hrel hκ hδ hη hρ hρ' hδ' hδκ h₁ h₃ h₂ h₄ hβ hle' hk⟩
    have := defect_add_le (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _)
      (h₀ _ _) hrel
    linarith

/-- The first spin on the left is seen. -/
theorem patternSum_Icc_zero (hm : 0 ≤ m) (φ : ℤ → ZMod 2) :
    patternSum b f (Icc 0 m) φ =
      patternSum b f (Icc (-1) m) φ + patternSum b f (Icc (-1) m) (φ + mark (· < 0)) := by
  refine (patternSum_Icc le_rfl hm φ).trans (congrArg₂ _ rfl (patternSum_congr fun i hi => ?_))
  rw [mem_Icc] at hi
  simp only [Pi.add_apply, mark]
  congr 2
  exact propext (by omega)

/-- The pattern on the right is open, up to a common sign, when nothing is seen on the left. -/
def IsOpenRight (b : ℤ → V) (W : (V → ZMod 2) → ℝ) (η : ℝ) (m : ℤ) (φ : ℤ → ZMod 2) : Prop :=
  η * (patternSum b W (Icc 0 m) φ + patternSum b W (Icc 0 m) (φ + mark (0 < ·))) ≤
    min (patternSum b W (Icc 0 m) φ) (patternSum b W (Icc 0 m) (φ + mark (0 < ·)))

/-- Whether the right is open depends only on the labels from `0` to `m`. -/
theorem isOpenRight_congr (h : ∀ i ∈ Icc 0 m, φ i = ψ i) :
    IsOpenRight b W η m φ ↔ IsOpenRight b W η m ψ := by
  have h₁ : patternSum b W (Icc 0 m) (φ + mark (0 < ·)) =
      patternSum b W (Icc 0 m) (ψ + mark (0 < ·)) :=
    patternSum_congr fun i hi => by rw [Pi.add_apply, Pi.add_apply, h i hi]
  rw [IsOpenRight, IsOpenRight, patternSum_congr h, h₁]

/-- Turning the right does not change whether it is open. -/
theorem isOpenRight_add : IsOpenRight b W η m (φ + mark (0 < ·)) ↔ IsOpenRight b W η m φ := by
  rw [IsOpenRight, IsOpenRight, add_add_self, add_comm, min_comm]

/-- A bound for the weight of the configurations whose right is open and whose left never becomes
known. -/
theorem sum_neverKnown_le (hW : IsTurnable ends p W) (hb : IsPlanarRim ends p b n m)
    (hm : 0 ≤ m) (hn : 0 < n) (hκ : 0 < κ) (hδ : 0 < δ) (hη : 0 < η) (hδ' : 4 * δ ≤ 1)
    (hδκ : 4 * δ ≤ κ ^ 2) (hδη : 4 * δ ≤ η * κ) :
    ∑ x, ({x | IsOpenRight b W η m (x ∘ b)} ∩ neverKnown b W κ η m n 1).indicator W x ≤
      ∑ x, ((8 * δ / (κ ^ 2 * η ^ 2) + κ) * W x +
        (2 / (κ ^ 2 * η ^ 2) + 1 / (8 * δ ^ 2)) * leafWeight b W m n x) := by
  refine sum_le_sum_of_quad (b := b) (I := Icc (-1) m) fun φ => ?_
  have h₀ : ∀ φ, 0 ≤ patternSum b W (Icc (-1) m) φ := fun φ => patternSum_nonneg hW.nonneg
  have hω : 0 ≤ quad (patternSum b (leafWeight b W m n) (Icc (-1) m)) φ := by
    have : ∀ φ, 0 ≤ patternSum b (leafWeight b W m n) (Icc (-1) m) φ := fun φ =>
      patternSum_nonneg fun x => mul_nonneg (hW.nonneg x) (Real.sqrt_nonneg _)
    unfold quad
    linarith [this φ, this (φ + mark (· < 0)), this (φ + mark (0 < ·)),
      this (φ + mark (· < 0) + mark (0 < ·))]
  have hr : quad (patternSum b (fun x => (8 * δ / (κ ^ 2 * η ^ 2) + κ) * W x +
      (2 / (κ ^ 2 * η ^ 2) + 1 / (8 * δ ^ 2)) * leafWeight b W m n x) (Icc (-1) m)) φ =
      (8 * δ / (κ ^ 2 * η ^ 2) + κ) * quad (patternSum b W (Icc (-1) m)) φ +
      (2 / (κ ^ 2 * η ^ 2) + 1 / (8 * δ ^ 2)) *
        quad (patternSum b (leafWeight b W m n) (Icc (-1) m)) φ := by
    simp only [quad, patternSum, sum_add_distrib, mul_sum, mul_add]
    ring
  rw [hr]
  by_cases hφ : IsOpenRight b W η m φ
  · have hle : quad (patternSum b (({x | IsOpenRight b W η m (x ∘ b)} ∩
        neverKnown b W κ η m n 1).indicator W) (Icc (-1) m)) φ ≤
        quad (patternSum b ((neverKnown b W κ η m n 1).indicator W) (Icc (-1) m)) φ :=
      quad_mono (fun ψ => patternSum_mono fun x =>
        Set.indicator_le_indicator_of_subset Set.inter_subset_right hW.nonneg x) φ
    refine hle.trans ?_
    rw [IsOpenRight, patternSum_Icc_zero hm, patternSum_Icc_zero hm,
      add_right_comm φ (mark (0 < ·)), le_min_iff, ← add_assoc, ← quad_eq] at hφ
    rcases (show 0 ≤ quad (patternSum b W (Icc (-1) m)) φ by
      unfold quad
      linarith [h₀ φ, h₀ (φ + mark (· < 0)), h₀ (φ + mark (0 < ·)),
        h₀ (φ + mark (· < 0) + mark (0 < ·))]).eq_or_lt with h₁ | h₁
    · refine (quad_mono (fun ψ => patternSum_mono fun x =>
        Set.indicator_le_self' (fun _ _ => hW.nonneg _) x) φ).trans (h₁.symm.trans_le ?_)
      rw [← h₁, mul_zero, zero_add]
      positivity
    refine ((quad_neverKnown_le_openBound hW hb hm hκ hδ hη hδ' hδκ hδη ?_ ?_ (n - 1).toNat 1
      one_pos (by omega) φ).2).trans
      (openBound_self_le (h₀ _) (h₀ _) (h₀ _) (h₀ _) hδ.le)
    · exact (le_div_iff₀ h₁).2 hφ.2
    · refine (div_le_iff₀ h₁).2 ?_
      have := quad_eq (F := patternSum b W (Icc (-1) m)) (φ := φ)
      linarith [hφ.1]
  · have h₂ : ∀ ψ, ¬IsOpenRight b W η m ψ → patternSum b (({x | IsOpenRight b W η m (x ∘ b)} ∩
        neverKnown b W κ η m n 1).indicator W) (Icc (-1) m) ψ = 0 := fun ψ hψ =>
      sum_eq_zero fun x hx => Set.indicator_of_notMem (fun hx' => hψ ((isOpenRight_congr
        fun i hi => (mem_filter.1 hx).2 i (by rw [mem_Icc] at hi ⊢; omega)).1 hx'.1)) W
    have h₃ : ∀ ψ, IsOpenRight b W η m (ψ + mark (· < 0)) ↔ IsOpenRight b W η m ψ := fun ψ =>
      isOpenRight_congr fun i hi => by
        rw [mem_Icc] at hi
        rw [Pi.add_apply, mark, if_neg (by omega), add_zero]
    rw [quad, h₂ _ hφ, h₂ _ (mt (h₃ _).1 hφ), h₂ _ (mt isOpenRight_add.1 hφ),
      h₂ _ (mt (isOpenRight_add.trans (h₃ _)).1 hφ), add_zero, add_zero, add_zero]
    have h₄ : 0 ≤ quad (patternSum b W (Icc (-1) m)) φ := by
      unfold quad
      linarith [h₀ φ, h₀ (φ + mark (· < 0)), h₀ (φ + mark (0 < ·)),
        h₀ (φ + mark (· < 0) + mark (0 < ·))]
    positivity

/-- The left labels are those of `φ` although the opposite was much more likely. -/
def IsSurprising (c : ℝ) (F : (ℤ → ZMod 2) → ℝ) (φ : ℤ → ZMod 2) : Prop :=
  F φ + F (φ + mark (0 < ·)) ≤ c * (F (φ + mark (· < 0)) + F (φ + mark (· < 0) + mark (0 < ·)))

/-- Whether a pattern is surprising depends only on the labels that are seen. -/
theorem isSurprising_congr {c : ℝ} {I : Finset ℤ} (h : ∀ i ∈ I, φ i = ψ i) :
    IsSurprising c (patternSum b W I) φ ↔ IsSurprising c (patternSum b W I) ψ := by
  have h₁ : ∀ χ : ℤ → ZMod 2, patternSum b W I (φ + χ) = patternSum b W I (ψ + χ) := fun χ =>
    patternSum_congr fun i hi => by rw [Pi.add_apply, Pi.add_apply, h i hi]
  simp only [IsSurprising, add_assoc φ, add_assoc ψ, h₁, patternSum_congr h]

/-- Turning the right does not change whether a pattern is surprising. -/
theorem isSurprising_add {c : ℝ} {F : (ℤ → ZMod 2) → ℝ} :
    IsSurprising c F (φ + mark (0 < ·)) ↔ IsSurprising c F φ := by
  unfold IsSurprising
  simp only [add_right_comm φ (mark (0 < ·)), add_add_self]
  rw [add_comm, add_comm (F (φ + mark (· < 0) + mark (0 < ·)))]

/-- The configurations whose left labels are surprising at some moment, when more and more spins are
seen on the left, from the place `-l` on. -/
def surprising (b : ℤ → V) (W : (V → ZMod 2) → ℝ) (c : ℝ) (m n l : ℤ) : Set (V → ZMod 2) :=
  {x | ∃ k, l ≤ k ∧ k ≤ n ∧ IsSurprising c (patternSum b W (Icc (-k) m)) (x ∘ b)}

/-- Among the configurations with a given pattern from `-l` to `m`, up to the sign of the right,
those that are surprising then or later weigh at most `c` times as much as the configurations with
the left turned. -/
theorem surprising_le (hW : ∀ x, 0 ≤ W x) (hm : 0 ≤ m) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ∀ l, 0 ≤ l → l + k = n + 1 → ∀ φ,
      patternSum b ((surprising b W c m n l).indicator W) (Icc (-l) m) φ +
        patternSum b ((surprising b W c m n l).indicator W) (Icc (-l) m) (φ + mark (0 < ·)) ≤
      c * (patternSum b W (Icc (-l) m) (φ + mark (· < 0)) +
        patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·))) := by
  have h₀ : ∀ l φ, 0 ≤ c * (patternSum b W (Icc (-l) m) (φ + mark (· < 0)) +
      patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·))) := fun l φ =>
    mul_nonneg hc (add_nonneg (patternSum_nonneg hW) (patternSum_nonneg hW))
  induction k with
  | zero =>
    intro l hl hln φ
    have h : surprising b W c m n l = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨k, h₁, h₂, _⟩ => by push_cast at hln; omega
    simpa [h, patternSum] using h₀ l φ
  | succ k ih =>
    intro l hl hln φ
    push_cast at hln
    by_cases h : IsSurprising c (patternSum b W (Icc (-l) m)) φ
    · refine le_trans (add_le_add ?_ ?_) h <;>
        exact patternSum_mono fun x => Set.indicator_le_self' (fun _ _ => hW _) x
    · have key : ∀ ψ, ¬IsSurprising c (patternSum b W (Icc (-l) m)) ψ →
          patternSum b ((surprising b W c m n l).indicator W) (Icc (-l) m) ψ ≤
            patternSum b ((surprising b W c m n (l + 1)).indicator W) (Icc (-l) m) ψ := by
        intro ψ hψ
        refine sum_le_sum fun x hx => ?_
        by_cases hx' : x ∈ surprising b W c m n l
        · refine (Set.indicator_of_mem hx' W).trans_le (Set.indicator_of_mem ?_ W).ge
          obtain ⟨k, h₁, h₂, h₃⟩ := hx'
          refine ⟨k, lt_of_le_of_ne h₁ ?_, h₂, h₃⟩
          rintro rfl
          exact hψ ((isSurprising_congr (mem_filter.1 hx).2).1 h₃)
        · exact (Set.indicator_of_notMem hx' W).trans_le (Set.indicator_nonneg (fun _ _ => hW _) x)
      refine (add_le_add (key _ h) (key _ (mt isSurprising_add.1 h))).trans ?_
      have h₁ := ih (l + 1) (by omega) (by omega) φ
      have h₂ := ih (l + 1) (by omega) (by omega) (φ + mark (· = -(l + 1)))
      simp only [patternSum_Icc hl hm, add_right_comm _ _ (mark (· = -(l + 1)))] at h₁ h₂ ⊢
      linarith

/-- **Surprises are rare.** -/
theorem sum_surprising_le (hW : ∀ x, 0 ≤ W x) (hm : 0 ≤ m) {c : ℝ} (hc : 0 ≤ c) (hn : 0 < n) :
    ∑ x, (surprising b W c m n 1).indicator W x ≤ c * ∑ x, W x := by
  rw [mul_sum]
  refine sum_le_sum_of_quad (b := b) (I := Icc (-1) m) fun φ => ?_
  have h₁ := surprising_le (b := b) (n := n) hW hm hc n.toNat 1 zero_le_one (by omega) φ
  have h₂ := surprising_le (b := b) (n := n) hW hm hc n.toNat 1 zero_le_one (by omega)
    (φ + mark (· < 0))
  simp only [add_add_self] at h₂
  have h₃ : ∀ ψ, patternSum b (fun x => c * W x) (Icc (-1) m) ψ =
    c * patternSum b W (Icc (-1) m) ψ := fun ψ => (mul_sum _ _ _).symm
  simp only [quad, h₃]
  linarith

omit [Fintype V] [DecidableEq V] in
/-- When two samples agree on the left but not at `0`, both can be turned at `0` and on a piece of
the boundary next to it on the right. -/
theorem exists_turn (hb : IsPlanarRim ends p b n m) (hm : 0 ≤ m) (hn₀ : 0 ≤ n) {σ : V → ZMod 2}
    (hσ : ∀ i ∈ Icc (-n) 0, σ (b i) = mark (· = 0) i) :
    ∃ χ : V → ZMod 2, (∀ v w, Joined ends p σ v w → χ v = χ w) ∧
      ∃ j, 0 ≤ j ∧ ∀ i ∈ Icc (-n) m, χ (b i) = mark (fun i => 0 ≤ i ∧ i ≤ j) i := by
  classical
  obtain ⟨j, hj, hmax⟩ := ((Icc 0 m).filter fun j => Joined ends p σ (b 0) (b j)).exists_max_image
    id ⟨0, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hm⟩, .refl⟩⟩
  simp only [mem_filter, mem_Icc, id, and_imp] at hj hmax
  refine ⟨_, clusters_eq σ (b '' {i | i ∈ Icc (-n) m ∧ 0 ≤ i ∧ i ≤ j}), j, hj.1.1,
    clusters_apply fun i hi k hk hij hik => ?_⟩
  rw [mem_Icc] at hi hk
  have hn : ∀ k, -n ≤ k → k < 0 → ¬Joined ends p σ (b 0) (b k) := fun k h₁ h₂ h₃ => by
    have := h₃.eq
    rw [hσ 0 (mem_Icc.2 ⟨by omega, le_rfl⟩), hσ k (mem_Icc.2 ⟨h₁, h₂.le⟩), mark, mark, if_pos rfl,
      if_neg h₂.ne] at this
    exact one_ne_zero this
  have h₁ : Joined ends p σ (b 0) (b i) → 0 ≤ k ∧ k ≤ j := fun h => by
    have h' := h.trans hik
    exact ⟨not_lt.1 fun hk' => hn k hk.1 hk' h',
      not_lt.1 fun hk' => absurd (hmax k (by omega) hk.2 h') (not_le.2 hk')⟩
  rcases hij.1.eq_or_lt with rfl | h₂
  · exact h₁ .refl
  rcases hij.2.eq_or_lt with rfl | h₃
  · exact h₁ hj.2
  refine ⟨not_lt.1 fun hk' => hn k hk.1 hk' (hb k 0 i j hk.1 hk' h₂ h₃ hj.1.2 σ hik.symm hj.2).symm,
    not_lt.1 fun hk' => absurd (h₁ (hb 0 i j k (by omega) h₂ h₃ hk' hk.2 σ hj.2 hik)).2
      (not_le.2 hk')⟩

/-- If the left is known while the right is open, the opposite is a surprise. -/
theorem isSurprising_of_isKnownLeft (hW : IsTurnable ends p W) (hb : IsPlanarRim ends p b n m)
    (hη : 0 < η) (hκη : κ ≤ η / 4) {j : ℤ} (hj : 0 ≤ j) (hl : l ≤ n)
    (h : IsKnownLeft κ η (patternSum b W (Icc (-l) m)) φ) (h₀ : 0 < patternSum b W (Icc (-l) m) φ)
    (hψ : ∀ i ∈ Icc (-l) m, ψ i = φ i + mark (fun i => 0 ≤ i ∧ i ≤ j) i) :
    IsSurprising (4 * κ / η) (patternSum b W (Icc (-l) m)) ψ := by
  have hrel := hW.turn_relation hb hl hj hψ
  have hp : ∀ φ, 0 ≤ patternSum b W (Icc (-l) m) φ := fun φ => patternSum_nonneg hW.nonneg
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hN : 0 < quad (patternSum b W (Icc (-l) m)) φ := by
    unfold quad
    linarith [hp (φ + mark (· < 0)), hp (φ + mark (0 < ·)), hp (φ + mark (· < 0) + mark (0 < ·))]
  have hκ := mul_le_mul_of_nonneg_right hκη hN.le
  have h₄ : η / 4 * quad (patternSum b W (Icc (-l) m)) φ ≤ patternSum b W (Icc (-l) m) φ := by
    linarith [hp (φ + mark (· < 0) + mark (0 < ·))]
  have h₅ : η / 4 * quad (patternSum b W (Icc (-l) m)) φ ≤
      patternSum b W (Icc (-l) m) (φ + mark (0 < ·)) := by
    linarith [hp (φ + mark (· < 0))]
  have h₆ : patternSum b W (Icc (-l) m) (φ + mark (· < 0)) ≤
      κ * quad (patternSum b W (Icc (-l) m)) φ := by
    linarith [hp (φ + mark (· < 0) + mark (0 < ·))]
  have h₇ : patternSum b W (Icc (-l) m) (φ + mark (· < 0) + mark (0 < ·)) ≤
      κ * quad (patternSum b W (Icc (-l) m)) φ := by
    linarith [hp (φ + mark (· < 0))]
  unfold IsSurprising
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  refine le_of_mul_le_mul_left ?_ hN
  have e₁ := mul_le_mul_of_nonneg_right h₄ (hp (ψ + mark (0 < ·)))
  have e₂ := mul_le_mul_of_nonneg_right h₅ (hp ψ)
  have e₃ := mul_le_mul_of_nonneg_right h₆ (hp (ψ + mark (· < 0) + mark (0 < ·)))
  have e₄ := mul_le_mul_of_nonneg_right h₇ (hp (ψ + mark (· < 0)))
  linarith

/-- The pattern of a configuration whose weight is not zero has a positive total weight. -/
theorem patternSum_comp_pos (hW : ∀ x, 0 ≤ W x) {x : V → ZMod 2} (hx : W x ≠ 0) (I : Finset ℤ) :
    0 < patternSum b W I (x ∘ b) :=
  ((hW x).lt_of_ne' hx).trans_le
    (single_le_sum (f := W) (fun y _ => hW y) (mem_filter.2 ⟨mem_univ x, fun _ _ => rfl⟩))

/-- **The planar lemma** with all constants: if the labels on the right are open, the sign of the
spin at `0` is known from the left. -/
theorem sum_isOpenRight_le (hW : IsTurnable ends p W) (hb : IsPlanarRim ends p b n m)
    (hm : 0 ≤ m) (hn : 0 < n) (hκ : 0 < κ) (hδ : 0 < δ) (hη : 0 < η) (hκη : κ ≤ η / 4)
    (hδ' : 4 * δ ≤ 1) (hδκ : 4 * δ ≤ κ ^ 2) (hδη : 4 * δ ≤ η * κ) :
    ∑ x, W x * {x | IsOpenRight b W η m (x ∘ b)}.indicator 1 x *
        (patternSum b W (Icc (-n) 0) (x ∘ b + mark (· = 0)) /
          (patternSum b W (Icc (-n) 0) (x ∘ b) +
            patternSum b W (Icc (-n) 0) (x ∘ b + mark (· = 0)))) ≤
      (8 * δ / (κ ^ 2 * η ^ 2) + κ + 4 * κ / η) * ∑ x, W x +
        (2 / (κ ^ 2 * η ^ 2) + 1 / (8 * δ ^ 2)) * ∑ x, leafWeight b W m n x := by
  have hind : ∀ (s : Set (V → ZMod 2)) x, W x * s.indicator 1 x = s.indicator W x := fun s x => by
    by_cases hx : x ∈ s <;> simp [hx]
  have h₁ := sum_neverKnown_le hW hb hm hn hκ hδ hη hδ' hδκ hδη
  have h₂ := sum_surprising_le (b := b) hW.nonneg hm (show 0 ≤ 4 * κ / η by positivity) hn
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h₁
  refine (sum_mul_le_of_turn hW
    (f := ({x | IsOpenRight b W η m (x ∘ b)} ∩ neverKnown b W κ η m n 1).indicator 1)
    (g := (surprising b W (4 * κ / η) m n 1).indicator 1)
    (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x) fun σ hσ => ?_).trans ?_
  · obtain ⟨U, hU, j, hj, hU'⟩ := exists_turn hb hm hn.le hσ
    refine ⟨U, hU, fun i hi => ?_, fun x hx => ?_⟩
    · rw [mem_Icc] at hi
      rw [hU' i (mem_Icc.2 ⟨hi.1, by omega⟩)]
      exact if_congr (by omega) rfl rfl
    · have h₀ : ∀ (s : Set (V → ZMod 2)) x, (0 : ℝ) ≤ s.indicator 1 x := fun s x =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) x
      by_cases hx₁ : x ∈ {x | IsOpenRight b W η m (x ∘ b)}
      · by_cases hx₂ : x ∈ neverKnown b W κ η m n 1
        · rw [Set.indicator_of_mem hx₁, Set.indicator_of_mem (Set.mem_inter hx₁ hx₂)]
          exact le_add_of_nonneg_right (h₀ _ _)
        · have hx₃ : x + U ∈ surprising b W (4 * κ / η) m n 1 := by
            obtain ⟨k, hk, hkn, h⟩ : ∃ k, 1 ≤ k ∧ k ≤ n ∧
                IsKnownLeft κ η (patternSum b W (Icc (-k) m)) (x ∘ b) := by
              by_contra! h
              exact hx₂ h
            refine ⟨k, hk, hkn, isSurprising_of_isKnownLeft hW hb hη hκη hj hkn h
              (patternSum_comp_pos hW.nonneg hx _) fun i hi => ?_⟩
            rw [mem_Icc] at hi
            exact congrArg (x (b i) + ·) (hU' i (mem_Icc.2 ⟨by omega, hi.2⟩))
          rw [Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₃]
          exact le_add_of_nonneg_left (h₀ _ _)
      · rw [Set.indicator_of_notMem hx₁]
        exact add_nonneg (h₀ _ _) (h₀ _ _)
  · simp only [hind]
    linarith

/-- The error of the best guess of the spin at the label `0` from the spins at the other labels in
`I`. -/
noncomputable def guessError (b : ℤ → V) (W : (V → ZMod 2) → ℝ) (I : Finset ℤ) (φ : ℤ → ZMod 2) :
    ℝ :=
  min (patternSum b W I φ) (patternSum b W I (φ + mark (· = 0))) /
    (patternSum b W I φ + patternSum b W I (φ + mark (· = 0)))

/-- The error of the best guess depends only on the labels in `I`. -/
theorem guessError_congr {I : Finset ℤ} (h : ∀ i ∈ I, φ i = ψ i) :
    guessError b W I φ = guessError b W I ψ := by
  have h₁ : patternSum b W I (φ + mark (· = 0)) = patternSum b W I (ψ + mark (· = 0)) :=
    patternSum_congr fun i hi => by rw [Pi.add_apply, Pi.add_apply, h i hi]
  rw [guessError, guessError, patternSum_congr h, h₁]

/-- The error of the best guess does not depend on the spin that is guessed. -/
theorem guessError_add {I : Finset ℤ} :
    guessError b W I (φ + mark (· = 0)) = guessError b W I φ := by
  rw [guessError, guessError, add_add_self, min_comm, add_comm (patternSum b W I (φ + _))]

/-- The error of the best guess is not negative. -/
theorem guessError_nonneg (hW : ∀ x, 0 ≤ W x) (I : Finset ℤ) : 0 ≤ guessError b W I φ :=
  div_nonneg (le_min (patternSum_nonneg hW) (patternSum_nonneg hW))
    (add_nonneg (patternSum_nonneg hW) (patternSum_nonneg hW))

/-- The best guess is wrong with probability at most one half. -/
theorem guessError_le_half (hW : ∀ x, 0 ≤ W x) (I : Finset ℤ) : guessError b W I φ ≤ 1 / 2 := by
  refine div_le_of_le_mul₀ (add_nonneg (patternSum_nonneg hW) (patternSum_nonneg hW))
    (by norm_num) ?_
  linarith [min_le_left (patternSum b W I φ) (patternSum b W I (φ + mark (· = 0))),
    min_le_right (patternSum b W I φ) (patternSum b W I (φ + mark (· = 0)))]

/-- Twice the geometric mean of `x` and `y` is at most `t` times their sum and `t⁻¹` times their
minimum. -/
theorem two_mul_sqrt_le {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    2 * √(x * y) ≤ t * (x + y) + t⁻¹ * min x y := by
  have h₀ : 0 ≤ min x y := le_min hx hy
  have h₁ : x * y ≤ (x + y) * min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      linarith [mul_self_nonneg x]
    · rw [min_eq_right h]
      linarith [mul_self_nonneg y]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) zero_le_two) ?_
  have h₂ : (x + y) * min x y = t * (x + y) * (t⁻¹ * min x y) := by
    field_simp
  have h₃ : 0 ≤ t * (x + y) := by positivity
  have h₄ : 0 ≤ t⁻¹ * min x y := by positivity
  rw [h₂, Real.sqrt_mul h₃]
  linarith [sq_nonneg (√(t * (x + y)) - √(t⁻¹ * min x y)), Real.sq_sqrt h₃, Real.sq_sqrt h₄]

/-- The sum of `leafWeight` is small if the spin at `0` can be guessed from all the others. -/
theorem sum_leafWeight_le (hW : IsTurnable ends p W) {t : ℝ} (ht : 0 < t) :
    ∑ x, leafWeight b W m n x ≤
      t * ∑ x, W x + t⁻¹ * ∑ x, W x * guessError b W (Icc (-n) m) (x ∘ b) := by
  have h₀ : ∀ φ, 0 ≤ patternSum b W (Icc (-n) m) φ := fun φ => patternSum_nonneg hW.nonneg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum_of_patternSum (b := b) (I := Icc (-n) m) (χ := ![0, mark (· = 0)]) (k := 0) rfl
    fun φ => ?_
  have h₁ : ∀ φ, patternSum b W (Icc (-n) m) (φ + mark (· < 0) + mark (0 < ·)) =
      patternSum b W (Icc (-n) m) (φ + mark (· = 0)) := fun φ => hW.patternSum_flip fun i _ => by
    simp only [Pi.add_apply, mark]
    rcases lt_trichotomy i 0 with h | h | h
    · rw [if_pos h, if_neg (by omega), if_neg h.ne]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, add_zero, add_zero, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · rw [if_neg (by omega), if_pos h, if_neg h.ne', add_zero]
  have h₂ : ∀ φ, patternSum b (fun x => t * W x + t⁻¹ * (W x * guessError b W (Icc (-n) m) (x ∘ b)))
      (Icc (-n) m) φ = t * patternSum b W (Icc (-n) m) φ +
        t⁻¹ * (patternSum b W (Icc (-n) m) φ * guessError b W (Icc (-n) m) φ) := fun φ => by
    simp only [patternSum, sum_add_distrib, ← mul_sum, sum_mul]
    congr 2
    exact sum_congr rfl fun x hx => by
      rw [guessError_congr (φ := x ∘ b) (mem_filter.1 hx).2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, h₂,
    patternSum_leafWeight hW, h₁, add_add_self, guessError_add]
  have h₃ : (patternSum b W (Icc (-n) m) φ + patternSum b W (Icc (-n) m) (φ + mark (· = 0))) *
      guessError b W (Icc (-n) m) φ =
      min (patternSum b W (Icc (-n) m) φ) (patternSum b W (Icc (-n) m) (φ + mark (· = 0))) :=
    mul_div_cancel_of_imp' fun h => le_antisymm ((min_le_left _ _).trans (by
      linarith [h₀ (φ + mark (· = 0))])) (le_min (h₀ _) (h₀ _))
  have h₄ := two_mul_sqrt_le (h₀ φ) (h₀ (φ + mark (· = 0))) ht
  rw [← h₃] at h₄
  rw [mul_comm (patternSum b W (Icc (-n) m) (φ + mark (· = 0)))]
  linarith

/-- The product of the errors of the guesses from the right and from the left is at most `η / 2`,
unless the right is open; then half the probability of the other value at `0`, given the left, is
added. -/
theorem guessError_mul_le (hW : IsTurnable ends p W) (hη : 0 < η) (φ : ℤ → ZMod 2) :
    guessError b W (Icc 0 m) φ * guessError b W (Icc (-n) 0) φ ≤ η / 2 +
      1 / 2 * ({φ | IsOpenRight b W η m φ}.indicator 1 φ *
        (patternSum b W (Icc (-n) 0) (φ + mark (· = 0)) /
          (patternSum b W (Icc (-n) 0) φ + patternSum b W (Icc (-n) 0) (φ + mark (· = 0))))) := by
  have h₀ : ∀ I φ, 0 ≤ patternSum b W I φ := fun I φ => patternSum_nonneg hW.nonneg
  have h₁ := guessError_nonneg (b := b) (φ := φ) hW.nonneg
  have h₂ := guessError_le_half (b := b) (φ := φ) hW.nonneg
  by_cases h : IsOpenRight b W η m φ
  · rw [Set.indicator_of_mem (show φ ∈ {φ | IsOpenRight b W η m φ} from h), Pi.one_apply, one_mul]
    have h₃ : guessError b W (Icc (-n) 0) φ ≤ patternSum b W (Icc (-n) 0) (φ + mark (· = 0)) /
        (patternSum b W (Icc (-n) 0) φ + patternSum b W (Icc (-n) 0) (φ + mark (· = 0))) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (add_nonneg (h₀ _ _) (h₀ _ _))
    have h₄ := mul_le_mul (h₂ (Icc 0 m)) h₃ (h₁ _) (by norm_num)
    linarith
  · have h₃ : guessError b W (Icc 0 m) φ ≤ η := by
      by_contra! h₄
      refine h ?_
      have h₅ : patternSum b W (Icc 0 m) (φ + mark (0 < ·)) =
          patternSum b W (Icc 0 m) (φ + mark (· = 0)) := hW.patternSum_flip fun i hi => by
        rw [mem_Icc] at hi
        simp only [Pi.add_apply, mark]
        rcases hi.1.eq_or_lt with h | h
        · rw [if_neg (by omega), if_pos h.symm, add_assoc, CharTwo.add_self_eq_zero]
        · rw [if_pos h, if_neg h.ne', add_zero]
      rcases (add_nonneg (h₀ (Icc 0 m) φ) (h₀ (Icc 0 m) (φ + mark (· = 0)))).eq_or_lt with h₆ | h₆
      · rw [guessError, ← h₆, div_zero] at h₄
        exact absurd h₄ hη.not_gt
      · rw [IsOpenRight, h₅]
        exact ((lt_div_iff₀ h₆).1 h₄).le
    rw [Set.indicator_of_notMem (show φ ∉ {φ | IsOpenRight b W η m φ} from h), zero_mul, mul_zero,
      add_zero]
    have h₄ := mul_le_mul h₃ (h₂ (Icc (-n) 0)) (h₁ _) hη.le
    linarith

/-- **The planar lemma.** If the spin at `0` is known from all spins on the rim, it is known from
the right or from the left, for most configurations. -/
theorem sum_guessError_mul_le (hW : IsTurnable ends p W) (hb : IsPlanarRim ends p b n m)
    (hm : 0 ≤ m) (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (h : ∑ x, W x * guessError b W (Icc (-n) m) (x ∘ b) ≤ η ^ 42 * ∑ x, W x) :
    ∑ x, W x * (guessError b W (Icc 0 m) (x ∘ b) * guessError b W (Icc (-n) 0) (x ∘ b)) ≤
      7 * η * ∑ x, W x := by
  have hN : 0 ≤ ∑ x, W x := sum_nonneg fun x _ => hW.nonneg x
  have e₁ : η ^ 2 ≤ η / 4 := by nlinarith
  have e₂ : 4 * η ^ 3 ≤ 1 := by
    have := pow_le_pow_left₀ hη.le hη' 3
    linarith
  have e₃ : 4 * η ^ 7 ≤ η ^ 4 := by nlinarith [pow_pos hη 4]
  have e₄ : η ^ 4 ≤ η ^ 3 := by nlinarith [pow_pos hη 3]
  have h₁ := sum_isOpenRight_le hW hb hm hn (κ := η ^ 2) (δ := η ^ 7) (by positivity)
    (by positivity) hη e₁ (by nlinarith) (by linarith) (by linarith)
  have h₂ : ∑ x, leafWeight b W m n x ≤ 2 * η ^ 21 * ∑ x, W x := by
    refine (sum_leafWeight_le hW (pow_pos hη 21)).trans ?_
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (η ^ 21)⁻¹)
    refine (add_le_add_right this _).trans_eq ?_
    field_simp
    ring
  have h₃ : ∑ x, W x * (guessError b W (Icc 0 m) (x ∘ b) * guessError b W (Icc (-n) 0) (x ∘ b)) ≤
      η / 2 * ∑ x, W x + 1 / 2 * ∑ x, W x * {x | IsOpenRight b W η m (x ∘ b)}.indicator 1 x *
        (patternSum b W (Icc (-n) 0) (x ∘ b + mark (· = 0)) /
          (patternSum b W (Icc (-n) 0) (x ∘ b) +
            patternSum b W (Icc (-n) 0) (x ∘ b + mark (· = 0)))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    refine (mul_le_mul_of_nonneg_left (guessError_mul_le hW hη (x ∘ b)) (hW.nonneg x)).trans_eq ?_
    rw [show {x | IsOpenRight b W η m (x ∘ b)}.indicator (1 : (V → ZMod 2) → ℝ) x =
      {φ | IsOpenRight b W η m φ}.indicator 1 (x ∘ b) from rfl]
    ring
  have h₄ : (8 * η ^ 7 / ((η ^ 2) ^ 2 * η ^ 2) + η ^ 2 + 4 * η ^ 2 / η) ≤ 49 / 4 * η := by
    have : 8 * η ^ 7 / ((η ^ 2) ^ 2 * η ^ 2) + η ^ 2 + 4 * η ^ 2 / η = 12 * η + η ^ 2 := by
      field_simp
      ring
    linarith
  have h₅ : (2 / ((η ^ 2) ^ 2 * η ^ 2) + 1 / (8 * (η ^ 7) ^ 2)) * (2 * η ^ 21) ≤ 1 / 2 * η := by
    have h₆ : (2 / ((η ^ 2) ^ 2 * η ^ 2) + 1 / (8 * (η ^ 7) ^ 2)) * (2 * η ^ 21) =
        4 * η ^ 15 + η ^ 7 / 4 := by
      field_simp
      ring
    have h₇ : η ^ 15 ≤ η ^ 3 := pow_le_pow_of_le_one hη.le (by linarith) (by norm_num)
    have h₈ : η ^ 7 ≤ η ^ 2 := pow_le_pow_of_le_one hη.le (by linarith) (by norm_num)
    have h₉ : η ^ 3 ≤ η ^ 2 / 4 := by nlinarith [pow_pos hη 2]
    linarith
  have h₆ := mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 2 / ((η ^ 2) ^ 2 * η ^ 2) + 1 / (8 * (η ^ 7) ^ 2))
  rw [← mul_assoc] at h₆
  have h₇ := h₁.trans (add_le_add (mul_le_mul_of_nonneg_right h₄ hN)
    (h₆.trans (mul_le_mul_of_nonneg_right h₅ hN)))
  refine h₃.trans ((add_le_add_right (mul_le_mul_of_nonneg_left h₇ one_half_pos.le) _).trans ?_)
  linarith [mul_nonneg hη.le hN]

end Chain

end ComparisonTheorems.RandomBond

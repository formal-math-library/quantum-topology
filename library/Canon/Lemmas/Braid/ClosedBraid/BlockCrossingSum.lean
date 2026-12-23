/-
The closure of two blocks of strands joined by one crossing is the connected sum of the closures
of the blocks.
-/
import Canon.Lemmas.Braid.ClosedBraid.SumCrossing
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.BlockStabilisation
import Canon.Lemmas.Knot.PrimeGenus
import Canon.Lemmas.Knot.ConnectedSumUnique

/-!
# The closure of `(b₁ ⊗ b₂) σ_k^{±1}` is the connected sum of the closures of `b₁` and `b₂`

Let `b₁` be a braid on `k + 1` strands and `b₂` a braid on `l + 1` strands.  The braid
`(b₁ ⊗ b₂) σ_k^{±1}` on `k + 1 + (l + 1)` strands performs `b₁` on the first block of strands and
`b₂` on the second, and then crosses the last strand of the first block with the first strand of
the second.  If knots close `b₁`, `b₂` and this braid, the third knot is a connected sum of the
first two (`Braid.isConnectedSum_of_isClosure_blockCrossing`).

## The proof

The model loop `Braid.sumLoop` of a word `(w₁ ⊗ w₂) σ_k^{±1}` is in sum position at a round
sphere about the centre of the half turn of the last letter (`Braid.IsSumCrossing.isSumLoop`):
the first block stays outside the sphere, the second inside, and the two crossing strands
exchange sides once.  So the sphere cuts the knot of the loop into two arcs, and the knot is a
connected sum of their types `X` and `Y` (`Braid.IsSumLoop.exists_splitsAlong`).

The type of an arc only depends on the strands that the knot follows along it
(`Braid.IsSumLoop.exists_splitsAlong_of_rel`), and along the first arc these are the strands of
the first block, which do not depend on `w₂` (`Braid.IsSumCrossing.exists_splitsAlong_of_le`);
along the second arc they are the strands of the second block, which do not depend on `w₁` up
to the numbering of the slots (`Braid.IsSumCrossing.exists_splitsAlong_of_lt`).  Comparing the
four words with the blocks `(w₁, w₂)`, `(w₁, 1)`, `(1, w₂)` and `(1, 1)`:

* the knot of `(w₁, 1)` is a sum of `X` and of a type `Y'`, and the knot of `(1, 1)`, a trivial
  knot, is a sum of a type `X₀` and of `Y'`; so `Y'` is trivial, and `X` is the knot of
  `(w₁, 1)`, which closes a stabilisation of `b₁`;
* likewise `Y` is the knot of `(1, w₂)`, which closes a braid Markov equivalent to `b₂`.
-/

open scoped Manifold ContDiff

namespace Braid

open ClosedBraid Knot

variable {k l : ℕ} {w₁ : List (Fin (k + 1 - 1) × Bool)} {w₂ : List (Fin (l + 1 - 1) × Bool)}
  {b : Bool} {R : ℝ}

/-- A slot in the cycle of a slot is reached from it in fewer steps than its period. -/
theorem exists_pow_apply_eq_of_sameCycle {n : ℕ} {π : Equiv.Perm (Fin n)} {a a' : Fin n}
    (h : π.SameCycle a a') : ∃ j < Function.minimalPeriod π a, (π ^ j) a = a' := by
  obtain ⟨i, hi⟩ := h
  have hN := minimalPeriod_pos π a
  have hNz : (0 : ℤ) < Function.minimalPeriod π a := by exact_mod_cast hN
  refine ⟨(i % Function.minimalPeriod π a).toNat, ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos i hNz
    have h2 := Int.emod_nonneg i hNz.ne'
    omega
  · have h2 := Int.emod_nonneg i hNz.ne'
    have h3 :
        (π ^ ((Function.minimalPeriod π a : ℤ) * (i / Function.minimalPeriod π a))) a = a := by
      rw [zpow_mul, zpow_natCast]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod_apply π a) _
    rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg h2]
    conv_rhs => rw [← Int.emod_add_mul_ediv i (Function.minimalPeriod π a), zpow_add,
      Equiv.Perm.mul_apply, h3]

/-- **Two model loops with the same first block.**  If the sphere cuts the knot of the model
loop of `(w₁ ⊗ w₂) σ_k^{±1}` that starts on the first block into the types `X` and `Y`, and the
knot of the model loop of `(w₁ ⊗ w₂') σ_k^{±1}` has at most as many turns, then the sphere cuts
that knot into the same first type `X` and some second type. -/
theorem IsSumCrossing.exists_splitsAlong_of_le {l' : ℕ} {w₂' : List (Fin (l' + 1 - 1) × Bool)}
    {a₁ a₂ : Fin (k + 1 + (l + 1))} {a₁' a₂' : Fin (k + 1 + (l' + 1))}
    (hc : IsSumCrossing w₁ w₂ b a₁ a₂) (hc' : IsSumCrossing w₁ w₂' b a₁' a₂')
    (hR : (l : ℝ) + 1 < R) (hR' : (l' : ℝ) + 1 < R) {N N' : ℕ}
    (hN : Function.minimalPeriod (strandPerm (sumWord w₁ w₂ b))
      (strandPerm (sumWord w₁ w₂ b) a₂) = N)
    (hN' : Function.minimalPeriod (strandPerm (sumWord w₁ w₂' b))
      (strandPerm (sumWord w₁ w₂' b) a₂') = N')
    (hNN' : N' ≤ N) {j₁ : ℕ}
    (hj₁ : (strandPerm (sumWord w₁ w₂ b) ^ j₁) (strandPerm (sumWord w₁ w₂ b) a₂) = a₁)
    (hj₁N : j₁ < N)
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K 0 t = cyl
      ((sumLoop w₁ w₂ b R (strandPerm (sumWord w₁ w₂ b) a₂) (N * t)).1,
        (sumLoop w₁ w₂ b R (strandPerm (sumWord w₁ w₂ b) a₂) (N * t)).2) (N * t))
    (hK' : ∀ t, K' 0 t = cyl
      ((sumLoop w₁ w₂' b R (strandPerm (sumWord w₁ w₂' b) a₂') (N' * t)).1,
        (sumLoop w₁ w₂' b R (strandPerm (sumWord w₁ w₂' b) a₂') (N' * t)).2) (N' * t))
    {X Y : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hsplit : SplitsAlong (Metric.sphere 0 (Real.sqrt (R ^ 2 + 1 / 4))) K
      ((11 * Real.pi / 6 - 2 * Real.pi) / N) ((11 * Real.pi / 6 + 2 * Real.pi * j₁) / N) X Y) :
    (strandPerm (sumWord w₁ w₂' b) ^ j₁) (strandPerm (sumWord w₁ w₂' b) a₂') = a₁' ∧ j₁ < N' ∧
      ∃ Y₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        SplitsAlong (Metric.sphere 0 (Real.sqrt (R ^ 2 + 1 / 4))) K'
          ((11 * Real.pi / 6 - 2 * Real.pi) / N') ((11 * Real.pi / 6 + 2 * Real.pi * j₁) / N')
          X Y₂ := by
  have hρ : 0 < Real.sqrt (R ^ 2 + 1 / 4) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨E, hE⟩ : ∃ E : Fin (k + 1 + (l + 1)) → Fin (k + 1 + (l' + 1)) → Prop,
      ∀ a a', E a a' ↔ a.val = a'.val ∧ a.val ≤ k := ⟨_, fun _ _ => Iff.rfl⟩
  have hE₀ : E (strandPerm (sumWord w₁ w₂ b) a₂) (strandPerm (sumWord w₁ w₂' b) a₂') :=
    (hE _ _).2 ⟨hc.apply_right.trans hc'.apply_right.symm, hc.apply_right.le⟩
  have hE₁ : ∀ a a', E a a' → (a = a₁ ↔ a' = a₁') ∧
      (a ≠ a₁ → E (strandPerm (sumWord w₁ w₂ b) a) (strandPerm (sumWord w₁ w₂' b) a')) := by
    intro a a' haa
    obtain ⟨haa', ha⟩ := (hE _ _).1 haa
    have hval := (sumLoop_eq_of_le w₁ w₂ b w₂' (R := R) haa' ha).1
    have hiff : a = a₁ ↔ a' = a₁' := by
      constructor
      · rintro rfl
        apply (strandPerm (sumWord w₁ w₂' b)).injective
        apply Fin.ext
        rw [← hval, hc.apply_left, hc'.apply_left]
      · rintro rfl
        apply (strandPerm (sumWord w₁ w₂ b)).injective
        apply Fin.ext
        rw [hval, hc.apply_left, hc'.apply_left]
    refine ⟨hiff, fun hne => (hE _ _).2 ⟨hval, ?_⟩⟩
    by_contra hlt
    have h1 := strandPerm_sumWord_val_of_le w₁ w₂ b ha (not_le.1 hlt)
    exact hne ((strandPerm (sumWord w₁ w₂ b)).injective (Fin.ext (h1.trans hc.apply_left.symm)))
  have hEeq : ∀ a a', E a a' → ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      (sumLoop w₁ w₂ b R a θ).1 = (sumLoop w₁ w₂' b R a' θ).1 ∧
        (sumLoop w₁ w₂ b R a θ).2 = (sumLoop w₁ w₂' b R a' θ).2 := by
    intro a a' haa θ hθ
    obtain ⟨haa', ha⟩ := (hE _ _).1 haa
    have h1 := (sumLoop_eq_of_le w₁ w₂ b w₂' (R := R) haa' ha).2 θ hθ
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hlast : ∀ θ ∈ Set.Icc (4 * Real.pi / 3) (2 * Real.pi),
      (sumLoop w₁ w₂ b R a₂ θ).1 = (sumLoop w₁ w₂' b R a₂' θ).1 ∧
        (sumLoop w₁ w₂ b R a₂ θ).2 = (sumLoop w₁ w₂' b R a₂' θ).2 := by
    intro θ hθ
    have e := sumLoop_of_lt_of_le w₁ w₂ b (R := R) hc.lt_val_right hc.apply_right.le hθ
    have e' := sumLoop_of_lt_of_le w₁ w₂' b (R := R) hc'.lt_val_right hc'.apply_right.le hθ
    exact ⟨by rw [e, e'], by rw [e, e']⟩
  obtain ⟨-, hj₁', hj₁N'⟩ := pow_apply_eq_of_rel hj₁ (hN ▸ hj₁N) hE₀ hE₁
  exact ⟨hj₁', hN' ▸ hj₁N', (hc.isSumLoop hR).exists_splitsAlong_of_rel (hc'.isSumLoop hR') hρ hN
    hN' hNN' hj₁ hj₁N hE₀ hE₁ hEeq (θ₁ := 4 * Real.pi / 3) (by linarith [Real.pi_pos]) hlast hK
    hK' hsplit⟩

/-- **Two model loops with the same second block.**  If the sphere cuts the knot of the model
loop of `(w₁ ⊗ w₂) σ_k^{±1}` that starts on the second block into the types `Y` and `X`, and the
knot of the model loop of `(w₁' ⊗ w₂) σ^{±1}` has at most as many turns, then the sphere cuts
that knot into the same first type `Y` and some second type. -/
theorem IsSumCrossing.exists_splitsAlong_of_lt {k' : ℕ} {w₁' : List (Fin (k' + 1 - 1) × Bool)}
    {a₁ a₂ : Fin (k + 1 + (l + 1))} {a₁' a₂' : Fin (k' + 1 + (l + 1))}
    (hc : IsSumCrossing w₁ w₂ b a₁ a₂) (hc' : IsSumCrossing w₁' w₂ b a₁' a₂')
    (hR : (l : ℝ) + 1 < R) {N N' : ℕ}
    (hN : Function.minimalPeriod (strandPerm (sumWord w₁ w₂ b))
      (strandPerm (sumWord w₁ w₂ b) a₁) = N)
    (hN' : Function.minimalPeriod (strandPerm (sumWord w₁' w₂ b))
      (strandPerm (sumWord w₁' w₂ b) a₁') = N')
    (hNN' : N' ≤ N) {j₂ : ℕ}
    (hj₂ : (strandPerm (sumWord w₁ w₂ b) ^ j₂) (strandPerm (sumWord w₁ w₂ b) a₁) = a₂)
    (hj₂N : j₂ < N)
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K 0 t = cyl
      ((sumLoop w₁ w₂ b R (strandPerm (sumWord w₁ w₂ b) a₁) (N * t)).1,
        (sumLoop w₁ w₂ b R (strandPerm (sumWord w₁ w₂ b) a₁) (N * t)).2) (N * t))
    (hK' : ∀ t, K' 0 t = cyl
      ((sumLoop w₁' w₂ b R (strandPerm (sumWord w₁' w₂ b) a₁') (N' * t)).1,
        (sumLoop w₁' w₂ b R (strandPerm (sumWord w₁' w₂ b) a₁') (N' * t)).2) (N' * t))
    {X Y : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hsplit : SplitsAlong (Metric.sphere 0 (Real.sqrt (R ^ 2 + 1 / 4))) K
      ((11 * Real.pi / 6 - 2 * Real.pi) / N) ((11 * Real.pi / 6 + 2 * Real.pi * j₂) / N) Y X) :
    (strandPerm (sumWord w₁' w₂ b) ^ j₂) (strandPerm (sumWord w₁' w₂ b) a₁') = a₂' ∧ j₂ < N' ∧
      ∃ X₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        SplitsAlong (Metric.sphere 0 (Real.sqrt (R ^ 2 + 1 / 4))) K'
          ((11 * Real.pi / 6 - 2 * Real.pi) / N') ((11 * Real.pi / 6 + 2 * Real.pi * j₂) / N')
          Y X₂ := by
  have hρ : 0 < Real.sqrt (R ^ 2 + 1 / 4) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨E, hE⟩ : ∃ E : Fin (k + 1 + (l + 1)) → Fin (k' + 1 + (l + 1)) → Prop,
      ∀ a a', E a a' ↔ a.val + k' = a'.val + k ∧ k < a.val := ⟨_, fun _ _ => Iff.rfl⟩
  have hE₀ : E (strandPerm (sumWord w₁ w₂ b) a₁) (strandPerm (sumWord w₁' w₂ b) a₁') :=
    (hE _ _).2 ⟨by rw [hc.apply_left, hc'.apply_left]; omega, by rw [hc.apply_left]; omega⟩
  have hE₁ : ∀ a a', E a a' → (a = a₂ ↔ a' = a₂') ∧
      (a ≠ a₂ → E (strandPerm (sumWord w₁ w₂ b) a) (strandPerm (sumWord w₁' w₂ b) a')) := by
    intro a a' haa
    obtain ⟨haa', ha⟩ := (hE _ _).1 haa
    have hval := (sumLoop_eq_of_lt w₁ w₂ b w₁' (R := R) haa' ha).1
    have hiff : a = a₂ ↔ a' = a₂' := by
      constructor
      · rintro rfl
        apply (strandPerm (sumWord w₁' w₂ b)).injective
        apply Fin.ext
        rw [hc.apply_right] at hval
        rw [hc'.apply_right]
        omega
      · rintro rfl
        apply (strandPerm (sumWord w₁ w₂ b)).injective
        apply Fin.ext
        rw [hc'.apply_right] at hval
        rw [hc.apply_right]
        omega
    refine ⟨hiff, fun hne => (hE _ _).2 ⟨hval, ?_⟩⟩
    by_contra hlt
    have h1 := strandPerm_sumWord_val_of_lt w₁ w₂ b ha (not_lt.1 hlt)
    exact hne ((strandPerm (sumWord w₁ w₂ b)).injective (Fin.ext (h1.trans hc.apply_right.symm)))
  have hEeq : ∀ a a', E a a' → ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      (sumLoop w₁ w₂ b R a θ).1 = (sumLoop w₁' w₂ b R a' θ).1 ∧
        (sumLoop w₁ w₂ b R a θ).2 = (sumLoop w₁' w₂ b R a' θ).2 := by
    intro a a' haa θ hθ
    obtain ⟨haa', ha⟩ := (hE _ _).1 haa
    have h1 := (sumLoop_eq_of_lt w₁ w₂ b w₁' (R := R) haa' ha).2 θ hθ
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hlast : ∀ θ ∈ Set.Icc (4 * Real.pi / 3) (2 * Real.pi),
      (sumLoop w₁ w₂ b R a₁ θ).1 = (sumLoop w₁' w₂ b R a₁' θ).1 ∧
        (sumLoop w₁ w₂ b R a₁ θ).2 = (sumLoop w₁' w₂ b R a₁' θ).2 := by
    intro θ hθ
    have e := sumLoop_of_le_of_lt w₁ w₂ b (R := R) hc.val_left_le
      (by rw [hc.apply_left]; omega) hθ
    have e' := sumLoop_of_le_of_lt w₁' w₂ b (R := R) hc'.val_left_le
      (by rw [hc'.apply_left]; omega) hθ
    exact ⟨by rw [e, e'], by rw [e, e']⟩
  obtain ⟨-, hj₂', hj₂N'⟩ := pow_apply_eq_of_rel hj₂ (hN ▸ hj₂N) hE₀ hE₁
  exact ⟨hj₂', hN' ▸ hj₂N', (hc.isSumLoop hR).symm.exists_splitsAlong_of_rel
    (hc'.isSumLoop hR).symm hρ hN hN' hNN' hj₂ hj₂N hE₀ hE₁ hEeq (θ₁ := 4 * Real.pi / 3)
    (by linarith [Real.pi_pos]) hlast hK hK' hsplit⟩

/-- **The closure of two blocks joined by a crossing is the connected sum of the closures of the
blocks.**  Let `w₁` be a word on `k + 1` strands and `w₂` a word on `l + 1` strands, and let the
word `(w₁ ⊗ w₂) σ_k^{±1}` on `k + 1 + (l + 1)` strands perform `w₁` on the first strands, `w₂`
on the last strands and then cross the last strand of the first block with the first strand of
the second.  If knots `K₁`, `K₂` and `K` close the braids of `w₁`, of `w₂` and of this word,
then `K` is a connected sum of `K₁` and `K₂`.

The model loop of the word is in sum position at a round sphere, which cuts its knot into two
arcs.  The first arc only sees the first block, so its type is also the first type of the word
`(w₁ ⊗ 1) σ^{±1}`, whose second type is the second type of `(1 ⊗ 1) σ^{±1}`, a summand of the
trivial knot; hence the first type is the closure of `(w₁ ⊗ 1) σ^{±1}`, a stabilisation of
`w₁`.  The second arc likewise. -/
theorem isConnectedSum_of_isClosure_blockCrossing {k l : ℕ}
    (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool)) (b : Bool)
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsClosure (BraidGroup.mk (k + 1) (FreeGroup.mk w₁)) K₁)
    (h₂ : IsClosure (BraidGroup.mk (l + 1) (FreeGroup.mk w₂)) K₂)
    (h : IsClosure (BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk
      (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
        [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)]))) K) :
    Knot.IsConnectedSum K₁ K₂ K := by
  -- the radius of the model loops, and the sphere
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = l + 2 := ⟨_, rfl⟩
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hR : (l : ℝ) + 1 < R := by rw [hRdef]; linarith
  have hR0 : ((0 : ℕ) : ℝ) + 1 < R := by rw [hRdef, Nat.cast_zero]; linarith
  have hρ : 0 < Real.sqrt (R ^ 2 + 1 / 4) := Real.sqrt_pos.2 (by positivity)
  have hS := (isSmoothSphere_sphere (0 : EuclideanSpace ℝ (Fin 3)) hρ).hasFramedSumPrinciple
  -- the four words: both blocks, the first block, the second block, no block
  have hM : IsClosure (BraidGroup.mk _ (FreeGroup.mk (sumWord w₁ w₂ b))) K := h
  have hM' : IsClosure (BraidGroup.mk _ (FreeGroup.mk
      (sumWord w₁ ([] : List (Fin (0 + 1 - 1) × Bool)) b))) K₁ :=
    (isClosure_blockCrossing_nil_right_iff w₁ b).2 h₁
  have hM'' : IsClosure (BraidGroup.mk _ (FreeGroup.mk
      (sumWord ([] : List (Fin (0 + 1 - 1) × Bool)) w₂ b))) K₂ :=
    (isClosure_blockCrossing_nil_left_iff w₂ b).2 h₂
  have hM₀ : IsClosure (BraidGroup.mk _ (FreeGroup.mk
      (sumWord ([] : List (Fin (0 + 1 - 1) × Bool)) ([] : List (Fin (0 + 1 - 1) × Bool)) b)))
      Knot.unknot := by
    refine (isClosure_blockCrossing_nil_right_iff ([] : List (Fin (0 + 1 - 1) × Bool)) b).2 ?_
    have h3 : BraidGroup.mk (0 + 1) (FreeGroup.mk ([] : List (Fin (0 + 1 - 1) × Bool))) = 1 :=
      map_one _
    rw [h3]
    exact isClosure_one_unknot
  -- their permutations are single cycles
  have hcyc := hM.sameCycle_strandPerm
  have hcyc' := hM'.sameCycle_strandPerm
  have hcyc'' := hM''.sameCycle_strandPerm
  have hcyc₀ := hM₀.sameCycle_strandPerm
  have hper := minimalPeriod_eq_of_forall_sameCycle hcyc
  have hper' := minimalPeriod_eq_of_forall_sameCycle hcyc'
  have hper'' := minimalPeriod_eq_of_forall_sameCycle hcyc''
  have hper₀ := minimalPeriod_eq_of_forall_sameCycle hcyc₀
  -- the crossing strands
  obtain ⟨a₁, a₂, hc⟩ := exists_isSumCrossing w₁ w₂ b
  obtain ⟨a₁', a₂', hc'⟩ := exists_isSumCrossing w₁ ([] : List (Fin (0 + 1 - 1) × Bool)) b
  obtain ⟨a₁'', a₂'', hc''⟩ := exists_isSumCrossing ([] : List (Fin (0 + 1 - 1) × Bool)) w₂ b
  obtain ⟨a₁₀, a₂₀, hc₀⟩ := exists_isSumCrossing ([] : List (Fin (0 + 1 - 1) × Bool))
    ([] : List (Fin (0 + 1 - 1) × Bool)) b
  -- the knots of the four model loops that start on the first block and on the second block
  obtain ⟨F, hFcl, hF⟩ := exists_isClosure_sumLoop w₁ w₂ b hR hcyc
    (strandPerm (sumWord w₁ w₂ b) a₂)
  obtain ⟨G, -, hG⟩ := exists_isClosure_sumLoop w₁ w₂ b hR hcyc
    (strandPerm (sumWord w₁ w₂ b) a₁)
  obtain ⟨F', hF'cl, hF'⟩ := exists_isClosure_sumLoop w₁ ([] : List (Fin (0 + 1 - 1) × Bool)) b
    hR0 hcyc' (strandPerm (sumWord w₁ ([] : List (Fin (0 + 1 - 1) × Bool)) b) a₂')
  obtain ⟨G', -, hG'⟩ := exists_isClosure_sumLoop w₁ ([] : List (Fin (0 + 1 - 1) × Bool)) b
    hR0 hcyc' (strandPerm (sumWord w₁ ([] : List (Fin (0 + 1 - 1) × Bool)) b) a₁')
  obtain ⟨F'', -, hF''⟩ := exists_isClosure_sumLoop ([] : List (Fin (0 + 1 - 1) × Bool)) w₂ b
    hR hcyc'' (strandPerm (sumWord ([] : List (Fin (0 + 1 - 1) × Bool)) w₂ b) a₂'')
  obtain ⟨G'', hG''cl, hG''⟩ := exists_isClosure_sumLoop ([] : List (Fin (0 + 1 - 1) × Bool)) w₂ b
    hR hcyc'' (strandPerm (sumWord ([] : List (Fin (0 + 1 - 1) × Bool)) w₂ b) a₁'')
  obtain ⟨F₀, hF₀cl, hF₀⟩ := exists_isClosure_sumLoop ([] : List (Fin (0 + 1 - 1) × Bool))
    ([] : List (Fin (0 + 1 - 1) × Bool)) b hR0 hcyc₀
    (strandPerm (sumWord ([] : List (Fin (0 + 1 - 1) × Bool))
      ([] : List (Fin (0 + 1 - 1) × Bool)) b) a₂₀)
  obtain ⟨G₀, hG₀cl, hG₀⟩ := exists_isClosure_sumLoop ([] : List (Fin (0 + 1 - 1) × Bool))
    ([] : List (Fin (0 + 1 - 1) × Bool)) b hR0 hcyc₀
    (strandPerm (sumWord ([] : List (Fin (0 + 1 - 1) × Bool))
      ([] : List (Fin (0 + 1 - 1) × Bool)) b) a₁₀)
  have hF₀u : F₀.IsotopicB unknot := Knot.Link.equivalent_iff_isotopic.1 (hF₀cl.equivalent hM₀)
  have hG₀u : G₀.IsotopicB unknot := Knot.Link.equivalent_iff_isotopic.1 (hG₀cl.equivalent hM₀)
  -- the sphere cuts the knot of both blocks into two types
  obtain ⟨j₁, hj₁N, hj₁⟩ := exists_pow_apply_eq_of_sameCycle
    (hcyc (strandPerm (sumWord w₁ w₂ b) a₂) a₁)
  rw [hper] at hj₁N
  obtain ⟨X, Y, hXY⟩ := (hc.isSumLoop hR).exists_splitsAlong hρ (hper _) hj₁ hj₁N hF
  -- the first type is the type of the first block
  obtain ⟨hj₁', hj₁N', Y', hXY'⟩ := hc.exists_splitsAlong_of_le hc' hR hR0 (hper _) (hper' _)
    (by omega) hj₁ hj₁N hF hF' hXY
  have hY'X := (hc'.isSumLoop hR0).splitsAlong_symm (hper' _) hj₁' hj₁N' hF' hG' hXY'
  obtain ⟨-, -, Z, hY'Z⟩ := hc'.exists_splitsAlong_of_lt hc₀ hR0 (hper' _) (hper₀ _) (by omega)
    (IsSumLoop.pow_apply_left (hper' _) hj₁'
      ((hc'.isSumLoop hR0).succ_lt_of_pow_apply_eq (hper' _) hj₁' hj₁N')) (by omega) hG' hG₀ hY'X
  have hY'u : Y'.IsotopicB unknot := ((hY'Z.isConnectedSum hS).isotopic_unknot hG₀u).1
  have hXK₁ : X.IsotopicB K₁ :=
    (isConnectedSum_unknot_right_iff.1 ((hXY'.isConnectedSum hS).congr (Link.IsotopicB.refl X)
      hY'u (Link.IsotopicB.refl F'))).trans
      (Knot.Link.equivalent_iff_isotopic.1 (hF'cl.equivalent hM'))
  -- the second type is the type of the second block
  have hj₂ := IsSumLoop.pow_apply_left (hper _) hj₁
    ((hc.isSumLoop hR).succ_lt_of_pow_apply_eq (hper _) hj₁ hj₁N)
  have hYX := (hc.isSumLoop hR).splitsAlong_symm (hper _) hj₁ hj₁N hF hG hXY
  obtain ⟨hj₂'', hj₂N'', X'', hYX''⟩ := hc.exists_splitsAlong_of_lt hc'' hR (hper _) (hper'' _)
    (by omega) hj₂ (by omega) hG hG'' hYX
  have hX''Y := (hc''.isSumLoop hR).symm.splitsAlong_symm (hper'' _) hj₂'' hj₂N'' hG'' hF'' hYX''
  obtain ⟨-, -, Z', hX''Z'⟩ := hc''.exists_splitsAlong_of_le hc₀ hR hR0 (hper'' _) (hper₀ _)
    (by omega) (IsSumLoop.pow_apply_left (hper'' _) hj₂''
      ((hc''.isSumLoop hR).symm.succ_lt_of_pow_apply_eq (hper'' _) hj₂'' hj₂N'')) (by omega)
    hF'' hF₀ hX''Y
  have hX''u : X''.IsotopicB unknot := ((hX''Z'.isConnectedSum hS).isotopic_unknot hF₀u).1
  have hYK₂ : Y.IsotopicB K₂ :=
    (isConnectedSum_unknot_right_iff.1 ((hYX''.isConnectedSum hS).congr (Link.IsotopicB.refl Y)
      hX''u (Link.IsotopicB.refl G''))).trans
      (Knot.Link.equivalent_iff_isotopic.1 (hG''cl.equivalent hM''))
  exact (hXY.isConnectedSum hS).congr hXK₁ hYK₂
    (Knot.Link.equivalent_iff_isotopic.1 (hFcl.equivalent hM))

end Braid

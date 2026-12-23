/-
Sums over all permutations in place of sums over shuffles.
-/
import Canon.Lemmas.FieldTheory.BV.Tensor
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Sums over all permutations

A sum over shuffles of a function invariant under block permutations is a multiple of its sum over
all permutations, which is easier to translate.  Permutations that put one place into the same
place differ by a permutation of the others, and a function of the side into which one place goes
has a sum that counts the sides.

## Main results

* `BVTheory.sum_shuffles_eq_inv_mul`
* `BVTheory.exists_blockPerm_of_apply_eq`
* `BVTheory.sum_perm_apply_side`
* `BVTheory.sum_antidiagonal_regroup`
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

namespace BVTheory

variable {k l m : ℕ}

/-- The sum over shuffles of a function invariant under block permutations. -/
theorem sum_shuffles_eq_inv_mul (f : Equiv.Perm (Fin (k + l)) → ℝ)
    (hf : ∀ σ τ ρ, f (blockPerm σ τ * ρ) = f ρ) :
    ∑ π ∈ shuffles k l, f π = ((k.factorial * l.factorial : ℕ) : ℝ)⁻¹ * ∑ ρ, f ρ := by
  rw [sum_perm_eq_smul_sum_shuffles f hf, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero k.factorial_ne_zero l.factorial_ne_zero)

/-- Sums over all permutations of equally many places agree. -/
theorem sum_perm_cast (h : k = l) (f : Equiv.Perm (Fin l) → ℝ) :
    ∑ θ, f θ = ∑ π, f ((finCongr h).permCongr π) :=
  (Equiv.sum_comp (finCongr h).permCongr f).symm

/-- A sum over all permutations is unchanged by a translation. -/
theorem sum_perm_mul_left (g : Equiv.Perm (Fin k)) (f : Equiv.Perm (Fin k) → ℝ) :
    ∑ θ, f (g * θ) = ∑ θ, f θ :=
  Equiv.sum_comp (Equiv.mulLeft g) f

/-- A permutation that fixes the first place permutes the others. -/
theorem exists_blockPerm_of_apply_eq_self {θ : Equiv.Perm (Fin (1 + l))}
    (hθ : θ (Fin.castAdd l 0) = Fin.castAdd l 0) :
    ∃ τ : Equiv.Perm (Fin l), θ = blockPerm 1 τ := by
  have hne : ∀ i : Fin l, ∃ j : Fin l, θ (Fin.natAdd 1 i) = Fin.natAdd 1 j := fun i => by
    refine ⟨⟨(θ (Fin.natAdd 1 i) : ℕ) - 1, ?_⟩, ?_⟩
    · have := (θ (Fin.natAdd 1 i)).2
      have := i.2
      omega
    · have h0 : (θ (Fin.natAdd 1 i) : ℕ) ≠ 0 := fun h0 => by
        have h := θ.injective ((Fin.ext (by simpa using h0)).trans hθ.symm :
          θ (Fin.natAdd 1 i) = θ (Fin.castAdd l 0))
        simp [Fin.ext_iff] at h
      exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  choose f hf using hne
  have hinj : Function.Injective f := fun i j hij =>
    Fin.natAdd_injective _ _ (θ.injective (by rw [hf, hf, hij]))
  refine ⟨Equiv.ofBijective f hinj.bijective_of_finite, Equiv.ext fun i =>
    Fin.addCases (fun a => ?_) (fun j => ?_) i⟩
  · rw [blockPerm_castAdd, Equiv.Perm.one_apply, Subsingleton.elim a 0, hθ]
  · rw [blockPerm_natAdd, hf]
    rfl

/-- Permutations that put the first place into the same place differ by a permutation of the
others. -/
theorem exists_blockPerm_of_apply_eq {ρ ρ' : Equiv.Perm (Fin (1 + l))}
    (h : ρ (Fin.castAdd l 0) = ρ' (Fin.castAdd l 0)) :
    ∃ τ : Equiv.Perm (Fin l), ρ' = ρ * blockPerm 1 τ := by
  obtain ⟨τ, hτ⟩ := exists_blockPerm_of_apply_eq_self (θ := ρ⁻¹ * ρ') (by
    rw [Equiv.Perm.mul_apply, ← h]; simp)
  exact ⟨τ, by rw [← hτ, mul_inv_cancel_left]⟩

/-- **A function of the side into which one place goes**: its sum over all permutations counts
the two sides. -/
theorem sum_perm_apply_side {a b : ℕ} (h : k = a + b) (p : Fin k) (x y : ℝ) :
    (k : ℝ) * ∑ ρ : Equiv.Perm (Fin k), (if (ρ p : ℕ) < a then x else y) =
      (k.factorial : ℝ) * ((a : ℝ) * x + (b : ℝ) * y) := by
  subst h
  let g : Fin (a + b) → ℝ := fun j => if (j : ℕ) < a then x else y
  have hind : ∀ q : Fin (a + b), ∑ ρ : Equiv.Perm (Fin (a + b)), g (ρ q) =
      ∑ ρ : Equiv.Perm (Fin (a + b)), g (ρ p) := fun q => by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap q p)) fun ρ => g (ρ p)]
    simp
  have hsum : ∑ j, g j = (a : ℝ) * x + (b : ℝ) * y := by
    simp [g, Fin.sum_univ_add]
  calc ((a + b : ℕ) : ℝ) * ∑ ρ : Equiv.Perm (Fin (a + b)), g (ρ p)
      = ∑ q : Fin (a + b), ∑ ρ : Equiv.Perm (Fin (a + b)), g (ρ q) := by
        rw [Finset.sum_congr rfl fun q _ => hind q]
        simp
    _ = ∑ ρ : Equiv.Perm (Fin (a + b)), ∑ j, g j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ρ _ => Equiv.sum_comp ρ g
    _ = _ := by rw [hsum]; simp [Fintype.card_perm, mul_add]

/-- Sums over splittings into three, grouped at the end or in front. -/
theorem sum_antidiagonal_regroup (m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2 =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂ h₁
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂ h₁
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨i, j⟩⟩ _
    rfl

end BVTheory

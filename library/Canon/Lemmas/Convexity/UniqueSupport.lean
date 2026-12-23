/-
Seminorms that are linear near a vector.
-/
import Canon.Lemmas.Convexity.IntegralSeminorm

/-!
# A seminorm that is linear along a vector has one supporting functional there

Let `p x = max |P x β|` over a finite set, and let `φ` be a vector.  If for every lattice vector
`z` some multiple `m • φ` has `p (m • φ + z) + p (m • φ - z) = 2 * m * p φ`, then either `p`
vanishes or exactly one functional supports `p` at `φ`, and `p` equals that functional on the
open cone where it exceeds the others.  This is the convexity step of Thurston's theorem that
fibred classes lie over top-dimensional faces.

## Main result

* `Seminorm.eq_zero_or_exists_linear_near`
-/

open scoped Pointwise

namespace Seminorm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {ι : Type*}
  [Fintype ι]

/-- If a maximum of absolute values of functionals is linear along `φ` in every lattice
direction, it is zero or coincides with one functional on an open cone around `φ`. -/
theorem eq_zero_or_exists_linear_near (b : Module.Basis ι ℝ V) (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    {B : Finset W} (hB : B.Nonempty) {p : Seminorm ℝ V}
    (hp : ∀ x, p x = B.sup' hB fun β ↦ |P x β|) {φ : V}
    (h : ∀ z ∈ Submodule.span ℤ (Set.range b),
      ∃ m : ℝ, 0 ≤ m ∧ p (m • φ + z) + p (m • φ - z) = 2 * m * p φ) :
    p = 0 ∨ 0 < p φ ∧ ∃ (ℓ : V →ₗ[ℝ] ℝ) (K : Finset (V →ₗ[ℝ] ℝ)), (∀ x, ℓ x ≤ p x) ∧
      ℓ φ = p φ ∧ (∀ k ∈ K, k φ < ℓ φ) ∧ ∀ x, (∀ k ∈ K, k x < ℓ x) → p x = ℓ x := by
  classical
  rcases (apply_nonneg p φ).eq_or_lt with h0 | hpos
  · refine Or.inl (eq_of_eqOn_span_int b fun z hz ↦ ?_)
    obtain ⟨m, -, hm⟩ := h z hz
    rw [← h0, mul_zero] at hm
    have hmφ : p (m • φ) = 0 := by rw [map_smul_eq_mul, ← h0, mul_zero]
    have h1 := map_add_le_add p (m • φ + z) (-(m • φ))
    rw [add_neg_cancel_comm, map_neg_eq_map, hmφ] at h1
    show p z = 0
    have := apply_nonneg p z
    have := apply_nonneg p (m • φ - z)
    linarith
  refine Or.inr ⟨hpos, ?_⟩
  set F : Finset (V →ₗ[ℝ] ℝ) := B.image (fun β ↦ P.flip β) ∪ B.image (fun β ↦ -P.flip β)
  have hle : ∀ k ∈ F, ∀ x, k x ≤ p x := by
    intro k hk x
    rw [hp]
    simp only [F, Finset.mem_union, Finset.mem_image] at hk
    rcases hk with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
    · exact (le_abs_self _).trans (Finset.le_sup' (fun β ↦ |P x β|) hβ)
    · exact (neg_le_abs (P x β)).trans (Finset.le_sup' (fun β ↦ |P x β|) hβ)
  have hmax : ∀ x, ∃ k ∈ F, k x = p x := by
    intro x
    obtain ⟨β, hβ, hβx⟩ := Finset.exists_mem_eq_sup' hB fun β ↦ |P x β|
    rcases abs_choice (P x β) with hc | hc
    · exact ⟨P.flip β, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hβ),
        by rw [hp, hβx, hc]; rfl⟩
    · exact ⟨-P.flip β, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hβ),
        by rw [hp, hβx, hc]; rfl⟩
  obtain ⟨ℓ, hℓ, hℓφ⟩ := hmax φ
  have huniq : ∀ k ∈ F, k φ = p φ → k = ℓ := by
    intro k hk hkφ
    refine b.ext fun i ↦ ?_
    obtain ⟨m, -, hm⟩ := h (b i) (Submodule.subset_span ⟨i, rfl⟩)
    have h1 := hle k hk (m • φ + b i)
    have h2 := hle ℓ hℓ (m • φ - b i)
    have h3 := hle ℓ hℓ (m • φ + b i)
    have h4 := hle k hk (m • φ - b i)
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hkφ, hℓφ] at h1 h2 h3 h4
    linarith
  refine ⟨ℓ, F.erase ℓ, hle ℓ hℓ, hℓφ, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Finset.mem_erase] at hk
    rw [hℓφ]
    exact (hle k hk.2 φ).lt_of_ne fun he ↦ hk.1 (huniq k hk.2 he)
  · obtain ⟨k, hk, hkx⟩ := hmax x
    rcases eq_or_ne k ℓ with rfl | hne
    · exact hkx.symm
    · exact absurd (hx k (Finset.mem_erase.2 ⟨hne, hk⟩)) (by rw [hkx]; exact not_lt.2 (hle ℓ hℓ x))

end Seminorm

/-
Rational cochains with integral coboundary: the cocycles of the Bockstein homomorphism.
-/
import Canon.Lemmas.AlgebraicTopology.CapCycle

/-!
# Rational cochains with integral coboundary

Let `γ` be a rational singular `k`-cochain whose coboundary is an integral cochain `α`.  Then
`α` is a cocycle, and the reduction of `γ` modulo `ℤ` is a cocycle with values in `ℚ/ℤ`: its
class is sent to the class of `α` by the Bockstein homomorphism.  A cocycle takes the same value
on two chains that differ by a boundary.

## Main results

* `AlgebraicTopology.mem_singularCocycles_of_singularCoboundary_eq`: `α` is a cocycle.
* `AlgebraicTopology.exists_singularCocycles_eq_coe`: the reduction of `γ` modulo `ℤ` is a
  cocycle.
* `AlgebraicTopology.linearCombination_eq_of_singularChainBoundary_eq_sub`: the value of a
  cocycle on homologous chains.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- An integral cochain that is the coboundary of a rational cochain is a cocycle. -/
theorem mem_singularCocycles_of_singularCoboundary_eq {k : ℕ} (α : singularCochain X ℤ (k + 1))
    (γ : singularCochain X ℚ k) (hγ : ∀ σ, singularCoboundary ℤ X ℚ k γ σ = (α σ : ℚ)) :
    α ∈ singularCocyclesB ℤ X ℤ (k + 1) := by
  rw [mem_singularCocycles]
  funext τ
  have h1 : singularCoboundary ℤ X ℚ (k + 1) (singularCoboundary ℤ X ℚ k γ) τ = 0 := by
    rw [singularCoboundary_singularCoboundary]
    rfl
  rw [singularCoboundary_apply] at h1 ⊢
  simp only [hγ] at h1
  have h2 : ((∑ i : Fin (k + 1 + 2), (-1 : ℤ) ^ (i : ℕ) • α
      ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) : ℤ) : ℚ) = 0 := by
    rw [← h1]
    simp only [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  exact_mod_cast h2

/-- The reduction modulo `ℤ` of a rational cochain with integral coboundary is a cocycle with
values in `ℚ/ℤ`. -/
theorem exists_singularCocycles_eq_coe {k : ℕ} (α : singularCochain X ℤ (k + 1))
    (γ : singularCochain X ℚ k) (hγ : ∀ σ, singularCoboundary ℤ X ℚ k γ σ = (α σ : ℚ)) :
    ∃ b : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) k,
      (b : singularCochain X (AddCircle (1 : ℚ)) k) =
        fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)) := by
  refine ⟨⟨fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)), ?_⟩, rfl⟩
  rw [mem_singularCocycles]
  funext ρ
  rw [singularCoboundary_apply]
  have h1 : ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((γ ((TopCat.toSSet.obj (TopCat.of X)).δ i ρ) : ℚ) : AddCircle (1 : ℚ)) =
      ((singularCoboundary ℤ X ℚ k γ ρ : ℚ) : AddCircle (1 : ℚ)) := by
    rw [singularCoboundary_apply]
    have h2 : ∀ x : ℚ, (x : AddCircle (1 : ℚ)) =
        QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) x := fun _ => rfl
    simp only [h2, ← map_zsmul, ← map_sum]
  rw [h1, hγ]
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨α ρ, by simp⟩

/-- A cocycle takes the same value on two chains that differ by a boundary. -/
theorem linearCombination_eq_of_singularChainBoundary_eq_sub {A : Type v} [AddCommGroup A]
    {n : ℕ} {φ : singularCochain X A n} (hφ : φ ∈ singularCocyclesB ℤ X A n)
    {μ μ' : singularChain X n} (w : singularChain X (n + 1))
    (hw : singularChainBoundary X (n + 1) w = μ' - μ) :
    Finsupp.linearCombination ℤ φ μ' = Finsupp.linearCombination ℤ φ μ := by
  have h1 := linearCombination_singularCoboundary_eq (R := ℤ) n φ w
  rw [mem_singularCocycles] at hφ
  rw [hφ, hw, map_sub] at h1
  have h2 : Finsupp.linearCombination ℤ (0 : singularCochain X A (n + 1)) w = 0 := by
    simp
  rw [h2] at h1
  exact sub_eq_zero.1 h1.symm

end AlgebraicTopology

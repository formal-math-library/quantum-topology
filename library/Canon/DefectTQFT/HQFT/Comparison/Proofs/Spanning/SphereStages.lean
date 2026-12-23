/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpherePatterns

/-!
# The sum of the twelve tetrahedra of a prism over a sphere splits

The prism over the boundary of a tetrahedron has the bottom vertices `0`, ..., `3`, the top
vertices `4`, ..., `7` and twelve tetrahedra.  With flat degrees, the sum over the ten edges and
twenty triangles inside of their weights is the weight of the tetrahedron `0123` times a sum that
sees the top only, the four tetrahedra over the top at the vertex `0`: three five-vertex
identities, two opposite pairs and one bubble.

## Main results

* `FieldTheoryResults.SurgeryHQFT.prismSum_eq`: the splitting.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- A sum of products of two sums, with the indices of the sums first. -/
theorem sum_sum_mul_sum {ι κ μ τ ν M : Type*} [CommSemiring M] (J : Finset ι) (X : ι → Finset κ)
    (Y : ι → Finset μ) (T : Finset τ) (S : Finset ν) (w : ι → M) (A : τ → M) (B : ν → M)
    (U : ι → κ → μ → τ → M) (V : ι → κ → μ → ν → M) :
    (∑ j ∈ J, w j * ∑ x ∈ X j, ∑ y ∈ Y j,
        (∑ t ∈ T, A t * U j x y t) * ∑ s ∈ S, V j x y s * B s) =
      ∑ t ∈ T, ∑ s ∈ S, A t * B s *
        ∑ j ∈ J, w j * ∑ x ∈ X j, ∑ y ∈ Y j, U j x y t * V j x y s := by
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Eq.trans (Finset.sum_congr rfl fun x _ =>
    Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun t _ => Finset.sum_comm)) <|
      Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ => Finset.sum_comm)) ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ => Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) (hγ : γ.IsGFusion k) (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  (σ : Bool) (P : Fin 8 → G) {a₀₁ a₀₂ a₀₃ a₁₂ a₁₃ a₂₃ b₄₅ b₄₆ b₄₇ b₅₆ b₅₇ b₆₇ : R.Label}

variable (h₀₁ : a₀₁.1 = P 1 * (P 0)⁻¹) (h₀₂ : a₀₂.1 = P 2 * (P 0)⁻¹) (h₀₃ : a₀₃.1 = P 3 * (P 0)⁻¹)
  (h₁₂ : a₁₂.1 = P 2 * (P 1)⁻¹) (h₁₃ : a₁₃.1 = P 3 * (P 1)⁻¹)
  (h₂₃ : a₂₃.1 = P 3 * (P 2)⁻¹) (h₅₇ : b₅₇.1 = P 7 * (P 5)⁻¹)
  {z₁₂₃ z₀₂₃ z₀₁₃ z₀₁₂ : ℕ}
  (hz : z₀₁₂ < R.rank a₁₂ a₀₂ a₀₁)

include hγ hD h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ h₅₇ hz in
/-- The six tetrahedra around the edge `17` are two. -/
theorem sum_around_oneSeven {l₀₅ l₀₇ l₂₅ l₂₇ : R.Label} (h₀₅ : l₀₅.1 = P 5 * (P 0)⁻¹)
    (h₀₇ : l₀₇.1 = P 7 * (P 0)⁻¹) (h₂₅ : l₂₅.1 = P 5 * (P 2)⁻¹) (h₂₇ : l₂₇.1 = P 7 * (P 2)⁻¹)
    {r₀₂₅ r₀₅₇ r₂₅₇ r₀₂₇ : ℕ}
    (hr : r₀₂₇ < R.rank l₂₇ l₀₇ a₀₂) :
    ∑ l₁₇ ∈ R.labelsOfDegree (P 7 * (P 1)⁻¹), R.weight l₁₇ *
      ∑ r₁₂₇ ∈ Finset.range (R.rank l₂₇ l₁₇ a₁₂), ∑ r₀₁₇ ∈ Finset.range (R.rank l₁₇ l₀₇ a₀₁),
        (∑ l₁₅ ∈ R.labelsOfDegree (P 5 * (P 1)⁻¹), R.weight l₁₅ *
          ∑ x ∈ Finset.range (R.rank b₅₇ l₁₇ l₁₅), ∑ y ∈ Finset.range (R.rank l₂₅ l₁₅ a₁₂),
            ∑ z ∈ Finset.range (R.rank l₁₅ l₀₅ a₀₁),
              signWeight R σ a₁₂ l₁₅ l₂₅ b₅₇ l₂₇ l₁₇ r₂₅₇ x r₁₂₇ y *
                signWeight R σ a₀₁ l₀₅ l₁₅ b₅₇ l₁₇ l₀₇ x r₀₅₇ r₀₁₇ z *
                  signWeight R σ a₀₁ a₀₂ a₁₂ l₂₅ l₁₅ l₀₅ y r₀₂₅ z z₀₁₂) *
        ∑ l₃₇ ∈ R.labelsOfDegree (P 7 * (P 3)⁻¹), R.weight l₃₇ *
          ∑ x ∈ Finset.range (R.rank l₃₇ l₂₇ a₂₃), ∑ y ∈ Finset.range (R.rank l₃₇ l₁₇ a₁₃),
            ∑ z ∈ Finset.range (R.rank l₃₇ l₀₇ a₀₃),
              signWeight R (!σ) a₁₂ a₁₃ a₂₃ l₃₇ l₂₇ l₁₇ x y r₁₂₇ z₁₂₃ *
                signWeight R σ a₀₂ a₀₃ a₂₃ l₃₇ l₂₇ l₀₇ x z r₀₂₇ z₀₂₃ *
                  signWeight R (!σ) a₀₁ a₀₃ a₁₃ l₃₇ l₁₇ l₀₇ y z r₀₁₇ z₀₁₃ =
      (R.weight a₀₂)⁻¹ * (signWeight R σ a₀₂ l₀₅ l₂₅ b₅₇ l₂₇ l₀₇ r₂₅₇ r₀₅₇ r₀₂₇ r₀₂₅ *
        signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ z₀₁₂) := by
  calc
    _ = ∑ l₁₇ ∈ R.labelsOfDegree (P 7 * (P 1)⁻¹), R.weight l₁₇ *
        ∑ r₁₂₇ ∈ Finset.range (R.rank l₂₇ l₁₇ a₁₂), ∑ r₀₁₇ ∈ Finset.range (R.rank l₁₇ l₀₇ a₀₁),
          (∑ t ∈ Finset.range (R.rank l₂₇ l₀₇ a₀₂),
            signWeight R σ a₀₂ l₀₅ l₂₅ b₅₇ l₂₇ l₀₇ r₂₅₇ r₀₅₇ t r₀₂₅ *
              signWeight R σ a₀₁ a₀₂ a₁₂ l₂₇ l₁₇ l₀₇ r₁₂₇ t r₀₁₇ z₀₁₂) *
          ∑ s ∈ Finset.range (R.rank a₁₂ a₀₂ a₀₁),
            signWeight R (!σ) a₀₁ a₀₂ a₁₂ l₂₇ l₁₇ l₀₇ r₁₂₇ r₀₂₇ r₀₁₇ s *
              signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ s := by
      refine Finset.sum_congr rfl fun l₁₇ hl => congrArg _ (Finset.sum_congr rfl fun r₁₂₇ _ =>
        Finset.sum_congr rfl fun r₀₁₇ _ => congrArg₂ (· * ·) ?_ ?_)
      · exact sum_three_around_middle R hγ hD σ ![P 0, P 1, P 2, P 5, P 7] h₀₁ h₀₂ h₀₅ h₀₇ h₁₂
          (R.mem_labelsOfDegree.1 hl) h₂₅ h₂₇ h₅₇ r₂₅₇ r₁₂₇ r₀₅₇ r₀₂₅ r₀₁₇ z₀₁₂
      · exact sum_three_around_last R hγ hD σ ![P 0, P 1, P 2, P 3, P 7] h₀₁ h₀₂ h₀₃ h₀₇ h₁₂
          (R.mem_labelsOfDegree.1 hl) h₂₃ h₂₇ h₁₃ r₁₂₇ z₁₂₃ r₀₂₇ z₀₂₃ r₀₁₇ z₀₁₃
    _ = ∑ t ∈ Finset.range (R.rank l₂₇ l₀₇ a₀₂), ∑ s ∈ Finset.range (R.rank a₁₂ a₀₂ a₀₁),
        (signWeight R σ a₀₂ l₀₅ l₂₅ b₅₇ l₂₇ l₀₇ r₂₅₇ r₀₅₇ t r₀₂₅ *
            signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ s) *
          ∑ l₁₇ ∈ R.labelsOfDegree (P 7 * (P 1)⁻¹), R.weight l₁₇ *
            ∑ r₁₂₇ ∈ Finset.range (R.rank l₂₇ l₁₇ a₁₂),
              ∑ r₀₁₇ ∈ Finset.range (R.rank l₁₇ l₀₇ a₀₁),
                signWeight R σ a₀₁ a₀₂ a₁₂ l₂₇ l₁₇ l₀₇ r₁₂₇ t r₀₁₇ z₀₁₂ *
                  signWeight R (!σ) a₀₁ a₀₂ a₁₂ l₂₇ l₁₇ l₀₇ r₁₂₇ r₀₂₇ r₀₁₇ s := by
      exact sum_sum_mul_sum _ _ _ _ _ _ _ _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single r₀₂₇ (fun t ht hne => ?_) fun h => absurd (Finset.mem_range.2 hr) h,
        Finset.sum_eq_single z₀₁₂ (fun s hs hne => ?_) fun h => absurd (Finset.mem_range.2 hz) h,
        sum_signWeight_mul_signWeight R hγ σ _ _ _ _ _ (by simp [h₁₂, h₂₇, mul_assoc]) hr hr hz hz,
        if_pos ⟨rfl, rfl⟩]
      · ring
      · rw [sum_signWeight_mul_signWeight R hγ σ _ _ _ _ _ (by simp [h₁₂, h₂₇, mul_assoc])
          hr hr hz (Finset.mem_range.1 hs), if_neg fun h => hne h.2.symm, mul_zero]
      · refine Finset.sum_eq_zero fun s hs => ?_
        rw [sum_signWeight_mul_signWeight R hγ σ _ _ _ _ _ (by simp [h₁₂, h₂₇, mul_assoc])
          (Finset.mem_range.1 ht) hr hz (Finset.mem_range.1 hs), if_neg fun h => hne h.1, mul_zero]

variable (h₅₆ : b₅₆.1 = P 6 * (P 5)⁻¹) (h₆₇ : b₆₇.1 = P 7 * (P 6)⁻¹) {u₅₆₇ : ℕ}

include hγ hD h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ h₅₇ hz h₅₆ h₆₇ in
/-- The nine tetrahedra off the top three at `04` are the bottom and one of the top. -/
theorem sum_around_twoFive {l₀₅ l₀₆ l₀₇ : R.Label} (h₀₅ : l₀₅.1 = P 5 * (P 0)⁻¹)
    (h₀₆ : l₀₆.1 = P 6 * (P 0)⁻¹) (h₀₇ : l₀₇.1 = P 7 * (P 0)⁻¹) {r₀₅₆ r₀₅₇ r₀₆₇ : ℕ}
    (hr : r₀₅₇ < R.rank b₅₇ l₀₇ l₀₅) :
    ∑ l₂₅ ∈ R.labelsOfDegree (P 5 * (P 2)⁻¹), R.weight l₂₅ *
      ∑ r₀₂₅ ∈ Finset.range (R.rank l₂₅ l₀₅ a₀₂),
        ∑ l₂₇ ∈ R.labelsOfDegree (P 7 * (P 2)⁻¹), R.weight l₂₇ *
          ∑ r₂₅₇ ∈ Finset.range (R.rank b₅₇ l₂₇ l₂₅), ∑ r₀₂₇ ∈ Finset.range (R.rank l₂₇ l₀₇ a₀₂),
            (∑ l₁₇ ∈ R.labelsOfDegree (P 7 * (P 1)⁻¹), R.weight l₁₇ *
              ∑ r₁₂₇ ∈ Finset.range (R.rank l₂₇ l₁₇ a₁₂),
                ∑ r₀₁₇ ∈ Finset.range (R.rank l₁₇ l₀₇ a₀₁),
                  (∑ l₁₅ ∈ R.labelsOfDegree (P 5 * (P 1)⁻¹), R.weight l₁₅ *
                    ∑ x ∈ Finset.range (R.rank b₅₇ l₁₇ l₁₅),
                      ∑ y ∈ Finset.range (R.rank l₂₅ l₁₅ a₁₂),
                        ∑ z ∈ Finset.range (R.rank l₁₅ l₀₅ a₀₁),
                          signWeight R σ a₁₂ l₁₅ l₂₅ b₅₇ l₂₇ l₁₇ r₂₅₇ x r₁₂₇ y *
                            signWeight R σ a₀₁ l₀₅ l₁₅ b₅₇ l₁₇ l₀₇ x r₀₅₇ r₀₁₇ z *
                              signWeight R σ a₀₁ a₀₂ a₁₂ l₂₅ l₁₅ l₀₅ y r₀₂₅ z z₀₁₂) *
                  ∑ l₃₇ ∈ R.labelsOfDegree (P 7 * (P 3)⁻¹), R.weight l₃₇ *
                    ∑ x ∈ Finset.range (R.rank l₃₇ l₂₇ a₂₃),
                      ∑ y ∈ Finset.range (R.rank l₃₇ l₁₇ a₁₃),
                        ∑ z ∈ Finset.range (R.rank l₃₇ l₀₇ a₀₃),
                          signWeight R (!σ) a₁₂ a₁₃ a₂₃ l₃₇ l₂₇ l₁₇ x y r₁₂₇ z₁₂₃ *
                            signWeight R σ a₀₂ a₀₃ a₂₃ l₃₇ l₂₇ l₀₇ x z r₀₂₇ z₀₂₃ *
                              signWeight R (!σ) a₀₁ a₀₃ a₁₃ l₃₇ l₁₇ l₀₇ y z r₀₁₇ z₀₁₃) *
            ∑ l₂₆ ∈ R.labelsOfDegree (P 6 * (P 2)⁻¹), R.weight l₂₆ *
              ∑ x ∈ Finset.range (R.rank b₆₇ l₂₇ l₂₆), ∑ y ∈ Finset.range (R.rank b₅₆ l₂₆ l₂₅),
                ∑ z ∈ Finset.range (R.rank l₂₆ l₀₆ a₀₂),
                  signWeight R (!σ) l₂₅ l₂₆ b₅₆ b₆₇ b₅₇ l₂₇ u₅₆₇ x r₂₅₇ y *
                    signWeight R (!σ) a₀₂ l₀₆ l₂₆ b₆₇ l₂₇ l₀₇ x r₀₆₇ r₀₂₇ z *
                      signWeight R (!σ) a₀₂ l₀₅ l₂₅ b₅₆ l₂₆ l₀₆ y r₀₅₆ z r₀₂₅ =
      signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ z₀₁₂ *
        signWeight R (!σ) l₀₅ l₀₆ b₅₆ b₆₇ b₅₇ l₀₇ u₅₆₇ r₀₆₇ r₀₅₇ r₀₅₆ := by
  have hw := fun j => weight_ne_zero R hγ j
  calc
    _ = ∑ l₂₅ ∈ R.labelsOfDegree (P 5 * (P 2)⁻¹), R.weight l₂₅ *
        ∑ r₀₂₅ ∈ Finset.range (R.rank l₂₅ l₀₅ a₀₂), ∑ q ∈ Finset.range (R.rank b₅₇ l₀₇ l₀₅),
          (R.weight a₀₂)⁻¹ * signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ z₀₁₂ *
              signWeight R (!σ) l₀₅ l₀₆ b₅₆ b₆₇ b₅₇ l₀₇ u₅₆₇ r₀₆₇ q r₀₅₆ *
            ∑ l₂₇ ∈ R.labelsOfDegree (P 7 * (P 2)⁻¹), R.weight l₂₇ *
              ∑ r₂₅₇ ∈ Finset.range (R.rank b₅₇ l₂₇ l₂₅),
                ∑ r₀₂₇ ∈ Finset.range (R.rank l₂₇ l₀₇ a₀₂),
                  signWeight R σ a₀₂ l₀₅ l₂₅ b₅₇ l₂₇ l₀₇ r₂₅₇ r₀₅₇ r₀₂₇ r₀₂₅ *
                    signWeight R (!σ) a₀₂ l₀₅ l₂₅ b₅₇ l₂₇ l₀₇ r₂₅₇ q r₀₂₇ r₀₂₅ := by
      refine Finset.sum_congr rfl fun l₂₅ h₂₅ => congrArg _ (Finset.sum_congr rfl fun r₀₂₅ _ => ?_)
      refine Eq.trans (Finset.sum_congr rfl fun l₂₇ h₂₇ => congrArg _ (Finset.sum_congr rfl
        fun r₂₅₇ _ => Finset.sum_congr rfl fun r₀₂₇ hr' => congrArg₂ (· * ·)
          (sum_around_oneSeven R hγ hD σ P h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ h₅₇ hz h₀₅ h₀₇
            (R.mem_labelsOfDegree.1 h₂₅) (R.mem_labelsOfDegree.1 h₂₇) (Finset.mem_range.1 hr'))
          (sum_three_around_middle R hγ hD (!σ) ![P 0, P 2, P 5, P 6, P 7] h₀₂ h₀₅ h₀₆ h₀₇
            (R.mem_labelsOfDegree.1 h₂₅) (R.mem_labelsOfDegree.1 h₂₇) h₅₆ h₅₇ h₆₇ u₅₆₇ r₂₅₇
            r₀₆₇ r₀₅₆ r₀₂₇ r₀₂₅))) ?_
      simp only [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => Eq.trans (Finset.sum_congr rfl fun x _ =>
        Finset.sum_comm) Finset.sum_comm) (Finset.sum_comm.trans ?_)
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ l₂₅ ∈ R.labelsOfDegree (P 5 * (P 2)⁻¹), R.weight l₂₅ *
        (R.rank l₂₅ l₀₅ a₀₂ : k) * ((R.weight a₀₂)⁻¹ * (R.weight l₀₅)⁻¹ *
          (signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ z₀₁₂ *
            signWeight R (!σ) l₀₅ l₀₆ b₅₆ b₆₇ b₅₇ l₀₇ u₅₆₇ r₀₆₇ r₀₅₇ r₀₅₆)) := by
      refine Finset.sum_congr rfl fun l₂₅ h₂₅ => ?_
      have hg : P 7 * (P 2)⁻¹ = b₅₇.1 * l₂₅.1 := by
        rw [h₅₇, R.mem_labelsOfDegree.1 h₂₅]
        group
      rw [mul_assoc]
      refine congrArg _ (Eq.trans (Finset.sum_congr rfl (g := fun _ =>
        (R.weight a₀₂)⁻¹ * signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ z₀₁₂ *
            signWeight R (!σ) l₀₅ l₀₆ b₅₆ b₆₇ b₅₇ l₀₇ u₅₆₇ r₀₆₇ r₀₅₇ r₀₅₆ * (R.weight l₀₅)⁻¹)
        fun r₀₂₅ h => ?_) ?_)
      · rw [Finset.sum_eq_single r₀₅₇ (fun q hq hne => ?_) fun h =>
          absurd (Finset.mem_range.2 hr) h,
          sum_signWeight_mul_signWeight R hγ σ _ _ _ _ _ hg hr hr (Finset.mem_range.1 h)
            (Finset.mem_range.1 h), if_pos ⟨rfl, rfl⟩]
        rw [sum_signWeight_mul_signWeight R hγ σ _ _ _ _ _ hg hr (Finset.mem_range.1 hq)
            (Finset.mem_range.1 h) (Finset.mem_range.1 h), if_neg fun h => hne h.1.symm, mul_zero]
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ = _ := by
      rw [← Finset.sum_mul,
        sum_weight_mul_rank R hγ l₀₅ a₀₂ (g := P 5 * (P 2)⁻¹) (by rw [h₀₅, h₀₂]; group)]
      field_simp [hw]

variable {u₄₅₆ u₄₅₇ u₄₆₇ : ℕ}

include hγ hD h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ h₅₇ hz h₅₆ h₆₇ in
/-- **The sum inside the prism splits**: the bottom tetrahedron and the top seen from `0`. -/
theorem prismSum_eq :
    ∑ l₀₄ ∈ R.labelsOfDegree (P 4 * (P 0)⁻¹), ∑ l₀₅ ∈ R.labelsOfDegree (P 5 * (P 0)⁻¹),
      ∑ l₀₆ ∈ R.labelsOfDegree (P 6 * (P 0)⁻¹), ∑ l₀₇ ∈ R.labelsOfDegree (P 7 * (P 0)⁻¹),
        R.weight l₀₄ * R.weight l₀₅ * R.weight l₀₆ * R.weight l₀₇ *
        ∑ r₀₄₅ ∈ Finset.range (R.rank b₄₅ l₀₅ l₀₄), ∑ r₀₄₆ ∈ Finset.range (R.rank b₄₆ l₀₆ l₀₄),
          ∑ r₀₄₇ ∈ Finset.range (R.rank b₄₇ l₀₇ l₀₄), ∑ r₀₅₆ ∈ Finset.range (R.rank b₅₆ l₀₆ l₀₅),
            ∑ r₀₅₇ ∈ Finset.range (R.rank b₅₇ l₀₇ l₀₅), ∑ r₀₆₇ ∈ Finset.range (R.rank b₆₇ l₀₇ l₀₆),
      (signWeight R σ l₀₄ l₀₅ b₄₅ b₅₆ b₄₆ l₀₆ u₄₅₆ r₀₅₆ r₀₄₆ r₀₄₅ *
        signWeight R σ l₀₄ l₀₆ b₄₆ b₆₇ b₄₇ l₀₇ u₄₆₇ r₀₆₇ r₀₄₇ r₀₄₆ *
        signWeight R (!σ) l₀₄ l₀₅ b₄₅ b₅₇ b₄₇ l₀₇ u₄₅₇ r₀₅₇ r₀₄₇ r₀₄₅) *
      ∑ l₂₅ ∈ R.labelsOfDegree (P 5 * (P 2)⁻¹), R.weight l₂₅ *
        ∑ r₀₂₅ ∈ Finset.range (R.rank l₂₅ l₀₅ a₀₂),
          ∑ l₂₇ ∈ R.labelsOfDegree (P 7 * (P 2)⁻¹), R.weight l₂₇ *
            ∑ r₂₅₇ ∈ Finset.range (R.rank b₅₇ l₂₇ l₂₅),
              ∑ r₀₂₇ ∈ Finset.range (R.rank l₂₇ l₀₇ a₀₂),
              (∑ l₁₇ ∈ R.labelsOfDegree (P 7 * (P 1)⁻¹), R.weight l₁₇ *
                ∑ r₁₂₇ ∈ Finset.range (R.rank l₂₇ l₁₇ a₁₂),
                  ∑ r₀₁₇ ∈ Finset.range (R.rank l₁₇ l₀₇ a₀₁),
                    (∑ l₁₅ ∈ R.labelsOfDegree (P 5 * (P 1)⁻¹), R.weight l₁₅ *
                      ∑ x ∈ Finset.range (R.rank b₅₇ l₁₇ l₁₅),
                        ∑ y ∈ Finset.range (R.rank l₂₅ l₁₅ a₁₂),
                          ∑ z ∈ Finset.range (R.rank l₁₅ l₀₅ a₀₁),
                            signWeight R σ a₁₂ l₁₅ l₂₅ b₅₇ l₂₇ l₁₇ r₂₅₇ x r₁₂₇ y *
                              signWeight R σ a₀₁ l₀₅ l₁₅ b₅₇ l₁₇ l₀₇ x r₀₅₇ r₀₁₇ z *
                                signWeight R σ a₀₁ a₀₂ a₁₂ l₂₅ l₁₅ l₀₅ y r₀₂₅ z z₀₁₂) *
                    ∑ l₃₇ ∈ R.labelsOfDegree (P 7 * (P 3)⁻¹), R.weight l₃₇ *
                      ∑ x ∈ Finset.range (R.rank l₃₇ l₂₇ a₂₃),
                        ∑ y ∈ Finset.range (R.rank l₃₇ l₁₇ a₁₃),
                          ∑ z ∈ Finset.range (R.rank l₃₇ l₀₇ a₀₃),
                            signWeight R (!σ) a₁₂ a₁₃ a₂₃ l₃₇ l₂₇ l₁₇ x y r₁₂₇ z₁₂₃ *
                              signWeight R σ a₀₂ a₀₃ a₂₃ l₃₇ l₂₇ l₀₇ x z r₀₂₇ z₀₂₃ *
                                signWeight R (!σ) a₀₁ a₀₃ a₁₃ l₃₇ l₁₇ l₀₇ y z r₀₁₇ z₀₁₃) *
              ∑ l₂₆ ∈ R.labelsOfDegree (P 6 * (P 2)⁻¹), R.weight l₂₆ *
                ∑ x ∈ Finset.range (R.rank b₆₇ l₂₇ l₂₆), ∑ y ∈ Finset.range (R.rank b₅₆ l₂₆ l₂₅),
                  ∑ z ∈ Finset.range (R.rank l₂₆ l₀₆ a₀₂),
                    signWeight R (!σ) l₂₅ l₂₆ b₅₆ b₆₇ b₅₇ l₂₇ u₅₆₇ x r₂₅₇ y *
                      signWeight R (!σ) a₀₂ l₀₆ l₂₆ b₆₇ l₂₇ l₀₇ x r₀₆₇ r₀₂₇ z *
                        signWeight R (!σ) a₀₂ l₀₅ l₂₅ b₅₆ l₂₆ l₀₆ y r₀₅₆ z r₀₂₅ =
    signWeight R σ a₀₁ a₀₂ a₁₂ a₂₃ a₁₃ a₀₃ z₁₂₃ z₀₂₃ z₀₁₃ z₀₁₂ *
      ∑ l₀₄ ∈ R.labelsOfDegree (P 4 * (P 0)⁻¹), ∑ l₀₅ ∈ R.labelsOfDegree (P 5 * (P 0)⁻¹),
      ∑ l₀₆ ∈ R.labelsOfDegree (P 6 * (P 0)⁻¹), ∑ l₀₇ ∈ R.labelsOfDegree (P 7 * (P 0)⁻¹),
        R.weight l₀₄ * R.weight l₀₅ * R.weight l₀₆ * R.weight l₀₇ *
        ∑ r₀₄₅ ∈ Finset.range (R.rank b₄₅ l₀₅ l₀₄), ∑ r₀₄₆ ∈ Finset.range (R.rank b₄₆ l₀₆ l₀₄),
          ∑ r₀₄₇ ∈ Finset.range (R.rank b₄₇ l₀₇ l₀₄), ∑ r₀₅₆ ∈ Finset.range (R.rank b₅₆ l₀₆ l₀₅),
            ∑ r₀₅₇ ∈ Finset.range (R.rank b₅₇ l₀₇ l₀₅), ∑ r₀₆₇ ∈ Finset.range (R.rank b₆₇ l₀₇ l₀₆),
      signWeight R σ l₀₄ l₀₅ b₄₅ b₅₆ b₄₆ l₀₆ u₄₅₆ r₀₅₆ r₀₄₆ r₀₄₅ *
        signWeight R σ l₀₄ l₀₆ b₄₆ b₆₇ b₄₇ l₀₇ u₄₆₇ r₀₆₇ r₀₄₇ r₀₄₆ *
        signWeight R (!σ) l₀₄ l₀₅ b₄₅ b₅₇ b₄₇ l₀₇ u₄₅₇ r₀₅₇ r₀₄₇ r₀₄₅ *
        signWeight R (!σ) l₀₅ l₀₆ b₅₆ b₆₇ b₅₇ l₀₇ u₅₆₇ r₀₆₇ r₀₅₇ r₀₅₆ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀₄ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀₅ h₀₅ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀₆ h₀₆ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀₇ h₀₇ => Eq.trans (congrArg _ ?_) (mul_left_comm _ _ _)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀₄₅ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀₄₆ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀₄₇ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀₅₆ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀₅₇ hr => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀₆₇ _ => ?_
  rw [sum_around_twoFive R hγ hD σ P h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ h₅₇ hz h₅₆ h₆₇
    (R.mem_labelsOfDegree.1 h₀₅) (R.mem_labelsOfDegree.1 h₀₆) (R.mem_labelsOfDegree.1 h₀₇)
    (Finset.mem_range.1 hr)]
  ring

end FieldTheoryResults.SurgeryHQFT

end

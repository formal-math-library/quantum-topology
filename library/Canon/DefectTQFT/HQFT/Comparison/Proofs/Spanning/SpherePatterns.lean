/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights

/-!
# Two identities of five vertices, written out

For labels of flat degrees on the ten edges of a simplex on five vertices: the facets that miss
`0`, `1`, `2`, around the edge `34`, and those that miss `0`, `2`, `4`, around the edge `13`, have
the sums of the two other facets, which share the triangle of these three vertices.

## Main results

* `FieldTheoryResults.SurgeryHQFT.sum_three_around_last`: the edge `34`.
* `FieldTheoryResults.SurgeryHQFT.sum_three_around_middle`: the edge `13`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum
open _root_.StateSum (sideSum sideEdges sideTriangles triangleVertex facetWeight)

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- A sum over families that are free at one more index. -/
theorem sum_piFinset_insert {ι J M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    {a : ι} {E : Finset ι} (ha : a ∉ E) (col : ι → Finset J) (b : ι → J) (F : (ι → J) → M) :
    ∑ l ∈ Fintype.piFinset (fun i => if i ∈ insert a E then col i else {b i}), F l =
      ∑ j ∈ col a, ∑ l ∈ Fintype.piFinset
        (fun i => if i ∈ E then col i else {Function.update b a j i}), F l := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun l _ => ⟨l a, l⟩) (fun p _ => p.2) (fun l hl => ?_) (fun p hp => ?_)
    (fun l _ => rfl) (fun p hp => ?_) fun l _ => rfl
  · simp only [Fintype.mem_piFinset, Finset.mem_sigma] at hl ⊢
    refine ⟨by simpa using hl a, fun i => ?_⟩
    rcases eq_or_ne i a with rfl | hi
    · simp [ha]
    · simpa [hi] using hl i
  · simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
    intro i
    rcases eq_or_ne i a with rfl | hi
    · have h := hp.2 i
      simp only [if_neg ha, Function.update_self, Finset.mem_singleton] at h
      simp [h, hp.1]
    · simpa [hi] using hp.2 i
  · simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp
    have h := hp.2 a
    simp only [if_neg ha, Function.update_self, Finset.mem_singleton] at h
    exact Sigma.ext h HEq.rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) (hγ : γ.IsGFusion k) (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  (σ : Bool) (e : Fin 5 → G)

/-- The labels of ten edges on the increasing pairs. -/
def pairLabels {J : Type*} (l₀₁ l₀₂ l₀₃ l₀₄ l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄ : J) (x : Fin 5 × Fin 5) : J :=
  ![![l₀₁, l₀₁, l₀₂, l₀₃, l₀₄], ![l₀₁, l₀₁, l₁₂, l₁₃, l₁₄], ![l₀₁, l₀₁, l₀₁, l₂₃, l₂₄],
    ![l₀₁, l₀₁, l₀₁, l₀₁, l₃₄], ![l₀₁, l₀₁, l₀₁, l₀₁, l₀₁]] x.1 x.2

variable {l₀₁ l₀₂ l₀₃ l₀₄ l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄ : R.Label}
  (h₀₁ : l₀₁.1 = e 1 * (e 0)⁻¹) (h₀₂ : l₀₂.1 = e 2 * (e 0)⁻¹) (h₀₃ : l₀₃.1 = e 3 * (e 0)⁻¹)
  (h₀₄ : l₀₄.1 = e 4 * (e 0)⁻¹) (h₁₂ : l₁₂.1 = e 2 * (e 1)⁻¹) (h₁₄ : l₁₄.1 = e 4 * (e 1)⁻¹)
  (h₂₃ : l₂₃.1 = e 3 * (e 2)⁻¹) (h₂₄ : l₂₄.1 = e 4 * (e 2)⁻¹)

include hγ hD h₀₁ h₀₂ h₀₃ h₀₄ h₁₂ h₁₄ h₂₃ h₂₄ in
/-- **The facets around the edge `34`.** -/
theorem sum_three_around_last (h₁₃ : l₁₃.1 = e 3 * (e 1)⁻¹) (u₀₃ u₀₄ u₁₃ u₁₄ u₂₃ u₂₄ : ℕ) :
    ∑ j ∈ R.labelsOfDegree (e 4 * (e 3)⁻¹), R.weight j *
      ∑ x ∈ Finset.range (R.rank j l₂₄ l₂₃), ∑ y ∈ Finset.range (R.rank j l₁₄ l₁₃),
        ∑ z ∈ Finset.range (R.rank j l₀₄ l₀₃),
          signWeight R (!σ) l₁₂ l₁₃ l₂₃ j l₂₄ l₁₄ x y u₀₃ u₀₄ *
            signWeight R σ l₀₂ l₀₃ l₂₃ j l₂₄ l₀₄ x z u₁₃ u₁₄ *
              signWeight R (!σ) l₀₁ l₀₃ l₁₃ j l₁₄ l₀₄ y z u₂₃ u₂₄ =
      ∑ t ∈ Finset.range (R.rank l₁₂ l₀₂ l₀₁),
        signWeight R (!σ) l₀₁ l₀₂ l₁₂ l₂₄ l₁₄ l₀₄ u₀₃ u₁₃ u₂₃ t *
          signWeight R σ l₀₁ l₀₂ l₁₂ l₂₃ l₁₃ l₀₃ u₀₄ u₁₄ u₂₄ t := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ j, j ∈ R.labelsOfDegree (e 4 * (e 3)⁻¹) :=
    ⟨⟨_, ⟨0, (R.isRepresentative _).nonempty⟩⟩, R.mem_labelsOfDegree.2 rfl⟩
  have key := R.isPatternIdentity hγ hD (P := {0, 1, 2}) (by simp) ⟨3, by decide⟩ σ
    (fun a b => e b * (e a)⁻¹) (pairLabels l₀₁ l₀₂ l₀₃ l₀₄ l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ i₀)
    (pairLabels 0 0 u₀₃ u₀₄ 0 u₁₃ u₁₄ u₂₃ u₂₄ 0) (fun a b c _ _ => by simp [mul_assoc])
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        simp_all [pairLabels, R.mem_labelsOfDegree])
  rw [sideSum, sideSum, show sideEdges ({0, 1, 2} : Finset (Fin 5)) = insert (3, 4) ∅ by decide,
    show sideTriangles ({0, 1, 2} : Finset (Fin 5)) =
      insert (0, 1) (insert (0, 2) (insert (1, 2) ∅)) by decide,
    show sideEdges ({0, 1, 2} : Finset (Fin 5))ᶜ = ∅ by decide,
    show sideTriangles ({0, 1, 2} : Finset (Fin 5))ᶜ = insert (3, 4) ∅ by decide,
    show ({0, 1, 2} : Finset (Fin 5))ᶜ = {3, 4} by decide] at key
  simp (disch := decide) only [sum_piFinset_insert, Finset.notMem_empty, if_false,
    Fintype.piFinset_singleton, Finset.sum_singleton] at key
  simp [pairLabels, facetWeight, triangleVertex, Fin.succAbove, Function.update,
    Nat.even_iff] at key
  cases σ <;> simpa [signWeight, mul_assoc] using key

include hγ hD h₀₁ h₀₂ h₀₃ h₀₄ h₁₂ h₁₄ h₂₃ h₂₄ in
/-- **The facets around the edge `13`.** -/
theorem sum_three_around_middle (h₃₄ : l₃₄.1 = e 4 * (e 3)⁻¹) (u₀₁ u₀₃ u₁₂ u₁₄ u₂₃ u₃₄ : ℕ) :
    ∑ j ∈ R.labelsOfDegree (e 3 * (e 1)⁻¹), R.weight j *
      ∑ x ∈ Finset.range (R.rank l₃₄ l₁₄ j), ∑ y ∈ Finset.range (R.rank l₂₃ j l₁₂),
        ∑ z ∈ Finset.range (R.rank j l₀₃ l₀₁),
          signWeight R σ l₁₂ j l₂₃ l₃₄ l₂₄ l₁₄ u₀₁ x u₀₃ y *
            signWeight R σ l₀₁ l₀₃ j l₃₄ l₁₄ l₀₄ x u₁₂ u₂₃ z *
              signWeight R σ l₀₁ l₀₂ l₁₂ l₂₃ j l₀₃ y u₁₄ z u₃₄ =
      ∑ t ∈ Finset.range (R.rank l₂₄ l₀₄ l₀₂),
        signWeight R σ l₀₂ l₀₃ l₂₃ l₃₄ l₂₄ l₀₄ u₀₁ u₁₂ t u₁₄ *
          signWeight R σ l₀₁ l₀₂ l₁₂ l₂₄ l₁₄ l₀₄ u₀₃ t u₂₃ u₃₄ := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ j, j ∈ R.labelsOfDegree (e 3 * (e 1)⁻¹) :=
    ⟨⟨_, ⟨0, (R.isRepresentative _).nonempty⟩⟩, R.mem_labelsOfDegree.2 rfl⟩
  have key := R.isPatternIdentity hγ hD (P := {0, 2, 4}) (by simp) ⟨3, by decide⟩ (!σ)
    (fun a b => e b * (e a)⁻¹) (pairLabels l₀₁ l₀₂ l₀₃ l₀₄ l₁₂ i₀ l₁₄ l₂₃ l₂₄ l₃₄)
    (pairLabels u₀₁ 0 u₀₃ 0 u₁₂ 0 u₁₄ u₂₃ 0 u₃₄) (fun a b c _ _ => by simp [mul_assoc])
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        simp_all [pairLabels, R.mem_labelsOfDegree])
  rw [sideSum, sideSum, show sideEdges ({0, 2, 4} : Finset (Fin 5)) = insert (1, 3) ∅ by decide,
    show sideTriangles ({0, 2, 4} : Finset (Fin 5)) =
      insert (0, 2) (insert (0, 4) (insert (2, 4) ∅)) by decide,
    show sideEdges ({0, 2, 4} : Finset (Fin 5))ᶜ = ∅ by decide,
    show sideTriangles ({0, 2, 4} : Finset (Fin 5))ᶜ = insert (1, 3) ∅ by decide,
    show ({0, 2, 4} : Finset (Fin 5))ᶜ = {1, 3} by decide] at key
  simp (disch := decide) only [sum_piFinset_insert, Finset.notMem_empty, if_false,
    Fintype.piFinset_singleton, Finset.sum_singleton] at key
  simp [pairLabels, facetWeight, triangleVertex, Fin.succAbove, Function.update,
    Nat.even_iff] at key
  cases σ <;> simpa [signWeight, mul_assoc] using key

end FieldTheoryResults.SurgeryHQFT

end

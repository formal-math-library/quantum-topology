/-
The cells of a subdivided target in the space of the target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCut
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.SegmentWalks
import Canon.Lemmas.LowDimensionalTopology.Tower.FaceCorners

/-!
# The cells of a subdivided target

A subdivision carries every tetrahedron into one tetrahedron, as the image of its centre lies in
one.  The images of its tetrahedra are cut out by boundedly many affine functions: so points of a
convex part of the target with the same signs lie in the image of one tetrahedron, and the
vertices over them make a face.

## Main results

* `LowDimensionalTopology.Tower.exists_member_of_image`: a tetrahedron goes into one tetrahedron.
* `LowDimensionalTopology.Tower.exists_cell_functions`: the affine functions.
-/

open Set Function NormalSurfaces Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {dY dZ : ℕ × List (List ℕ)} {R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}

/-- A linear map into the space takes a tetrahedron into one tetrahedron: that of the image of
its centre. -/
theorem exists_member_of_image (hR : R '' tetrahedraSpace dZ ⊆ tetrahedraSpace dY) {l : List ℕ}
    (hl : l ∈ dZ.2) (hne : ∃ i : Fin (dZ.1 + 1), (i : ℕ) ∈ l) :
    ∃ m ∈ dY.2, R '' faceSet dZ.1 l ⊆ faceSet dY.1 m := by
  classical
  set T : Finset (Fin (dZ.1 + 1)) := {i | (i : ℕ) ∈ l} with hT
  have hmemT : ∀ i, i ∈ T ↔ (i : ℕ) ∈ l := fun i => by simp [T]
  have hcard : (0 : ℝ) < T.card := by
    obtain ⟨i, hi⟩ := hne
    exact_mod_cast Finset.card_pos.2 ⟨i, (hmemT i).2 hi⟩
  set b : Fin (dZ.1 + 1) → ℝ := ∑ i ∈ T, (1 / (T.card : ℝ)) • Pi.single i 1 with hb
  have hbl : b ∈ faceSet dZ.1 l :=
    (convex_faceSet dZ.1 l).sum_mem (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcard.ne'])
      fun i hi => single_mem_faceSet ((hmemT i).1 hi)
  obtain ⟨m, hm, hbm⟩ := mem_space_iff_faceSet.1
    (hR (mem_image_of_mem R (faceSet_member_subset hl hbl)))
  refine ⟨m, hm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨_, -, h⟩ := mem_space_iff_faceSet.1
      (hR (mem_image_of_mem R (faceSet_member_subset hl hu)))
    exact h.1
  have hnn : ∀ i ∈ T, 0 ≤ R (Pi.single i 1) j := fun i hi => by
    obtain ⟨_, -, h⟩ := mem_space_iff_faceSet.1 (hR (mem_image_of_mem R
      (faceSet_member_subset hl (single_mem_faceSet ((hmemT i).1 hi)))))
    exact h.1.1 j
  have h0 : R b j = 0 := hbm.2 j hj
  simp only [hb, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [← Finset.mul_sum, mul_eq_zero, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
  have h0' := h0.resolve_left (by positivity)
  rw [pi_eq_sum_univ' u]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ T
  · rw [h0' i hi, mul_zero]
  · rw [(mem_faceSet.1 hu).2 i fun h => hi ((hmemT i).2 h), zero_mul]

/-- Points with the same signs satisfy the weak conditions of a convex combination. -/
theorem sign_of_centroid {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E →ᵃ[ℝ] ℝ) {a b c g : E}
    (hg : f g = (f a + f b + f c) / 3) (hab : 0 ≤ f a * f b) (hbc : 0 ≤ f b * f c)
    (hac : 0 ≤ f a * f c) :
    (0 ≤ f g → 0 ≤ f a ∧ 0 ≤ f b ∧ 0 ≤ f c) ∧ (f g = 0 → f a = 0 ∧ f b = 0 ∧ f c = 0) := by
  have key : 0 ≤ f g → 0 ≤ f a ∧ 0 ≤ f b ∧ 0 ≤ f c := fun h => by
    rw [hg] at h
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hn <;> rw [not_le] at hn <;> nlinarith
  refine ⟨key, fun h => ?_⟩
  obtain ⟨ha, hb, hc⟩ := key h.ge
  rw [hg] at h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The cells of a subdivision.**  There are boundedly many affine functions on the space of the
target such that three points of a convex part of it with the same signs lie in the image of one
tetrahedron. -/
theorem exists_cell_functions {s : ℕ} (hlab : dY.1 ≤ s) (hR : IsSubdividedTarget s dY dZ R) :
    ∃ (q : ℕ) (φ : Fin q → (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ), q ≤ 3 * (s + 2) ^ 2 ∧
      ∀ C ⊆ tetrahedraSpace dY, Convex ℝ C → ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
        SameSigns φ a b → SameSigns φ b c → SameSigns φ a c →
          ∃ l ∈ dZ.2, a ∈ R '' faceSet dZ.1 l ∧ b ∈ R '' faceSet dZ.1 l ∧
            c ∈ R '' faceSet dZ.1 l := by
  classical
  let lst : Fin (tetraList dZ).length → List ℕ := fun t => (tetraList dZ)[(t : ℕ)]
  have hlst : ∀ t, ∃ l ∈ dZ.2, faceSet dZ.1 (lst t) = faceSet dZ.1 l := fun t => by
    obtain ⟨l, hl, he⟩ := mem_tetraList.1 (List.getElem_mem t.isLt)
    exact ⟨l, hl, by rw [show lst t = sortLabels dZ.1 l from he.symm, faceSet_sortLabels]⟩
  have hinv : ∀ t, ∃ B : (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] (Fin (dZ.1 + 1) → ℝ),
      ∀ u ∈ faceSet dZ.1 (lst t), B (R u) = u := fun t => by
    obtain ⟨l, hl, he⟩ := hlst t
    rw [he]
    exact exists_affine_leftInverse (convex_faceSet dZ.1 l) R.toAffineMap
      (hR.injOn.mono (faceSet_member_subset hl))
  choose B hB using hinv
  let ι := Fin (tetraList dZ).length × (Fin (dZ.1 + 1) ⊕ (Unit ⊕ Fin (dY.1 + 1)))
  let ψ : ι → (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    match i.2 with
    | .inl a => (LinearMap.proj a : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (B i.1)
    | .inr (.inl _) => (∑ a, (LinearMap.proj a : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] ℝ)).toAffineMap.comp
        (B i.1) - AffineMap.const ℝ _ 1
    | .inr (.inr j) =>
        (LinearMap.proj j : (Fin (dY.1 + 1) → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp
          ((R.toAffineMap.comp (B i.1)) - AffineMap.id ℝ _)
  refine ⟨Fintype.card ι, fun i => ψ ((Fintype.equivFin ι).symm i), ?_, ?_⟩
  · simp only [ι, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    calc _ ≤ s * (s + 1 + (1 + (s + 1))) :=
          Nat.mul_le_mul hR.card_tetraList_le (by have := hR.card_label_le; omega)
      _ ≤ 3 * (s + 2) ^ 2 := by ring_nf; omega
  intro C hCY hC a ha b hb c hc hab hbc hac
  have hs : ∀ {x y : Fin (dY.1 + 1) → ℝ}, SameSigns (fun i => ψ ((Fintype.equivFin ι).symm i)) x y →
      ∀ i, 0 ≤ ψ i x * ψ i y := fun h i => by simpa using h ((Fintype.equivFin ι) i)
  set g := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c with hgd
  have hgC : g ∈ C := by
    have hmid : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ∈ C :=
      hC ha hb (by norm_num) (by norm_num) (by norm_num)
    convert hC hmid hc (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      (by norm_num) using 1
    rw [hgd]
    module
  obtain ⟨u, hu, hug⟩ := hR.image_eq.symm.subset (hCY hgC)
  obtain ⟨l₀, hl₀, hul⟩ := mem_space_iff_faceSet.1 hu
  obtain ⟨t, ht⟩ := List.getElem_of_mem (mem_tetraList.2 ⟨l₀, hl₀, rfl⟩)
  have htl : lst ⟨t, ht.1⟩ = sortLabels dZ.1 l₀ := ht.2
  rw [← faceSet_sortLabels, ← htl] at hul
  set τ : Fin (tetraList dZ).length := ⟨t, ht.1⟩
  have hBg : B τ g = u := by rw [← hug, hB τ u hul]
  have hval : ∀ i, ψ i g = (ψ i a + ψ i b + ψ i c) / 3 := fun i => by
    rw [(ψ i).decomp]
    simp only [hgd, Pi.add_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hsign := fun i => sign_of_centroid (ψ i) (hval i) (hs hab i) (hs hbc i) (hs hac i)
  have h₁ : ∀ p, 0 ≤ ψ (τ, .inl p) g := fun p => by
    simp only [ψ, AffineMap.coe_comp, LinearMap.coe_toAffineMap, comp_apply, LinearMap.proj_apply,
      hBg]
    exact hul.1.1 p
  have h₂ : ∀ p : Fin (dZ.1 + 1), (p : ℕ) ∉ lst τ → ψ (τ, .inl p) g = 0 := fun p hp => by
    simp only [ψ, AffineMap.coe_comp, LinearMap.coe_toAffineMap, comp_apply, LinearMap.proj_apply,
      hBg]
    exact (mem_faceSet.1 hul).2 p hp
  have h₃ : ψ (τ, .inr (.inl ())) g = 0 := by
    simp [ψ, hBg, hul.1.2]
  have h₄ : ∀ j, ψ (τ, .inr (.inr j)) g = 0 := fun j => by
    simp [ψ, hBg, hug]
  obtain ⟨l, hl, he⟩ := hlst τ
  have hin : ∀ x, (∀ p, 0 ≤ ψ (τ, .inl p) x) →
      (∀ p : Fin (dZ.1 + 1), (p : ℕ) ∉ lst τ → ψ (τ, .inl p) x = 0) →
      ψ (τ, .inr (.inl ())) x = 0 → (∀ j, ψ (τ, .inr (.inr j)) x = 0) →
      x ∈ R '' faceSet dZ.1 l := by
    intro x k₁ k₂ k₃ k₄
    refine ⟨B τ x, he ▸ mem_faceSet.2 ⟨⟨fun p => ?_, ?_⟩, fun p hp => ?_⟩, funext fun j => ?_⟩
    · simpa [ψ] using k₁ p
    · simpa [ψ, sub_eq_zero] using k₃
    · simpa [ψ] using k₂ p hp
    · simpa [ψ, sub_eq_zero] using k₄ j
  refine ⟨l, hl, hin a ?_ ?_ ?_ ?_, hin b ?_ ?_ ?_ ?_, hin c ?_ ?_ ?_ ?_⟩
  · exact fun p => ((hsign (τ, .inl p)).1 (h₁ p)).1
  · exact fun p hp => ((hsign (τ, .inl p)).2 (h₂ p hp)).1
  · exact ((hsign (τ, .inr (.inl ()))).2 h₃).1
  · exact fun j => ((hsign (τ, .inr (.inr j))).2 (h₄ j)).1
  · exact fun p => ((hsign (τ, .inl p)).1 (h₁ p)).2.1
  · exact fun p hp => ((hsign (τ, .inl p)).2 (h₂ p hp)).2.1
  · exact ((hsign (τ, .inr (.inl ()))).2 h₃).2.1
  · exact fun j => ((hsign (τ, .inr (.inr j))).2 (h₄ j)).2.1
  · exact fun p => ((hsign (τ, .inl p)).1 (h₁ p)).2.2
  · exact fun p hp => ((hsign (τ, .inl p)).2 (h₂ p hp)).2.2
  · exact ((hsign (τ, .inr (.inl ()))).2 h₃).2.2
  · exact fun j => ((hsign (τ, .inr (.inr j))).2 (h₄ j)).2.2

end LowDimensionalTopology.Tower

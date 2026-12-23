/-
A polyhedral seminorm ball has finitely many top-dimensional faces.
-/
import Canon.Lemmas.Convexity.TopFace

/-!
# Finitely many top-dimensional faces

When a seminorm is the largest absolute value of finitely many functionals, each of its
top-dimensional faces is cut out by one of these functionals or its negative.

## Main results

* `Seminorm.finite_setOf_isTopDimensionalFace`
* `Seminorm.IsTopDimensionalFace.exists_forall_add_mem`: the open cone over such a face is open.
-/

open Set

namespace Seminorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {p : Seminorm ℝ V}

/-- A vector in the open cone over a top-dimensional face can be moved a little along finitely many
vectors at once. -/
theorem IsTopDimensionalFace.exists_forall_add_mem {F : Set V} (h : p.IsTopDimensionalFace F)
    {ι : Type*} (S : Finset ι) (z : ι → V) {w : V} (hw : w ∈ openConeOver F) : ∃ ε : ℝ, 0 < ε ∧
      ∀ s : ι → ℝ, (∀ i ∈ S, |s i| ≤ ε) → w + ∑ i ∈ S, s i • z i ∈ openConeOver F := by
  classical
  obtain ⟨-, -, -, hcomb, -, hopen⟩ := h.exists_linear_on_openConeOver
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun s _ => by simpa using hw⟩
  | insert j S hj ih =>
    obtain ⟨ε, hε, hεw⟩ := ih
    obtain ⟨δ, hδ, hδw⟩ := hopen w hw (z j)
    refine ⟨min ε δ / 2, half_pos (lt_min hε hδ), fun s hs => ?_⟩
    have h2 : ∀ i ∈ insert j S, |2 * s i| ≤ min ε δ := fun i hi => by
      rw [abs_mul, abs_two]
      linarith [hs i hi]
    have key := hcomb _ (hδw (2 * s j) ((h2 j (Finset.mem_insert_self j S)).trans
      (min_le_right _ _))) _ (hεw (fun i => 2 * s i) fun i hi =>
        (h2 i (Finset.mem_insert_of_mem hi)).trans (min_le_left _ _)) (1 / 2) (1 / 2)
          one_half_pos one_half_pos
    convert key using 1
    rw [Finset.sum_insert hj, smul_add, smul_add, Finset.smul_sum]
    simp only [smul_smul, one_div, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
    module

/-- **A polyhedral ball has finitely many top-dimensional faces.** -/
theorem finite_setOf_isTopDimensionalFace {W : Type*} [AddCommGroup W] [Module ℝ W]
    (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {B : Finset W} (hB : B.Nonempty)
    (hp : ∀ x, p x = B.sup' hB fun β ↦ |P x β|) :
    {F | p.IsTopDimensionalFace F ∧ (openConeOver F).Nonempty}.Finite := by
  let face : (V →ₗ[ℝ] ℝ) → Set V := fun ℓ => p.closedBall 0 1 ∩ {v | ℓ v = 1}
  refine ((B.finite_toSet.image fun β => face (P.flip β)).union
    (B.finite_toSet.image fun β => face (-P.flip β))).subset fun F ⟨hF, w, hw⟩ => ?_
  obtain ⟨-, -, -, -, -, hopen⟩ := hF.exists_linear_on_openConeOver
  obtain ⟨-, ℓ, hball, hFℓ⟩ := hF.1
  have hℓ := le_of_forall_mem_closedBall_le_one hball
  have hval : ∀ u ∈ openConeOver F, p u = ℓ u := by
    rintro _ ⟨t, ht, u, hu, rfl⟩
    have huF : u ∈ F := @intrinsicInterior_subset ℝ V V _ _ _ (moduleTopology ℝ V) _ F u hu
    rw [hFℓ] at huF
    have h1 : p u = 1 := le_antisymm (p.mem_closedBall_zero.1 huF.1) (huF.2 ▸ hℓ u)
    rw [map_smul_eq_mul, map_smul, smul_eq_mul, h1, huF.2, Real.norm_of_nonneg ht.le]
  -- a functional below the seminorm that supports it at `w` is the functional of the face
  have huniq : ∀ k : V →ₗ[ℝ] ℝ, (∀ x, k x ≤ p x) → k w = p w → k = ℓ := fun k hk hkw => by
    refine LinearMap.ext fun z => ?_
    obtain ⟨ε, hε, hεw⟩ := hopen w hw z
    have h1 := (hk _).trans_eq (hval _ (hεw ε (abs_of_pos hε).le))
    have h2 := (hk _).trans_eq (hval _ (hεw (-ε) ((abs_neg ε).trans (abs_of_pos hε)).le))
    simp only [map_add, map_smul, smul_eq_mul, hkw, hval w hw] at h1 h2
    nlinarith
  obtain ⟨β, hβ, hβw⟩ := Finset.exists_mem_eq_sup' hB fun β ↦ |P w β|
  have hle : ∀ x, |P x β| ≤ p x := fun x => by
    rw [hp]
    exact Finset.le_sup' (fun β ↦ |P x β|) hβ
  rcases abs_choice (P w β) with hc | hc
  · exact Or.inl ⟨β, hβ, hFℓ ▸ congrArg face (huniq (P.flip β)
      (fun x => (le_abs_self _).trans (hle x)) (by rw [hp, hβw, hc]; rfl))⟩
  · exact Or.inr ⟨β, hβ, hFℓ ▸ congrArg face (huniq (-P.flip β)
      (fun x => (neg_le_abs _).trans (hle x)) (by rw [hp, hβw, hc]; rfl))⟩

end Seminorm

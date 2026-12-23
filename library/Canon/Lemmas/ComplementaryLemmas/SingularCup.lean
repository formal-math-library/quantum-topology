/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The cup product on singular simplices

Davis and Kirk (Section 3.4) define the front `p`-face of a singular simplex `σ` by
`(t₀, …, t_p) ↦ σ (t₀, …, t_p, 0, …, 0)` and its back `q`-face by
`(t₀, …, t_q) ↦ σ (0, …, 0, t₀, …, t_q)`.

## Main result

* `ComplementaryLemmas.SingularCup.cochainCup_ofMap`: in every pair of degrees, the cup product of
  singular cochains takes on `σ` the product of their values on these two faces.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace ComplementaryLemmas.SingularCup

universe u v v' v'' w

/-- A vertex map that is injective moves the barycentric coordinates along. -/
theorem map_apply_of_injective {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (t : stdSimplex ℝ (Fin m)) (i : Fin m) : stdSimplex.map f t (f i) = t i := by
  classical
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hf.eq_iff, Finset.filter_eq']

/-- The barycentric coordinates outside the image of a vertex map are zero. -/
theorem map_apply_of_notMem {m n : ℕ} {f : Fin m → Fin n} (t : stdSimplex ℝ (Fin m)) (j : Fin n)
    (hj : ∀ i, f i ≠ j) : stdSimplex.map f t j = 0 := by
  classical
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hj]

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The cup product of singular cochains in all degrees: the value on a singular simplex `σ` is the
product of the values on its front face `(t₀, …, t_p) ↦ σ (t₀, …, t_p, 0, …, 0)` and its back
face `(t₀, …, t_q) ↦ σ (0, …, 0, t₀, …, t_q)`. -/
theorem cochainCup_ofMap (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ)
    (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A)
    (ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B)
    (σ : C(stdSimplex ℝ (Fin (p + q + 1)), X))
    (front : C(stdSimplex ℝ (Fin (p + 1)), X)) (back : C(stdSimplex ℝ (Fin (q + 1)), X))
    (hfront : ∀ t s, (∀ i : Fin (p + 1), s (Fin.castLE (by omega) i) = t i) →
      (∀ j, p < j.val → s j = 0) → front t = σ s)
    (hback : ∀ t s, (∀ i : Fin (q + 1), s (Fin.natAdd p i) = t i) →
      (∀ j, j.val < p → s j = 0) → back t = σ s) :
    cochainCup m p q φ ψ (SingularSimplex.ofMap σ) =
      m (φ (SingularSimplex.ofMap front)) (ψ (SingularSimplex.ofMap back)) := by
  have hle : p + 1 ≤ p + q + 1 := by omega
  have hf : ∀ i : Fin (p + 1), (frontFace p (p + q)).toOrderHom i = Fin.castLE hle i :=
    fun i => Fin.ext (Nat.min_eq_left (by have := i.isLt; omega))
  have hb : ∀ i : Fin (q + 1), (backFace q (p + q)).toOrderHom i = Fin.natAdd p i :=
    fun i => Fin.ext (show p + q - (q - i.val) = p + i.val by have := i.isLt; omega)
  have h1 : front = σ.comp ⟨stdSimplex.map (frontFace p (p + q)).toOrderHom,
      stdSimplex.continuous_map _⟩ := by
    ext t
    refine hfront t _ (fun i => ?_) fun j hj => map_apply_of_notMem t j fun i h => ?_
    · rw [← hf i]
      refine map_apply_of_injective (fun a b h => ?_) t i
      rw [hf, hf] at h
      exact Fin.castLE_injective _ h
    · rw [hf] at h
      have := i.isLt
      rw [← h, Fin.val_castLE] at hj
      omega
  have h2 : back = σ.comp ⟨stdSimplex.map (backFace q (p + q)).toOrderHom,
      stdSimplex.continuous_map _⟩ := by
    ext t
    refine hback t _ (fun i => ?_) fun j hj => map_apply_of_notMem t j fun i h => ?_
    · rw [← hb i]
      refine map_apply_of_injective (fun a b h => ?_) t i
      rw [hb, hb] at h
      exact Fin.natAdd_injective _ _ h
    · rw [hb] at h
      rw [← h, Fin.val_natAdd] at hj
      omega
  rw [h1, h2]
  rfl

end ComplementaryLemmas.SingularCup

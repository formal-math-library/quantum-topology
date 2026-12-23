/-
Chains of matrix algebras with a finite group of automorphisms, and covariant representations.
-/
import Canon.Analysis.CStarAlgebra.Representation

/-!
# Matrix chains with a symmetry

The abstract setting of the equivariant homogeneity theorem: a C*-algebra is the closure of an
increasing sequence of matrix algebras, a finite group acts preserving each of them, and beyond
each of them there is room for projections that are almost orthogonal to their translates.

## Main definitions

* `CStarAlgebra.IsEquivariantMatrixChain`: such a chain.
* `CStarAlgebra.IsCovariantPair`: a representation with implementing unitaries of a given cocycle.
-/

open scoped InnerProductSpace

namespace CStarAlgebra

variable {B : Type*} [CStarAlgebra B] {G : Type*} [Group G]

/-- The subalgebras `C m` form a chain of matrix algebras with dense union, each preserved by the
action `β`, and in the commutant of each there are, for every `ε` and `k`, a projection whose
products with its translates have norm at most `ε` and `k` orthogonal subprojections of it that
annihilate no nonzero element of the algebra. -/
structure IsEquivariantMatrixChain (β : G → B ≃⋆ₐ[ℂ] B) (C : ℕ → StarSubalgebra ℂ B) : Prop where
  /-- The action multiplies. -/
  action_mul : ∀ g h b, β (g * h) b = β g (β h b)
  /-- The chain increases. -/
  mono : Monotone C
  /-- Its union is dense. -/
  dense : Dense (⋃ m, (C m : Set B))
  /-- Every member is preserved. -/
  invariant : ∀ g m, ∀ b ∈ C m, β g b ∈ C m
  /-- Every member is spanned by a system of matrix units. -/
  units : ∀ m, ∃ (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → B),
    (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ (∀ i j, star (e i j) = e j i) ∧
      ∑ i, e i i = 1 ∧ e 0 0 ≠ 0 ∧
      (∀ i j, e i j ∈ C m) ∧ ∀ b ∈ C m, b ∈ Submodule.span ℂ (Set.range (Function.uncurry e))
  /-- There is room beyond every member. -/
  tail : ∀ m, ∀ ε > (0 : ℝ), ∀ k, ∃ (p : B) (r : Fin k → B),
    (∀ b ∈ C m, Commute b p ∧ ∀ i, Commute b (r i)) ∧ IsStarProjection p ∧
      (∀ g, g ≠ 1 → ‖p * β g p‖ ≤ ε) ∧ (∀ i, IsStarProjection (r i) ∧ p * r i = r i) ∧
      (Pairwise fun i j => r i * r j = 0) ∧ ∀ i, ∀ b ∈ C m, b ≠ 0 → r i * b ≠ 0

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The unitaries `u` implement the action `β` in the representation `ρ` and multiply up to the
cocycle `c`. -/
structure IsCovariantPair (β : G → B ≃⋆ₐ[ℂ] B) (c : G → G → ℂ) (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (u : G → unitary (K →L[ℂ] K)) : Prop where
  /-- The unitaries implement the action. -/
  implements : ∀ g b, ρ (β g b) = (u g : K →L[ℂ] K) * ρ b * star (u g : K →L[ℂ] K)
  /-- They multiply up to the cocycle. -/
  mul : ∀ g h, (u g : K →L[ℂ] K) * u h = c g h • (u (g * h) : K →L[ℂ] K)
  /-- The cocycle has modulus one. -/
  norm_cocycle : ∀ g h, ‖c g h‖ = 1

namespace IsEquivariantMatrixChain

variable {β : G → B ≃⋆ₐ[ℂ] B} {C : ℕ → StarSubalgebra ℂ B}

/-- The neutral element acts trivially. -/
theorem action_one (hC : IsEquivariantMatrixChain β C) (b : B) : β 1 b = b :=
  EquivLike.injective (β 1) (by rw [← hC.action_mul, one_mul])

/-- The inverse element acts inversely. -/
theorem action_inv (hC : IsEquivariantMatrixChain β C) (g : G) (b : B) : β g (β g⁻¹ b) = b := by
  rw [← hC.action_mul, mul_inv_cancel, hC.action_one]

/-- Every element is within any distance of the members beyond some index. -/
theorem exists_norm_sub_lt (hC : IsEquivariantMatrixChain β C) (b : B) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ M, m ≤ M ∧ ∃ x ∈ C M, ‖b - x‖ < ε := by
  obtain ⟨x, hxU, hbx⟩ := Metric.mem_closure_iff.1 (hC.dense b) ε hε
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hxU
  exact ⟨max m k, le_max_left _ _, x, hC.mono (le_max_right _ _) hk, by rwa [← dist_eq_norm]⟩

end IsEquivariantMatrixChain

namespace IsCovariantPair

variable {β : G → B ≃⋆ₐ[ℂ] B} {c : G → G → ℂ} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}
  {u : G → unitary (K →L[ℂ] K)}

omit [Group G] in
/-- An implementing unitary undoes its adjoint. -/
theorem apply_star_apply (g : G) (v : K) :
    (u g : K →L[ℂ] K) (star (u g : K →L[ℂ] K) v) = v :=
  DFunLike.congr_fun (Unitary.mul_star_self_of_mem (u g).2) v

omit [Group G] in
/-- The adjoint of an implementing unitary undoes it. -/
theorem star_apply_apply (g : G) (v : K) :
    star (u g : K →L[ℂ] K) ((u g : K →L[ℂ] K) v) = v :=
  DFunLike.congr_fun (Unitary.star_mul_self_of_mem (u g).2) v

/-- An implementing unitary carries `ρ b` to `ρ (β g b)`. -/
theorem apply_rep (h : IsCovariantPair β c ρ u) (g : G) (b : B) (v : K) :
    (u g : K →L[ℂ] K) (ρ b v) = ρ (β g b) ((u g : K →L[ℂ] K) v) := by
  rw [h.implements, mul_apply_eq_comp, mul_apply_eq_comp, star_apply_apply]

/-- The unitaries multiply on vectors. -/
theorem apply_apply (h : IsCovariantPair β c ρ u) (g k : G) (v : K) :
    (u g : K →L[ℂ] K) ((u k : K →L[ℂ] K) v) = c g k • (u (g * k) : K →L[ℂ] K) v := by
  have := DFunLike.congr_fun (h.mul g k) v
  simpa using this

/-- A fixed element of the algebra commutes with the unitaries. -/
theorem apply_rep_of_fixed (h : IsCovariantPair β c ρ u) (g : G) {b : B} (hb : β g b = b) (v : K) :
    (u g : K →L[ℂ] K) (ρ b v) = ρ b ((u g : K →L[ℂ] K) v) := by
  rw [h.apply_rep, hb]

end IsCovariantPair

end CStarAlgebra

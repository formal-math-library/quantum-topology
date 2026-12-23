/-
The algebra that removes the boundary degeneration term from the square of a minus differential.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The square of a differential that is a multiple of the identity up to degenerations

Over a commutative ring of characteristic two let `δ` be an endomorphism of the free module on a
finite set of generators.  In a Floer complex the only possible term of `δ² x` not coming from an
end of broken pairs is `u x` for a scalar `u` given by the boundary degenerations.  The trace of
`δ²` vanishes because the broken pairs cancel by swapping, so a scalar independent of `x` vanishes
when the number of generators is odd.

## Main results

* `FloerAnalysis.comp_apply_single`: the entries of a composite.
* `FloerAnalysis.sum_entry_comp_self_eq_zero`: the trace of `δ²` vanishes when the diagonal of `δ`
  does.
* `FloerAnalysis.comp_self_eq_zero_of_diagonal`: `δ² x = u x` for all generators, an odd number of
  generators and vanishing diagonal give `δ² = 0`.
* `FloerAnalysis.scalar_eq_of_commute`: scalars squares intertwined by a map agree along each
  non-zero entry of the map.
-/

namespace FloerAnalysis

variable {R : Type*} [CommRing R] {G G' G'' : Type*}

/-- The entry of a composite of linear maps of free modules is the sum of the products of the
entries. -/
theorem comp_apply_single [Fintype G'] (f : (G →₀ R) →ₗ[R] (G' →₀ R))
    (g : (G' →₀ R) →ₗ[R] (G'' →₀ R)) (x : G) (z : G'') :
    g (f (Finsupp.single x 1)) z =
      ∑ y, f (Finsupp.single x 1) y * g (Finsupp.single y 1) z := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single (f (Finsupp.single x 1))]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- In characteristic two the products `A x y * A y x` of a matrix with zero diagonal cancel in
pairs. -/
theorem sum_mul_swap_eq_zero [CharP R 2] [Fintype G] (A : G → G → R) (hdiag : ∀ x, A x x = 0) :
    ∑ x, ∑ y, A x y * A y x = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp h => hp ?_)
    (fun _ _ => by simp) (fun _ _ => rfl)
  · simp only [mul_comm (A p.2 p.1)]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨x, y⟩ := p
    simp only [Prod.mk.injEq] at h
    simp [h.1, hdiag]

/-- The trace of the square of an endomorphism with zero diagonal vanishes in characteristic
two. -/
theorem sum_entry_comp_self_eq_zero [CharP R 2] [Fintype G] (δ : (G →₀ R) →ₗ[R] (G →₀ R))
    (hdiag : ∀ x, δ (Finsupp.single x 1) x = 0) :
    ∑ x, δ (δ (Finsupp.single x 1)) x = 0 := by
  simp only [comp_apply_single δ δ]
  exact sum_mul_swap_eq_zero (fun x y => δ (Finsupp.single x 1) y) hdiag

/-- An endomorphism with zero diagonal on an odd number of generators, whose square multiplies
every generator by the same scalar, squares to zero in characteristic two. -/
theorem comp_self_eq_zero_of_diagonal [CharP R 2] [Fintype G] (δ : (G →₀ R) →ₗ[R] (G →₀ R))
    (u : R) (hodd : Odd (Fintype.card G)) (hdiag : ∀ x, δ (Finsupp.single x 1) x = 0)
    (hsq : ∀ x, δ (δ (Finsupp.single x 1)) = Finsupp.single x u) :
    δ.comp δ = 0 := by
  have htrace := sum_entry_comp_self_eq_zero δ hdiag
  simp only [hsq, Finsupp.single_eq_same, Finset.sum_const, Finset.card_univ] at htrace
  obtain ⟨k, hk⟩ := hodd
  have hu : u = 0 := by
    simpa [nsmul_eq_mul, hk, CharTwo.two_eq_zero] using htrace
  refine Finsupp.lhom_ext fun x r => ?_
  rw [LinearMap.comp_apply, ← Finsupp.smul_single_one, map_smul, map_smul, hsq, hu]
  simp

/-- If a linear map intertwines two endomorphisms whose squares are diagonal, then the two
diagonal scalars agree along each non-zero entry of the map. -/
theorem scalar_eq_of_commute [IsDomain R] [Fintype G] [Fintype G']
    (δ : (G →₀ R) →ₗ[R] (G →₀ R)) (δ' : (G' →₀ R) →ₗ[R] (G' →₀ R))
    (f : (G →₀ R) →ₗ[R] (G' →₀ R)) (u : G → R) (u' : G' → R)
    (hf : f.comp δ = δ'.comp f) (hsq : ∀ x, δ (δ (Finsupp.single x 1)) = Finsupp.single x (u x))
    (hsq' : ∀ y, δ' (δ' (Finsupp.single y 1)) = Finsupp.single y (u' y))
    {x : G} {y : G'} (hxy : f (Finsupp.single x 1) y ≠ 0) : u x = u' y := by
  classical
  have hsquare : f (δ (δ (Finsupp.single x 1))) = δ' (δ' (f (Finsupp.single x 1))) := by
    rw [← LinearMap.comp_apply f δ, hf, LinearMap.comp_apply, ← LinearMap.comp_apply f δ, hf,
      LinearMap.comp_apply]
  have hl : f (δ (δ (Finsupp.single x 1))) y = u x * f (Finsupp.single x 1) y := by
    rw [hsq, ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hr : δ' (δ' (f (Finsupp.single x 1))) y = f (Finsupp.single x 1) y * u' y := by
    have h := comp_apply_single f (δ'.comp δ') x y
    simp only [LinearMap.comp_apply, hsq', Finsupp.single_apply] at h
    simpa using h
  rw [hsquare, hr, mul_comm] at hl
  exact mul_right_cancel₀ hxy hl.symm

/-- An endomorphism all of whose non-zero entries lower an integer grading by an odd number has
zero diagonal. -/
theorem diagonal_eq_zero_of_odd_degree (δ : (G →₀ R) →ₗ[R] (G →₀ R)) (M : G → ℤ)
    (hodd : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → Odd (M x - M y)) (x : G) :
    δ (Finsupp.single x 1) x = 0 := by
  by_contra h
  obtain ⟨k, hk⟩ := hodd x x h
  omega

end FloerAnalysis

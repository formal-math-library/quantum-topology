import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Determinant of an operator that is scalar on the summands of a decomposition

Let `V` be a vector space over a field `k` that is presented as a finite direct sum of
finite-dimensional spaces `W a` by projections `P a : V → W a` and inclusions `Q a : W a → V`.
If an endomorphism `L` of `V` multiplies the image of each `Q a` by a scalar `c a`, then
`det L = ∏ a, c a ^ dim (W a)`, and `dim V = ∑ a, dim (W a)`.

These are the linear-algebra facts behind the determinant computation in the proof of the
Anderson–Moore–Vafa equation (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1).
-/

namespace AndersonMooreVafa

open Module

variable {k : Type*} [Field k] {J : Type*} [Fintype J]

section Pi

variable {W : J → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module k (W a)]
  [∀ a, Module.Finite k (W a)]

/-- The map on a finite product of finite-dimensional spaces that multiplies the `a`-th
coordinate by the scalar `c a` has determinant `∏ a, c a ^ dim (W a)`. -/
theorem det_pi_smul_proj (c : J → k) :
    LinearMap.det (LinearMap.pi fun a => c a • LinearMap.proj a : (∀ a, W a) →ₗ[k] ∀ a, W a)
      = ∏ a, c a ^ finrank k (W a) := by
  classical
  let b : ∀ a, Basis (Fin (finrank k (W a))) k (W a) := fun a => Module.finBasis k (W a)
  let B : Basis (Σ a, Fin (finrank k (W a))) k (∀ a, W a) := Pi.basis b
  have hB : ∀ x, (LinearMap.pi fun a => c a • LinearMap.proj a : (∀ a, W a) →ₗ[k] ∀ a, W a) (B x)
      = c x.1 • B x := by
    rintro ⟨a, i⟩
    funext a'
    simp only [B, Pi.basis_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Pi.smul_apply]
    by_cases h : a' = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hmat : LinearMap.toMatrix B B
      (LinearMap.pi fun a => c a • LinearMap.proj a : (∀ a, W a) →ₗ[k] ∀ a, W a)
        = Matrix.diagonal fun x => c x.1 := by
    ext x y
    rw [LinearMap.toMatrix_apply, hB, map_smul, Finsupp.smul_apply, Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix B, hmat, Matrix.det_diagonal, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp

end Pi

section Decomposition

variable {V : Type*} [AddCommGroup V] [Module k V]
  {W : J → Type*} [∀ a, AddCommGroup (W a)] [∀ a, Module k (W a)]

/-- A family of projections `P a` and inclusions `Q a` with `P a ∘ Q a = id`, `P b ∘ Q a = 0`
for `a ≠ b` and `∑ a, Q a ∘ P a = id` identifies `V` with the product of the `W a`. -/
noncomputable def decompositionEquiv (P : ∀ a, V →ₗ[k] W a) (Q : ∀ a, W a →ₗ[k] V)
    (hPQ : ∀ a, P a ∘ₗ Q a = LinearMap.id) (hPQ' : ∀ a b, a ≠ b → P b ∘ₗ Q a = 0)
    (hQP : ∑ a, Q a ∘ₗ P a = LinearMap.id) : V ≃ₗ[k] ∀ a, W a :=
  LinearEquiv.ofLinearMap (LinearMap.pi P) (∑ a, Q a ∘ₗ LinearMap.proj a)
    (by
      classical
      refine LinearMap.ext fun w => funext fun b => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply, LinearMap.id_coe,
        id_eq, LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.proj_apply]
      rw [Finset.sum_eq_single b]
      · exact LinearMap.congr_fun (hPQ b) (w b)
      · intro a _ hab
        exact LinearMap.congr_fun (hPQ' a b hab) (w a)
      · intro h; exact absurd (Finset.mem_univ b) h)
    (by
      ext v
      simpa using LinearMap.congr_fun hQP v)

/-- If `V` is a finite direct sum of the spaces `W a` (given by projections and inclusions),
then `dim V = ∑ a, dim (W a)`. -/
theorem finrank_eq_sum_of_decomposition [∀ a, Module.Finite k (W a)]
    (P : ∀ a, V →ₗ[k] W a) (Q : ∀ a, W a →ₗ[k] V)
    (hPQ : ∀ a, P a ∘ₗ Q a = LinearMap.id) (hPQ' : ∀ a b, a ≠ b → P b ∘ₗ Q a = 0)
    (hQP : ∑ a, Q a ∘ₗ P a = LinearMap.id) :
    finrank k V = ∑ a, finrank k (W a) := by
  rw [(decompositionEquiv P Q hPQ hPQ' hQP).finrank_eq, Module.finrank_pi_fintype]

/-- If `V` is a finite direct sum of finite-dimensional spaces `W a` (given by projections
`P a` and inclusions `Q a`) and `L` multiplies the image of each `Q a` by the scalar `c a`,
then `det L = ∏ a, c a ^ dim (W a)`. -/
theorem det_eq_prod_pow_of_decomposition [∀ a, Module.Finite k (W a)]
    (P : ∀ a, V →ₗ[k] W a) (Q : ∀ a, W a →ₗ[k] V)
    (hPQ : ∀ a, P a ∘ₗ Q a = LinearMap.id) (hPQ' : ∀ a b, a ≠ b → P b ∘ₗ Q a = 0)
    (hQP : ∑ a, Q a ∘ₗ P a = LinearMap.id)
    (L : V →ₗ[k] V) (c : J → k) (hL : ∀ a, L ∘ₗ Q a = c a • Q a) :
    LinearMap.det L = ∏ a, c a ^ finrank k (W a) := by
  classical
  set e := decompositionEquiv P Q hPQ hPQ' hQP with he
  rw [← det_pi_smul_proj (W := W) c, ← LinearMap.det_conj L e]
  congr 1
  refine LinearMap.ext fun w => funext fun b => ?_
  have hsymm : (e.symm : (∀ a, W a) →ₗ[k] V) = ∑ a, Q a ∘ₗ LinearMap.proj a := rfl
  have hcoe : (e : V →ₗ[k] ∀ a, W a) = LinearMap.pi P := rfl
  simp only [LinearMap.coe_comp, Function.comp_apply, hsymm, hcoe, LinearMap.pi_apply,
    LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.proj_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single b]
  · have h1 : L (Q b (w b)) = c b • Q b (w b) := LinearMap.congr_fun (hL b) (w b)
    rw [h1, map_smul]
    congr 1
    exact LinearMap.congr_fun (hPQ b) (w b)
  · intro a _ hab
    have h1 : L (Q a (w a)) = c a • Q a (w a) := LinearMap.congr_fun (hL a) (w a)
    rw [h1, map_smul]
    have h2 : P b (Q a (w a)) = 0 := LinearMap.congr_fun (hPQ' a b hab) (w a)
    rw [h2, smul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

end Decomposition

end AndersonMooreVafa

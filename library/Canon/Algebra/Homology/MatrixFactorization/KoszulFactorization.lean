import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensor products of duplexes and Koszul factorizations

For a commutative ring `R`, the tensor product over `R` of an `(R, w₁)`-duplex and an
`(R, w₂)`-duplex is an `(R, w₁ + w₂)`-duplex, with the Koszul sign rule. Iterating it from left to
right gives the tensor product of finitely many duplexes (`Duplex.iteratedTensor`) and, applied to
the rank-one factorizations `{aᵢ, bᵢ}`, the Koszul factorization `{a, b}` of a pair of sequences
(`Duplex.koszulFactorization`).
-/

universe v u

open TensorProduct

namespace Duplex

variable {R : Type u} [CommRing R]

/-- The factorization `{a, b}` of `w = a b`: both modules are `R`, the map `M⁰ → M¹` is
multiplication by `a` and the map `M¹ → M⁰` is multiplication by `b`. -/
def rankOne (a b : R) {w : R} (hw : a * b = w) : Duplex.{u} R w where
  X₀ := ModuleCat.of R R
  X₁ := ModuleCat.of R R
  d₀ := a • LinearMap.id
  d₁ := b • LinearMap.id
  d₁_comp_d₀ := LinearMap.ext fun x => show b • a • x = w • x by rw [smul_smul, mul_comm, hw]
  d₀_comp_d₁ := LinearMap.ext fun x => show a • b • x = w • x by rw [smul_smul, hw]

/-- The tensor product `M ⊗ N` over `R` of an `(R, w₁)`-duplex and an `(R, w₂)`-duplex, a duplex
with potential `w₁ + w₂`: `(M ⊗ N)⁰ = M⁰ ⊗ N⁰ ⊕ M¹ ⊗ N¹`, `(M ⊗ N)¹ = M⁰ ⊗ N¹ ⊕ M¹ ⊗ N⁰` and
`d (x ⊗ y) = d x ⊗ y + (-1)ⁱ x ⊗ d y` for `x ∈ Mⁱ`. -/
def tensorProduct {w₁ w₂ w : R} (M : Duplex.{v} R w₁) (N : Duplex.{v} R w₂) (hw : w₁ + w₂ = w) :
    Duplex.{v} R w where
  X₀ := ModuleCat.of R ((M.X₀ ⊗[R] N.X₀) × (M.X₁ ⊗[R] N.X₁))
  X₁ := ModuleCat.of R ((M.X₀ ⊗[R] N.X₁) × (M.X₁ ⊗[R] N.X₀))
  d₀ := ((map .id N.d₀).coprod (map M.d₁ .id)).prod
    ((map M.d₀ .id).coprod (-map (LinearMap.id (M := M.X₁)) N.d₁))
  d₁ := ((map .id N.d₁).coprod (map M.d₁ .id)).prod
    ((map M.d₀ .id).coprod (-map (LinearMap.id (M := M.X₁)) N.d₀))
  d₁_comp_d₀ := by
    subst hw
    have hM (x : M.X₀) : M.d₁ (M.d₀ x) = w₁ • x := LinearMap.congr_fun M.d₁_comp_d₀ x
    have hN (x : N.X₀) : N.d₁ (N.d₀ x) = w₂ • x := LinearMap.congr_fun N.d₁_comp_d₀ x
    have hM' (x : M.X₁) : M.d₀ (M.d₁ x) = w₁ • x := LinearMap.congr_fun M.d₀_comp_d₁ x
    have hN' (x : N.X₁) : N.d₀ (N.d₁ x) = w₂ • x := LinearMap.congr_fun N.d₀_comp_d₁ x
    refine LinearMap.prod_ext (TensorProduct.ext' fun x y => ?_) (TensorProduct.ext' fun x y => ?_)
    · apply Prod.ext <;> simp [hM, hN, tmul_smul, smul_tmul', add_smul, add_comm]
    · apply Prod.ext <;> simp [hM', hN', tmul_smul, smul_tmul', add_smul]
  d₀_comp_d₁ := by
    subst hw
    have hM (x : M.X₀) : M.d₁ (M.d₀ x) = w₁ • x := LinearMap.congr_fun M.d₁_comp_d₀ x
    have hN (x : N.X₀) : N.d₁ (N.d₀ x) = w₂ • x := LinearMap.congr_fun N.d₁_comp_d₀ x
    have hM' (x : M.X₁) : M.d₀ (M.d₁ x) = w₁ • x := LinearMap.congr_fun M.d₀_comp_d₁ x
    have hN' (x : N.X₁) : N.d₀ (N.d₁ x) = w₂ • x := LinearMap.congr_fun N.d₀_comp_d₁ x
    refine LinearMap.prod_ext (TensorProduct.ext' fun x y => ?_) (TensorProduct.ext' fun x y => ?_)
    · apply Prod.ext <;> simp [hM, hN', tmul_smul, smul_tmul', add_smul, add_comm]
    · apply Prod.ext <;> simp [hM', hN, tmul_smul, smul_tmul', add_smul]

/-- The tensor product `M₀ ⊗ M₁ ⊗ ⋯ ⊗ M_m` over `R` of finitely many duplexes, `Mᵢ` with potential
`wᵢ`: a duplex whose potential is the sum of the `wᵢ`, so a 2-periodic complex when they add up to
`0`. It is the iterated tensor product `(⋯(M₀ ⊗ M₁) ⊗ ⋯) ⊗ M_m`: its two modules are the sums of
the `M₀^{ε₀} ⊗ ⋯ ⊗ M_m^{ε_m}` with `ε₀ + ⋯ + ε_m` even, respectively odd, and the differential is
`d (x₀ ⊗ ⋯ ⊗ x_m) = ∑ᵢ (-1)^{|x₀| + ⋯ + |xᵢ₋₁|} x₀ ⊗ ⋯ ⊗ d xᵢ ⊗ ⋯ ⊗ x_m`.

Wider than the source, which takes factorizations (both modules free) and potentials adding up
to `0`: here the `Mᵢ` are any duplexes, and the sum of the potentials is any `w'`.
See more: standard textbooks -/
def iteratedTensor : (m : ℕ) → (w : Fin (m + 1) → R) → (∀ i, Duplex.{v} R (w i)) → (w' : R) →
    ∑ i, w i = w' → Duplex.{v} R w'
  | 0, w, M, w', hw =>
    ⟨(M 0).X₀, (M 0).X₁, (M 0).d₀, (M 0).d₁,
      by rw [(M 0).d₁_comp_d₀, ← hw, Fin.sum_univ_one],
      by rw [(M 0).d₀_comp_d₁, ← hw, Fin.sum_univ_one]⟩
  | m + 1, w, M, _, hw =>
    tensorProduct (iteratedTensor m (fun i => w i.castSucc) (fun i => M i.castSucc) _ rfl)
      (M (Fin.last _)) ((Fin.sum_univ_castSucc w).symm.trans hw)

/-- The Koszul factorization `{a, b}` of a pair of sequences `a = (a₁, …, a_m)`,
`b = (b₁, …, b_m)` of elements of `R`, a factorization of `w = ∑ᵢ aᵢ bᵢ`: the iterated tensor
product `(⋯({a₁, b₁} ⊗ {a₂, b₂}) ⊗ ⋯) ⊗ {a_m, b_m}` of the rank-one factorizations
`{aᵢ, bᵢ} = (R --aᵢ--> R --bᵢ--> R)`. For `m = 0` it is `R → 0 → R` and for `m = 1` it is
`{a₁, b₁}`.

Convention: the tensor product of duplexes is the `ℤ/2`-graded one, with
`d (x ⊗ y) = d x ⊗ y + (-1)ⁱ x ⊗ d y` for `x` of degree `i`, bracketed from left to right.
Wider than the source, where `R` is Noetherian: here `R` is any commutative ring.
See more: khovanov-rozansky-matrix-factorizations-i p.14
See more: khovanov-rozansky-matrix-factorizations-i p.15 -/
def koszulFactorization : (m : ℕ) → (a b : Fin m → R) → Duplex.{u} R (∑ i, a i * b i)
  | 0, _, _ =>
    ⟨ModuleCat.of R R, ModuleCat.of R PUnit, 0, 0,
      by rw [LinearMap.comp_zero, Fin.sum_univ_zero, zero_smul],
      by rw [LinearMap.comp_zero, Fin.sum_univ_zero, zero_smul]⟩
  | 1, a, b => rankOne (a 0) (b 0) (Fin.sum_univ_one fun i => a i * b i).symm
  | m + 2, a, b =>
    tensorProduct (koszulFactorization (m + 1) (fun i => a i.castSucc) (fun i => b i.castSucc))
      (rankOne (a (Fin.last _)) (b (Fin.last _)) rfl)
      (Fin.sum_univ_castSucc fun i => a i * b i).symm

end Duplex

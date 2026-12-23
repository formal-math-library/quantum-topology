/-
The equation of the core on the stabiliser of the surface word.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.LinearAlgebra.MeyerTransvection
import Canon.Surface.MeyerCocycle.Proofs.Signature

/-!
# The equation of the core

Meyer's signature of the symplectic action and the cocycle `ω(k α⁻¹, k β)` of the crossed
homomorphism on the stabiliser of the surface word, and the functions whose coboundary is
`ω(k α⁻¹, k β) + r τ(α, β)`.

## Main results

* `FiniteTypeFoundations.MoritaCore.sigma_cocycle`, `pairCocycle_cocycle`: both are cocycles.
* `FiniteTypeFoundations.MoritaCore.IsCoreFun.apply_prod`: the value at a product.
* `FiniteTypeFoundations.MoritaCore.IsCoreFun.apply_conj`: the value at a conjugate of a
  transvection.
-/

open Matrix LinearMap.BilinForm

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

variable (g) in
/-- The action over the real numbers. -/
def realHom : wordStabilizer g →* GL (Fin g ⊕ Fin g) ℝ :=
  MonoidHom.toHomUnits (((Int.castRingHom ℝ).mapMatrix.toMonoidHom.comp classHom).comp
    (wordStabilizer g).subtype)

/-- The matrix of the real action. -/
theorem coe_realHom (α : wordStabilizer g) :
    (realHom g α : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) =
      (classMatrix (α : Aut g)).map (Int.castRingHom ℝ) := rfl

variable (g) in
/-- The real action as linear automorphisms. -/
def realEquiv : wordStabilizer g →* ((Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] (Fin g ⊕ Fin g → ℝ)) :=
  (Matrix.linearEquivHom _).comp (realHom g)

/-- The real action preserves the form. -/
theorem realEquiv_isometry (α : wordStabilizer g) (v w : Fin g ⊕ Fin g → ℝ) :
    Matrix.meyerSymplecticForm (Fin g) (realEquiv g α v) (realEquiv g α w) =
      Matrix.meyerSymplecticForm (Fin g) v w := by
  have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
  have h := congrArg (Int.castRingHom ℝ).mapMatrix
    (SymplecticGroup.mem_iff'.1 (classMatrix_mem_symplecticGroup α))
  rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.transpose_map, hJ] at h
  simp only [realEquiv, MonoidHom.comp_apply, Matrix.linearEquivHom_apply, coe_realHom]
  exact Matrix.meyerSymplecticForm_mulVec h v w

/-- Meyer's signature of the actions. -/
def sigma (α β : wordStabilizer g) : ℤ :=
  meyerFormSig (Matrix.meyerSymplecticForm (Fin g)) (realEquiv g α) (realEquiv g β)

/-- Meyer's signature is a cocycle. -/
theorem sigma_cocycle (α β γ : wordStabilizer g) :
    sigma α β + sigma (α * β) γ = sigma α (β * γ) + sigma β γ := by
  simp only [sigma, map_mul]
  exact meyerFormSig_cocycle Matrix.meyerSymplecticForm_isAlt
    Matrix.meyerSymplecticForm_nondegenerate (realEquiv_isometry α) (realEquiv_isometry β)
    (realEquiv_isometry γ)

/-- Meyer's signature against an inverse. -/
theorem sigma_inv_right (α : wordStabilizer g) : sigma α α⁻¹ = 0 := by
  rw [sigma, map_inv]
  exact meyerFormSig_inv Matrix.meyerSymplecticForm_isAlt Matrix.meyerSymplecticForm_nondegenerate
    (realEquiv_isometry α)

/-- The real action of an element trivial on the classes. -/
theorem realEquiv_eq_one {α : wordStabilizer g} (h : classMatrix (α : Aut g) = 1) :
    realEquiv g α = 1 := by
  refine LinearEquiv.ext fun v => ?_
  simp [realEquiv, coe_realHom, h]

/-- Meyer's signature vanishes when the first element is trivial on the classes. -/
theorem sigma_eq_zero_left {α : wordStabilizer g} (h : classMatrix (α : Aut g) = 1)
    (β : wordStabilizer g) : sigma α β = 0 := by
  rw [sigma, realEquiv_eq_one h, meyerFormSig_one_left]

/-- Meyer's signature vanishes when the second element is trivial on the classes. -/
theorem sigma_eq_zero_right {β : wordStabilizer g} (h : classMatrix (β : Aut g) = 1)
    (α : wordStabilizer g) : sigma α β = 0 := by
  rw [sigma, realEquiv_eq_one h]
  exact meyerFormSig_one_right Matrix.meyerSymplecticForm_isAlt
    Matrix.meyerSymplecticForm_nondegenerate (realEquiv_isometry α)

/-- The cocycle of the crossed homomorphism. -/
def pairCocycle (α β : wordStabilizer g) : ℤ :=
  omega (crossed (α : Aut g)⁻¹) (crossed (β : Aut g))

/-- The cocycle in the crossed vectors of the element and of the product. -/
theorem pairCocycle_eq (α β : wordStabilizer g) : pairCocycle α β =
    -omega (crossed (α : Aut g)) (crossed ((α * β : wordStabilizer g) : Aut g)) := by
  have h : classMatrix (α : Aut g) *ᵥ crossed (α : Aut g)⁻¹ = -crossed (α : Aut g) := by
    have := crossed_mul α α⁻¹
    rw [mul_inv_cancel, Subgroup.coe_one, crossed_one] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  rw [crossed_mul, map_add, omega_self, zero_add, pairCocycle,
    ← omega_mulVec α (crossed (α : Aut g)⁻¹), h, map_neg, LinearMap.neg_apply]

/-- The cocycle of the crossed homomorphism is a cocycle. -/
theorem pairCocycle_cocycle (α β γ : wordStabilizer g) :
    pairCocycle β γ + pairCocycle α (β * γ) = pairCocycle (α * β) γ + pairCocycle α β := by
  have h1 := omega_mulVec α (crossed (β : Aut g)) (crossed ((β * γ : wordStabilizer g) : Aut g))
  have eP := crossed_mul α β
  have eR := crossed_mul α (β * γ)
  rw [← mul_assoc] at eR
  simp only [pairCocycle_eq, ← mul_assoc, eP, eR, ← h1, map_add, LinearMap.add_apply, omega_self,
    omega_swap (classMatrix (α : Aut g) *ᵥ crossed (β : Aut g)) (crossed (α : Aut g))]
  ring

/-- The function `d` has coboundary `ω(k α⁻¹, k β) + r τ(α, β)`. -/
def IsCoreFun (r : ℚ) (d : wordStabilizer g → ℚ) : Prop :=
  ∀ α β, d α + d β - d (α * β) = (pairCocycle α β : ℚ) + r * sigma α β

/-- The sum of a function of two variables over the prefixes of a list. -/
def prefixSum {E : Type*} [Monoid E] (F : E → E → ℤ) : E → List E → ℤ
  | _, [] => 0
  | p, a :: l => F p a + prefixSum F (p * a) l

namespace IsCoreFun

variable {r : ℚ} {d : wordStabilizer g → ℚ}

/-- The value at the unit. -/
theorem apply_one (hd : IsCoreFun r d) : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul, pairCocycle_eq, sigma_eq_zero_left (by simp)] at h
  simpa using h

/-- The value at an inverse. -/
theorem apply_inv (hd : IsCoreFun r d) (α : wordStabilizer g) : d α⁻¹ = -d α := by
  have h := hd α α⁻¹
  rw [mul_inv_cancel, hd.apply_one, pairCocycle_eq, mul_inv_cancel, sigma_inv_right] at h
  simp at h
  linarith

/-- The value at a product. -/
theorem apply_prod (hd : IsCoreFun r d) : ∀ (p : wordStabilizer g) (l : List (wordStabilizer g)),
    d (p * l.prod) = d p + (l.map d).sum - prefixSum pairCocycle p l - r * prefixSum sigma p l
  | p, [] => by simp [prefixSum]
  | p, a :: l => by
    have h := hd p a
    rw [List.prod_cons, ← mul_assoc, apply_prod hd (p * a) l, prefixSum, prefixSum, List.map_cons,
      List.sum_cons]
    push_cast
    linear_combination -h

/-- The value at a conjugate of a transvection. -/
theorem apply_conj (hd : IsCoreFun r d) {a : wordStabilizer g} {s : ℝ}
    {v : Fin g ⊕ Fin g → ℝ} (hs : s * s = 1)
    (ha : ∀ x, realEquiv g a x = x + (s * Matrix.meyerSymplecticForm (Fin g) x v) • v)
    (q : wordStabilizer g) :
    d (q * a * q⁻¹) = d a - (prefixSum pairCocycle q [a, q⁻¹] : ℚ) := by
  have h := hd.apply_prod q [a, q⁻¹]
  have hσ : sigma q a + sigma (q * a) q⁻¹ = 0 := by
    have h1 := sigma_cocycle (q * a) q⁻¹ q
    have h2 : sigma (q * a * q⁻¹) q = sigma q a := by
      simp only [sigma, map_mul, map_inv]
      exact meyerFormSig_conj_transvection Matrix.meyerSymplecticForm_isAlt
        Matrix.meyerSymplecticForm_nondegenerate (realEquiv_isometry q) ha hs
    have h3 : sigma q⁻¹ q = 0 := by simpa using sigma_inv_right q⁻¹
    rw [inv_mul_cancel, sigma_eq_zero_right (β := (1 : wordStabilizer g)) (by simp), h2, h3] at h1
    omega
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hd.apply_inv, prefixSum, add_zero, ← mul_assoc] at h ⊢
  rw [hσ] at h
  simpa using h

end IsCoreFun

end FiniteTypeFoundations.MoritaCore

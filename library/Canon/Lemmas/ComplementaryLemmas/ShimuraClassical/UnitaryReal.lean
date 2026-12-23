import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.RealPlaces
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.Unitary

/-!
# The real points of a unitary similitude group

Let `A` be a rational algebra with involution over a totally real number field `F₀` and let
`A ⊗ ℝ = ∏ᵥ M_{rᵥ+sᵥ}(ℂ)` be an isomorphism over `F₀` that carries the involution to the adjoints of
`I_{rᵥ,sᵥ}`. Then the group of unitary similitudes of `A` is over the real numbers the product of
the groups `GU(rᵥ, sᵥ)`, and it has the homomorphism `h` with `h(z) = diag(z I_r, z̄ I_s)` at the
places where `rᵥ sᵥ ≠ 0`.
-/

open TensorProduct CategoryTheory Matrix ShimuraDatum

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

section Splitting

variable {F₀ A : Type} [Field F₀] [NumberField F₀] [NumberField.IsTotallyReal F₀] [Ring A]
  [StarRing A] [Algebra F₀ A] [Algebra ℚ A] {r s : (F₀ →+* ℝ) → ℕ}
  (φ : A ⊗[ℚ] ℝ ≃ₐ[ℚ] ∀ v, Matrix (Fin (r v) ⊕ Fin (s v)) (Fin (r v) ⊕ Fin (s v)) ℂ)

omit [StarRing A] in
/-- An isomorphism that is `v` on `F₀` at every place is given on `F₀ ⊗ ℝ` by `realPlaces`. -/
theorem splitting_baseTensor (h1 : ∀ x t v, φ (algebraMap F₀ A x ⊗ₜ t) v = (v x * t) • 1)
    (c : F₀ ⊗[ℚ] ℝ) (v : F₀ →+* ℝ) : φ (baseTensor F₀ A ℝ c) v = realPlaces F₀ ℝ c v • 1 := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, zero_smul]
  | tmul x t => rw [baseTensor_tmul, h1, realPlaces_tmul, Algebra.algebraMap_self_apply]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, add_smul]

omit [NumberField F₀] [NumberField.IsTotallyReal F₀] [Algebra F₀ A] in
/-- The extended involution is the adjoint of `I_{r,s}` at every place. -/
theorem splitting_tensorStar (h2 : ∀ a t v, φ (star a ⊗ₜ t) v =
      diagonal (Sum.elim 1 (-1)) * (φ (a ⊗ₜ t) v)ᴴ * diagonal (Sum.elim 1 (-1)))
    (x : A ⊗[ℚ] ℝ) (v : F₀ →+* ℝ) : φ (tensorStar A x) v =
      diagonal (Sum.elim 1 (-1)) * (φ x v)ᴴ * diagonal (Sum.elim 1 (-1)) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [tensorStar_zero, map_zero, Pi.zero_apply, conjTranspose_zero, Matrix.mul_zero,
      Matrix.zero_mul]
  | tmul a t => rw [tensorStar_tmul, h2]
  | add x y hx hy =>
    rw [tensorStar_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, conjTranspose_add,
      Matrix.mul_add, Matrix.add_mul]

/-- `I_{r,s}² = 1`. -/
theorem signature_mul_self (r s : ℕ) :
    (diagonal (Sum.elim 1 (-1)) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) *
      diagonal (Sum.elim 1 (-1)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rcases i with i | i <;> simp

/-- The real points of the unitary similitude group are the product of the groups `GU(rᵥ, sᵥ)`. -/
theorem mem_similitudes_real_iff
    (h1 : ∀ x t v, φ (algebraMap F₀ A x ⊗ₜ t) v = (v x * t) • 1)
    (h2 : ∀ a t v, φ (star a ⊗ₜ t) v =
      diagonal (Sum.elim 1 (-1)) * (φ (a ⊗ₜ t) v)ᴴ * diagonal (Sum.elim 1 (-1))) (x : A ⊗[ℚ] ℝ) :
    x ∈ similitudes F₀ A ℝ ↔ ∀ v, ∃ (u : GL (Fin (r v) ⊕ Fin (s v)) ℂ) (ν : ℝˣ), φ x v = u.1 ∧
      u.1 * diagonal (Sum.elim 1 (-1)) * u.1ᴴ = ((ν : ℝ) : ℂ) • diagonal (Sum.elim 1 (-1)) := by
  have h3 : ∀ v, φ (x * tensorStar A x) v = φ x v * diagonal (Sum.elim 1 (-1)) * (φ x v)ᴴ *
      diagonal (Sum.elim 1 (-1)) := fun v => by
    rw [map_mul, Pi.mul_apply, splitting_tensorStar φ h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  constructor
  · rintro ⟨hx, c, hc⟩ v
    obtain ⟨u, hu⟩ := Pi.isUnit_iff.1 (hx.map φ) v
    refine ⟨u, Units.map ((Pi.evalMonoidHom _ v).comp
      (realPlaces F₀ ℝ : F₀ ⊗[ℚ] ℝ →* (F₀ →+* ℝ) → ℝ)) c, hu.symm, ?_⟩
    have h4 := congrArg (· * diagonal (Sum.elim 1 (-1))) ((h3 v).symm.trans
      ((congrFun (congrArg φ hc) v).trans (splitting_baseTensor φ h1 c v)))
    simp only [Matrix.mul_assoc, signature_mul_self, Matrix.mul_one, ← hu] at h4
    rw [Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.one_mul]
    exact (Complex.coe_smul _ _).symm
  · intro h
    choose u ν hu hν using h
    refine ⟨?_, Units.map (realPlaces F₀ ℝ).symm (MulEquiv.piUnits.symm ν), ?_⟩
    · have h5 : IsUnit (φ x) := Pi.isUnit_iff.2 fun v => hu v ▸ (u v).isUnit
      exact (MulEquiv.isUnit_map φ).1 h5
    · apply φ.injective
      funext v
      rw [h3, splitting_baseTensor φ h1, hu, hν, Matrix.smul_mul, signature_mul_self]
      simp

/-- The homomorphism `h : 𝕊 → G_ℝ` of a Shimura datum of type A: `h(z) = diag(z I_r, z̄ I_s)` at the
places with `r s ≠ 0`, and `h = 1` at the others. -/
theorem exists_unitaryHom
    (h1 : ∀ x t v, φ (algebraMap F₀ A x ⊗ₜ t) v = (v x * t) • 1)
    (h2 : ∀ a t v, φ (star a ⊗ₜ t) v =
      diagonal (Sum.elim 1 (-1)) * (φ (a ⊗ₜ t) v)ᴴ * diagonal (Sum.elim 1 (-1)))
    (hF : ∀ x, star (algebraMap F₀ A x) = algebraMap F₀ A x) :
    ∃ h : DeligneHom (unitaryGroup F₀ A), ∀ z v,
      φ (unitaryGroupPoints F₀ A (.of ℚ ℝ) (h.toFun z)) v =
        if r v * s v ≠ 0 then diagonal (Sum.elim (fun _ => (z : ℂ)) fun _ => star (z : ℂ))
        else 1 := by
  classical
  let j : ∀ v, Matrix (Fin (r v) ⊕ Fin (s v)) (Fin (r v) ⊕ Fin (s v)) ℂ := fun v =>
    diagonal (Sum.elim (fun _ => Complex.I) fun _ => -Complex.I)
  have hJ : φ.symm j * φ.symm j = -1 := by
    rw [← map_mul, ← map_one φ.symm, ← map_neg]
    congr 1
    funext v
    rw [Pi.mul_apply, Pi.neg_apply, Pi.one_apply, diagonal_mul_diagonal, ← diagonal_one,
      diagonal_neg]
    congr 1
    funext i
    rcases i with i | i <;> simp
  have hJs : tensorStar A (φ.symm j) = -φ.symm j := by
    apply φ.injective
    funext v
    rw [splitting_tensorStar φ h2, map_neg, φ.apply_symm_apply, Pi.neg_apply,
      diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine Eq.trans (congrArg diagonal ?_) (diagonal_neg _).symm
    funext i
    rcases i with i | i <;> simp
  let c : (F₀ →+* ℝ) → ℝ := fun v => if r v * s v ≠ 0 then 1 else 0
  have he : (realPlaces F₀ ℝ).symm c * (realPlaces F₀ ℝ).symm c = (realPlaces F₀ ℝ).symm c := by
    rw [← map_mul]
    congr 1
    funext v
    simp only [c, Pi.mul_apply]
    split_ifs <;> simp
  refine ⟨unitaryHom hJ hJs he hF, fun z v => ?_⟩
  have h3 : ∀ t : ℝ, φ (1 ⊗ₜ t) v = t • 1 := fun t => by
    rw [← map_one (algebraMap F₀ A), h1, map_one, one_mul]
  rw [unitaryGroupPoints_unitaryHom, map_add, map_mul, map_add, map_mul, map_sub, map_one,
    φ.apply_symm_apply]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, h3,
    splitting_baseTensor φ h1, AlgEquiv.apply_symm_apply, c]
  split_ifs with h
  · rw [one_smul, sub_self, add_zero, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one]
    ext i k
    rcases i with i | i <;> rcases k with k | k <;>
      simp [j, Matrix.diagonal_apply, Matrix.one_apply]
    · split_ifs <;> simp
    · split_ifs
      · apply Complex.ext <;> simp
      · rw [add_zero]
  · rw [zero_smul, sub_zero, Matrix.mul_zero, zero_add]

end Splitting

end ComplementaryLemmas.ShimuraClassical

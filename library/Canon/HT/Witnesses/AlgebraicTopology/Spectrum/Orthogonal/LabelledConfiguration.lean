import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Coeff

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration

/-- The coordinate line `ℂ eᵢ` of `ℂⁿ` at the label `some i`, zero at the basepoint `none`. -/
def coordSpace (n : ℕ) : Option (Fin n) → Submodule ℂ (EuclideanSpace ℂ (Fin n))
  | none => ⊥
  | some i => ℂ ∙ EuclideanSpace.single i 1

theorem coordSpace_isOrtho (n : ℕ) :
    Pairwise fun a b : Option (Fin n) => coordSpace n a ⟂ coordSpace n b := by
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact Submodule.isOrtho_bot_left
  · exact Submodule.isOrtho_bot_right
  · have hij' : i ≠ j := fun h => hij (congrArg some h)
    simp only [coordSpace]
    rw [Submodule.isOrtho_span]
    rintro u rfl v rfl
    simp [EuclideanSpace.inner_single_left, hij']

/-- The coordinate configuration of `ℂⁿ`: the line `ℂ eᵢ` labelled `i`, for each `i < n`. -/
def coordConfig (n : ℕ) :
    OrthogonalConfiguration (EuclideanSpace ℂ (Fin n)) (Option (Fin n)) none where
  space := coordSpace n
  space_basepoint := rfl
  pairwise_isOrtho := coordSpace_isOrtho n
  finiteDimensional_iSup := inferInstance

/-- Inhabitant: the two coordinate lines `ℂ e₀ ⟂ ℂ e₁` of `ℂ²`, labelled by `2₊ = {∗, 0, 1}`;
a non-basepoint point of `C(ℂ², 2₊)` (Schwede, GHT Construction 6.3.1). -/
def coordLines : OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2)) (Option (Fin 2)) none :=
  coordConfig 2

theorem coordLines_space_some (i : Fin 2) :
    coordLines.space (some i) = ℂ ∙ EuclideanSpace.single i 1 := rfl

/-- The algebra map `Sym(ℂ) → ℂ[X]`, `ι c ↦ c X`. -/
def toPoly : SymmetricAlgebra ℂ ℂ →ₐ[ℂ] Polynomial ℂ :=
  SymmetricAlgebra.lift (LinearMap.toSpanSingleton ℂ (Polynomial ℂ) Polynomial.X)

theorem toPoly_prod_ι (n : ℕ) (v : Fin n → ℂ) :
    toPoly (∏ i, SymmetricAlgebra.ι ℂ ℂ (v i)) = Polynomial.monomial n (∏ i, v i) := by
  rw [map_prod]
  simp only [toPoly, SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply,
    Polynomial.smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Polynomial.C_mul_X_pow_eq_monomial]

/-- The sesquilinear pairing `⟨p, q⟩ = ∑ₖ k! conj (pₖ) qₖ` on `ℂ[X]`, read on `Sym(ℂ)`. -/
def fockPair (p q : SymmetricAlgebra ℂ ℂ) : ℂ :=
  (toPoly q).sum fun k b => (k.factorial : ℂ) * (conj ((toPoly p).coeff k) * b)

/-- Inhabitant: the Hermitian form on `Sym(ℂ) ≅ ℂ[X]` with `⟨Xⁿ, Xᵐ⟩ = δₙₘ n!`, the permanent
normalisation of Schwede's Proposition 6.3.8 (GHT p. 630) for `V = ℂ`. -/
def fockForm : SymmetricAlgebra.HermitianForm ℂ where
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) fockPair
    (fun p₁ p₂ q => by
      simp only [fockPair, Polynomial.sum_def]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [map_add, Polynomial.coeff_add, add_mul, mul_add])
    (fun c p q => by
      simp only [fockPair, Polynomial.sum_def, map_smul, Polynomial.coeff_smul, smul_eq_mul,
        map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun p q₁ q₂ => by
      simp only [fockPair, map_add]
      exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by ring)
    (fun c p q => by
      simp only [fockPair, map_smul]
      rw [Polynomial.sum_smul_index _ _ _ fun _ => by simp]
      simp only [Polynomial.sum_def, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
  form_prod_ι n m v w := by
    simp only [LinearMap.mk₂'ₛₗ_apply, fockPair, toPoly_prod_ι]
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      simp only [RCLike.inner_apply', Fin.cast_eq_self, Finset.prod_mul_distrib, map_prod]
      simp only [fun σ : Equiv.Perm (Fin n) => Equiv.prod_comp σ w, Finset.sum_const,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    · simp

theorem fockForm_X_pow (n m : ℕ) :
    fockForm.form (SymmetricAlgebra.ι ℂ ℂ 1 ^ n) (SymmetricAlgebra.ι ℂ ℂ 1 ^ m) =
      if n = m then (n.factorial : ℂ) else 0 := by
  have := fockForm.form_prod_ι n m (fun _ => 1) (fun _ => 1)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inner_self_eq_norm_sq_to_K,
    norm_one] at this
  rw [this]
  split_ifs <;> simp [Fintype.card_perm]

end HT.Witnesses.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration

end

import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Ideal

open CategoryTheory TensorProduct PeriodSheaf Polynomial

noncomputable section

namespace AlgebraicGroup.SchubertCellWidening

/-- The period data of the witness: evaluation at `0`, `ℚ[X] → ℚ`, with kernel `(X)`; its residue
field `ℚ` is not algebraically closed.
See more: caraiani-scholze-generic-part, §3.4, unnumbered, pdf p. 30.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
abbrev thetaZero : ℚ[X] →+* ℚ := Polynomial.evalRingHom 0

/-- The multiplicative group `𝔾_m` over `ℚ` as a group functor on `ℚ`-algebras: `R ↦ (ℚ ⊗ R)ˣ`.
See more: caraiani-scholze-generic-part, §3.4, unnumbered, pdf p. 30.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
abbrev gmRat : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙ forget₂ CommGrpCat GrpCat

/-- The dropped assumption fails at the witness: the residue field `ℚ` of `thetaZero` is not
algebraically closed (`-1` is not a square).
See more: caraiani-scholze-generic-part, §3.4, unnumbered, pdf p. 30.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  nlinarith [mul_self_nonneg z]

/-- The declaration at the witness: the point `µ(ξ)⁻¹ G(B_dR⁺)` for `µ = id` lies in the Schubert
cell of `µ` over the period data `thetaZero`, `ξ = X`.
See more: caraiani-scholze-generic-part, §3.4, unnumbered, pdf p. 30.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
theorem inv_xiUnit_mem_schubertCell :
    (QuotientGroup.mk (((𝟙 gmRat : gmRat ⟶ gmRat).app
        (CommAlgCat.of ℚ (BdR thetaZero X))).hom (xiUnit ℚ thetaZero X))⁻¹ :
      BdRAffineGrassmannian gmRat thetaZero X) ∈ schubertCell gmRat thetaZero X (𝟙 gmRat) :=
  ⟨1, by simp⟩

/-- The cell at the witness is not degenerate: the point `µ(ξ)⁻¹ G(B_dR⁺)` is not the base point
`1 · G(B_dR⁺)`, since `X` is not a unit of `B_dR⁺` up to powers of `X` (read modulo `X^{n+1}`).
See more: caraiani-scholze-generic-part, §3.4, unnumbered, pdf p. 30.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
theorem inv_xiUnit_ne_one :
    (QuotientGroup.mk (((𝟙 gmRat : gmRat ⟶ gmRat).app
        (CommAlgCat.of ℚ (BdR thetaZero X))).hom (xiUnit ℚ thetaZero X))⁻¹ :
      BdRAffineGrassmannian gmRat thetaZero X) ≠ QuotientGroup.mk 1 := by
  intro h
  rw [QuotientGroup.eq, inv_inv, mul_one] at h
  obtain ⟨u, hu⟩ := h
  set f := IsScalarTower.toAlgHom ℚ (BdRPlus thetaZero) (BdR thetaZero X) with hf
  have hval : Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f
      (show (ℚ ⊗[ℚ] BdRPlus thetaZero)ˣ from u).1 =
      Algebra.TensorProduct.includeRight
        (algebraMap (BdRPlus thetaZero) (BdR thetaZero X)
          (algebraMap ℚ[X] (BdRPlus thetaZero) X)) :=
    congrArg Units.val hu
  have hlid : ∀ x : ℚ ⊗[ℚ] BdRPlus thetaZero,
      Algebra.TensorProduct.lid ℚ _ (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) f x) =
        f (Algebra.TensorProduct.lid ℚ _ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hv := congrArg (Algebra.TensorProduct.lid ℚ (BdR thetaZero X)) hval
  rw [hlid] at hv
  simp only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lid_tmul,
    one_smul, hf, IsScalarTower.coe_toAlgHom'] at hv
  have hunit : IsUnit (Algebra.TensorProduct.lid ℚ (BdRPlus thetaZero)
      (show (ℚ ⊗[ℚ] BdRPlus thetaZero)ˣ from u).1) :=
    (show (ℚ ⊗[ℚ] BdRPlus thetaZero)ˣ from u).isUnit.map _
  obtain ⟨⟨c, n, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers (algebraMap ℚ[X] (BdRPlus thetaZero) X)) (BdR thetaZero X)).1 hv
  have he := congrArg (AdicCompletion.evalₐ (RingHom.ker thetaZero) (n + 1)) hc
  simp only [map_mul, map_pow, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.evalₐ_of] at he
  have hw := hunit.map (AdicCompletion.evalₐ (RingHom.ker thetaZero) (n + 1))
  have hX : X ∈ RingHom.ker thetaZero := by simp [RingHom.mem_ker]
  have hnil : IsNilpotent (-(Ideal.Quotient.mk (RingHom.ker thetaZero ^ (n + 1)) X)) :=
    ⟨n + 1, by
      rw [neg_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hX _), mul_zero]⟩
  have hsub := hnil.isUnit_add_left_of_commute hw (Commute.all _ _)
  have hzero : Ideal.Quotient.mk (RingHom.ker thetaZero ^ (n + 1)) X ^ n = 0 := by
    rw [← hsub.mul_left_eq_zero, mul_add, he, mul_neg, add_neg_cancel]
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ker_evalRingHom, map_zero, sub_zero,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    pow_dvd_pow_iff X_ne_zero not_isUnit_X] at hzero
  omega

/-- The witness whole, at one instance: over the period data `thetaZero : ℚ[X] → ℚ`, `ξ = X`, with
`G = 𝔾_m` and `µ = id`, the residue field `ℚ` is not algebraically closed, while the Schubert
cell of `µ` holds the point `µ(ξ)⁻¹ G(B_dR⁺)`, which is not the base point.
See more: caraiani-scholze-generic-part, §3.4, unnumbered, pdf p. 30.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
theorem widening_witness :
    ¬ IsAlgClosed ℚ ∧
      (QuotientGroup.mk (((𝟙 gmRat : gmRat ⟶ gmRat).app
          (CommAlgCat.of ℚ (BdR thetaZero X))).hom (xiUnit ℚ thetaZero X))⁻¹ :
        BdRAffineGrassmannian gmRat thetaZero X) ∈ schubertCell gmRat thetaZero X (𝟙 gmRat) ∧
      (QuotientGroup.mk (((𝟙 gmRat : gmRat ⟶ gmRat).app
          (CommAlgCat.of ℚ (BdR thetaZero X))).hom (xiUnit ℚ thetaZero X))⁻¹ :
        BdRAffineGrassmannian gmRat thetaZero X) ≠ QuotientGroup.mk 1 :=
  ⟨not_isAlgClosed_rat, inv_xiUnit_mem_schubertCell, inv_xiUnit_ne_one⟩

end AlgebraicGroup.SchubertCellWidening

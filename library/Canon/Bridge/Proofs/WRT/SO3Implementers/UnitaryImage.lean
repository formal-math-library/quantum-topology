/-
The closed group of unitary implementers, its commutant and the braid relation of twists.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.UnitaryTwist
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The image of the projective unitary representation

The matrices of the unitaries whose class lies in the closure of the image form a closed set, stable
under products and adjoints, with the unitary scalars; it is the whole unitary group only if the
image is dense.  Twists about curves crossing once satisfy the braid relation, and for a prime index
only scalars commute with all twists of a Humphries system.

## Main results

* `WRT.HeegaardSplitting.unitaryImage_properties`: the properties of the closed set.
* `WRT.HeegaardSplitting.denseRange_of_unitaryImage`: density from its being everything.
* `Canon.Skein.aeval_oddTwistPolynomial_braid`: the braid relation.
* `WRT.HeegaardSplitting.exists_eq_smul_one_of_commute_twists`: the commutant of the twists.
-/

noncomputable section

open Set Function Polynomial Matrix
open scoped Manifold ContDiff

namespace Canon.Skein

variable {A : ℂˣ} {m : ℕ} (hA : IsPrimitiveRoot A (2 * (2 * m + 1))) (hm : 1 ≤ m)
  {B : Type*} [Ring B] [Algebra ℂ B] {x y z w : B}
  (hS : aeval x (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0)
  (hC : aeval x (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0)
  (hS' : aeval y (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0)
  (hC' : aeval y (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0)
include hA hm hS hC hS' hC'

/-- **The braid relation** of the twist polynomials of two elements with the relations of the
curves of a punctured torus. -/
theorem aeval_oddTwistPolynomial_braid
    (h₁ : (A : ℂ) • (x * y) - (↑A⁻¹ : ℂ) • (y * x) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • z)
    (h₃ : (A : ℂ) • (z * x) - (↑A⁻¹ : ℂ) • (x * z) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • y)
    (k₁ : (A : ℂ) • (y * x) - (↑A⁻¹ : ℂ) • (x * y) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • w)
    (k₃ : (A : ℂ) • (w * y) - (↑A⁻¹ : ℂ) • (y * w) = ((A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2) • x) :
    aeval x (oddTwistPolynomial A m) * aeval y (oddTwistPolynomial A m) *
        aeval x (oddTwistPolynomial A m) =
      aeval y (oddTwistPolynomial A m) * aeval x (oddTwistPolynomial A m) *
        aeval y (oddTwistPolynomial A m) := by
  have hTy := aeval_oddTwistPolynomial_mul hA hS hC hm h₁ h₃
  have hTx := aeval_oddTwistPolynomial_mul hA hS' hC' hm k₁ k₃
  set X := aeval x (oddTwistPolynomial A m)
  set Y := aeval y (oddTwistPolynomial A m)
  have hXx : X * x = x * X :=
    (Algebra.commute_of_mem_adjoin_self (aeval_mem_adjoin_singleton ℂ x)).symm.eq
  set d := (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2
  have hd : d ≠ 0 := fun h0 => by
    have h4 : (A : ℂ) ^ 4 = 1 := by
      simp only [d, Units.val_inv_eq_inv_val] at h0
      field_simp at h0
      linear_combination h0
    exact (IsPrimitiveRoot.coe_units_iff.2 hA).pow_ne_one_of_pos_of_lt (by norm_num) (by omega) h4
  have hXw : X * w = y * X := by
    refine smul_right_injective B hd ?_
    show d • (X * w) = d • (y * X)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← k₁, ← h₃, mul_sub, sub_mul, mul_smul_comm,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← mul_assoc, ← mul_assoc, hTy, hXx,
      mul_assoc z X, mul_assoc x X, hTy, hXx, ← mul_assoc, ← mul_assoc]
  have hconj : SemiconjBy (X * Y) x y := by
    show X * Y * x = y * (X * Y)
    rw [mul_assoc, hTx, ← mul_assoc, hXw, mul_assoc]
  have hpoly : ∀ P : ℂ[X], SemiconjBy (X * Y) (aeval x P) (aeval y P) := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [map_add] using hP.add_right hQ
    | monomial k a =>
      rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def]
      exact (hconj.pow_right k).smul_right a
  rw [(hpoly _).eq, mul_assoc]

end Canon.Skein

namespace WRT.HeegaardSplitting

open Skein

variable {n : ℕ} {G : Type*} [Group G]
  (φ : G →* unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ))

/-- The matrices of the unitaries whose class lies in the closure of the image. -/
def unitaryImage : Set (Matrix (Fin n) (Fin n) ℂ) :=
  Subtype.val '' ((QuotientGroup.mk : unitaryGroup (Fin n) ℂ →
    unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ)) ⁻¹' closure (range φ))

/-- The set is closed, stable under products and adjoints, unitary, and has the unitary scalars. -/
theorem unitaryImage_properties :
    IsClosed (unitaryImage φ) ∧
      (∀ a ∈ unitaryImage φ, ∀ b ∈ unitaryImage φ, a * b ∈ unitaryImage φ) ∧
      (∀ a ∈ unitaryImage φ, star a ∈ unitaryImage φ) ∧
      (∀ a ∈ unitaryImage φ, star a * a = 1) ∧
      (∀ c : ℂ, ‖c‖ = 1 → c • 1 ∈ unitaryImage φ) ∧
      ∀ x (U : unitaryGroup (Fin n) ℂ), (QuotientGroup.mk U : _ ⧸ Subgroup.center _) = φ x →
        (U : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryImage φ := by
  set K := φ.range.topologicalClosure
  have hK : (K : Set _) = closure (range φ) := by
    rw [Subgroup.topologicalClosure_coe, MonoidHom.coe_range]
  have hmem : ∀ U : unitaryGroup (Fin n) ℂ,
      (U : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryImage φ ↔
        (QuotientGroup.mk U : _ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ)) ∈ K := fun U => by
    rw [← SetLike.mem_coe, hK]
    exact Subtype.val_injective.mem_set_image
  refine ⟨?_, ?_, ?_, ?_, fun c hc => ?_, fun x U hU => (hmem U).2
    (Subgroup.le_topologicalClosure _ ⟨x, hU.symm⟩)⟩
  · have hcl : IsClosed (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
      rw [show (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {U | star U * U = 1} from Set.ext fun U => mem_unitaryGroup_iff']
      exact isClosed_eq (continuous_star.mul continuous_id) continuous_const
    exact hcl.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_closure.preimage continuous_quotient_mk')
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    refine (hmem (U * V)).2 ?_
    rw [QuotientGroup.mk_mul]
    exact mul_mem ((hmem U).1 ⟨U, hU, rfl⟩) ((hmem V).1 ⟨V, hV, rfl⟩)
  · rintro _ ⟨U, hU, rfl⟩
    refine (hmem U⁻¹).2 ?_
    rw [QuotientGroup.mk_inv]
    exact inv_mem ((hmem U).1 ⟨U, hU, rfl⟩)
  · rintro _ ⟨U, -, rfl⟩
    exact mem_unitaryGroup_iff'.1 U.2
  · have hu : c • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, mul_one,
        show star c * c = 1 by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
          norm_num, one_smul]
    refine (hmem ⟨_, hu⟩).2 ?_
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun W => Subtype.ext (by
      simp))]
    exact one_mem K

/-- The image is dense if every unitary is in the set. -/
theorem denseRange_of_unitaryImage
    (h : ∀ U ∈ unitaryGroup (Fin n) ℂ, U ∈ unitaryImage φ) : DenseRange φ := by
  refine fun q => ?_
  obtain ⟨U, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨V, hV, e⟩ := h U U.2
  obtain rfl : V = U := Subtype.ext e
  exact hV

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} {s : HeegaardSplitting o g} {A : ℂˣ} {m : ℕ}
  {b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)}
  {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}
  (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) (hm : 1 ≤ m)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {c : ℕ → Set S}

include hρ hm hA in
/-- The twist matrices of two curves crossing once satisfy the braid relation. -/
theorem toMatrix_twist_braid {a a' : Canon.SimpleClosedCurve (𝓡 2) S}
    (h : Surface.CrossOnce a.range a'.range) {φ φ' : Surface.Mod o (∅ : Set S)}
    (hφ : Surface.IsDehnTwist o ∅ a.range φ) (hφ' : Surface.IsDehnTwist o ∅ a'.range φ') :
    let X := aeval (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A a.range)))
      (Canon.Skein.oddTwistPolynomial A m)
    let Y := aeval (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A a'.range)))
      (Canon.Skein.oddTwistPolynomial A m)
    X * Y * X = Y * X * Y := by
  intro X Y
  have hA' : IsPrimitiveRoot A (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.1 hA
  have hd := isUnit_sq_sub_inv_sq hm hA
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨f', hf'⟩ := QuotientGroup.mk_surjective φ'
  obtain ⟨e₁, e₃⟩ := diffeoAct_twist_crossOnce (R := ℂ) (A := A) h hd hφ hf
  obtain ⟨k₁, k₃⟩ := diffeoAct_twist_crossOnce (R := ℂ) (A := A) h.symm hd hφ' hf'
  obtain ⟨hS, hC⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ a
  obtain ⟨hS', hC'⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ a'
  have e₁' := congrArg ρ e₁
  have e₃' := congrArg ρ e₃
  have k₁' := congrArg ρ k₁
  have k₃' := congrArg ρ k₃
  simp only [map_sub, map_smul, map_mul] at e₁' e₃' k₁' k₃'
  have key := congrArg (LinearMap.toMatrixAlgEquiv b)
    (Canon.Skein.aeval_oddTwistPolynomial_braid hA' hm hS hC hS' hC' e₁' e₃' k₁' k₃')
  simp only [map_mul, ← AlgEquiv.coe_toAlgHom, ← aeval_algHom_apply] at key
  exact key

include hρ hm hA in
/-- **Only scalars commute with the twists** of a Humphries system at a prime index. -/
theorem exists_eq_smul_one_of_commute_twists (hsurj : Surjective ρ) (hp : (2 * m + 1).Prime)
    (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i))
    (htop : Algebra.adjoin ℂ ((fun i => curveClass o ℂ A (c i)) ''
      (Surface.humphriesIndices g : Set ℕ)) = ⊤)
    {N : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i ∈ Surface.humphriesIndices g, Commute N
      (aeval (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c i))))
        (Canon.Skein.oddTwistPolynomial A m))) :
    ∃ k : ℂ, N = k • 1 := by
  have hA' : IsPrimitiveRoot A (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.1 hA
  let Φ := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ
  have hle : (⊤ : Subalgebra ℂ (Skein.SkeinAlgebra o ℂ A)) ≤
      (Subalgebra.centralizer ℂ {N}).comap Φ := by
    rw [← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨a, ha⟩ := (hsm i hi).exists_simpleClosedCurve
    obtain ⟨hS, hC⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ a
    rw [ha] at hS hC
    obtain ⟨P, hP⟩ := Canon.Skein.exists_aeval_oddTwistPolynomial (B := Matrix (Fin n) (Fin n) ℂ)
      (x := Φ (curveClass o ℂ A (c i))) hA'
      (by simp only [Φ, AlgHom.comp_apply, aeval_algHom_apply, hS, map_zero])
      (by simp only [Φ, AlgHom.comp_apply, aeval_algHom_apply, hC, map_zero]) hp
    show Φ _ ∈ Subalgebra.centralizer ℂ ({N} : Set (Matrix (Fin n) (Fin n) ℂ))
    rw [← hP]
    refine Algebra.adjoin_le ?_ (aeval_mem_adjoin_singleton ℂ _)
    rintro _ rfl
    rintro _ rfl
    exact (h i hi).eq
  refine exists_eq_smul_one_of_commute_links hρ hsurj (b := b) fun L => ?_
  have := hle (Algebra.mem_top (x := SkeinModule.mk (thickenedOrientation o) ℂ A L)) N rfl
  show _ = _
  rw [← hρ]
  exact this

end WRT.HeegaardSplitting

end

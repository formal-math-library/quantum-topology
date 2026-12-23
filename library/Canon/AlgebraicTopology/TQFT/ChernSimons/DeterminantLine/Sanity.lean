import Canon.AlgebraicTopology.TQFT.ChernSimons.DeterminantLine
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis

open VertexOperator
open scoped TensorProduct

noncomputable section

namespace DeterminantLineSanity

section Det

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- For a commensurable pair (both `(Λ₁ + Λ₂)/Λᵢ` finite-dimensional) `det(Λ₁|Λ₂)` is a line. -/
theorem finrank_relativeDeterminantLine (Λ₁ Λ₂ : Submodule K V)
    [FiniteDimensional K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₁.comap (Λ₁ ⊔ Λ₂).subtype)]
    [FiniteDimensional K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₂.comap (Λ₁ ⊔ Λ₂).subtype)] :
    Module.finrank K (Λ₁.relativeDeterminantLine Λ₂) = 1 := by
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, exteriorPower.finrank_eq,
    exteriorPower.finrank_eq, Nat.choose_self, Nat.choose_self]

/-- Degenerate case: `det(Λ|Λ)` is a line for every subspace `Λ` of any vector space, with no
finiteness hypothesis (both quotients `(Λ + Λ)/Λ` are zero). -/
theorem finrank_relativeDeterminantLine_self (Λ : Submodule K V) :
    Module.finrank K (Λ.relativeDeterminantLine Λ) = 1 := by
  have htop : Λ.comap (Λ ⊔ Λ).subtype = ⊤ := Submodule.comap_subtype_eq_top.mpr (sup_idem Λ).le
  have : Subsingleton (↥(Λ ⊔ Λ) ⧸ Λ.comap (Λ ⊔ Λ).subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact finrank_relativeDeterminantLine Λ Λ

/-- Zhu's orientation: the scalar `c · id` acts on `det(Λ₁|Λ₂) = det(L/Λ₁) ⊗ det(L/Λ₂)⁻¹` by
`c ^ dim(L/Λ₁) · c⁻¹ ^ dim(L/Λ₂)`, through `⋀(c · id)` on the first factor and the transpose of
`⋀(c⁻¹ · id)` on the dualised second factor (the swapped orientation would dualise the first). -/
theorem smul_action_relativeDeterminantLine (Λ₁ Λ₂ : Submodule K V) (c : K) :
    TensorProduct.map
        (exteriorPower.map (Module.finrank K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₁.comap (Λ₁ ⊔ Λ₂).subtype))
          (c • LinearMap.id (R := K) (M := ↥(Λ₁ ⊔ Λ₂) ⧸ Λ₁.comap (Λ₁ ⊔ Λ₂).subtype)))
        (Module.Dual.transpose (R := K)
          (exteriorPower.map (Module.finrank K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₂.comap (Λ₁ ⊔ Λ₂).subtype))
            (c⁻¹ • LinearMap.id (R := K) (M := ↥(Λ₁ ⊔ Λ₂) ⧸ Λ₂.comap (Λ₁ ⊔ Λ₂).subtype)))) =
      (c ^ Module.finrank K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₁.comap (Λ₁ ⊔ Λ₂).subtype) *
          c⁻¹ ^ Module.finrank K (↥(Λ₁ ⊔ Λ₂) ⧸ Λ₂.comap (Λ₁ ⊔ Λ₂).subtype)) •
        LinearMap.id (R := K) (M := Λ₁.relativeDeterminantLine Λ₂) := by
  have key : ∀ (P Q : Type _) [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
      (d₁ d₂ : ℕ), TensorProduct.map (exteriorPower.map d₁ (c • LinearMap.id (R := K) (M := P)))
        (Module.Dual.transpose (R := K)
          (exteriorPower.map d₂ (c⁻¹ • LinearMap.id (R := K) (M := Q)))) =
        (c ^ d₁ * c⁻¹ ^ d₂) • LinearMap.id := by
    intro P Q _ _ _ _ d₁ d₂
    have hmap : ∀ (W : Type _) [AddCommGroup W] [Module K W] (n : ℕ) (a : K),
        exteriorPower.map n (a • LinearMap.id (R := K) (M := W)) = a ^ n • LinearMap.id := by
      intro W _ _ n a
      ext m
      simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
        LinearMap.smul_apply, LinearMap.id_apply]
      congr 1
      have h := (exteriorPower.ιMulti K n (M := W)).map_smul_univ (fun _ => a) m
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      exact h
    rw [hmap, hmap, LinearMap.map_smul, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right]
    have ht : Module.Dual.transpose (R := K)
        (LinearMap.id (R := K) (M := ⋀[K]^d₂ Q)) = LinearMap.id :=
      LinearMap.ext fun l => l.comp_id
    rw [ht, TensorProduct.map_id]
    exact (mul_smul _ _ _).symm
  exact key _ _ _ _

end Det

section Koszul

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜]

/-- Degenerate case, the even part: `1* = 1`, and the unsigned rule `(ab)* = b* a*` holds as soon
as one factor is even (on a purely even algebra the structure is an ordinary anti-involution). -/
theorem KoszulStarStructure.adjoint_one_and_mul_of_even (S : KoszulStarStructure 𝒜) :
    S.adjoint 1 = 1 ∧
      (∀ (j : ZMod 2) (a b : A), a ∈ 𝒜 0 → b ∈ 𝒜 j →
        S.adjoint (a * b) = S.adjoint b * S.adjoint a) ∧
      (∀ (i : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 0 →
        S.adjoint (a * b) = S.adjoint b * S.adjoint a) := by
  have h0 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  refine ⟨?_, fun j a b ha hb => ?_, fun i a b ha hb => ?_⟩
  · have h3 := S.adjoint_mul 0 0 1 (S.adjoint 1) h0 (S.adjoint_mem 0 1 h0)
    simp only [one_mul, S.adjoint_adjoint, ZMod.val_zero, mul_zero, pow_zero, one_smul] at h3
    exact h3.symm
  · rw [S.adjoint_mul 0 j a b ha hb]
    simp only [ZMod.val_zero, zero_mul, pow_zero, one_smul]
  · rw [S.adjoint_mul i 0 a b ha hb]
    simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul]

/-- Freed–Hopkins' justification: the square of an odd self-adjoint element is skew-adjoint. -/
theorem KoszulStarStructure.adjoint_mul_self_of_odd_of_adjoint_eq (S : KoszulStarStructure 𝒜)
    {a : A} (ha : a ∈ 𝒜 1) (hsa : S.adjoint a = a) : S.adjoint (a * a) = -(a * a) := by
  have hv : (1 : ZMod 2).val = 1 := rfl
  rw [S.adjoint_mul 1 1 a a ha ha, hsa, hv]
  simp only [mul_one, pow_one, neg_smul, one_smul]

/-- (A.39): an odd `Φ` with `Φ* = iΦ` has self-adjoint square, as a real field should. -/
theorem KoszulStarStructure.adjoint_mul_self_of_adjoint_eq_I_smul (S : KoszulStarStructure 𝒜)
    {a : A} (ha : a ∈ 𝒜 1) (h : S.adjoint a = Complex.I • a) : S.adjoint (a * a) = a * a := by
  have hv : (1 : ZMod 2).val = 1 := rfl
  rw [S.adjoint_mul 1 1 a a ha ha, h, hv, smul_mul_smul_comm, Complex.I_mul_I]
  simp only [mul_one, pow_one, neg_smul, one_smul, smul_neg, neg_neg]

/-- The adjoint is conjugate-linear: if `Φ* = iΦ` then `(iΦ)* = Φ` (a `ℂ`-linear adjoint would
give `-Φ`). -/
theorem KoszulStarStructure.adjoint_I_smul_of_adjoint_eq_I_smul (S : KoszulStarStructure 𝒜)
    {a : A} (h : S.adjoint a = Complex.I • a) : S.adjoint (Complex.I • a) = a := by
  rw [map_smulₛₗ, h, smul_smul]
  simp only [Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Non-instance (Remark A.37 in its smallest case): in the Clifford algebra of
`x ↦ x²` on `ℂ`, graded by parity, no Koszul-compatible adjoint makes the odd generator `ι 1`
self-adjoint. -/
theorem KoszulStarStructure.adjoint_ι_ne
    (S : KoszulStarStructure (CliffordAlgebra.evenOdd (QuadraticMap.sq : QuadraticForm ℂ ℂ))) :
    S.adjoint (CliffordAlgebra.ι _ 1) ≠ CliffordAlgebra.ι _ 1 := by
  intro h
  have he : CliffordAlgebra.ι (QuadraticMap.sq : QuadraticForm ℂ ℂ) 1 ∈
      CliffordAlgebra.evenOdd _ 1 := CliffordAlgebra.ι_mem_evenOdd_one _ _
  have hsq : CliffordAlgebra.ι (QuadraticMap.sq : QuadraticForm ℂ ℂ) 1 *
      CliffordAlgebra.ι _ 1 = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar, QuadraticMap.sq_apply, mul_one, map_one]
  have h0 : (1 : CliffordAlgebra (QuadraticMap.sq : QuadraticForm ℂ ℂ)) ∈
      CliffordAlgebra.evenOdd _ 0 := SetLike.GradedOne.one_mem
  have h1 : S.adjoint 1 = 1 := by
    have h3 := S.adjoint_mul 0 0 1 (S.adjoint 1) h0 (S.adjoint_mem 0 1 h0)
    simp only [one_mul, S.adjoint_adjoint] at h3
    simpa only [ZMod.val_zero, mul_zero, pow_zero, one_smul] using h3.symm
  have hv : (1 : ZMod 2).val = 1 := rfl
  have h2 := S.adjoint_mul 1 1 _ _ he he
  rw [h, hv, hsq, h1] at h2
  simp only [mul_one, pow_one, neg_smul, one_smul] at h2
  have h3 := congrArg (CliffordAlgebra.lift (QuadraticMap.sq : QuadraticForm ℂ ℂ)
    ⟨LinearMap.id, fun m => by simp [QuadraticMap.sq_apply]⟩) h2
  rw [map_one, map_neg, map_one] at h3
  norm_num at h3

end Koszul

section WZW

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {tr : LinearMap.BilinForm ℂ g} {htr : tr.lieInvariant g} {hs : tr.IsSymm} {k : ℤ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The central charge is the `c` of `ω₍₃₎ω = (c/2)|0⟩`: any `c` with this property is it. -/
theorem WZWModel.centralCharge_eq_of_ncoeff (M : WZWModel g tr htr hs k V H) {c : ℂ}
    (hc : ncoeff (M.chiralAlgebra.field M.chiralAlgebra.conformalVector) 3
      M.chiralAlgebra.conformalVector = (c / 2) • M.chiralAlgebra.vacuum) :
    M.centralCharge = c := by
  have h := M.chiralAlgebra.ncoeff_three_conformalVector
  rw [hc] at h
  have h' : c / 2 = M.chiralAlgebra.centralCharge / 2 :=
    smul_left_injective ℂ M.chiralAlgebra.vacuum_ne_zero h
  unfold WZWModel.centralCharge
  linear_combination -2 * h'

/-- Degenerate case: a vanishing conformal vector has central charge `0`. -/
theorem WZWModel.centralCharge_eq_zero_of_conformalVector_eq_zero
    (M : WZWModel g tr htr hs k V H) (h0 : M.chiralAlgebra.conformalVector = 0) :
    M.centralCharge = 0 :=
  WZWModel.centralCharge_eq_of_ncoeff M (by
    rw [h0]
    simp only [map_zero, Pi.zero_apply, zero_div, zero_smul])

end WZW

/-- Degenerate case `i = 0`: `E₀ = χ(∅) - 1 = -1`. -/
theorem EulerTheory.sphereEulerConstant_zero : EulerTheory.sphereEulerConstant 0 = -1 := by
  norm_num [EulerTheory.sphereEulerConstant]

/-- `E₁ = χ(S⁰) - 1 = 1`, `E₂ = χ(S¹) - 1 = -1`, `E₃ = χ(S²) - 1 = 1`. -/
theorem EulerTheory.sphereEulerConstant_one_two_three :
    EulerTheory.sphereEulerConstant 1 = 1 ∧ EulerTheory.sphereEulerConstant 2 = -1 ∧
      EulerTheory.sphereEulerConstant 3 = 1 := by
  norm_num [EulerTheory.sphereEulerConstant]

/-- `E_{i+1} = χ(Sⁱ) - 1` with `χ(Sⁱ) = 1 + (-1)ⁱ`. -/
theorem EulerTheory.sphereEulerConstant_succ (i : ℕ) :
    EulerTheory.sphereEulerConstant (i + 1) = (1 + (-1) ^ i) - 1 := by
  unfold EulerTheory.sphereEulerConstant
  ring

end DeterminantLineSanity

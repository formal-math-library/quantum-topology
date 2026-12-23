import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.KoComparison
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

universe w v u

open CategoryTheory Limits CategoryTheory.Pretriangulated MonoidalCategory MvPolynomial
  TensorProduct

noncomputable section

namespace ConnectiveKTheory.KoComparisonSanity

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [MonoidalCategory C]
  {K : ConnectiveKTheory} {S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0}}
  {γ : OrthogonalSpectrum.{0} ⥤ C} [γ.IsLocalization S.stableEquivalence]
  {sphereIso : γ.obj S.sphere ≅ 𝟙_ C} {suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ)} {H : C}
  {A : K.AdamsTower S γ sphereIso suspIso H}
  {μ : γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum ⊗
      γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum ⟶
        γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum}

/-- Characterisation: `ku₁ ∧ ku₀ → ku₁ → ku` is `μ ∘ (a ⊗ 1)`, the pairing lifting the ring
product (catches a family of maps not tied to `μ`).
Catalogue: ht-con-the-pairing-of-adams-covers-ku-sigma-ku-sigma-ku-sigma-sigma. -/
theorem pair_one_zero (P : A.CoverPairing μ) :
    P.pair (0 + 1) 0 (0 + 1) (by norm_num) le_rfl (by norm_num) ≫ A.resolution.a 0 (0 + 1) rfl ≫
      A.resolution.base.hom =
    ((A.resolution.a 0 (0 + 1) rfl ≫ A.resolution.base.hom) ⊗ₘ A.resolution.base.hom) ≫ μ := by
  rw [← Category.assoc, P.pair_left 0 0 0 le_rfl le_rfl (add_zero 0), Category.assoc, P.pair_zero,
    ← Category.assoc, whiskerRight_comp_tensorHom]

/-- Characterisation: `ku₀ ∧ ku₁ → ku₁ → ku` is `μ ∘ (1 ⊗ a)` (catches a pairing compatible with
the tower in the first variable only).
Catalogue: ht-con-the-pairing-of-adams-covers-ku-sigma-ku-sigma-ku-sigma-sigma. -/
theorem pair_zero_one (P : A.CoverPairing μ) :
    P.pair 0 (0 + 1) (0 + 1) le_rfl (by norm_num) (by norm_num) ≫ A.resolution.a 0 (0 + 1) rfl ≫
      A.resolution.base.hom =
    (A.resolution.base.hom ⊗ₘ (A.resolution.a 0 (0 + 1) rfl ≫ A.resolution.base.hom)) ≫ μ := by
  rw [← Category.assoc, P.pair_right 0 0 0 le_rfl le_rfl (add_zero 0), Category.assoc, P.pair_zero,
    ← Category.assoc, whiskerLeft_comp_tensorHom]

end ConnectiveKTheory.KoComparisonSanity

namespace SteenrodAlgebra.DavisMahowald.KoComparisonSanity

open AOne

/-- `2 = 0` in `𝔽₂[e₀, e₁, y₀, y₁]`. -/
theorem two_eq_zero : (2 : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) = 0 := CharTwo.two_eq_zero

/-- The Koszul derivation `eᵢ ↦ yᵢ`, `yᵢ ↦ 0` on `𝔽₂[e₀, e₁, y₀, y₁]`. -/
abbrev koszulDerivation : Derivation (ZMod 2) (MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2))
    (MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) :=
  mkDerivation (ZMod 2) (Sum.elim (fun i ↦ X (Sum.inr i)) 0)

/-- `δ` on the class of `p` is the class of `koszulDerivation p`. -/
theorem koszulDifferential_mk (p : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) :
    koszulDifferential 2 (Ideal.Quotient.mk (koszulIdeal 2) p) =
      Ideal.Quotient.mk (koszulIdeal 2) (koszulDerivation p) := rfl

/-- The unit `1 ∈ Ω⁰_{A(1)_*}(E(ξ₁²))`. -/
def oneSyzygy : aOneSyzygy 0 :=
  ⟨1, ⟨1, isWeightedHomogeneous_one (ZMod 2) _,
    map_one (Ideal.Quotient.mkₐ (ZMod 2) (koszulIdeal 2))⟩, by
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [← map_one (Ideal.Quotient.mk (koszulIdeal 2)), koszulDifferential_mk,
      Derivation.map_one_eq_zero, map_zero]⟩

/-- Characterisation: `1 ∈ Ω⁰` is a unit for the pairing (3.3) (catches a zero or twisted
pairing).
Catalogue: ht-con-the-pairing-of-adams-covers-ku-sigma-ku-sigma-ku-sigma-sigma. -/
theorem syzygyPairing_one_left (σ : ℕ) (x : aOneSyzygy σ) :
    (syzygyPairing 0 σ oneSyzygy x : KoszulAlgebra 2) = x :=
  one_mul (x : KoszulAlgebra 2)

/-- Characterisation: the pairing (3.3) is commutative, `K(2)` being commutative (catches a
pairing not induced by the product).
Catalogue: ht-con-the-pairing-of-adams-covers-ku-sigma-ku-sigma-ku-sigma-sigma. -/
theorem syzygyPairing_comm (σ σ' : ℕ) (x : aOneSyzygy σ) (y : aOneSyzygy σ') :
    (syzygyPairing σ σ' x y : KoszulAlgebra 2) = syzygyPairing σ' σ y x :=
  mul_comm (x : KoszulAlgebra 2) y

/-- `φ(x₄) = v₀` in `K(2)`. -/
theorem phi_mk_X0 : phi (Ideal.Quotient.mk barIdeal (X 0)) =
    Ideal.Quotient.mk (koszulIdeal 2) (X (.inr 0)) := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp only [aOneGen, Fin.isValue, RingHom.coe_coe, aeval_X, Matrix.cons_val_zero]

/-- `φ(x₆) = ξ₁²v₀ + v₁` in `K(2)`. -/
theorem phi_mk_X1 : phi (Ideal.Quotient.mk barIdeal (X 1)) =
    Ideal.Quotient.mk (koszulIdeal 2) (X (.inl 0) ^ 2 * X (.inr 0) + X (.inr 1)) := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp only [aOneGen, Fin.isValue, RingHom.coe_coe, aeval_X, Matrix.cons_val_one,
    Matrix.cons_val_zero, map_add, map_mul, map_pow]

/-- `φ(x₇) = ξ̄₂v₀ + ξ₁v₁` in `K(2)`. -/
theorem phi_mk_X2 : phi (Ideal.Quotient.mk barIdeal (X 2)) =
    Ideal.Quotient.mk (koszulIdeal 2) (X (.inl 1) * X (.inr 0) + X (.inl 0) * X (.inr 1)) := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp only [aOneGen, Fin.isValue, RingHom.coe_coe, aeval_X, Matrix.cons_val, map_add, map_mul]

/-- `φ(x₄) = v₀` lies in `Ω¹_{A(1)_*}(E(ξ₁²))` (catches `φ(x₄) = ξ₁`, of `v`-degree `0`
with `δ(ξ₁) = v₀`).
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
theorem phi_x4_mem : phi (Ideal.Quotient.mk barIdeal (X 0)) ∈ aOneSyzygy 1 := by
  rw [phi_mk_X0]
  refine ⟨⟨X (.inr 0), isWeightedHomogeneous_X (ZMod 2) _ _, rfl⟩, ?_⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  rw [koszulDifferential_mk]
  simp only [koszulDerivation, mkDerivation_X, Sum.elim_inr, Pi.zero_apply, map_zero]

/-- `φ(x₆) = ξ₁²v₀ + v₁` is a `δ`-cycle (catches `φ(x₆) = ξ₁v₀ + v₁`, with
`δ = v₀² ≠ 0`).
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
theorem phi_x6_isCycle : koszulDifferential 2 (phi (Ideal.Quotient.mk barIdeal (X 1))) = 0 := by
  have hD : koszulDerivation (X (.inl 0) ^ 2 * X (.inr 0) + X (.inr 1)) = 0 := by
    simp only [koszulDerivation, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      mkDerivation_X, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (X (.inl 0) * X (.inr 0) ^ 2) * two_eq_zero
  rw [phi_mk_X1, koszulDifferential_mk, hD, map_zero]

/-- `φ(x₇) = ξ̄₂v₀ + ξ₁v₁` is a `δ`-cycle (catches `φ(x₇) = ξ̄₂v₀ + ξ₁v₀`).
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
theorem phi_x7_isCycle : koszulDifferential 2 (phi (Ideal.Quotient.mk barIdeal (X 2))) = 0 := by
  have hD : koszulDerivation (X (.inl 1) * X (.inr 0) + X (.inl 0) * X (.inr 1)) = 0 := by
    simp only [koszulDerivation, map_add, Derivation.leibniz, mkDerivation_X, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, smul_eq_mul]
    linear_combination (X (.inr 0) * X (.inr 1)) * two_eq_zero
  rw [phi_mk_X2, koszulDifferential_mk, hD, map_zero]

/-- The Leibniz rule for `δ` on `K(2)`. -/
theorem koszulDifferential_mul (x y : KoszulAlgebra 2) : koszulDifferential 2 (x * y) =
    x * koszulDifferential 2 y + y * koszulDifferential 2 x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, koszulDifferential_mk, koszulDifferential_mk, koszulDifferential_mk,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

/-- `δ(1) = 0`. -/
theorem koszulDifferential_one : koszulDifferential 2 1 = 0 := by
  rw [← map_one (Ideal.Quotient.mk (koszulIdeal 2)), koszulDifferential_mk,
    Derivation.map_one_eq_zero, map_zero]

/-- An algebra map sending each variable into the piece of its weight sends a
weighted-homogeneous polynomial into the piece of its weight. -/
theorem aeval_mem {ι B : Type} [CommRing B] [Algebra (ZMod 2) B] (M : ℕ → Submodule (ZMod 2) B)
    (one_mem : (1 : B) ∈ M 0) (mul_mem : ∀ a b (x y : B), x ∈ M a → y ∈ M b → x * y ∈ M (a + b))
    (wt : ι → ℕ) (f : MvPolynomial ι (ZMod 2) →ₐ[ZMod 2] B) (hf : ∀ i, f (X i) ∈ M (wt i))
    {p : MvPolynomial ι (ZMod 2)} {σ : ℕ} (hp : IsWeightedHomogeneous wt p σ) : f p ∈ M σ := by
  have hmono (d : ι →₀ ℕ) : f (monomial d 1) ∈ M (Finsupp.weight wt d) := by
    induction d using Finsupp.induction_linear with
    | zero => simpa only [map_zero, monomial_zero', C_1, map_one] using one_mem
    | add d d' hd hd' =>
      rw [← mul_one (1 : ZMod 2), ← monomial_mul, map_mul, map_add]
      exact mul_mem _ _ _ _ hd hd'
    | single i k =>
      rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
      induction k with
      | zero => simpa only [zero_mul, pow_zero] using one_mem
      | succ k ih => rw [pow_succ, add_mul, one_mul]; exact mul_mem _ _ _ _ ih (hf i)
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← hp (mem_support_iff.1 hd), show monomial d (coeff d p) = coeff d p • monomial d 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact Submodule.smul_mem _ _ (hmono d)

/-- The `v`-degree is additive. -/
theorem koszulDegree_mul (a b : ℕ) (x y : KoszulAlgebra 2) (hx : x ∈ koszulDegree 2 a)
    (hy : y ∈ koszulDegree 2 b) : x * y ∈ koszulDegree 2 (a + b) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p * q, IsWeightedHomogeneous.mul hp hq,
    map_mul (Ideal.Quotient.mkₐ (ZMod 2) (koszulIdeal 2)) p q⟩

/-- Classes of weighted-homogeneous polynomials lie in `koszulDegree`. -/
theorem mk_mem_koszulDegree {p : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)} {σ : ℕ}
    (hp : IsWeightedHomogeneous (Sum.elim (fun _ ↦ (0 : ℕ)) fun _ ↦ 1) p σ) :
    Ideal.Quotient.mk (koszulIdeal 2) p ∈ koszulDegree 2 σ :=
  ⟨p, hp, rfl⟩

/-- Every `φ(x)` is a `δ`-cycle. -/
theorem koszulDifferential_phi_mk (p : RStar) :
    koszulDifferential 2 (phi (Ideal.Quotient.mk barIdeal p)) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show Ideal.Quotient.mk barIdeal (C a) = algebraMap (ZMod 2) RBar a from rfl,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, koszulDifferential_one,
      smul_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, map_mul, koszulDifferential_mul, hp, mul_zero, add_zero]
    refine (congrArg (_ * ·) ?_).trans (mul_zero _)
    match i with
    | 0 =>
      rw [phi_mk_X0, koszulDifferential_mk]
      simp only [koszulDerivation, mkDerivation_X, Sum.elim_inr, Pi.zero_apply, map_zero]
    | 1 =>
      have hD : koszulDerivation (X (.inl 0) ^ 2 * X (.inr 0) + X (.inr 1)) = 0 := by
        simp only [koszulDerivation, map_add, Derivation.leibniz, Derivation.leibniz_pow,
          mkDerivation_X, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, smul_eq_mul,
          nsmul_eq_mul, Nat.cast_ofNat]
        linear_combination (X (.inl 0) * X (.inr 0) ^ 2) * two_eq_zero
      rw [phi_mk_X1, koszulDifferential_mk, hD, map_zero]
    | 2 =>
      have hD : koszulDerivation (X (.inl 1) * X (.inr 0) + X (.inl 0) * X (.inr 1)) = 0 := by
        simp only [koszulDerivation, map_add, Derivation.leibniz, mkDerivation_X, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, smul_eq_mul]
        linear_combination (X (.inr 0) * X (.inr 1)) * two_eq_zero
      rw [phi_mk_X2, koszulDifferential_mk, hD, map_zero]

/-- Characterisation: `φ(R̄^σ) ⊆ Ω^σ_{A(1)_*}(E(ξ₁²))` for every `σ`, so that `φ^σ : R̄^σ → Ω^σ`
is well defined and `cok(φ^σ) = Ω^σ/im(φ^σ)` (catches `φ(x₆) = ξ₁v₀ + v₁`, not a cycle).
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
theorem phi_mem_aOneSyzygy (σ : ℕ) (x : RBar) (hx : x ∈ barPiece σ) : phi x ∈ aOneSyzygy σ := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨aeval_mem (koszulDegree 2) (mk_mem_koszulDegree (isWeightedHomogeneous_one (ZMod 2) _))
    koszulDegree_mul 1 (phi.comp (Ideal.Quotient.mkₐ (ZMod 2) barIdeal)) (fun i ↦ ?_) hp,
    koszulDifferential_phi_mk p⟩
  rw [Pi.one_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  match i with
  | 0 => rw [phi_mk_X0]; exact mk_mem_koszulDegree (isWeightedHomogeneous_X (ZMod 2) _ _)
  | 1 =>
    rw [phi_mk_X1]
    exact mk_mem_koszulDegree (IsWeightedHomogeneous.add
      (((isWeightedHomogeneous_X (ZMod 2) _ (Sum.inl 0)).pow 2).mul (isWeightedHomogeneous_X _ _ _))
      (isWeightedHomogeneous_X _ _ _))
  | 2 =>
    rw [phi_mk_X2]
    exact mk_mem_koszulDegree (IsWeightedHomogeneous.add
      ((isWeightedHomogeneous_X (ZMod 2) _ (Sum.inl 1)).mul (isWeightedHomogeneous_X _ _ _))
      ((isWeightedHomogeneous_X (ZMod 2) _ (Sum.inl 0)).mul (isWeightedHomogeneous_X _ _ _)))

/-- `ξ₁ ∈ A(1)_*`. -/
abbrev xiOne : DualTwo.FiniteDual 1 := Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (X 0)

/-- `ξ̄₂ ∈ A(1)_*`. -/
abbrev xiBarTwo : DualTwo.FiniteDual 1 :=
  Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2)

/-- `(π ⊗ 1)ν(x₄) = 1 ⊗ x₄`. -/
theorem coactOne_X0 : coactOne (X 0) = 1 ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val_zero,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]

/-- `(π ⊗ 1)ν(x₆) = 1 ⊗ x₆ + ξ₁² ⊗ x₄`. -/
theorem coactOne_X1 : coactOne (X 1) = 1 ⊗ₜ X 1 + (xiOne ^ 2) ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    map_add, Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq, add_right_inj]
  rfl

/-- `(π ⊗ 1)ν(x₇) = 1 ⊗ x₇ + ξ₁ ⊗ x₆ + ξ̄₂ ⊗ x₄`. -/
theorem coactOne_X2 : coactOne (X 2) = 1 ⊗ₜ X 2 + xiOne ⊗ₜ X 1 + xiBarTwo ⊗ₜ X 0 := by
  simp only [coactOne, coactTwo, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_pow,
    AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val, map_add,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]
  rfl

/-- `φ(x₄) = v₀`. -/
theorem phi_x4 : phi (Ideal.Quotient.mk barIdeal (X 0)) = aOneGen (.inr 0) := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp only [Fin.isValue, RingHom.coe_coe, aeval_X, Matrix.cons_val_zero]

/-- `φ(x₆) = ξ₁²v₀ + v₁`. -/
theorem phi_x6 : phi (Ideal.Quotient.mk barIdeal (X 1)) =
    aOneGen (.inl 0) ^ 2 * aOneGen (.inr 0) + aOneGen (.inr 1) := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp only [Fin.isValue, RingHom.coe_coe, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- `φ(x₇) = ξ̄₂v₀ + ξ₁v₁`. -/
theorem phi_x7 : phi (Ideal.Quotient.mk barIdeal (X 2)) =
    aOneGen (.inl 1) * aOneGen (.inr 0) + aOneGen (.inl 0) * aOneGen (.inr 1) := by
  rw [phi, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp only [Fin.isValue, RingHom.coe_coe, aeval_X, Matrix.cons_val]

/-- The coaction of `K(2)` on its generators. -/
theorem aOneCoaction_aOneGen (i : Fin 2 ⊕ Fin 2) :
    aOneCoaction (aOneGen i) = Sum.elim
      ![xiOne ⊗ₜ 1 + 1 ⊗ₜ aOneGen (.inl 0),
        xiBarTwo ⊗ₜ 1 + xiOne ⊗ₜ (aOneGen (.inl 0) ^ 2) + 1 ⊗ₜ aOneGen (.inl 1)]
      (fun i ↦ 1 ⊗ₜ aOneGen (.inr i)) i := by
  rw [aOneCoaction, aOneGen, Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  rw [RingHom.coe_coe, aeval_X]
  rfl

/-- `ν(ξ₁) = ξ₁ ⊗ 1 + 1 ⊗ ξ₁`. -/
theorem aOneCoaction_xi1 : aOneCoaction (aOneGen (.inl 0)) = xiOne ⊗ₜ 1 + 1 ⊗ₜ aOneGen (.inl 0) :=
  aOneCoaction_aOneGen _

/-- `ν(ξ̄₂) = ξ̄₂ ⊗ 1 + ξ₁ ⊗ ξ₁² + 1 ⊗ ξ̄₂`. -/
theorem aOneCoaction_xiBar2 : aOneCoaction (aOneGen (.inl 1)) =
    xiBarTwo ⊗ₜ 1 + xiOne ⊗ₜ (aOneGen (.inl 0) ^ 2) + 1 ⊗ₜ aOneGen (.inl 1) :=
  aOneCoaction_aOneGen _

/-- `ν(vᵢ) = 1 ⊗ vᵢ`. -/
theorem aOneCoaction_v (i : Fin 2) : aOneCoaction (aOneGen (.inr i)) = 1 ⊗ₜ aOneGen (.inr i) :=
  aOneCoaction_aOneGen _

/-- `ν(ξ₁²) = ξ₁² ⊗ 1 + 1 ⊗ ξ₁²`. -/
theorem aOneCoaction_aOneGen_sq :
    aOneCoaction (aOneGen (.inl 0) ^ 2) = (xiOne ^ 2) ⊗ₜ 1 + 1 ⊗ₜ (aOneGen (.inl 0) ^ 2) := by
  have h2 : (2 : DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2)) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  rw [show aOneCoaction (aOneGen (.inl 0) ^ 2) = aOneCoaction (aOneGen (.inl 0)) ^ 2 from
    aOneCoaction.toRingHom.map_pow _ _, aOneCoaction_xi1,
    add_sq (α := DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2), Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, one_pow]
  linear_combination (xiOne ⊗ₜ[ZMod 2] (1 : KoszulAlgebra 2) * 1 ⊗ₜ aOneGen (.inl 0)) * h2

/-- `ν` is multiplicative. -/
theorem aOneCoaction_mul (x y : KoszulAlgebra 2) :
    aOneCoaction (x * y) = aOneCoaction x * aOneCoaction y := aOneCoaction.toRingHom.map_mul x y

/-- Characterisation: `φ` is a map of `A(1)_*`-comodule algebras,
`ν ∘ φ ∘ q = (1 ⊗ φ ∘ q) ∘ (π ⊗ 1)ν` on `R_*`; as the coaction of `R̄^σ` is the one induced from
`(π ⊗ 1)ν` along `q`, each `φ^σ` is a comodule map (catches `φ(x₆) = ξ₁v₀ + v₁`, where
`ν(ξ₁v₀) ≠ ξ₁² ⊗ v₀ + 1 ⊗ ξ₁v₀`).
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
theorem aOneCoaction_phi : aOneCoaction.comp (phi.comp (Ideal.Quotient.mkₐ (ZMod 2) barIdeal)) =
    (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) (DualTwo.FiniteDual 1))
      (phi.comp (Ideal.Quotient.mkₐ (ZMod 2) barIdeal))).comp coactOne := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  match i with
  | 0 =>
    rw [coactOne_X0, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      phi_x4, aOneCoaction_v]
    rfl
  | 1 =>
    rw [coactOne_X1, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, phi_x6, phi_x4, map_add,
      aOneCoaction_mul, aOneCoaction_aOneGen_sq, aOneCoaction_v, aOneCoaction_v,
      Distrib.right_distrib (R := DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2),
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      tmul_add]
    simp only [AlgHom.coe_id, id_eq, one_mul]
    abel
  | 2 =>
    rw [coactOne_X2, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, phi_x7, phi_x6, phi_x4,
      map_add, aOneCoaction_mul, aOneCoaction_mul, aOneCoaction_xiBar2, aOneCoaction_xi1,
      aOneCoaction_v, aOneCoaction_v,
      Distrib.right_distrib (R := DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2),
      Distrib.right_distrib (R := DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2),
      Distrib.right_distrib (R := DualTwo.FiniteDual 1 ⊗[ZMod 2] KoszulAlgebra 2),
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    simp only [AlgHom.coe_id, id_eq, mul_one, one_mul, tmul_add]
    abel

/-- Characterisation: `ψ¹(φ¹(x₄)) = 0`, the cokernel is taken modulo `im φ¹` (catches `φ^σ = 0`,
so that `cok(φ^σ) = Ω^σ`).
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
theorem psi_phi_x4 : psi 1 ⟨_, phi_x4_mem⟩ = 0 := by
  exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2
    ⟨⟨Ideal.Quotient.mk barIdeal (X 0), X 0, isHomogeneous_X (ZMod 2) 0, rfl⟩, rfl⟩))

/-- Characterisation: `ψ^σ` is onto `cok(φ^σ)` (catches `ψ^σ = 0`).
Catalogue: ht-def-the-comparison-map-phi-r-bar-direct-sum-of-syzygies-and-phi. -/
theorem psi_surjective (σ : ℕ) : Function.Surjective (psi σ) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Agreement: the map on Ext induced by the identity chain map is the identity (catches an
`extMap` not given by post-composition).
Catalogue: ht-def-the-ko-module-g. -/
theorem extMap_id {L N Γ : Type} [AddCommGroup L] [Module (ZMod 2) L] [AddCommGroup N]
    [Module (ZMod 2) N] [AddCommGroup Γ] [Module (ZMod 2) Γ] [Coalgebra (ZMod 2) Γ]
    (P : LeftComodule (ZMod 2) Γ L) {Q : LeftComodule (ZMod 2) Γ N} (I : Q.InjectiveResolution)
    (s : ℕ) :
    LeftComodule.extMap P (𝟙 I.X) (fun t ↦ show (I.comod t).coact ∘ₗ LinearMap.id =
      LinearMap.lTensor Γ LinearMap.id ∘ₗ (I.comod t).coact by
        rw [LinearMap.lTensor_id, LinearMap.comp_id, LinearMap.id_comp]) s = 𝟙 _ := by
  unfold LeftComodule.extMap
  refine (congrArg (HomologicalComplex.homologyMap · s) ?_).trans
    (HomologicalComplex.homologyMap_id _ s)
  refine HomologicalComplex.hom_ext _ _ fun t ↦ ModuleCat.hom_ext
    (LinearMap.ext fun g ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_))
  rfl

section ExtMap

variable {L N N' N'' Γ : Type} [AddCommGroup L] [Module (ZMod 2) L] [AddCommGroup N]
  [Module (ZMod 2) N] [AddCommGroup N'] [Module (ZMod 2) N'] [AddCommGroup N'']
  [Module (ZMod 2) N''] [AddCommGroup Γ] [Module (ZMod 2) Γ] [Coalgebra (ZMod 2) Γ]
  (P : LeftComodule (ZMod 2) Γ L) {Q : LeftComodule (ZMod 2) Γ N}
  {Q' : LeftComodule (ZMod 2) Γ N'} {Q'' : LeftComodule (ZMod 2) Γ N''}
  {I : Q.InjectiveResolution} {I' : Q'.InjectiveResolution} {I'' : Q''.InjectiveResolution}

/-- A composite of comodule chain maps is a comodule chain map. -/
theorem comp_mem_hom (f : I.X ⟶ I'.X) (g : I'.X ⟶ I''.X)
    (hf : ∀ s, (f.f s).hom ∈ (I.comod s).hom (I'.comod s))
    (hg : ∀ s, (g.f s).hom ∈ (I'.comod s).hom (I''.comod s)) (s : ℕ) :
    ((f ≫ g).f s).hom ∈ (I.comod s).hom (I''.comod s) := by
  have hf' : (I'.comod s).coact ∘ₗ (f.f s).hom = (f.f s).hom.lTensor Γ ∘ₗ (I.comod s).coact :=
    hf s
  have hg' : (I''.comod s).coact ∘ₗ (g.f s).hom = (g.f s).hom.lTensor Γ ∘ₗ (I'.comod s).coact :=
    hg s
  show (I''.comod s).coact ∘ₗ ((f ≫ g).f s).hom =
    ((f ≫ g).f s).hom.lTensor Γ ∘ₗ (I.comod s).coact
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, ← LinearMap.comp_assoc, hg',
    LinearMap.comp_assoc, hf', LinearMap.lTensor_comp, LinearMap.comp_assoc]

/-- A zero chain map induces zero on Ext. -/
theorem extMap_eq_zero (f : I.X ⟶ I'.X) (hf : ∀ s, (f.f s).hom ∈ (I.comod s).hom (I'.comod s))
    (h : f = 0) (s : ℕ) : LeftComodule.extMap P f hf s = 0 := by
  subst h
  unfold LeftComodule.extMap
  refine (congrArg (HomologicalComplex.homologyMap · s) ?_).trans
    (HomologicalComplex.homologyMap_zero _ _ s)
  refine HomologicalComplex.hom_ext _ _ fun t ↦ ModuleCat.hom_ext
    (LinearMap.ext fun g ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_))
  rfl

/-- Characterisation: `extMap` is functorial, `(g ∘ f)_* = g_* ∘ f_*` (catches an `extMap` that
does not compose, e.g. one through a fixed non-natural map).
Catalogue: ht-def-the-ko-module-g. -/
theorem extMap_comp (f : I.X ⟶ I'.X) (g : I'.X ⟶ I''.X)
    (hf : ∀ s, (f.f s).hom ∈ (I.comod s).hom (I'.comod s))
    (hg : ∀ s, (g.f s).hom ∈ (I'.comod s).hom (I''.comod s))
    (hfg : ∀ s, ((f ≫ g).f s).hom ∈ (I.comod s).hom (I''.comod s)) (s : ℕ) :
    LeftComodule.extMap P (f ≫ g) hfg s =
      LeftComodule.extMap P f hf s ≫ LeftComodule.extMap P g hg s := by
  unfold LeftComodule.extMap
  rw [← HomologicalComplex.homologyMap_comp]
  refine congrArg (HomologicalComplex.homologyMap · s) ?_
  refine HomologicalComplex.hom_ext _ _ fun t ↦ ModuleCat.hom_ext
    (LinearMap.ext fun g ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_))
  rfl

end ExtMap

variable [Coalgebra (ZMod 2) (DualTwo.FiniteDual 1)]

/-- Degenerate: when the lift of `ψ^σ` is zero, `G^σ` is all of `ku_σ^{s,*}` (catches `G^σ = 0`
or `G^σ` the image instead of the kernel).
Catalogue: ht-def-the-ko-module-g. -/
theorem koModuleG_eq_top_of_lift_eq_zero {σ : ℕ} (P : PsiLift σ) (h : P.lift = 0) (s : ℕ) :
    koModuleG P s = ⊤ := by
  rw [koModuleG, LinearMap.ker_eq_top, extMap_eq_zero _ P.lift P.lift_hom h]
  exact ModuleCat.hom_zero

/-- Characterisation: `G^σ` is all of `ku_σ^{s,*}` exactly when `ψ^σ_*` vanishes (catches
`G^σ = ku_σ^{s,*}`, the kernel condition dropped).
Catalogue: ht-def-the-ko-module-g. -/
theorem koModuleG_eq_top_iff {σ : ℕ} (P : PsiLift σ) (s : ℕ) :
    koModuleG P s = ⊤ ↔
      LeftComodule.extMap (LeftComodule.trivial (ZMod 2) P.omega.unit) P.lift P.lift_hom s = 0 := by
  rw [koModuleG, LinearMap.ker_eq_top]
  exact ⟨fun h ↦ ModuleCat.hom_ext (h.trans ModuleCat.hom_zero.symm),
    fun h ↦ (congrArg ModuleCat.Hom.hom h).trans ModuleCat.hom_zero⟩

/-- Characterisation: for a comodule chain map `f` into the resolution of `Ω^σ` whose composite
with the lift of `ψ^σ` is zero, `im(f_*) ⊆ G^σ`; for `f` a lift of `φ^σ` this is the half
`im(φ^σ_*) ⊆ G^σ` of Lemma 3.24 that follows from `ψ^σφ^σ = 0` (catches `G^σ = 0`, or `G^σ` a
kernel of a map other than `ψ^σ_*`).
Catalogue: ht-def-the-ko-module-g. -/
theorem range_extMap_le_koModuleG {σ : ℕ} (P : PsiLift σ)
    (D : AOneComodule (barPiece σ) (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap
      coactOne.toLinearMap)
    (f : D.resolution.X ⟶ P.omega.resolution.X)
    (hf : ∀ s, (f.f s).hom ∈ (D.resolution.comod s).hom (P.omega.resolution.comod s))
    (hzero : f ≫ P.lift = 0) (s : ℕ) :
    LinearMap.range (LeftComodule.extMap (LeftComodule.trivial (ZMod 2) P.omega.unit) f hf s).hom
      ≤ koModuleG P s := by
  rintro _ ⟨b, rfl⟩
  have hfg := comp_mem_hom f P.lift hf P.lift_hom
  have h := extMap_comp (LeftComodule.trivial (ZMod 2) P.omega.unit) f P.lift hf P.lift_hom hfg s
  rw [extMap_eq_zero _ _ hfg hzero] at h
  show (LeftComodule.extMap _ P.lift P.lift_hom s).hom
    ((LeftComodule.extMap _ f hf s).hom b) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← h, ModuleCat.hom_zero, LinearMap.zero_apply]

section PhiLift

variable {σ : ℕ} {D : ∀ τ, AOneComodule (barPiece τ)
  (Ideal.Quotient.mkₐ (ZMod 2) barIdeal).toLinearMap coactOne.toLinearMap} {P : PsiLift σ}

omit [Coalgebra (ZMod 2) (DualTwo.FiniteDual 1)] in
/-- `ψ^σ` kills `φ^σ(x)`. -/
theorem psi_phiPiece (x : barPiece σ) (hx : phiPiece σ x ∈ aOneSyzygy σ) :
    psi σ ⟨phiPiece σ x, hx⟩ = 0 :=
  Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x))

/-- The lift of `ψ^σ` kills the coaugmentation of `φ^σ(x)`. -/
theorem lift_ι_phiPiece (P : PsiLift σ) (x : barPiece σ) (hx : phiPiece σ x ∈ aOneSyzygy σ) :
    (P.lift.f 0).hom (P.omega.resolution.ι ⟨phiPiece σ x, hx⟩) = 0 := by
  have hl := LinearMap.congr_fun P.lift_ι ⟨phiPiece σ x, hx⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hl
  rw [hl, psi_phiPiece, map_zero]

/-- Degree `0` of the composite of the lifts. -/
theorem comp_lift_f_zero (Φ : PhiLift D P) :
    ((Φ.phiLift ≫ P.lift).f 0).hom = (P.lift.f 0).hom ∘ₗ (Φ.phiLift.f 0).hom := by
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp]

/-- Characterisation: `ψ^σ ∘ φ^σ = 0` on resolutions in degree `0`: the lift of `φ^σ` followed by
the lift of `ψ^σ` kills the image of `R̄^σ` (catches a lift not restricting to `φ^σ`).
Catalogue: ht-not-notation-x-4-for-classes-in-the-davis-mahowald-e1-term-1. -/
theorem phiLift_comp_lift_ι (Φ : PhiLift D P) (x : barPiece σ) :
    ((Φ.phiLift ≫ P.lift).f 0).hom ((D σ).resolution.ι x) = 0 := by
  obtain ⟨hx, h⟩ := Φ.phiLift_ι x
  rw [comp_lift_f_zero, LinearMap.comp_apply, h, lift_ι_phiPiece]

/-- Characterisation: `φ^σ_*` followed by `ψ^σ_*` is induced by the composite of the lifts
(catches a `φ^σ_*` not induced by `phiLift`, e.g. zero).
Catalogue: ht-not-notation-x-4-for-classes-in-the-davis-mahowald-e1-term-1. -/
theorem phiExt_comp_extMap_lift (Φ : PhiLift D P) (s : ℕ) :
    Φ.phiExt s ≫ LeftComodule.extMap _ P.lift P.lift_hom s =
      LeftComodule.extMap (LeftComodule.trivial (ZMod 2) P.omega.unit) (Φ.phiLift ≫ P.lift)
        (comp_mem_hom _ _ Φ.phiLift_hom P.lift_hom) s :=
  (extMap_comp _ _ _ _ _ _ s).symm

/-- Characterisation: the class `a x₄^σ` determines `a` (catches a notation whose classes are not
tied to `φ^σ_*`).
Catalogue: ht-not-notation-x-4-for-classes-in-the-davis-mahowald-e1-term-1. -/
theorem xFour_unique (Φ : PhiLift D P) {s : ℕ}
    {a a' : (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext P.omega.resolution s}
    {b : (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext (D σ).resolution s}
    (h : XFour Φ s a b) (h' : XFour Φ s a' b) : a = a' :=
  h.symm.trans h'

/-- Characterisation: when the lifts of `φ^σ` and `ψ^σ` compose to zero, every `a` with a class
`a x₄^σ` lies in `G^σ` (catches the same).
Catalogue: ht-not-notation-x-4-for-classes-in-the-davis-mahowald-e1-term-1. -/
theorem mem_koModuleG_of_xFour (Φ : PhiLift D P) (hzero : Φ.phiLift ≫ P.lift = 0) {s : ℕ}
    {a : (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext P.omega.resolution s}
    {b : (LeftComodule.trivial (ZMod 2) P.omega.unit).Ext (D σ).resolution s}
    (h : XFour Φ s a b) : a ∈ koModuleG P s := by
  rw [← h]
  exact range_extMap_le_koModuleG P (D σ) Φ.phiLift Φ.phiLift_hom hzero s ⟨b, rfl⟩

end PhiLift

end SteenrodAlgebra.DavisMahowald.KoComparisonSanity

namespace SteenrodAlgebra.DavisMahowald.KoComparisonSanity

open AOne

/-- `truncate` on a monomial. -/
theorem truncate_monomial (m : Fin 3 →₀ ℕ) (c : ZMod 2) :
    truncate (monomial m c) = if m 2 < 4 then monomial m c else 0 := by
  have h : monomial m c = c • basisMonomials (Fin 3) (ZMod 2) m := by
    simp only [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, truncate, Module.Basis.constr_basis]
  split_ifs
  · simp only [coe_basisMonomials]
  · simp only [smul_zero]

/-- `S(1) = 1`. -/
theorem sectionMap_one : sectionMap (1 : RBar) = 1 := by
  rw [← map_one (Ideal.Quotient.mk barIdeal)]
  show truncate 1 = 1
  rw [← C_1, C_apply, truncate_monomial]
  simp only [Fin.isValue, Finsupp.coe_zero, Pi.zero_apply, Nat.ofNat_pos, ↓reduceIte,
    monomial_zero', C_1]

/-- The summand `k = 1` of the splitting carries `1` to `x₄⁷ = x₇⁴` (catches the
`x₈⁷ = x₇⁸`-splitting in place of the `x₄⁷`-splitting).
Catalogue: ht-con-the-s-induced-splitting-of-e1. -/
theorem e1Splitting_single_one : e1Splitting (Finsupp.single 1 1) = (X 2 : RStar) ^ 4 := by
  simp only [e1Splitting, Fin.isValue, Finsupp.lsum_single, mul_one, LinearMap.coe_comp,
    Function.comp_apply, sectionMap_one, LinearMap.mulRight_apply, one_mul]

/-- Degenerate: the summand `k = 0` is `S` itself, `1 ↦ 1` (catches a splitting offset by one
power of `x₄⁷`, `r x₇^{4k} ↦ S(r)x₇^{4(k+1)}`).
Catalogue: ht-con-the-s-induced-splitting-of-e1. -/
theorem e1Splitting_single_zero : e1Splitting (Finsupp.single 0 1) = 1 := by
  simp only [e1Splitting, Fin.isValue, Finsupp.lsum_single, mul_zero, pow_zero,
    LinearMap.mulRight_one, LinearMap.id_comp, sectionMap_one]

/-- Characterisation: `x₈⁷ = x₇⁸` vanishes in `R_*/(x₈⁷)`.
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
theorem x7_pow_eight_eq_zero : (Ideal.Quotient.mk _ (X 2 ^ 8) : RBarBar) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- Non-instance: `x₄⁷ = x₇⁴` survives in `R_*/(x₈⁷)` (catches `Ē̄₁` confused with `Ē₁`, i.e.
the quotient by `x₇⁴`).
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
theorem x7_pow_four_ne_zero : (Ideal.Quotient.mk _ (X 2 ^ 4) : RBarBar) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact pow_ne_zero 4 (X_ne_zero 2) hc
  have hd := congrArg totalDegree hc
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero 2)) hc0, totalDegree_X_pow,
    totalDegree_X_pow] at hd
  omega

/-- `(0, 1) ↦ x₄⁷`, the class of `x₇⁴` in `Ē̄₁` (catches `x₈⁷` in place of `x₄⁷`).
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
theorem barBarSplitting_zero_one :
    barBarSplitting (0, 1) = (Ideal.Quotient.mk _ (X 2 ^ 4) : RBarBar) := by
  simp only [barBarSplitting, Fin.isValue, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
    Ideal.Quotient.mkₐ_eq_mk, Function.comp_apply, LinearMap.coprod_apply, map_zero, sectionMap_one,
    LinearMap.mulRight_apply, one_mul, zero_add, map_pow]

variable [Coalgebra (ZMod 2) (DualTwo.FiniteDual 1)]

/-- Degenerate: `Ē̄₁^{σ,s} = 0` for `s < σ` (catches the vanishing range inverted).
Catalogue: ht-con-x87-periodicity-and-the-long-exact-sequence-3-6-for-the-davi. -/
theorem e1BarBar_subsingleton (D : ∀ σ, AOneComodule (barBarPiece σ)
    (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {(X 2 : RStar) ^ 8})).toLinearMap
      coactOne.toLinearMap) {σ s : ℕ} (h : s < σ) : Subsingleton (e1BarBar D σ s) := by
  rw [e1BarBar, if_neg (by omega)]
  exact inferInstanceAs (Subsingleton PUnit)

end SteenrodAlgebra.DavisMahowald.KoComparisonSanity


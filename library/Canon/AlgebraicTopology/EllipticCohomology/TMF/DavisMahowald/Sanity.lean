import Canon.AlgebraicTopology.EllipticCohomology.TMF.DavisMahowald

open TensorProduct MvPolynomial

namespace SteenrodAlgebra.DavisMahowald

/-- The coaction `m ↦ 1 ⊗ m` of the trivial comodule `𝔽₃` (the library's `LeftComodule.trivial`
along the group-like `1`). -/
local notation "ν₀" =>
  LeftComodule.coact (LeftComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero))

/-- `ξ₁³ = 0` in `Λ_*`. -/
theorem xi_pow_three : xi ^ 3 = 0 := by
  show AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) ^ 3 = 0
  rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self

/-- `ξ₁ ≠ 0` in `Λ_*`. -/
theorem xi_ne_zero : xi ≠ 0 := by
  show AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) ≠ 0
  rw [← AdjoinRoot.mk_X, Ne, AdjoinRoot.mk_eq_zero]
  rintro ⟨q, hq⟩
  rw [mul_comm] at hq
  have := congrArg (fun p : Polynomial (ZMod 3) => p.coeff 1) hq
  simp [Polynomial.coeff_mul_X_pow'] at this

/-- The Koszul differential sends `τ₀, τ₁, θ₂` to `x₁, x₅, x₉`. -/
theorem koszulDifferential_koszulGenerator (i : Fin 3) :
    koszulDifferential (koszulGenerator i) = algebraMap ResolutionPoly KoszulAlgebra (X i) := by
  simp [koszulDifferential, koszulGenerator, CliffordAlgebra.contractLeft_ι,
    Finsupp.linearCombination_single]

/-- The Koszul differential squares to zero: `d ∘ d = 0`. -/
theorem koszulDifferential_sq (x : KoszulAlgebra) :
    koszulDifferential (koszulDifferential x) = 0 := by
  simp only [koszulDifferential, CliffordAlgebra.contractLeft_contractLeft]

/-- The Koszul sign: `d(τ₀ τ₁) = x₁ τ₁ - x₅ τ₀`. -/
theorem koszulDifferential_tau0_tau1 :
    koszulDifferential (koszulGenerator 0 * koszulGenerator 1) =
      (X 0 : ResolutionPoly) • koszulGenerator 1 - (X 1 : ResolutionPoly) • koszulGenerator 0 := by
  simp only [koszulDifferential, koszulGenerator, Fin.isValue, CliffordAlgebra.contractLeft_ι_mul,
    Finsupp.linearCombination_single, smul_eq_mul, one_mul, Algebra.smul_def, Algebra.commutes,
    CliffordAlgebra.contractLeft_ι]

/-- Coassociativity of `ν` on `x₉`: `(ψ ⊗ 1)ν(x₉) = (1 ⊗ ν)ν(x₉)`. -/
theorem coaction_coassoc_X_two :
    TensorProduct.assoc (ZMod 3) DualPZero DualPZero ResolutionPoly
        (TensorProduct.map DualPZero.comul.toLinearMap LinearMap.id (coaction (X 2))) =
      TensorProduct.map LinearMap.id coaction.toLinearMap (coaction (X 2)) := by
  have h3 : ((3 : ℕ) : DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ResolutionPoly)) = 0 := by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  simp only [coaction, aeval_X, Matrix.cons_val, map_add, map_sub, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, LinearMap.id_apply, DualPZero.comul, AdjoinRoot.liftAlgHom_root,
    map_one, pow_two, map_mul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, Algebra.TensorProduct.one_def, add_tmul,
    TensorProduct.assoc_tmul, tmul_add, tmul_sub]
  linear_combination -(xi ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (X 0 : ResolutionPoly))) * h3

/-- `Δ = x₉³` is a comodule primitive: `ν(Δ) = 1 ⊗ Δ`. -/
theorem coaction_discriminant : coaction discriminant = 1 ⊗ₜ discriminant := by
  have h3 := map_natCast (algebraMap (ZMod 3) (DualPZero ⊗[ZMod 3] ResolutionPoly)) 3
  rw [ZMod.natCast_self, map_zero] at h3
  have kA : ∀ u v : DualPZero ⊗[ZMod 3] ResolutionPoly, (u + v) ^ 3 = u ^ 3 + v ^ 3 :=
    fun u v => by linear_combination -(u ^ 2 * v + u * v ^ 2) * h3
  have kS : ∀ u v : DualPZero ⊗[ZMod 3] ResolutionPoly, (u - v) ^ 3 = u ^ 3 - v ^ 3 :=
    fun u v => by linear_combination (u ^ 2 * v - u * v ^ 2) * h3
  have hxi2 : (xi ^ 2) ^ 3 = 0 := by rw [← pow_mul, pow_mul', xi_pow_three]; norm_num
  simp only [discriminant, map_pow, coaction, aeval_X, Matrix.cons_val, kA, kS,
    Algebra.TensorProduct.tmul_pow, one_pow, xi_pow_three, hxi2, zero_tmul, sub_zero, add_zero]

/-- `c₄ = x₅² + x₁x₉` is a comodule primitive: `ν(c₄) = 1 ⊗ c₄`. -/
theorem coaction_c4 : coaction c4 = 1 ⊗ₜ c4 := by
  have h3 := map_natCast (algebraMap (ZMod 3) (DualPZero ⊗[ZMod 3] ResolutionPoly)) 3
  rw [ZMod.natCast_self, map_zero] at h3
  have e0 : coaction (X 0) = 1 ⊗ₜ X 0 := by simp [coaction]
  have e1 : coaction (X 1) = 1 ⊗ₜ X 1 + (xi ⊗ₜ 1) * (1 ⊗ₜ X 0) := by
    simp [coaction, Algebra.TensorProduct.tmul_mul_tmul]
  have e2 : coaction (X 2) =
      1 ⊗ₜ X 2 + (xi ⊗ₜ 1) * (1 ⊗ₜ X 1) - (xi ⊗ₜ 1) ^ 2 * (1 ⊗ₜ X 0) := by
    simp [coaction, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow]
  have r : (1 : DualPZero) ⊗ₜ[ZMod 3] c4 =
      ((1 : DualPZero) ⊗ₜ X 1) ^ 2 + ((1 : DualPZero) ⊗ₜ X 0) * (1 ⊗ₜ X 2) := by
    simp [c4, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow, tmul_add]
  rw [r, c4, map_add, map_pow, map_mul, e0, e1, e2]
  linear_combination
    -((xi ⊗ₜ[ZMod 3] (1 : ResolutionPoly)) * (1 ⊗ₜ X 0) * (1 ⊗ₜ X 1)) * h3

/-- `c₆ = x₅³` is a comodule primitive: `ν(c₆) = 1 ⊗ c₆`. -/
theorem coaction_c6 : coaction c6 = 1 ⊗ₜ c6 := by
  have h3 := map_natCast (algebraMap (ZMod 3) (DualPZero ⊗[ZMod 3] ResolutionPoly)) 3
  rw [ZMod.natCast_self, map_zero] at h3
  have kA : ∀ u v : DualPZero ⊗[ZMod 3] ResolutionPoly, (u + v) ^ 3 = u ^ 3 + v ^ 3 :=
    fun u v => by linear_combination -(u ^ 2 * v + u * v ^ 2) * h3
  simp only [c6, map_pow, coaction, aeval_X, Matrix.cons_val, kA,
    Algebra.TensorProduct.tmul_pow, one_pow, xi_pow_three, zero_tmul, add_zero]

/-- The relation `c₄³ = c₆² + a₀³Δ` in `R_*`. -/
theorem c4_pow_three : c4 ^ 3 = c6 ^ 2 + a0 ^ 3 * discriminant := by
  simp only [c4, c6, a0, discriminant]
  linear_combination ((X 1 ^ 2) ^ 2 * (X 0 * X 2) + X 1 ^ 2 * (X 0 * X 2) ^ 2) *
    (CharP.cast_eq_zero ResolutionPoly 3)

/-- `c₄` is a cocycle of `R_*` of word length `2`, so defines a class of `E₁^{2,2}`. -/
theorem c4_mem_eOne : ∃ h : c4 ∈ LinearMap.ker (cobarDifferential coactionComodule.coact 0),
    Submodule.Quotient.mk ⟨c4, h⟩ ∈ eOne 2 0 := by
  have hd : cobarDifferential coactionComodule.coact 0 c4 = 0 := by
    show (TensorProduct.mk (ZMod 3) DualPZero ResolutionPoly 1 + -coaction.toLinearMap) c4 = 0
    rw [LinearMap.add_apply, LinearMap.neg_apply, TensorProduct.mk_apply,
      AlgHom.toLinearMap_apply, coaction_c4, add_neg_cancel]
  refine ⟨hd, Submodule.mem_map_of_mem (f := Submodule.mkQ _) ?_⟩
  show c4 ∈ homogeneousSubmodule (Fin 3) (ZMod 3) 2
  rw [mem_homogeneousSubmodule]
  exact ((isHomogeneous_X (R := ZMod 3) (i := (1 : Fin 3))).pow 2).add
    ((isHomogeneous_X (R := ZMod 3) (i := (0 : Fin 3))).mul
      (isHomogeneous_X (R := ZMod 3) (i := (2 : Fin 3))))

/-- `h₀ = [ξ₁]` is a cobar cocycle. -/
theorem h0_isCocycle : cobarDifferential ν₀ 1 h0 = 0 := by
  have key : ((TensorProduct.mk (ZMod 3) DualPZero (DualPZero ⊗[ZMod 3] ZMod 3) 1 +
      (-((TensorProduct.assoc (ZMod 3) DualPZero DualPZero (ZMod 3)).toLinearMap ∘ₗ
        TensorProduct.map DualPZero.comul.toLinearMap LinearMap.id) -
        TensorProduct.map LinearMap.id (-ν₀)) :
      DualPZero ⊗[ZMod 3] ZMod 3 →ₗ[ZMod 3] DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3))
        (xi ⊗ₜ[ZMod 3] (1 : ZMod 3))) = 0 := by
    simp [LeftComodule.trivial, GroupLike.val_one,
        DualPZero.comul, TensorProduct.add_tmul, TensorProduct.tmul_neg]
  exact key

/-- `b₀ = [ξ₁|ξ₁²] + [ξ₁²|ξ₁]` is a cobar cocycle. -/
theorem b0_isCocycle : cobarDifferential ν₀ 2 b0 = 0 := by
  have key : ((TensorProduct.mk (ZMod 3) DualPZero
      (DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3)) 1 +
      (-((TensorProduct.assoc (ZMod 3) DualPZero DualPZero
        (DualPZero ⊗[ZMod 3] ZMod 3)).toLinearMap ∘ₗ
          TensorProduct.map DualPZero.comul.toLinearMap LinearMap.id) -
        TensorProduct.map LinearMap.id
          ((-((TensorProduct.assoc (ZMod 3) DualPZero DualPZero (ZMod 3)).toLinearMap ∘ₗ
            TensorProduct.map DualPZero.comul.toLinearMap LinearMap.id) -
            TensorProduct.map LinearMap.id (-ν₀)) :
          DualPZero ⊗[ZMod 3] ZMod 3 →ₗ[ZMod 3] DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3))) :
      DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3) →ₗ[ZMod 3]
        DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3)))
      (xi ⊗ₜ[ZMod 3] ((xi ^ 2) ⊗ₜ[ZMod 3] (1 : ZMod 3)) +
        (xi ^ 2) ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (1 : ZMod 3)))) = 0 := by
    simp only [LeftComodule.trivial, GroupLike.val_one,
        DualPZero.comul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      AdjoinRoot.liftAlgHom_root, pow_two, map_mul, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.add_tmul,
      TensorProduct.assoc_tmul, map_add, TensorProduct.tmul_add, TensorProduct.tmul_neg,
      TensorProduct.tmul_sub]
    abel
  exact key

/-- `h₀ ≠ 0` in `Ext^1_{Λ_*}(𝔽₃, 𝔽₃)`. -/
theorem h0_ne_zero (h : h0 ∈ LinearMap.ker (cobarDifferential ν₀ 1)) :
    (Submodule.Quotient.mk ⟨h0, h⟩ : CobarExt ν₀ 1) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  change h0 ∉ LinearMap.range (cobarDifferential ν₀ 0)
  rintro ⟨x, hx⟩
  have key : ∀ y : ZMod 3,
      (TensorProduct.mk (ZMod 3) DualPZero (ZMod 3) 1 + -ν₀) y = 0 := fun y => by
    simp [LeftComodule.trivial]
  have hd : cobarDifferential ν₀ 0 x = 0 := key x
  rw [hd] at hx
  have hx' : (0 : DualPZero ⊗[ZMod 3] ZMod 3) = xi ⊗ₜ[ZMod 3] (1 : ZMod 3) := hx
  have := congrArg (TensorProduct.rid (ZMod 3) DualPZero) hx'
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at this
  exact xi_ne_zero this.symm

/-- `ψ(ξ₁) = ξ₁ ⊗ 1 + 1 ⊗ ξ₁`. -/
theorem comul_xi : DualPZero.comul xi = xi ⊗ₜ 1 + 1 ⊗ₜ xi := by
  rw [DualPZero.comul, AdjoinRoot.liftAlgHom_root]; try exact add_comm _ _

/-- `ε(ξ₁) = 0`. -/
theorem counit_xi : DualPZero.counit xi = 0 := AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `χ(ξ₁) = -ξ₁`. -/
theorem antipode_xi : DualPZero.antipode xi = -xi := AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Coassociativity of `ψ`: `(ψ ⊗ 1)ψ = (1 ⊗ ψ)ψ` (up to the associator). -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 3) (ZMod 3) (ZMod 3) DualPZero DualPZero
        DualPZero).toAlgHom.comp
      ((Algebra.TensorProduct.map DualPZero.comul (AlgHom.id _ _)).comp DualPZero.comul) =
    (Algebra.TensorProduct.map (AlgHom.id _ _) DualPZero.comul).comp DualPZero.comul := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.coe_coe, comul_xi, map_add,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.assoc_tmul, add_tmul, tmul_add]
  abel

/-- Left counitality of `ψ`: `(ε ⊗ 1)ψ = id`. -/
theorem comul_counit_left :
    (Algebra.TensorProduct.lid (ZMod 3) DualPZero).toAlgHom.comp
      ((Algebra.TensorProduct.map DualPZero.counit (AlgHom.id _ _)).comp DualPZero.comul) =
    AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  simp [comul_xi, counit_xi]

/-- Right counitality of `ψ`: `(1 ⊗ ε)ψ = id`. -/
theorem comul_counit_right :
    (Algebra.TensorProduct.rid (ZMod 3) (ZMod 3) DualPZero).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id _ _) DualPZero.counit).comp DualPZero.comul) =
    AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  simp [comul_xi, counit_xi]

/-- The antipode axiom: `μ(χ ⊗ 1)ψ = ηε`. -/
theorem antipode_mul_left :
    (Algebra.TensorProduct.lmul' (ZMod 3)).comp
      ((Algebra.TensorProduct.map DualPZero.antipode (AlgHom.id _ _)).comp DualPZero.comul) =
    (Algebra.ofId (ZMod 3) DualPZero).comp DualPZero.counit := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, comul_xi, map_add, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one, antipode_xi, Algebra.TensorProduct.lmul'_apply_tmul, mul_one,
    one_mul, counit_xi, map_zero, neg_add_cancel]

/-- The antipode is an involution: `χ ∘ χ = id`. -/
theorem antipode_antipode : DualPZero.antipode.comp DualPZero.antipode = AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, antipode_xi, map_neg, neg_neg, AlgHom.id_apply]

/-- `ν(x₁) = 1 ⊗ x₁`. -/
theorem coaction_X0 : coaction (X 0) = 1 ⊗ₜ X 0 := by simp [coaction]
/-- `ν(x₅) = 1 ⊗ x₅ + ξ₁ ⊗ x₁`. -/
theorem coaction_X1 : coaction (X 1) = 1 ⊗ₜ X 1 + xi ⊗ₜ X 0 := by simp [coaction]
/-- `ν(x₉) = 1 ⊗ x₉ + ξ₁ ⊗ x₅ - ξ₁² ⊗ x₁`. -/
theorem coaction_X2 : coaction (X 2) = 1 ⊗ₜ X 2 + xi ⊗ₜ X 1 - (xi ^ 2) ⊗ₜ X 0 := by
  simp [coaction]

/-- The associator of `Λ_* ⊗ Λ_* ⊗ R_*` on pure tensors. -/
theorem assocR_tmul (a b : DualPZero) (c : ResolutionPoly) :
    Algebra.TensorProduct.assoc (ZMod 3) (ZMod 3) (ZMod 3) DualPZero DualPZero ResolutionPoly
      ((a ⊗ₜ b) ⊗ₜ c) = a ⊗ₜ (b ⊗ₜ c) := rfl

/-- `𝔽₃ ⊗ R_* ≅ R_*` on pure tensors. -/
theorem lidR_tmul (r : ZMod 3) (x : ResolutionPoly) :
    Algebra.TensorProduct.lid (ZMod 3) ResolutionPoly (r ⊗ₜ x) = r • x := rfl

/-- Coassociativity of `ν` on all of `R_*`: `(ψ ⊗ 1)ν = (1 ⊗ ν)ν` (up to the associator). -/
theorem coaction_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 3) (ZMod 3) (ZMod 3) DualPZero DualPZero
        ResolutionPoly).toAlgHom.comp
      ((Algebra.TensorProduct.map DualPZero.comul (AlgHom.id _ _)).comp coaction) =
    (Algebra.TensorProduct.map (AlgHom.id _ _) coaction).comp coaction := by
  have h3 : ((3 : ℕ) : DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ResolutionPoly)) = 0 := by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.coe_coe, coaction_X0,
    coaction_X1, coaction_X2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_sub,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, map_pow, map_mul, comul_xi, pow_two,
    add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Algebra.TensorProduct.one_def, add_tmul, sub_tmul, assocR_tmul,
    tmul_add, tmul_sub]
  · abel
  · linear_combination -(xi ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (X 0 : ResolutionPoly))) * h3

/-- Counitality of `ν` on all of `R_*`: `(ε ⊗ 1)ν = id`. -/
theorem coaction_counit :
    (Algebra.TensorProduct.lid (ZMod 3) ResolutionPoly).toAlgHom.comp
      ((Algebra.TensorProduct.map DualPZero.counit (AlgHom.id _ _)).comp coaction) =
    AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.coe_coe, coaction_X0,
    coaction_X1, coaction_X2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_sub,
    map_pow, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, counit_xi,
    lidR_tmul, zero_smul, one_smul, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- The comparison sends `ξ₁` to the class of `ξ₁` in the library's `Λ_* = P(0)_*`. -/
theorem toReducedPowerQuotient_xi :
    DualPZero.toReducedPowerQuotient xi = RingQuot.mkAlgHom (ZMod 3) _
      (algebraMap (MvPolynomial ℕ (ZMod 3)) (DualOdd 3 ℕ) (X 0)) := by
  show Ideal.Quotient.liftₐ _ _ _ (AdjoinRoot.mk _ Polynomial.X) = _
  exact Polynomial.aeval_X _

/-- The comparison `𝔽₃[ξ₁]/(ξ₁³) → Λ_*` with the library's `P(0)_*` is bijective. -/
theorem toReducedPowerQuotient_bijective :
    Function.Bijective DualPZero.toReducedPowerQuotient := by
  let g : DualOdd 3 ℕ →ₐ[ZMod 3] DualPZero :=
    (aeval fun i : ℕ => if i = 0 then xi else 0).comp
      ((ExteriorAlgebra.algebraMapInv (R := MvPolynomial ℕ (ZMod 3))).restrictScalars (ZMod 3))
  have hg : ∀ ⦃a b⦄, DualOdd.ProfileRel 3 (fun i => 0 + 1 - i) ∅ a b → g a = g b := by
    rintro _ _ (⟨i⟩ | ⟨j, -⟩)
    · simp only [g, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        ExteriorAlgebra.algebraMap_leftInverse, map_pow, aeval_X, map_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simpa using xi_pow_three
      · simp [hi.ne']
    · simp [g, DualOdd.tau, ExteriorAlgebra.algebraMapInv]
  let inv : Λ_* →ₐ[ZMod 3] DualPZero := RingQuot.liftAlgHom (ZMod 3) ⟨g, hg⟩
  have hleft : inv.comp DualPZero.toReducedPowerQuotient = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [toReducedPowerQuotient_xi, RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [g, ExteriorAlgebra.algebraMap_leftInverse]
  refine ⟨fun a b h => by simpa [← AlgHom.comp_apply, hleft] using congrArg inv h, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 3) _ y
  suffices RingQuot.mkAlgHom (ZMod 3) (DualOdd.ProfileRel 3 (fun i => 0 + 1 - i) ∅) z ∈
      DualPZero.toReducedPowerQuotient.range from this
  induction z using ExteriorAlgebra.induction with
  | algebraMap r =>
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add, map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact ⟨xi, toReducedPowerQuotient_xi⟩
      · have := RingQuot.mkAlgHom_rel (ZMod 3) (DualOdd.ProfileRel.xi (p := 3)
          (h := fun i => 0 + 1 - i) (T := ∅) i)
        rw [show 0 + 1 - i = 0 by omega, pow_zero, pow_one, map_zero] at this
        rw [this]; exact Subalgebra.zero_mem _
  | ι m =>
    induction m using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]; exact Subalgebra.zero_mem _
    | add m n hm hn => rw [map_add, map_add]; exact Subalgebra.add_mem _ hm hn
    | single j r =>
      have hτ := RingQuot.mkAlgHom_rel (ZMod 3) (DualOdd.ProfileRel.tau (p := 3)
          (h := fun i => 0 + 1 - i) (T := ∅) j (Set.notMem_empty j))
      rw [map_zero] at hτ
      rw [show (Finsupp.single j r : ℕ →₀ MvPolynomial ℕ (ZMod 3)) = r • Finsupp.single j 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, Algebra.smul_def, map_mul]
      rw [show ExteriorAlgebra.ι (MvPolynomial ℕ (ZMod 3)) (Finsupp.single j 1) = DualOdd.tau 3 j
        from rfl, hτ, mul_zero]
      exact Subalgebra.zero_mem _
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb

/-- With the weights `generatorDegree`, `c₄ = x₅² + x₁x₉` has internal degree `10`. -/
theorem c4_mem_weightedHomogeneousSubmodule :
    c4 ∈ weightedHomogeneousSubmodule (ZMod 3) generatorDegree 10 := by
  rw [mem_weightedHomogeneousSubmodule]
  exact ((isWeightedHomogeneous_X (ZMod 3) generatorDegree 1).pow 2).add
    ((isWeightedHomogeneous_X (ZMod 3) generatorDegree 0).mul
      (isWeightedHomogeneous_X (ZMod 3) generatorDegree 2))

/-- With the weights `generatorDegree`, `Δ = x₉³` has internal degree `27`. -/
theorem discriminant_mem_weightedHomogeneousSubmodule :
    discriminant ∈ weightedHomogeneousSubmodule (ZMod 3) generatorDegree 27 := by
  rw [mem_weightedHomogeneousSubmodule]
  exact (isWeightedHomogeneous_X (ZMod 3) generatorDegree 2).pow 3

/-- `a₀ = x₁` is a comodule primitive: `ν(a₀) = 1 ⊗ a₀`. -/
theorem coaction_a0 : coaction a0 = 1 ⊗ₜ a0 := by simp [coaction, a0]

/-- Non-degeneracy: `c₄³ ≠ c₆²` in `R_*` (the relation needs the `a₀³Δ` term). -/
theorem c4_pow_three_ne : c4 ^ 3 ≠ c6 ^ 2 := by
  intro h
  have h' := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ZMod 3))) h
  simp [c4, c6] at h'

/-- `ν̄` is induced by `ν`: `ν̄ ∘ (R_* → R̄_*) = (1 ⊗ (R_* → R̄_*)) ∘ ν`. -/
theorem reducedCoaction_comp_mk :
    reducedCoaction.comp (Ideal.Quotient.mkₐ (ZMod 3) (Ideal.span {discriminant})) =
      (Algebra.TensorProduct.map (AlgHom.id _ _)
        (Ideal.Quotient.mkₐ (ZMod 3) (Ideal.span {discriminant}))).comp coaction :=
  AlgHom.ext fun _ => rfl

/-- `ν̄(x₉) = 1 ⊗ x₉ + ξ₁ ⊗ x₅ - ξ₁² ⊗ x₁` in `Λ_* ⊗ R̄_*`. -/
theorem reducedCoaction_mk_X_two :
    reducedCoaction (Ideal.Quotient.mk _ (X 2)) =
      1 ⊗ₜ Ideal.Quotient.mk _ (X 2) + xi ⊗ₜ Ideal.Quotient.mk _ (X 1) -
        (xi ^ 2) ⊗ₜ Ideal.Quotient.mk (Ideal.span {discriminant}) (X 0) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk (ZMod 3), ← AlgHom.comp_apply, reducedCoaction_comp_mk]
  simp [coaction]

/-- The image of `a₀` in `R̄_*` is a cocycle whose class lies in `Ē₁^{1,1}`. -/
theorem a0_mem_eOneBar : ∃ h : Ideal.Quotient.mk (Ideal.span {discriminant}) a0 ∈
      LinearMap.ker (cobarDifferential reducedCoactionComodule.coact 0),
    Submodule.Quotient.mk ⟨_, h⟩ ∈ eOneBar 1 0 := by
  have hd : cobarDifferential reducedCoactionComodule.coact 0
      (Ideal.Quotient.mk (Ideal.span {discriminant}) a0) = 0 := by
    show (TensorProduct.mk (ZMod 3) DualPZero ReducedPoly 1 + -reducedCoaction.toLinearMap)
      (Ideal.Quotient.mk _ a0) = 0
    rw [LinearMap.add_apply, LinearMap.neg_apply, TensorProduct.mk_apply,
      AlgHom.toLinearMap_apply, ← Ideal.Quotient.mkₐ_eq_mk (ZMod 3), ← AlgHom.comp_apply,
      reducedCoaction_comp_mk, AlgHom.comp_apply, coaction_a0, Algebra.TensorProduct.map_tmul,
      map_one, add_neg_cancel]
  refine ⟨hd, Submodule.mem_map_of_mem (f := Submodule.mkQ _) ?_⟩
  show Ideal.Quotient.mk _ a0 ∈
    (homogeneousSubmodule (Fin 3) (ZMod 3) 1).map (Ideal.Quotient.mkₐ (ZMod 3) _).toLinearMap
  exact Submodule.mem_map_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X _ _))

/-- The image of `c₄` in `R̄_*` is a cocycle whose class lies in `Ē₁^{2,2}`. -/
theorem c4_mem_eOneBar : ∃ h : Ideal.Quotient.mk (Ideal.span {discriminant}) c4 ∈
      LinearMap.ker (cobarDifferential reducedCoactionComodule.coact 0),
    Submodule.Quotient.mk ⟨_, h⟩ ∈ eOneBar 2 0 := by
  have hd : cobarDifferential reducedCoactionComodule.coact 0
      (Ideal.Quotient.mk (Ideal.span {discriminant}) c4) = 0 := by
    show (TensorProduct.mk (ZMod 3) DualPZero ReducedPoly 1 + -reducedCoaction.toLinearMap)
      (Ideal.Quotient.mk _ c4) = 0
    rw [LinearMap.add_apply, LinearMap.neg_apply, TensorProduct.mk_apply,
      AlgHom.toLinearMap_apply, ← Ideal.Quotient.mkₐ_eq_mk (ZMod 3), ← AlgHom.comp_apply,
      reducedCoaction_comp_mk, AlgHom.comp_apply, coaction_c4, Algebra.TensorProduct.map_tmul,
      map_one, add_neg_cancel]
  refine ⟨hd, Submodule.mem_map_of_mem (f := Submodule.mkQ _) ?_⟩
  show Ideal.Quotient.mk _ c4 ∈
    (homogeneousSubmodule (Fin 3) (ZMod 3) 2).map (Ideal.Quotient.mkₐ (ZMod 3) _).toLinearMap
  exact Submodule.mem_map_of_mem ((mem_homogeneousSubmodule _ _).2
    (((isHomogeneous_X (R := ZMod 3) (i := (1 : Fin 3))).pow 2).add
      ((isHomogeneous_X (R := ZMod 3) (i := (0 : Fin 3))).mul
        (isHomogeneous_X (R := ZMod 3) (i := (2 : Fin 3))))))

/-- The class of `a₀` (word length `1`) does not lie in the `σ = 2` summand of `E₁`. -/
theorem a0_not_mem_eOne_two :
    ∃ hz : a0 ∈ LinearMap.ker (cobarDifferential coactionComodule.coact 0),
      (Submodule.Quotient.mk ⟨a0, hz⟩ : CobarExt coactionComodule.coact 0) ∉ eOne 2 0 := by
  have hz : a0 ∈ LinearMap.ker (cobarDifferential coactionComodule.coact 0) := by
    show (1 : DualPZero) ⊗ₜ[ZMod 3] a0 + -coaction a0 = (0 : DualPZero ⊗[ZMod 3] ResolutionPoly)
    rw [coaction_a0, add_neg_cancel]
  refine ⟨hz, ?_⟩
  rintro ⟨x, hx, hxeq⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at hxeq
  have hxa : x.1 = a0 := by
    have h0 : (show ResolutionPoly from x.1) - a0 = 0 := hxeq
    exact sub_eq_zero.1 h0
  have hx' : x.1 ∈ homogeneousSubmodule (Fin 3) (ZMod 3) 2 := hx
  rw [hxa] at hx'
  have := (isHomogeneous_X (ZMod 3) (0 : Fin 3)).inj_right
    ((mem_homogeneousSubmodule _ _).mp hx') (X_ne_zero _)
  omega

/-- The class of the image of `a₀` in `R̄_*` (word length `1`) does not lie in the `σ = 2` summand
`Ē₁^{2,2}` of `Ē₁`: `a₀` is not congruent modulo `Δ = x₉³` to a quadratic polynomial. -/
theorem a0_not_mem_eOneBar_two :
    ∃ h : Ideal.Quotient.mk (Ideal.span {discriminant}) a0 ∈
        LinearMap.ker (cobarDifferential reducedCoactionComodule.coact 0),
      (Submodule.Quotient.mk ⟨_, h⟩ : CobarExt reducedCoactionComodule.coact 0) ∉
        eOneBar 2 0 := by
  obtain ⟨hz, -⟩ := a0_mem_eOneBar
  refine ⟨hz, ?_⟩
  rintro ⟨y, hy, hyeq⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at hyeq
  have hya : (y.1 : ReducedPoly) = Ideal.Quotient.mk _ a0 := by
    have h0 : (show ReducedPoly from y.1) - Ideal.Quotient.mk _ a0 = 0 := hyeq
    exact sub_eq_zero.1 h0
  have hy' : (y.1 : ReducedPoly) ∈ (homogeneousSubmodule (Fin 3) (ZMod 3) 2).map
      (Ideal.Quotient.mkₐ (ZMod 3) (Ideal.span {discriminant})).toLinearMap := hy
  obtain ⟨p, hp, hpy⟩ := hy'
  rw [hya, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at hpy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hpy
  have hcoeff := congrArg (coeff (Finsupp.single (0 : Fin 3) 1)) hc
  have hp0 : coeff (Finsupp.single (0 : Fin 3) 1) p = 0 := by
    by_contra hne
    have := (mem_homogeneousSubmodule _ _).1 hp hne
    simp only [Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, smul_eq_mul,
      mul_one] at this
    omega
  have hle : ¬ Finsupp.single (2 : Fin 3) 3 ≤ Finsupp.single 0 1 := by
    rw [Finsupp.single_le_iff, Finsupp.single_apply, if_neg (by decide)]; decide
  rw [discriminant, X_pow_eq_monomial, coeff_mul_monomial', coeff_sub, hp0, a0, coeff_X,
    if_neg hle, if_pos rfl, zero_sub] at hcoeff
  exact absurd hcoeff (by decide)

/-- The cobar differential of `𝔽₃` on `[a]`. -/
theorem cobarDifferential_trivialCoaction_one_apply (a : DualPZero) :
    cobarDifferential ν₀ 1
      (a ⊗ₜ[ZMod 3] (1 : ZMod 3) : DualPZero ⊗[ZMod 3] ZMod 3) =
      ((1 : DualPZero) ⊗ₜ[ZMod 3] (a ⊗ₜ[ZMod 3] (1 : ZMod 3)) +
        (-(TensorProduct.assoc (ZMod 3) DualPZero DualPZero (ZMod 3)
            (DualPZero.comul a ⊗ₜ[ZMod 3] (1 : ZMod 3)))
          - a ⊗ₜ[ZMod 3] (-(ν₀ 1))) :
        DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3)) := rfl

/-- `ψ(ξ₁²) = ξ₁² ⊗ 1 - ξ₁ ⊗ ξ₁ + 1 ⊗ ξ₁²`. -/
theorem comul_xi_sq :
    DualPZero.comul (xi ^ 2) = (xi ^ 2) ⊗ₜ 1 - xi ⊗ₜ xi + 1 ⊗ₜ (xi ^ 2) := by
  have h3 : ((3 : ℕ) : DualPZero ⊗[ZMod 3] DualPZero) = 0 := by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  have e1 : ((xi ^ 2) ⊗ₜ[ZMod 3] (1 : DualPZero)) = (xi ⊗ₜ[ZMod 3] (1 : DualPZero)) ^ 2 := by
    simp [Algebra.TensorProduct.tmul_pow]
  have e2 : ((1 : DualPZero) ⊗ₜ[ZMod 3] (xi ^ 2)) = ((1 : DualPZero) ⊗ₜ[ZMod 3] xi) ^ 2 := by
    simp [Algebra.TensorProduct.tmul_pow]
  have e3 : (xi ⊗ₜ[ZMod 3] xi) =
      (xi ⊗ₜ[ZMod 3] (1 : DualPZero)) * ((1 : DualPZero) ⊗ₜ[ZMod 3] xi) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [map_pow, comul_xi, e1, e2, e3]
  linear_combination (xi ⊗ₜ[ZMod 3] (1 : DualPZero)) * ((1 : DualPZero) ⊗ₜ[ZMod 3] xi) * h3

/-- `d[ξ₁²] = [ξ₁|ξ₁]` (so `h₀² = 0` in Ext); with this module's signs `-2 = 1` in `𝔽₃`. -/
theorem cobarDifferential_xi_sq :
    cobarDifferential ν₀ 1
      ((xi ^ 2) ⊗ₜ[ZMod 3] (1 : ZMod 3) : DualPZero ⊗[ZMod 3] ZMod 3) =
      (xi ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (1 : ZMod 3)) :
        DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3)) := by
  have hψ := comul_xi_sq
  refine (cobarDifferential_trivialCoaction_one_apply (xi ^ 2)).trans ?_
  rw [hψ]
  simp only [LeftComodule.trivial, GroupLike.val_one,
      TensorProduct.mk_apply, add_tmul, sub_tmul, map_add, map_sub,
    TensorProduct.assoc_tmul, tmul_neg]
  abel

/-- `b₀` is not a coboundary: the functional `[a|b] ↦ (ξ₁-coeff of a)(ξ₁²-coeff of b)` kills
the image of `d¹` and is `1` on `b₀`. -/
theorem b0_not_mem_cobarCoboundaries : b0 ∉ cobarCoboundaries ν₀ 2 := by
  have hm : (Polynomial.X ^ 3 : Polynomial (ZMod 3)).Monic := Polynomial.monic_X_pow 3
  let c : ℕ → DualPZero →ₗ[ZMod 3] ZMod 3 := fun k =>
    (Polynomial.lcoeff (ZMod 3) k).comp (AdjoinRoot.modByMonicHom hm)
  have hc : ∀ j k : ℕ, j < 3 → c k (xi ^ j) = if k = j then 1 else 0 := by
    intro j k hj
    have hx : xi ^ j = AdjoinRoot.mk _ (Polynomial.X ^ j) := by rw [map_pow, AdjoinRoot.mk_X]
    simp only [c, LinearMap.comp_apply]
    rw [hx, AdjoinRoot.modByMonicHom_mk,
      (Polynomial.modByMonic_eq_self_iff hm).2 (by
        rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact_mod_cast hj),
      Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hc1 : ∀ k, c k 1 = if k = 0 then 1 else 0 := fun k => by
    simpa using hc 0 k (by norm_num)
  have hcx : ∀ k, c k xi = if k = 1 then 1 else 0 := fun k => by
    simpa using hc 1 k (by norm_num)
  have hcx2 : ∀ k, c k (xi ^ 2) = if k = 2 then 1 else 0 := fun k => hc 2 k (by norm_num)
  let Φ : DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    (TensorProduct.lid (ZMod 3) (ZMod 3)).toLinearMap ∘ₗ TensorProduct.map (c 1)
      ((TensorProduct.lid (ZMod 3) (ZMod 3)).toLinearMap ∘ₗ TensorProduct.map (c 2) LinearMap.id)
  have hΦ : ∀ a b r, Φ (a ⊗ₜ (b ⊗ₜ r)) = c 1 a * (c 2 b * r) := fun a b r => by
    simp [Φ]
  let pb := AdjoinRoot.powerBasis' hm
  let L : DualPZero →ₗ[ZMod 3] ZMod 3 :=
    Φ ∘ₗ (cobarDifferential ν₀ 1 :
      DualPZero ⊗[ZMod 3] ZMod 3 →ₗ[ZMod 3] DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3)) ∘ₗ
      (TensorProduct.mk (ZMod 3) DualPZero (ZMod 3)).flip 1
  have hL : L = 0 := by
    refine pb.basis.ext fun i => ?_
    have hi : (i : ℕ) < 3 := by
      have := i.isLt; simpa [pb, Polynomial.natDegree_X_pow] using this
    rw [PowerBasis.coe_basis]
    show Φ (cobarDifferential ν₀ 1
      ((pb.gen ^ (i : ℕ)) ⊗ₜ[ZMod 3] (1 : ZMod 3) : DualPZero ⊗[ZMod 3] ZMod 3)) = 0
    rw [cobarDifferential_trivialCoaction_one_apply]
    have hgen : pb.gen = xi := rfl
    rw [hgen]
    interval_cases h : (i : ℕ)
    · simp [hΦ, LeftComodule.trivial, GroupLike.val_one,
        hc1, Algebra.TensorProduct.one_def, TensorProduct.tmul_neg,
        TensorProduct.neg_tmul]
    · simp [hΦ, LeftComodule.trivial, GroupLike.val_one,
        hc1, hcx, comul_xi, add_tmul, TensorProduct.tmul_neg,
        TensorProduct.neg_tmul]
    · simp [hΦ, LeftComodule.trivial, GroupLike.val_one,
        hc1, hcx, hcx2, comul_xi_sq, add_tmul, sub_tmul,
        TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  let D : DualPZero ⊗[ZMod 3] ZMod 3 →ₗ[ZMod 3] DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3) :=
    cobarDifferential ν₀ 1
  have key : ∀ y, Φ (D y) = 0 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a r =>
      have e : (a ⊗ₜ[ZMod 3] r : DualPZero ⊗[ZMod 3] ZMod 3) =
          (r • a) ⊗ₜ[ZMod 3] (1 : ZMod 3) := by
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      rw [e]
      exact LinearMap.congr_fun hL (r • a)
    | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
  rintro ⟨y, hy⟩
  have hΦy : Φ (D y) = 0 := key y
  rw [show D y = b0 from hy] at hΦy
  have hb0 : Φ b0 = 1 := by
    show Φ (xi ⊗ₜ[ZMod 3] ((xi ^ 2) ⊗ₜ[ZMod 3] (1 : ZMod 3)) +
      (xi ^ 2) ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (1 : ZMod 3))) = 1
    rw [map_add, hΦ, hΦ, hcx, hcx, hc 2 1 (by norm_num), hc 2 2 (by norm_num)]
    norm_num
  rw [hb0] at hΦy
  exact one_ne_zero hΦy

/-- `h0Class` is the class of the cocycle `[ξ₁]`. -/
theorem h0Class_eq :
    h0Class = Submodule.Quotient.mk ⟨h0, LinearMap.mem_ker.2 h0_isCocycle⟩ := by
  rw [h0Class, dif_pos (LinearMap.mem_ker.2 h0_isCocycle)]

/-- `h₀ ≠ 0` in `Ext^1_{Λ_*}(𝔽₃, 𝔽₃)`. -/
theorem h0Class_ne_zero : h0Class ≠ 0 := by
  rw [h0Class_eq]; exact h0_ne_zero _

/-- `b0Class` is the class of the cocycle `[ξ₁|ξ₁²] + [ξ₁²|ξ₁]`. -/
theorem b0Class_eq :
    b0Class = Submodule.Quotient.mk ⟨b0, LinearMap.mem_ker.2 b0_isCocycle⟩ := by
  rw [b0Class, dif_pos (LinearMap.mem_ker.2 b0_isCocycle)]

/-- `b₀ ≠ 0` in `Ext^2_{Λ_*}(𝔽₃, 𝔽₃)`. -/
theorem b0Class_ne_zero : b0Class ≠ 0 := by
  rw [b0Class_eq, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact b0_not_mem_cobarCoboundaries

section CobarComplex

open CategoryTheory

variable {M : Type} [AddCommGroup M] [Module (ZMod 3) M]

/-- On the library's `Γ^{⊗n} ⊗ M`, `Σ_{j ≤ n} (-1)^{j+1} d_{j+1} = cobarTail`. -/
theorem sum_cobarTensorCoface_apply (Q : LeftComodule (ZMod 3) DualPZero M) (n : ℕ)
    (x : cobarCochain M n) :
    ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • Q.cobarTensorCoface n j x =
      cobarTail Q.coact n x := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : ∀ (a : DualPZero) (c : cobarCochain M n), Q.cobarTensorCoface (n + 1) 0 (a ⊗ₜ c) =
        TensorProduct.assoc (ZMod 3) DualPZero DualPZero (cobarCochain M n)
          (Coalgebra.comul (R := ZMod 3) a ⊗ₜ c) := fun _ _ => rfl
    have hs : ∀ (j : Fin (n + 1)) (a : DualPZero) (c : cobarCochain M n),
        Q.cobarTensorCoface (n + 1) ((j : ℕ) + 1) (a ⊗ₜ c) = a ⊗ₜ Q.cobarTensorCoface n j c :=
      fun _ _ _ => rfl
    have ht : ∀ (a : DualPZero) (c : cobarCochain M n), cobarTail Q.coact (n + 1) (a ⊗ₜ c) =
        -(TensorProduct.assoc (ZMod 3) DualPZero DualPZero (cobarCochain M n)
          (Coalgebra.comul (R := ZMod 3) a ⊗ₜ c)) - a ⊗ₜ cobarTail Q.coact n c := fun _ _ => rfl
    have hz : ∀ f : cobarCochain M (n + 1) →ₗ[ZMod 3] cobarCochain M (n + 2),
        f (0 : DualPZero ⊗[ZMod 3] cobarCochain M n) = 0 := fun f => f.map_zero
    have hadd : ∀ (f : cobarCochain M (n + 1) →ₗ[ZMod 3] cobarCochain M (n + 2))
        (x y : DualPZero ⊗[ZMod 3] cobarCochain M n), f (x + y) = f x + f y :=
      fun f x y => f.map_add x y
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [hz, smul_zero, Finset.sum_const_zero, add_zero]
    | tmul a c =>
      let T := DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] cobarCochain M n)
      show ((-1 : ℤ) ^ ((0 : ℕ) + 1)) • (show T from Q.cobarTensorCoface (n + 1) 0 (a ⊗ₜ c)) +
          ∑ i : Fin (n + 1), ((-1 : ℤ) ^ ((i : ℕ) + 1 + 1)) •
            (show T from Q.cobarTensorCoface (n + 1) ((i : ℕ) + 1) (a ⊗ₜ c)) =
        (show T from cobarTail Q.coact (n + 1) (a ⊗ₜ c))
      simp only [h0, hs, ht, zero_add, pow_zero, pow_one, pow_succ, mul_neg, mul_one, neg_smul,
        one_smul,
        neg_neg, ← ih, tmul_sum, tmul_smul, tmul_neg, Finset.sum_neg_distrib]
      exact (sub_neg_eq_add _ _).symm
    | add x y hx hy =>
      simp only [hadd, smul_add, Finset.sum_add_distrib, ← hx, ← hy]
      abel

/-- The library's cobar differential on `𝔽₃ ⊗ Γ^{⊗n} ⊗ M` (`𝔽₃` trivial along `1`) is
`1 ⊗ d`. -/
theorem cobarDifferential_trivial_one_tmul (Q : LeftComodule (ZMod 3) DualPZero M) (n : ℕ)
    (x : cobarCochain M n) :
    (RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarDifferential Q n
      ((1 : ZMod 3) ⊗ₜ x) = (1 : ZMod 3) ⊗ₜ cobarDifferential Q.coact n x := by
  let T := ZMod 3 ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] cobarCochain M n)
  have h0 : (RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarCoface Q n 0
      ((1 : ZMod 3) ⊗ₜ x) = (show T from (1 : ZMod 3) ⊗ₜ ((1 : DualPZero) ⊗ₜ x)) := rfl
  have hs : ∀ i : Fin (n + 1),
      (RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarCoface Q n i.succ
        ((1 : ZMod 3) ⊗ₜ x) = (show T from (1 : ZMod 3) ⊗ₜ Q.cobarTensorCoface n i x) :=
    fun _ => rfl
  rw [RightComodule.cobarDifferential, LinearMap.sum_apply, cobarDifferential,
    LinearMap.add_apply]
  simp only [LinearMap.smul_apply]
  show ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • (show T from
      (RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarCoface Q n i
        ((1 : ZMod 3) ⊗ₜ x)) =
    (show T from (1 : ZMod 3) ⊗ₜ ((1 : DualPZero) ⊗ₜ[ZMod 3] x +
      (show DualPZero ⊗[ZMod 3] cobarCochain M n from cobarTail Q.coact n x)))
  rw [Fin.sum_univ_succ, h0]
  simp only [hs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, ← sum_cobarTensorCoface_apply]
  erw [tmul_add, tmul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (tmul_smul _ _ _).symm

/-- `CobarExt ν n` is `Ext^n_{Λ_*}(𝔽₃, M)` as the library computes it: there is a linear
equivalence with the `n`-th homology of `RightComodule.cobarComplex` with `𝔽₃` the trivial right
comodule along the group-like `1` (`C^n(𝔽₃, Λ_*, M) = 𝔽₃ ⊗ Λ_*^{⊗n} ⊗ M`) sending the class of
every cocycle `x` to the homology class of the cycle `1 ⊗ x`. -/
theorem cobarExt_linearEquiv_homology (Q : LeftComodule (ZMod 3) DualPZero M) (n : ℕ) :
    ∃ e : CobarExt Q.coact n ≃ₗ[ZMod 3]
        ((RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarComplex
          Q).homology n,
      ∀ (x : cobarCochain M n) (hx : x ∈ LinearMap.ker (cobarDifferential Q.coact n)),
        ∃ z : ((RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarComplex
            Q).cycles n,
          (((RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarComplex
              Q).iCycles n).hom z = (TensorProduct.lid (ZMod 3) (cobarCochain M n)).symm x ∧
          e (Submodule.Quotient.mk ⟨x, hx⟩) =
            (((RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarComplex
              Q).homologyπ n).hom z := by
  set K := (RightComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).cobarComplex Q
  let e : ∀ k, cobarCochain M k ≃ₗ[ZMod 3] K.X k :=
    fun k => (TensorProduct.lid (ZMod 3) (cobarCochain M k)).symm
  have hd : ∀ k x, (K.d k (k + 1)).hom (e k x) = e (k + 1) (cobarDifferential Q.coact k x) := by
    intro k x
    simp only [K, RightComodule.cobarComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact cobarDifferential_trivial_one_tmul Q k x
  obtain ⟨i, hi, hB⟩ : ∃ i, (ComplexShape.up ℕ).prev n = i ∧ ∀ y : cobarCochain M n,
      y ∈ cobarCoboundaries Q.coact n ↔ e n y ∈ LinearMap.range (K.d i n).hom := by
    cases n with
    | zero =>
      refine ⟨0, CochainComplex.prev_nat_zero, fun y => ?_⟩
      rw [K.shape 0 0 (by simp)]
      simp only [cobarCoboundaries, Submodule.mem_bot, ModuleCat.hom_zero, LinearMap.range_zero,
        LinearEquiv.map_eq_zero_iff]
    | succ m =>
      refine ⟨m, CochainComplex.prev_nat_succ m, fun y => ⟨?_, ?_⟩⟩
      · rintro ⟨x, rfl⟩
        exact ⟨e m x, hd m x⟩
      · rintro ⟨z, hz⟩
        refine ⟨(e m).symm z, (e (m + 1)).injective ?_⟩
        rw [← hd, LinearEquiv.apply_symm_apply]
        exact hz
  let S := K.sc' i n (n + 1)
  have hker : (LinearMap.ker (cobarDifferential Q.coact n)).map (e n).toLinearMap =
      LinearMap.ker S.g.hom := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      replace hx : cobarDifferential Q.coact n x = 0 := hx
      exact (show (K.d n (n + 1)).hom (e n x) = 0 by rw [hd, hx, map_zero])
    · intro hz
      refine ⟨(e n).symm z, LinearMap.mem_ker.2 ((e (n + 1)).injective ?_),
        LinearEquiv.apply_symm_apply _ _⟩
      rw [map_zero, ← hd, LinearEquiv.apply_symm_apply]
      exact LinearMap.mem_ker.1 hz
  let f := (e n).ofSubmodules _ _ hker
  have hn : (ComplexShape.up ℕ).next n = n + 1 := by simp
  let E := (K.homologyIsoSc' i n (n + 1) hi hn).trans S.moduleCatHomologyIso
  refine ⟨(Submodule.Quotient.equiv _ _ f ?_).trans E.symm.toLinearEquiv, fun x hx => ?_⟩
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a, ha⟩ := (hB u.1).1 hu
      exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      have ha : S.f.hom a ∈
          (LinearMap.ker (cobarDifferential Q.coact n)).map (e n).toLinearMap := by
        rw [hker]; exact (S.moduleCatToCycles a).2
      obtain ⟨y, hy, hye⟩ := ha
      exact ⟨⟨y, hy⟩, (hB y).2 ⟨a, hye.symm⟩, Subtype.ext hye⟩
  let w : LinearMap.ker S.g.hom := f ⟨x, hx⟩
  refine ⟨(K.cyclesIsoSc' i n (n + 1) hi hn).inv.hom (S.moduleCatCyclesIso.inv.hom w), ?_, ?_⟩
  · change (S.moduleCatCyclesIso.inv ≫ (K.cyclesIsoSc' i n (n + 1) hi hn).inv ≫
      K.iCycles n).hom w = _
    rw [HomologicalComplex.cyclesIsoSc'_inv_iCycles]
    erw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  · change E.inv.hom (S.moduleCatLeftHomologyData.π.hom w) =
      (S.moduleCatCyclesIso.inv ≫ (K.cyclesIsoSc' i n (n + 1) hi hn).inv ≫
        K.homologyπ n).hom w
    rw [← HomologicalComplex.π_homologyIsoSc'_inv]
    erw [ShortComplex.moduleCatCyclesIso_inv_π_assoc]
    rfl

end CobarComplex

end SteenrodAlgebra.DavisMahowald

import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Canon.AlgebraicTopology.EllipticCohomology.TMF.ModuleAdamsSpectralSequence
import Canon.RingTheory.HopfAlgebra.Comodule.Cobar
import Mathlib.RingTheory.Bialgebra.GroupLike

open TensorProduct MvPolynomial

noncomputable section

namespace SteenrodAlgebra.DavisMahowald

/-- The Hopf algebra `Λ_* = P(0)_* = 𝔽₃[ξ₁]/(ξ₁³)` (as an algebra; coproduct `DualPZero.comul`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
abbrev DualPZero : Type := AdjoinRoot (Polynomial.X ^ 3 : Polynomial (ZMod 3))

/-- The generator `ξ₁ ∈ Λ_*`, of internal degree `4`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
abbrev xi : DualPZero := AdjoinRoot.root _

/-- The coproduct `ψ : Λ_* → Λ_* ⊗ Λ_*`, the algebra map with `ψ(ξ₁) = ξ₁ ⊗ 1 + 1 ⊗ ξ₁`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def DualPZero.comul : DualPZero →ₐ[ZMod 3] DualPZero ⊗[ZMod 3] DualPZero :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (xi ⊗ₜ 1 + 1 ⊗ₜ xi) <| by
    have h3 := map_natCast (algebraMap (ZMod 3) (DualPZero ⊗[ZMod 3] DualPZero)) 3
    rw [ZMod.natCast_self, map_zero] at h3
    have hxi : xi ^ 3 = 0 := by
      show AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) ^ 3 = 0
      rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self
    rw [Polynomial.eval₂_X_pow, show ∀ u v : DualPZero ⊗[ZMod 3] DualPZero,
      (u + v) ^ 3 = u ^ 3 + v ^ 3 from fun u v => by
        linear_combination -(u ^ 2 * v + u * v ^ 2) * h3]
    simp only [Algebra.TensorProduct.tmul_pow, hxi, one_pow, zero_tmul, tmul_zero, add_zero]

/-- The counit `ε : Λ_* → 𝔽₃` of the Hopf algebra `Λ_*`, the algebra map with `ε(ξ₁) = 0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def DualPZero.counit : DualPZero →ₐ[ZMod 3] ZMod 3 :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) 0 <| by
    simp only [Polynomial.eval₂_X_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- The antipode `χ : Λ_* → Λ_*` of the Hopf algebra `Λ_*`, the algebra map with `χ(ξ₁) = -ξ₁`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def DualPZero.antipode : DualPZero →ₐ[ZMod 3] DualPZero :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (-xi) <| by
    have hxi : xi ^ 3 = 0 := by
      show AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) ^ 3 = 0
      rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self
    rw [Polynomial.eval₂_X_pow, Odd.neg_pow (by decide), hxi, neg_zero]

set_option linter.unusedSimpArgs false in
/-- The bialgebra `Λ_*`: coproduct `DualPZero.comul`, counit `DualPZero.counit`. Scoped to
`SteenrodAlgebra.DavisMahowald`, so it is not a global instance on `AdjoinRoot (X ^ 3)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
scoped instance instBialgebraDualPZero : Bialgebra (ZMod 3) DualPZero :=
  have hA : ∀ a b c : DualPZero,
      (Algebra.TensorProduct.assoc (ZMod 3) (ZMod 3) (ZMod 3) DualPZero DualPZero
        DualPZero).toAlgHom ((a ⊗ₜ b) ⊗ₜ c) = a ⊗ₜ (b ⊗ₜ c) := fun _ _ _ => rfl
  Bialgebra.ofAlgHom DualPZero.comul DualPZero.counit
    (AdjoinRoot.algHom_ext <| by
      simp only [AlgHom.comp_apply, DualPZero.comul, AdjoinRoot.liftAlgHom_root, map_add, map_mul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def,
        hA, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, add_tmul, tmul_add]
      abel)
    (AdjoinRoot.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.coe_coe, DualPZero.comul, DualPZero.counit,
        AdjoinRoot.liftAlgHom_root, map_add, map_mul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, map_one, zero_tmul, zero_add, add_zero, zero_mul,
        Algebra.TensorProduct.lid_symm_apply, Algebra.TensorProduct.one_def,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.tmul_mul_tmul])
    (AdjoinRoot.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.coe_coe, DualPZero.comul, DualPZero.counit,
        AdjoinRoot.liftAlgHom_root, map_add, map_mul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, map_one, tmul_zero, zero_add, add_zero, mul_zero,
        Algebra.TensorProduct.rid_symm_apply, Algebra.TensorProduct.one_def,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.tmul_mul_tmul])

/-- The comparison `𝔽₃[ξ₁]/(ξ₁³) → Λ_*` with the library's `P(0)_*`, `ξ₁ ↦ ξ₁`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def DualPZero.toReducedPowerQuotient : DualPZero →ₐ[ZMod 3] Λ_* :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval (RingQuot.mkAlgHom (ZMod 3) _
    (algebraMap (MvPolynomial ℕ (ZMod 3)) (DualOdd 3 ℕ) (X 0)))) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow, Polynomial.aeval_X, ← map_pow, ← map_pow,
      show (X 0 : MvPolynomial ℕ (ZMod 3)) ^ 3 = X 0 ^ 3 ^ ((fun i => 0 + 1 - i) 0) from rfl,
      RingQuot.mkAlgHom_rel (ZMod 3) (DualOdd.ProfileRel.xi 0), map_zero, mul_zero]

/-- `R_* = 𝔽₃[x₁, x₅, x₉]`; `Xᵢ` is `x₁, x₅, x₉` for `i = 0, 1, 2`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
abbrev ResolutionPoly : Type := MvPolynomial (Fin 3) (ZMod 3)

/-- The internal degrees `|x₁| = 1`, `|x₅| = 5`, `|x₉| = 9`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def generatorDegree : Fin 3 → ℕ := ![1, 5, 9]

/-- The coaction `ν : R_* → Λ_* ⊗ R_*`, the algebra map with `ν(x₁) = 1 ⊗ x₁`,
`ν(x₅) = 1 ⊗ x₅ + ξ₁ ⊗ x₁`, `ν(x₉) = 1 ⊗ x₉ + ξ₁ ⊗ x₅ - ξ₁² ⊗ x₁`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def coaction : ResolutionPoly →ₐ[ZMod 3] DualPZero ⊗[ZMod 3] ResolutionPoly :=
  aeval ![1 ⊗ₜ X 0, 1 ⊗ₜ X 1 + xi ⊗ₜ X 0, 1 ⊗ₜ X 2 + xi ⊗ₜ X 1 - (xi ^ 2) ⊗ₜ X 0]

set_option linter.unusedSimpArgs false in
/-- `R_*` as a library `LeftComodule` over `Λ_*`, with coaction `ν` (`coaction`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def coactionComodule : LeftComodule (ZMod 3) DualPZero ResolutionPoly where
  coact := coaction.toLinearMap
  coassoc := by
    have h3 : ((3 : ℕ) : DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ResolutionPoly)) = 0 := by
      rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
    have hA : ∀ (a b : DualPZero) (c : ResolutionPoly),
        (Algebra.TensorProduct.assoc (ZMod 3) (ZMod 3) (ZMod 3) DualPZero DualPZero
          ResolutionPoly).toAlgHom ((a ⊗ₜ b) ⊗ₜ c) = a ⊗ₜ (b ⊗ₜ c) := fun _ _ _ => rfl
    have h : (Algebra.TensorProduct.assoc (ZMod 3) (ZMod 3) (ZMod 3) DualPZero DualPZero
        ResolutionPoly).toAlgHom.comp
          ((Algebra.TensorProduct.map DualPZero.comul (AlgHom.id _ _)).comp coaction) =
        (Algebra.TensorProduct.map (AlgHom.id _ _) coaction).comp coaction := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;>
      simp only [AlgHom.comp_apply, coaction, aeval_X, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, map_add, map_sub, map_neg, hA, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, map_one, map_pow, map_mul, DualPZero.comul, AdjoinRoot.liftAlgHom_root,
        pow_two, add_mul, mul_add, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, Algebra.TensorProduct.one_def, add_tmul, sub_tmul, neg_tmul, tmul_add, tmul_sub,
        tmul_neg] <;>
      first
        | abel1
        | linear_combination (xi ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (X 0 : ResolutionPoly))) * h3
        | linear_combination -(xi ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (X 0 : ResolutionPoly))) * h3
    exact LinearMap.ext fun x => DFunLike.congr_fun h x
  counit_coact := by
    have hL : ∀ (r : ZMod 3) (x : ResolutionPoly),
        (Algebra.TensorProduct.lid (ZMod 3) ResolutionPoly).toAlgHom (r ⊗ₜ x) = r • x :=
      fun _ _ => rfl
    have h : (Algebra.TensorProduct.lid (ZMod 3) ResolutionPoly).toAlgHom.comp
        ((Algebra.TensorProduct.map DualPZero.counit (AlgHom.id _ _)).comp coaction) =
        AlgHom.id _ _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;>
      simp only [AlgHom.comp_apply, coaction, aeval_X, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, map_add, map_sub, map_neg, hL, map_pow, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, map_one, DualPZero.counit, AdjoinRoot.liftAlgHom_root, zero_smul,
        one_smul, add_zero, sub_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    exact LinearMap.ext fun x => DFunLike.congr_fun h x

/-- The comodule algebra `Ω_* ⊗ R_* = E(τ₀, τ₁, θ₂) ⊗ 𝔽₃[x₁, x₅, x₉]`, the exterior algebra over
`R_*` on the free module with basis `τ₀, τ₁, θ₂`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
abbrev KoszulAlgebra : Type := ExteriorAlgebra ResolutionPoly (Fin 3 →₀ ResolutionPoly)

/-- The exterior generators `τ₀, τ₁, θ₂` of `Ω_*` (`i = 0, 1, 2`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def koszulGenerator (i : Fin 3) : KoszulAlgebra := ExteriorAlgebra.ι _ (Finsupp.single i 1)

/-- The differential of `Ω_* ⊗ R_*`: the `R_*`-linear antiderivation with `d(τ₀) = x₁`,
`d(τ₁) = x₅`, `d(θ₂) = x₉`, i.e. `d(τ ∧ ω) = d(τ) ω - τ ∧ d(ω)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-con-the-comodule-algebra-resolution-r-of-f3-for-tmf-at-p-3. -/
def koszulDifferential : KoszulAlgebra →ₗ[ResolutionPoly] KoszulAlgebra :=
  CliffordAlgebra.contractLeft (Finsupp.linearCombination ResolutionPoly fun i => X i)

/-- The discriminant `Δ = x₉³ ∈ R_*`, a comodule primitive.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def discriminant : ResolutionPoly := X 2 ^ 3

/-- `R̄_* = R_*/(x₉³)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
abbrev ReducedPoly : Type := ResolutionPoly ⧸ Ideal.span {discriminant}

/-- The coaction `ν̄ : R̄_* → Λ_* ⊗ R̄_*` induced by `ν` (defined since `ν(Δ) = 1 ⊗ Δ`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def reducedCoaction : ReducedPoly →ₐ[ZMod 3] DualPZero ⊗[ZMod 3] ReducedPoly :=
  Ideal.Quotient.liftₐ (Ideal.span {discriminant}) ((Algebra.TensorProduct.map (AlgHom.id _ _)
    (Ideal.Quotient.mkₐ (ZMod 3) (Ideal.span {discriminant}))).comp coaction) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h3 := map_natCast (algebraMap (ZMod 3) (DualPZero ⊗[ZMod 3] ResolutionPoly)) 3
    rw [ZMod.natCast_self, map_zero] at h3
    have kA : ∀ u v : DualPZero ⊗[ZMod 3] ResolutionPoly, (u + v) ^ 3 = u ^ 3 + v ^ 3 :=
      fun u v => by linear_combination -(u ^ 2 * v + u * v ^ 2) * h3
    have kS : ∀ u v : DualPZero ⊗[ZMod 3] ResolutionPoly, (u - v) ^ 3 = u ^ 3 - v ^ 3 :=
      fun u v => by linear_combination (u ^ 2 * v - u * v ^ 2) * h3
    have hxi : xi ^ 3 = 0 := by
      show AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) ^ 3 = 0
      rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self
    have hxi2 : (xi ^ 2) ^ 3 = 0 := by
      rw [← pow_mul, pow_mul', hxi]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hν : coaction discriminant = 1 ⊗ₜ discriminant := by
      simp only [discriminant, map_pow, coaction, aeval_X, Matrix.cons_val, kA, kS,
        Algebra.TensorProduct.tmul_pow, one_pow, hxi, hxi2, zero_tmul, sub_zero, add_zero]
    simp only [map_mul, AlgHom.comp_apply, hν, Algebra.TensorProduct.map_tmul,
      Ideal.Quotient.mkₐ_eq_mk, tmul_zero, (Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span (Set.mem_singleton discriminant)) :
          Ideal.Quotient.mk (Ideal.span {discriminant}) discriminant = 0)]
    exact mul_zero (M₀ := DualPZero ⊗[ZMod 3] ReducedPoly) _

/-- `R̄_*` as a library `LeftComodule` over `Λ_*`, with coaction `ν̄` (`reducedCoaction`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def reducedCoactionComodule : LeftComodule (ZMod 3) DualPZero ReducedPoly where
  coact := reducedCoaction.toLinearMap
  coassoc := by
    let q := (Ideal.Quotient.mkₐ (ZMod 3) (Ideal.span {discriminant})).toLinearMap
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective (ZMod 3) _ x
    have hν : ∀ r, reducedCoaction.toLinearMap (q r) = q.lTensor DualPZero (coaction r) :=
      fun _ => rfl
    have hL : ∀ y : DualPZero ⊗[ZMod 3] ResolutionPoly,
        TensorProduct.assoc (ZMod 3) DualPZero DualPZero ReducedPoly
          ((Coalgebra.comul (R := ZMod 3) (A := DualPZero)).rTensor ReducedPoly
            (q.lTensor DualPZero y)) =
        (q.lTensor DualPZero).lTensor DualPZero (TensorProduct.assoc (ZMod 3) DualPZero DualPZero
          ResolutionPoly ((Coalgebra.comul (R := ZMod 3) (A := DualPZero)).rTensor _ y)) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c r =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        induction Coalgebra.comul (R := ZMod 3) c using TensorProduct.induction_on with
        | zero => simp only [zero_tmul, map_zero]
        | tmul u v => simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
        | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
      | add y z hy hz => simp only [map_add, hy, hz]
    have hR : ∀ y : DualPZero ⊗[ZMod 3] ResolutionPoly,
        reducedCoaction.toLinearMap.lTensor DualPZero (q.lTensor DualPZero y) =
        (q.lTensor DualPZero).lTensor DualPZero (coaction.toLinearMap.lTensor DualPZero y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c r => simp only [LinearMap.lTensor_tmul, hν, AlgHom.toLinearMap_apply]
      | add y z hy hz => simp only [map_add, hy, hz]
    have h := congrArg ((q.lTensor DualPZero).lTensor DualPZero)
      (LinearMap.congr_fun coactionComodule.coassoc a)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    change TensorProduct.assoc (ZMod 3) DualPZero DualPZero ReducedPoly
        ((Coalgebra.comul (R := ZMod 3) (A := DualPZero)).rTensor ReducedPoly
          (reducedCoaction.toLinearMap (q a))) =
      reducedCoaction.toLinearMap.lTensor DualPZero (reducedCoaction.toLinearMap (q a))
    rw [hν, hL, hR]
    exact h
  counit_coact := by
    let q := (Ideal.Quotient.mkₐ (ZMod 3) (Ideal.span {discriminant})).toLinearMap
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective (ZMod 3) _ x
    have hν : ∀ r, reducedCoaction.toLinearMap (q r) = q.lTensor DualPZero (coaction r) :=
      fun _ => rfl
    have hL : ∀ y : DualPZero ⊗[ZMod 3] ResolutionPoly,
        TensorProduct.lid (ZMod 3) ReducedPoly
          ((Coalgebra.counit (R := ZMod 3) (A := DualPZero)).rTensor ReducedPoly
            (q.lTensor DualPZero y)) =
        q (TensorProduct.lid (ZMod 3) ResolutionPoly
          ((Coalgebra.counit (R := ZMod 3) (A := DualPZero)).rTensor _ y)) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c r => simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, map_smul]
      | add y z hy hz => simp only [map_add, hy, hz]
    have h := congrArg q (LinearMap.congr_fun coactionComodule.counit_coact a)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
    change TensorProduct.lid (ZMod 3) ReducedPoly
        ((Coalgebra.counit (R := ZMod 3) (A := DualPZero)).rTensor ReducedPoly
          (reducedCoaction.toLinearMap (q a))) = q a
    rw [hν, hL]
    exact h

/-- The unnormalised cobar complex `C^n = Λ_*^{⊗n} ⊗ M` of a `Λ_*`-comodule `M`: the library's
`Γ^{⊗n} ⊗ M` (`Coalgebra.cobarTensor`) for `Γ = Λ_*`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
abbrev cobarCochain (M : Type) [AddCommGroup M] [Module (ZMod 3) M] (n : ℕ) :
    ModuleCat.{0} (ZMod 3) :=
  Coalgebra.cobarTensor (ZMod 3) DualPZero M n

variable {M : Type} [AddCommGroup M] [Module (ZMod 3) M]
  (ν : M →ₗ[ZMod 3] DualPZero ⊗[ZMod 3] M)

/-- `Σ_{i ≥ 1} (-1)ⁱ δᵢ` on `C^n`; on `a ⊗ c` it is
`-ψ(a) ⊗ c - a ⊗ (Σ_{i≥1} (-1)ⁱ δᵢ c)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def cobarTail : (n : ℕ) → cobarCochain M n →ₗ[ZMod 3] cobarCochain M (n + 1)
  | 0 => -ν
  | n + 1 =>
    -((TensorProduct.assoc (ZMod 3) DualPZero DualPZero (cobarCochain M n)).toLinearMap ∘ₗ
      TensorProduct.map DualPZero.comul.toLinearMap LinearMap.id) -
      TensorProduct.map LinearMap.id (cobarTail n)

/-- The cobar differential `d = Σ_{i=0}^{n+1} (-1)ⁱ δᵢ : C^n → C^{n+1}`, `δ₀ = 1 ⊗ -`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def cobarDifferential (n : ℕ) : cobarCochain M n →ₗ[ZMod 3] cobarCochain M (n + 1) :=
  (show cobarCochain M n →ₗ[ZMod 3] cobarCochain M (n + 1) from
    TensorProduct.mk (ZMod 3) DualPZero (cobarCochain M n) 1) + cobarTail ν n

/-- The coboundaries in `C^n`: `0` for `n = 0`, the image of `d` otherwise.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def cobarCoboundaries : (n : ℕ) → Submodule (ZMod 3) (cobarCochain M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (cobarDifferential ν n)

/-- `Ext^n_{Λ_*}(𝔽₃, M)`, summed over internal degrees: cocycles modulo coboundaries of `C^•`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
abbrev CobarExt (n : ℕ) : Type :=
  LinearMap.ker (cobarDifferential ν n) ⧸
    (cobarCoboundaries ν n).comap (LinearMap.ker (cobarDifferential ν n)).subtype

/-- `Λ_*^{⊗n} ⊗ W ⊆ C^n` for a subspace `W ⊆ M`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def cobarLevel (W : Submodule (ZMod 3) M) : (n : ℕ) → Submodule (ZMod 3) (cobarCochain M n)
  | 0 => W
  | n + 1 => Submodule.map₂ (TensorProduct.mk (ZMod 3) DualPZero (cobarCochain M n)) ⊤
      (cobarLevel W n)

/-- The summand of `Ext^n_{Λ_*}(𝔽₃, M)` from a subcomodule `W`: classes with cocycles in
`Λ_*^{⊗n} ⊗ W`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def cobarExtSummand (W : Submodule (ZMod 3) M) (n : ℕ) : Submodule (ZMod 3) (CobarExt ν n) :=
  ((cobarLevel W n).comap (LinearMap.ker (cobarDifferential ν n)).subtype).map (Submodule.mkQ _)

/-- The Davis–Mahowald `E₁`-term `E₁^{σ, σ+n, *} = Ext^n_{Λ_*}(𝔽₃, R_σ)`, converging to
`Ext_{Γ_*}(𝔽₃, 𝔽₃)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def eOne (σ n : ℕ) : Submodule (ZMod 3) (CobarExt coactionComodule.coact n) :=
  cobarExtSummand coactionComodule.coact (homogeneousSubmodule (Fin 3) (ZMod 3) σ) n

/-- The reduced term `Ē₁^{σ, σ+n, *} = Ext^n_{Λ_*}(𝔽₃, R̄_σ)`, `E₁ = 𝔽₃[Δ] ⊗ Ē₁`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula),
cf. Definition 2.15.
Catalogue: ht-con-davis-mahowald-spectral-sequence-4. -/
def eOneBar (σ n : ℕ) : Submodule (ZMod 3) (CobarExt reducedCoactionComodule.coact n) :=
  cobarExtSummand reducedCoactionComodule.coact
    ((homogeneousSubmodule (Fin 3) (ZMod 3) σ).map (Ideal.Quotient.mkₐ (ZMod 3) _).toLinearMap) n

/-- `a₀ = x₁`, representing a class of `E₁^{1,1}` and of `Ē₁^{1,1}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-not-the-classes-a0-c4-c6-and-the-presentation-of-1. -/
def a0 : ResolutionPoly := X 0

/-- `c₄ = x₅² + x₁x₉`, representing a class of `E₁^{2,2}` and of `Ē₁^{2,2}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-not-the-classes-a0-c4-c6-and-the-presentation-of-1. -/
def c4 : ResolutionPoly := X 1 ^ 2 + X 0 * X 2

/-- `c₆ = x₅³`, representing a class of `E₁^{3,3}` and of `Ē₁^{3,3}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formulas).
Catalogue: ht-not-the-classes-a0-c4-c6-and-the-presentation-of-1. -/
def c6 : ResolutionPoly := X 1 ^ 3

/-- The cobar cocycle `h₀ = [ξ₁]` of `Ext^{1,4}_{Λ_*}(𝔽₃, 𝔽₃)`, `(t - s, s) = (3, 1)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula).
Catalogue: ht-not-the-classes-h0-and-b0-in-ext-f3-f3. -/
def h0 : cobarCochain (ZMod 3) 1 := (xi ⊗ₜ[ZMod 3] (1 : ZMod 3) : DualPZero ⊗[ZMod 3] ZMod 3)

/-- The cobar cocycle `b₀ = [ξ₁|ξ₁²] + [ξ₁²|ξ₁]` of `Ext^{2,12}_{Λ_*}(𝔽₃, 𝔽₃)`,
`(t - s, s) = (10, 2)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula).
Catalogue: ht-not-the-classes-h0-and-b0-in-ext-f3-f3. -/
def b0 : cobarCochain (ZMod 3) 2 :=
  (xi ⊗ₜ[ZMod 3] ((xi ^ 2) ⊗ₜ[ZMod 3] (1 : ZMod 3)) +
      (xi ^ 2) ⊗ₜ[ZMod 3] (xi ⊗ₜ[ZMod 3] (1 : ZMod 3)) :
    DualPZero ⊗[ZMod 3] (DualPZero ⊗[ZMod 3] ZMod 3))

/-- The class `h₀ ∈ Ext^{1,4}_{Λ_*}(𝔽₃, 𝔽₃)` of the cobar cocycle `[ξ₁]`: its image in
`CobarExt` of the trivial comodule `𝔽₃` (`LeftComodule.trivial` along the group-like `1`) under
the cocycle proof `d[ξ₁] = 0` (the `else` branch is never taken, sanity `h0Class_eq`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula).
Catalogue: ht-not-the-classes-h0-and-b0-in-ext-f3-f3. -/
def h0Class : CobarExt (LeftComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).coact 1 :=
  haveI := Classical.propDecidable (h0 ∈ LinearMap.ker (cobarDifferential
    (LeftComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).coact 1))
  if h : h0 ∈ LinearMap.ker (cobarDifferential
      (LeftComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).coact 1) then
    Submodule.Quotient.mk ⟨h0, h⟩ else 0

/-- The class `b₀ ∈ Ext^{2,12}_{Λ_*}(𝔽₃, 𝔽₃)` of the cobar cocycle `[ξ₁|ξ₁²] + [ξ₁²|ξ₁]`: its image
in `CobarExt` of the trivial comodule `𝔽₃` (`LeftComodule.trivial` along `1`) under the cocycle
proof `d b₀ = 0` (the `else` branch is never taken, sanity `b0Class_eq`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §13.2, unnumbered (displayed formula).
Catalogue: ht-not-the-classes-h0-and-b0-in-ext-f3-f3. -/
def b0Class : CobarExt (LeftComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).coact 2 :=
  haveI := Classical.propDecidable (b0 ∈ LinearMap.ker (cobarDifferential
    (LeftComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).coact 2))
  if h : b0 ∈ LinearMap.ker (cobarDifferential
      (LeftComodule.trivial (ZMod 3) (1 : GroupLike (ZMod 3) DualPZero)).coact 2) then
    Submodule.Quotient.mk ⟨b0, h⟩ else 0

end SteenrodAlgebra.DavisMahowald

end

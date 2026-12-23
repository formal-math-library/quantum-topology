import Canon.Lemmas.DrinfeldCategory.OpForm.Transfer
import Canon.Lemmas.DrinfeldCategory.TwistAssociatorAxioms
import Canon.Lemmas.DrinfeldCategory.TwistPackageOp
import Canon.Lemmas.DrinfeldCategory.TwistPackageOpForm.Comul
import Canon.Lemmas.DrinfeldCategory.TwistPackageOpForm.Counit
import Canon.Lemmas.DrinfeldCategory.TwistPackagePointed
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeFormBaseChange

/-!
# The twist package of `U_h(𝔤)` for the R-matrix `D Θ⁻¹`, from the package for `R̃ R̊`

The algebra `U_h(𝔤)` at the parameter `t` is the algebra at `-t`, by the isomorphism that fixes
the generators; under it the coproduct at `t` is the opposite of the coproduct at `-t` conjugated
by the diagonal part `D`, and the R-matrix `D Θ⁻¹` at `t` is `D` times the flip of the
quasi-R-matrix at `-t`.  So a twist package `(F, ψ)` of the algebra at `-t` for the product
`R̃ R̊` gives the twist package `(D_ψ F₂₁, ψ')` of the algebra at `t` for `D Θ⁻¹`, where `ψ'` is
`ψ` after that isomorphism and `D_ψ` is the series of the image of `D` under `ψ' ⊗̂ ψ'`.

## Main results

* `QuantumGroup.UhB.IsTwistPackage.exists_isTwistPackageOp`: the twist package for `D Θ⁻¹` at the
  parameter `t` from a twist package for `R̃ R̊` at `-t`.
* `QuantumGroup.UhB.exists_isTwistPackageOp_of_rat`: the twist package for `D Θ⁻¹` and the Casimir
  tensor of an invariant form, with the constant terms of the images of the generators, from the
  universal R-matrix over the rational numbers.
-/

open scoped TensorProduct

open PowerSeries UniversalEnvelopingAlgebra

universe u v

namespace UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The counit applied in a factor of a series with its two factors exchanged is the counit
applied in the other factor of the series. -/
theorem map_counitAt_map_legs_swap (i : Fin 2)
    (Z : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (counitAt k g i).toRingHom
        (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom Z) =
      PowerSeries.map (counitAt k g (Equiv.swap (0 : Fin 2) 1 i)).toRingHom Z := by
  have e : ∀ j : Fin 2, (fun c : Fin 1 => (some (j.succAbove c)).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) =
      fun a => some ((Equiv.swap (0 : Fin 2) 1 j).succAbove a) := by decide
  rw [legs_swap_two, ← pull_fin, counitAt_eq_pull, counitAt_eq_pull, map_pull_map_pull, e i]

end UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

section Counit

variable {I : Type*} {k : Type u} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {g : Type v} [LieRing g] [LieAlgebra k g]

/-- Every homomorphism of `U_h(𝔤)` to `U(g)[[ℏ]]` carries the counit of `U_h(𝔤)` to the counit of
`U(g)`. -/
theorem map_counit_toPowerSeries
    (ψ : UhB k C t →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) (x : UhB k C t) :
    PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ x)) = UhB.counit k C t x := by
  let εU : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧ :=
    { toRingHom := (PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom).comp
        (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom
      commutes' := fun r => by
        change PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
          (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) r) = r
        ext n
        simp [PowerSeries.coeff_map] }
  exact DFunLike.congr_fun (eq_counit k C t (εU.comp ψ)) x

end Counit

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type u} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {g : Type v} [LieRing g] [LieAlgebra k g]

/-- **The twist package for `D Θ⁻¹` from the twist package for `R̃ R̊`.**  Let `(F, ψ)` be a
twist package of `U_h(𝔤)` at the parameter `s = -t`, for a symmetric invariant tensor `τ` and
the product `R̃ R̊` along a word `w`, and suppose that the product `D Θ⁻¹` along `w` is a
universal R-matrix of `U_h(𝔤)` at the parameter `t`.  Then `U_h(𝔤)` at the parameter `t` has a
twist package `(F', ψ')` for `τ` and the R-matrix `D Θ⁻¹`, in which `ψ'` sends the generators
`Eᵢ`, `Fᵢ`, `Hᵢ` where `ψ` sends them: `ψ'` is `ψ` after the isomorphism of the algebra at `t`
onto the algebra at `-t` that fixes the generators, and `F' = D_ψ F₂₁` for the series `D_ψ` of
the image of the diagonal part `D` under `ψ' ⊗̂ ψ'`. -/
theorem IsTwistPackage.exists_isTwistPackageOp (hC : C.IsFiniteType) {s t : k⟦X⟧} (hst : s = -t)
    {τ : g ⊗[k] g} (hτ : LieAlgebra.IsSymmInvariantTensor k τ) {w : List I}
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {ψ : UhB k C s ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)}
    (h : IsTwistPackage k C s g τ w F ψ)
    (hR : Hadic.IsUniversalRMatrix k (UhB.comul k C t) (rMatrixOp k C t hC w)) :
    ∃ (F' : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ' : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackageOp k C t g hC τ w F' ψ' ∧ (∀ i, ψ' (E k C t i) = ψ (E k C s i)) ∧
      (∀ i, ψ' (UhB.F k C t i) = ψ (UhB.F k C s i)) ∧ ∀ i, ψ' (H k C t i) = ψ (H k C s i) := by
  subst hst
  let ψ' : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) :=
    (negEquiv k C t).symm.trans ψ
  let ser : Hadic.completedTensor k (UhB k C t) (UhB k C t) →
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) := fun z =>
    Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
      (UniversalEnvelopingAlgebra k g) (Hadic.completedTensorMap k ψ'.toAlgHom ψ'.toAlgHom z))
  let σ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
  have hε : ∀ x : UhB k C t, PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ' x)) = UhB.counit k C t x :=
    map_counit_toPowerSeries ψ'.toAlgHom
  -- the twist `F' = D_ψ F₂₁`
  let D : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
    ⟨ser (rMatrix.cartan k C t t), ser (rMatrix.cartan k C t (-t)),
      tensorSquare_cartan_mul_cartan_neg C t ψ' t, tensorSquare_cartan_neg_mul_cartan C t ψ' t⟩
  let F' : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
    D * Units.map (σ : _ →* _) F
  have hF'v : (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      ser (rMatrix.cartan k C t t) * σ ↑F := rfl
  have hF'i : ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      σ ↑F⁻¹ * ser (rMatrix.cartan k C t (-t)) := by
    change ((D * Units.map (σ : _ →* _) F)⁻¹ : (PowerSeries _)ˣ).val = _
    rw [mul_inv_rev, Units.val_mul]
    rfl
  have hF0 : PowerSeries.coeff 0
      (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [hF'v, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (ser (rMatrix.cartan k C t t)) *
      PowerSeries.coeff 0 (PowerSeries.map _ _) = 1
    rw [coeff_zero_tensorSquare_cartan C t ψ' t, one_mul, PowerSeries.coeff_map, h.coeff_zero,
      map_one]
  have hFε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := fun i => by
    rw [hF'v, map_mul]
    change PowerSeries.map (counitAt k g i).toRingHom (ser (rMatrix.cartan k C t t)) *
      PowerSeries.map (counitAt k g i).toRingHom (PowerSeries.map _ _) = 1
    rw [map_counitAt_tensorSquare_cartan C t ψ' hε t i, one_mul, map_counitAt_map_legs_swap]
    fin_cases i
    · exact h.counit_one
    · exact h.counit_zero
  have hΔ : ∀ x : UhB k C t, Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ'.toAlgHom ψ'.toAlgHom (UhB.comul k C t x))) =
      (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries (ψ' x)) *
        ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := fun x => by
    rw [hF'v, hF'i, ← mul_assoc]
    exact tensorSquare_map_negEquiv_symm_trans_comul k C t g hC ψ F h.comul x
  have hRF : Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ'.toAlgHom ψ'.toAlgHom (UhB.rMatrixOp k C t hC w))) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g τ *
        ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    have hmul := tensorSquare_rMatrixOp_mul hC t w hτ.1 F ψ h.rMatrix
    have hσ : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        ser (rMatrix.cartan k C t t) * ↑F := by
      rw [hF'v, map_mul]
      change PowerSeries.map _ (ser (rMatrix.cartan k C t t)) *
        PowerSeries.map _ (PowerSeries.map _ _) = _
      rw [map_legs_swap_map_legs_swap]
      exact congrArg (· * _) (map_swap_tensorSquare_cartan t t ψ'.toAlgHom)
    rw [hσ, ← hmul, mul_assoc, ← hF'v, Units.mul_inv, mul_one]
  refine ⟨F', ψ', ⟨hF0, hFε, ?_, hΔ, hRF, hε⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · refine isAlgAssociator_twistAssociator_of_isUniversalRMatrix hτ
      (Hadic.transportComul k ψ' (UhB.comul k C t)) _
      ((isBialgebra k C t).transport k ψ').coassoc (hR.transport k ψ') F' hF0 hFε (fun x => ?_)
      hRF
    obtain ⟨y, rfl⟩ := ψ'.surjective x
    rw [Hadic.transportComul_apply]
    exact hΔ y
  · have e : (negEquiv k C t).symm (E k C t i) = E k C (-t) i :=
      (negEquiv k C t).symm_apply_eq.2 (negHomSymm_E k C t i).symm
    exact (AlgEquiv.trans_apply _ _ _).trans (congrArg ψ e)
  · have e : (negEquiv k C t).symm (UhB.F k C t i) = UhB.F k C (-t) i :=
      (negEquiv k C t).symm_apply_eq.2 (negHomSymm_F k C t i).symm
    exact (AlgEquiv.trans_apply _ _ _).trans (congrArg ψ e)
  · have e : (negEquiv k C t).symm (H k C t i) = H k C (-t) i :=
      (negEquiv k C t).symm_apply_eq.2 (negHomSymm_H k C t i).symm
    exact (AlgEquiv.trans_apply _ _ _).trans (congrArg ψ e)

/-- **The twist package for `D Θ⁻¹` with its constant terms.**  Let `k` be a commutative
`ℚ`-algebra, `C` a Cartan datum of finite type with a reduced word `w` of the longest element,
`g` a Lie algebra over `k`, finite and free as a module, with Chevalley generators `b` of the
type of `C`, and `B` a nondegenerate invariant symmetric form on `g` with
`B(hᵢ, hᵢ) · c · dᵢ = 1` for all `i`, for a unit `c` of `k`.  If the product `R̃ R̊` along `w` is a
universal R-matrix of `U_h(𝔤)` over the rational numbers at the parameter `-1`, then `U_h(𝔤)`
over `k` at the parameter `c` has a twist package `(F, ψ)` for the Casimir tensor of `B` and the
R-matrix `D Θ⁻¹` along `w`, in which the constant terms of `ψ(Eᵢ)`, `ψ(Fᵢ)`, `ψ(Hᵢ)` are the
generators `eᵢ`, `fᵢ`, `hᵢ` of `g`. -/
theorem exists_isTwistPackageOp_of_rat {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type}
    [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
    {g : Type u} [LieRing g] [LieAlgebra k g] [Module.Finite k g] [Module.Free k g]
    {H : LieSubalgebra k g} (b : LieAlgebra.Basis I H) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm k g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (c : k) (hc : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1)
    (hcu : IsUnit c) (w : List I) (hw : C.IsLongestWord w)
    (hRℚ : Hadic.IsUniversalRMatrix ℚ (comul ℚ C (-1))
      (rMatrix.quasi ℚ C (-1) w * rMatrix.cartan ℚ C (-1) 1)) :
    ∃ (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ : UhB k C (PowerSeries.C c) ≃ₐ[k⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackageOp k C (PowerSeries.C c) g hC (LieAlgebra.casimirTensor B) w F ψ ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.E k C (PowerSeries.C c) i))) = UniversalEnvelopingAlgebra.ι k (b.e i)) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.F k C (PowerSeries.C c) i))) = UniversalEnvelopingAlgebra.ι k (b.f i)) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.H k C (PowerSeries.C c) i))) = UniversalEnvelopingAlgebra.ι k (b.h i) := by
  obtain ⟨F₀, ψ₀, h₀, hE, hF, hH⟩ :=
    exists_isTwistPackage_of_rat C hC b hb B hB hsymm hinv c hc w hw hRℚ
  obtain ⟨F, ψ, h, hE', hF', hH'⟩ := h₀.exists_isTwistPackageOp hC
    (map_neg (PowerSeries.C (R := k)) c)
    (LieAlgebra.isSymmInvariantTensor_casimirTensor_of_isSymm B hsymm hinv)
    (isUniversalRMatrix_rMatrixOp_of_rat k C hC hcu w hRℚ)
  refine ⟨F, ψ, h, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hE', hE]
  · rw [hF', hF]
  · rw [hH', hH]

end UhB

end QuantumGroup

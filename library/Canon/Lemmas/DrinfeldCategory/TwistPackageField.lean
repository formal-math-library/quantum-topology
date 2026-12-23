import Canon.Lemmas.DrinfeldCategory.RMatrixPin
import Canon.Lemmas.DrinfeldCategory.RNormal
import Canon.Lemmas.Hadic.CoproductTwist
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalIso
import Canon.Lemmas.QuantumGroup.UhRMatrixModH
import Canon.Lemmas.DrinfeldCategory.UhCoproductModH
import Canon.Lemmas.DrinfeldCategory.TwistPackage
import Canon.Lemmas.Hadic.CounitSeries
import Canon.Lemmas.DrinfeldCategory.AssociatorDescent
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.Lie.PrimitiveTensors

/-!
# The twist package of `U_h(𝔤)` over a field

Over a field of characteristic zero, the Drinfeld–Jimbo algebra `U_h(𝔤)` of a Cartan datum of
finite type, at the parameter matched to a nondegenerate invariant symmetric form `B` of the split
semisimple Lie algebra `g`, has a twist package for the Casimir tensor `τ` of `B`: an isomorphism
`ψ` of `U_h(𝔤)` onto `U(g)[[ℏ]]` and an invertible series `F` of `(U(g) ⊗ U(g))[[ℏ]]` such that
`ψ` carries the coproduct to `x ↦ F Δ₀(x) F⁻¹` and the universal R-matrix to
`F₂₁ exp(ℏ τ / 2) F⁻¹`, and the twist by `F` of the trivial associator is an associator of
`(g, τ)`.

## Main results

* `QuantumGroup.UhB.exists_isTwistPackage_of_field`: the twist package.
-/

open PowerSeries
open scoped TensorProduct

universe u

namespace QuantumGroup.UhB

open UniversalEnvelopingAlgebra Hadic

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type u} [Field K] [CharZero K]
  [Algebra ℚ K] (C : CartanDatum I)

/-- **The twist package over a field.**  Let `K` be a field of characteristic zero, `C` a
Cartan datum of finite type with a reduced word `w` of the longest element, `g` a
finite-dimensional Lie algebra with Chevalley generators of the type of `C`, `B` a nondegenerate
invariant symmetric form on `g` and `c ≠ 0` a scalar with `B(hᵢ, hᵢ) · c · dᵢ = 1` for all `i`.
If the universal R-matrix of `U_h(𝔤)` at the parameter `-c` is a universal R-matrix for its
coproduct, then there are an isomorphism `ψ` of `U_h(𝔤)` onto `U(g)[[ℏ]]` and an invertible
series `F` that form a twist package for the Casimir tensor of `B`, and the constant terms of
`ψ(Eᵢ)`, `ψ(Fᵢ)`, `ψ(Hᵢ)` are the Chevalley generators `eᵢ`, `fᵢ`, `hᵢ`.

The isomorphism is the identity modulo `ℏ` on the generators.  The coproduct carried along it
is conjugate to the cocommutative coproduct by a series `F₁`, by the first Whitehead lemma; the
R-matrix carried back by `F₁` acts on the tensor square of a highest weight vector of the adjoint
representation as `exp(ℏ τ / 2)` does, which gives an invariant series `J` such that `F = F₁ J`
carries the R-matrix to `F₂₁ exp(ℏ τ / 2) F⁻¹` and the trivial associator to an associator. -/
theorem exists_isTwistPackage_of_field (hC : C.IsFiniteType)
    {g : Type u} [LieRing g] [LieAlgebra K g] [Module.Finite K g]
    {H : LieSubalgebra K g} (b : LieAlgebra.Basis I H) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm K g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) {c : K} (hc0 : c ≠ 0)
    (hc : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1) (w : List I) (hw : C.IsLongestWord w)
    (hR : Hadic.IsUniversalRMatrix K (comul K C (PowerSeries.C (-c)))
      (rMatrix.quasi K C (PowerSeries.C (-c)) w *
        rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c)))) :
    ∃ (F : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g))ˣ)
      (ψ : UhB K C (PowerSeries.C (-c)) ≃ₐ[K⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra K g)),
      IsTwistPackage K C (PowerSeries.C (-c)) g (LieAlgebra.casimirTensor B) w F ψ ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.E K C (PowerSeries.C (-c)) i))) =
        UniversalEnvelopingAlgebra.ι K (b.e i)) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.F K C (PowerSeries.C (-c)) i))) =
        UniversalEnvelopingAlgebra.ι K (b.f i)) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.H K C (PowerSeries.C (-c)) i))) =
        UniversalEnvelopingAlgebra.ι K (b.h i) := by
  obtain rfl : ‹Algebra ℚ K› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have ht : constantCoeff (PowerSeries.C (-c) : K⟦X⟧) ≠ 0 := by
    rw [constantCoeff_C]
    exact neg_ne_zero.mpr hc0
  obtain ⟨ψ, hψE, hψF, hψH⟩ :=
    exists_algEquiv_formalSeries K C (PowerSeries.C (-c)) b hC ht w hw hb
  have hKill : LieAlgebra.IsKilling K g := b.isKilling C hb hC
  have hτ : LieAlgebra.IsSymmInvariantTensor K (LieAlgebra.casimirTensor B) :=
    LieAlgebra.isSymmInvariantTensor_casimirTensor_of_isSymm B hsymm hinv
  -- the structure of `U_h(𝔤)` carried to `U(g)[[h]]`
  have hbi : Hadic.IsBialgebra K (transportComul K ψ (comul K C (PowerSeries.C (-c))))
      ((counit K C (PowerSeries.C (-c))).comp ψ.symm.toAlgHom) :=
    (isBialgebra K C (PowerSeries.C (-c))).transport K ψ
  have hR' : Hadic.IsUniversalRMatrix K (transportComul K ψ (comul K C (PowerSeries.C (-c))))
      (completedTensorMap K ψ.toAlgHom ψ.toAlgHom
        (rMatrix.quasi K C (PowerSeries.C (-c)) w *
          rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c)))) :=
    hR.transport K ψ
  have hΔψ : ∀ u, completedTensorMap K ψ.toAlgHom ψ.toAlgHom
      (comul K C (PowerSeries.C (-c)) u) =
      transportComul K ψ (comul K C (PowerSeries.C (-c))) (ψ u) := fun u =>
    (transportComul_apply K ψ _ u).symm
  have hε : ∀ x, ((counit K C (PowerSeries.C (-c))).comp ψ.symm.toAlgHom) x =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit K g).toRingHom
        (FormalSeries.toPowerSeries x) := fun x =>
    Hadic.Rigidity.algHom_eq_map_counit (LieAlgebra.IsKilling.derivedSeries_one_eq_top K g) _ x
  -- the constant term of the R-matrix
  have hR0 : PowerSeries.coeff 0 (FormalSeries.toPowerSeries
      (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
        (completedTensorMap K ψ.toAlgHom ψ.toAlgHom
          (rMatrix.quasi K C (PowerSeries.C (-c)) w *
            rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c)))))) = 1 := by
    let f : completedTensor K (UhB K C (PowerSeries.C (-c))) (UhB K C (PowerSeries.C (-c))) →+*
        ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g :=
      (constantCoeff (R := ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)).comp
        ((FormalSeries.toPowerSeries
          (S := ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)).toRingHom.comp
        ((FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)).toRingHom.comp
          (completedTensorMap K ψ.toAlgHom ψ.toAlgHom).toRingHom))
    have hf : ∀ z, f ((X : K⟦X⟧) • z) = 0 := fun z => by
      change constantCoeff (FormalSeries.toPowerSeries
        (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ.toAlgHom ψ.toAlgHom ((X : K⟦X⟧) • z)))) = 0
      rw [map_smul]
      exact constantCoeff_tensorSquare_X_smul _
    rw [coeff_zero_eq_constantCoeff_apply]
    exact map_rMatrix_eq_one K C (PowerSeries.C (-c)) f hf w
  -- the coproduct twist
  obtain ⟨F₁, hΔF, hqt⟩ := exists_isQuasitriangularTwist
    (fun δ hδ => LieAlgebra.IsKilling.exists_commutator_eq_of_derivation (diag K g 2)
      (exists_fg_stable_diag 2) δ hδ)
    (transportComul K ψ (comul K C (PowerSeries.C (-c))))
    (completedTensorMap K ψ.toAlgHom ψ.toAlgHom
      (rMatrix.quasi K C (PowerSeries.C (-c)) w *
        rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c))))
    (coeff_zero_tensorSquare_comul_ι C (PowerSeries.C (-c)) b ψ hψE hψF _ hΔψ)
    (fun i x => map_counitAt_tensorSquare_comul _ _ hε hbi i x) hbi.coassoc hR' hR0
  -- the normalisation of the twist
  have hF₁c : constantCoeff
      (F₁ : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hqt.coeff_zero
  have hV : ∀ v ∈ {v : g ⊗[K] g | ∃ e : g, e ≠ 0 ∧ (∀ i, ⁅b.e i, e⁆ = 0) ∧
      (∃ μ : I → K, ∀ j, ⁅b.h j, e⁆ = μ j • e) ∧ v = e ⊗ₜ[K] e},
      TensorProduct.comm K g g v = v ∧ (∀ a : K, a • v = 0 → a = 0) ∧
      (∀ x ∈ invariants K g 2, ∃ a : K, adjointSq K g x v = a • v) ∧
      ∃ κ : K, adjointSq K g (legPair K g 2 0 1 (LieAlgebra.casimirTensor B)) v = κ • v ∧
        ∀ n, adjointSq K g (PowerSeries.coeff n (PowerSeries.map
            (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
              (twistBraiding K g F₁ (FormalSeries.toPowerSeries
                (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
                  (completedTensorMap K ψ.toAlgHom ψ.toAlgHom
                    (rMatrix.quasi K C (PowerSeries.C (-c)) w *
                      rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c))))))) *
            twistBraiding K g F₁ (FormalSeries.toPowerSeries
              (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
                (completedTensorMap K ψ.toAlgHom ψ.toAlgHom
                  (rMatrix.quasi K C (PowerSeries.C (-c)) w *
                    rMatrix.cartan K C (PowerSeries.C (-c)) (-PowerSeries.C (-c)))))))) v =
          (algebraMap ℚ K (1 / (n.factorial : ℚ)) * κ ^ n) • v := by
    rintro v ⟨e, he0, hee, ⟨μ, heh⟩, rfl⟩
    have htop := exists_topScalar_of_top hC b hb B hB hsymm hinv hc
      ψ.toAlgHom hψH w hw.1 F₁ hF₁c rfl hqt.invariant_rMatrix he0 hee heh
    obtain ⟨κ, -, hκ, hinvs, hcoeff⟩ := htop
    refine ⟨TensorProduct.comm_tmul K g g e e, fun a ha => ?_, hinvs, κ, hκ, hcoeff⟩
    obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.toSpanSingleton K g e) (LinearMap.ker_toSpanSingleton K he0)
    have hφe : φ e = 1 := by
      have h := LinearMap.congr_fun hφ 1
      simpa using h
    have h := congrArg (fun z => TensorProduct.lid K K (TensorProduct.map φ φ z)) ha
    simpa [hφe] using h
  have hzero : ∀ s : g ⊗[K] g, (∀ x : g, ⁅x, s⁆ = 0) →
      (∀ v ∈ {v : g ⊗[K] g | ∃ e : g, e ≠ 0 ∧ (∀ i, ⁅b.e i, e⁆ = 0) ∧
        (∃ μ : I → K, ∀ j, ⁅b.h j, e⁆ = μ j • e) ∧ v = e ⊗ₜ[K] e},
        adjointSq K g (legPair K g 2 0 1 s) v = 0) → s = 0 := fun s hs hVs =>
    b.eq_zero_of_adjointSq_legPair_of_top C hb hC s hs fun e μ he0 hee heh =>
      hVs _ ⟨e, he0, hee, ⟨μ, heh⟩, rfl⟩
  have hprim : ∀ ρ ∈ invariants K g 2,
      pull K g (![some 1, some 0] : Fin 2 → Option (Fin 2)) ρ = ρ →
      pull K g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) ρ =
        pull K g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) ρ +
          pull K g (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) ρ →
      ∃ s : g ⊗[K] g, LieAlgebra.IsSymmInvariantTensor K s ∧ legPair K g 2 0 1 s = ρ :=
    fun ρ hρ hsw hpr => exists_isSymmInvariantTensor_legPair_eq_of_isKilling K g hρ hsw hpr
  have hJ := hqt.exists_isAlgAssociator hτ (isPrimitiveOperator_symPrimitive K g)
    (LieAlgebra.isAlgAssociator_ratAssociator K g hτ) hV hzero hprim
  obtain ⟨J, hJ, hJ0, hJε, hassoc, hRJ⟩ := hJ
  exact ⟨F₁ * J, ψ, IsTwistPackage.of_twistAssociator_mul C _ w ψ hqt.coeff_zero hqt.counit
    (fun x => by rw [hΔψ x]; exact hΔF (ψ x)) hJ hJ0 hJε hassoc hRJ, hψE, hψF, hψH⟩

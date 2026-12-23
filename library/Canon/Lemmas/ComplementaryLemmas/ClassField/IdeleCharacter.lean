/-
Characters of the idele group that are trivial on almost all Frobenius elements.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.WeakApproximation

/-!
# Characters of the idele group of a number field

A homomorphism from the ideles of a number field to a group of finite exponent is trivial as soon as
it is trivial on the field, on the uniformisers at almost all finite places and on the units near
`1`.

* `ComplementaryLemmas.IdeleCharacter.eq_one`: this statement.
-/

open IsDedekindDomain HeightOneSpectrum NumberField ComplementaryLemmas.AdeleTensor ComplementaryLemmas.IdeleNorm
open scoped WithZero

namespace ComplementaryLemmas.IdeleCharacter

/-- A homomorphism from the completion at a finite place that is trivial on the uniformisers is
trivial. -/
theorem eq_one_of_uniformizer {R K C : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommGroup C] {v : HeightOneSpectrum R}
    (f : (v.adicCompletion K)ˣ →* C)
    (hf : ∀ π : (v.adicCompletion K)ˣ, Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
      f π = 1) (u : (v.adicCompletion K)ˣ) : f u = 1 := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer K
  have hϖ0 : algebraMap K (v.adicCompletion K) ϖ ≠ 0 := fun h => by
    rw [← LocalPowers.valued_algebraMap, h, map_zero] at hϖ
    exact WithZero.coe_ne_zero hϖ.symm
  set π := Units.mk0 _ hϖ0 with hπ
  have h1 : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
    (LocalPowers.valued_algebraMap v ϖ).trans hϖ
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v (u : v.adicCompletion K) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 u.ne_zero)).symm⟩
  have h2 : f (u * π ^ (k + 1)) = 1 := hf _ <| by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, h1, hk, ← WithZero.exp_zsmul,
      ← WithZero.exp_add]
    simp
  rwa [map_mul, map_zpow, hf π h1, one_zpow, mul_one] at h2

variable {F : Type*} [Field F] [NumberField F]

/-- A homomorphism from the ideles of a number field to a group of finite exponent is trivial if it
is trivial on the field, on the uniformisers at almost all finite places and on the units near
`1`. -/
theorem eq_one {C : Type*} [CommGroup C] (f : (AdeleRing (𝓞 F) F)ˣ →* C) {M : ℕ} (hM : M ≠ 0)
    (hC : ∀ c : C, c ^ M = 1)
    (h₁ : ∀ x : Fˣ, f (Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom x) = 1)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h₂ : ∀ v ∉ T, ∀ α : (AdeleRing (𝓞 F) F)ˣ, (α : AdeleRing (𝓞 F) F).1 = 1 →
      (∀ w, w ≠ v → finitePart w (α : AdeleRing (𝓞 F) F) = 1) →
      Valued.v (finitePart v (α : AdeleRing (𝓞 F) F)) = WithZero.exp (-1 : ℤ) → f α = 1)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (h₃ : ∀ α : (AdeleRing (𝓞 F) F)ˣ, (α : AdeleRing (𝓞 F) F).1 = 1 →
      (∀ v, Valued.v (finitePart v (α : AdeleRing (𝓞 F) F)) = 1) →
      (∀ v ∈ S, finitePart v (α : AdeleRing (𝓞 F) F) = 1) → f α = 1)
    (α : (AdeleRing (𝓞 F) F)ˣ) : f α = 1 := by
  classical
  obtain ⟨x, γ, δ, rfl, hδ, hδT⟩ := WeakApproximation.exists_eq_mul_pow_mul T α hM
  rw [map_mul, map_mul, map_pow, h₁, hC, one_mul, one_mul]
  have hfin : {v | ¬ Valued.v (finitePart v (δ : AdeleRing (𝓞 F) F)) = 1}.Finite :=
    Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1
      (δ.isUnit.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))).2
  set ε : (AdeleRing (𝓞 F) F)ˣ := ∏ v ∈ S ∪ hfin.toFinset,
    localIdele v (Units.map (finitePart v : AdeleRing (𝓞 F) F →+* _).toMonoidHom δ) with hε
  have h4 : f ε = 1 := by
    rw [hε, map_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    by_cases hv : v ∈ T
    · have h5 : Units.map (finitePart v : AdeleRing (𝓞 F) F →+* _).toMonoidHom δ = 1 :=
        Units.ext (hδT v hv)
      rw [h5, map_one, map_one]
    · refine eq_one_of_uniformizer (f.comp (localIdele v)) (fun π hπ => ?_) _
      exact h₂ v hv _ (funext fun w => infinitePart_localIdele v w π)
        (fun w hw => finitePart_localIdele_of_ne v hw π) (by rw [finitePart_localIdele_same, hπ])
  have h5 (v) (hv : v ∈ S ∪ hfin.toFinset) :
      finitePart v ((δ * ε⁻¹ : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) = 1 := by
    refine map_mul_inv_eq_one (finitePart v) (Eq.symm ?_)
    rw [hε, Units.coe_prod, map_prod, Finset.prod_eq_single_of_mem v hv fun w _ hw =>
      finitePart_localIdele_of_ne w hw.symm _]
    exact finitePart_localIdele_same v _
  have h6 : f (δ * ε⁻¹) = 1 := by
    refine h₃ _ (funext fun w => map_mul_inv_eq_one (infinitePart w) ?_) (fun v => ?_)
      fun v hv => h5 v (Finset.mem_union_left _ hv)
    · rw [hδ w, hε, Units.coe_prod, map_prod,
        Finset.prod_eq_one fun v _ => infinitePart_localIdele v w _]
    · by_cases hv : v ∈ S ∪ hfin.toFinset
      · rw [h5 v hv, map_one]
      · have h7 : finitePart v ((1 * ε⁻¹ : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F) = 1 := by
          refine map_mul_inv_eq_one (finitePart v) ?_
          rw [hε, Units.coe_prod, map_prod, Finset.prod_eq_one fun w hw =>
            finitePart_localIdele_of_ne w (ne_of_mem_of_not_mem hw hv).symm _]
          exact map_one _
        rw [Units.val_mul, map_mul, ← one_mul ε⁻¹, h7, mul_one]
        by_contra h8
        exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h8))
  rw [map_mul, map_inv, h4, inv_one, mul_one] at h6
  exact h6

end ComplementaryLemmas.IdeleCharacter

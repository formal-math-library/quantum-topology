/-
Herbrand's theorem for extensions of the fraction field of a discrete valuation ring.
-/
import Canon.Lemmas.ComplementaryLemmas.UpperNumbering.Tower
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Herbrand's theorem for field extensions
-/

open IsLocalRing

namespace ComplementaryLemmas.UpperNumbering

section

variable (A K N : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Field N]
  [Algebra K N] [Algebra A N] [IsScalarTower A K N]

include K in
theorem faithfulSMul_integralClosure : FaithfulSMul A (integralClosure A N) := by
  have hinj : Function.Injective (algebraMap A N) := by
    rw [IsScalarTower.algebraMap_eq A K N]
    exact (algebraMap K N).injective.comp (IsFractionRing.injective A K)
  exact (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => hinj (congrArg Subtype.val h)

variable [IsDomain A] [IsDiscreteValuationRing A] [FiniteDimensional K N] [Algebra.IsSeparable K N]
  [IsLocalRing (integralClosure A N)]

include K in
theorem isDiscreteValuationRing_integralClosure :
    IsDiscreteValuationRing (integralClosure A N) := by
  have := faithfulSMul_integralClosure A K N
  have := integralClosure.isDedekindDomain A K N
  have hf : ¬IsField (integralClosure A N) := fun h => IsDiscreteValuationRing.not_isField A
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective A (integralClosure A N)) h)
  exact ((IsDiscreteValuationRing.TFAE _ hf).out 0 2).2 this

include K in
/-- The ideal in the definition of the upper numbering is the maximal ideal. -/
theorem radical_map_maximalIdeal :
    ((maximalIdeal A).map (algebraMap A (integralClosure A N))).radical =
      maximalIdeal (integralClosure A N) := by
  have := faithfulSMul_integralClosure A K N
  have := isDiscreteValuationRing_integralClosure A K N
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (integralClosure A N)
  have hne : (maximalIdeal A).map (algebraMap A (integralClosure A N)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field A)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.span_singleton_one] at hn
    have hloc : IsLocalHom (algebraMap A (integralClosure A N)) := inferInstance
    exact (maximalIdeal.isMaximal _).ne_top
      (top_le_iff.1 (hn.symm.trans_le (((local_hom_TFAE _).out 0 2).1 hloc)))
  rw [hn, ← Ideal.span_singleton_pow, Ideal.radical_pow _ hn0, ← hϖ.maximalIdeal_eq,
    (maximalIdeal.isMaximal _).isPrime.radical]

end

/-- **Herbrand's theorem** for finite Galois extensions `K ⊆ M ⊆ N` of the fraction field of a
discrete valuation ring `A` with perfect residue field, if `A` has only one extension to `N`:
restriction to `M` maps `Gal(N/K)^v` into `Gal(M/K)^v`. -/
theorem restrictNormalHom_mem {A K M N : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [PerfectField (ResidueField A)] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field M] [Field N] [Algebra K M] [Algebra K N] [Algebra M N]
    [IsScalarTower K M N] [Algebra A M] [Algebra A N] [IsScalarTower A K M] [IsScalarTower A K N]
    [FiniteDimensional K N] [IsGalois K N] [IsGalois K M] [IsLocalRing (integralClosure A N)]
    {v : ℝ} {σ : Gal(N/K)}
    (hσ : σ ∈ Ideal.upperRamificationGroup Gal(N/K)
      ((maximalIdeal A).map (algebraMap A (integralClosure A N))).radical v) :
    AlgEquiv.restrictNormalHom M σ ∈ Ideal.upperRamificationGroup Gal(M/K)
      ((maximalIdeal A).map (algebraMap A (integralClosure A M))).radical v := by
  have : FiniteDimensional K M := FiniteDimensional.left K M N
  have := faithfulSMul_integralClosure A K N
  have := faithfulSMul_integralClosure A K M
  let _ : Algebra (integralClosure A M) (integralClosure A N) :=
    (((IsScalarTower.toAlgHom K M N).restrictScalars A).mapIntegralClosure).toRingHom.toAlgebra
  have hmap (c : integralClosure A M) :
      (algebraMap (integralClosure A M) (integralClosure A N) c : N) = algebraMap M N c := rfl
  have : FaithfulSMul (integralClosure A M) (integralClosure A N) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => Subtype.ext
      ((algebraMap M N).injective (congrArg Subtype.val h))
  have : IsScalarTower A (integralClosure A M) (integralClosure A N) := by
    refine IsScalarTower.of_algebraMap_eq fun a => Subtype.ext ?_
    change algebraMap A N a = algebraMap M N (algebraMap A M a)
    rw [IsScalarTower.algebraMap_apply A K N, IsScalarTower.algebraMap_apply K M N,
      IsScalarTower.algebraMap_apply A K M]
  have : Module.Finite A (integralClosure A N) := IsIntegralClosure.finite A K N _
  have : Module.Finite A (integralClosure A M) := IsIntegralClosure.finite A K M _
  have : Module.Finite (integralClosure A M) (integralClosure A N) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have : IsLocalRing (integralClosure A M) :=
    (algebraMap (integralClosure A M) (integralClosure A N)).domain_isLocalRing
  have := isDiscreteValuationRing_integralClosure A K N
  have := isDiscreteValuationRing_integralClosure A K M
  have hcomp (σ : Gal(N/K)) (c : integralClosure A M) :
      σ • algebraMap (integralClosure A M) (integralClosure A N) c =
        algebraMap _ _ (AlgEquiv.restrictNormalHom M σ • c) :=
    Subtype.ext (AlgEquiv.restrictNormal_commutes σ M c).symm
  have : IsFractionRing (integralClosure A N) N :=
    integralClosure.isFractionRing_of_finite_extension K N
  have : FaithfulSMul Gal(N/K) (integralClosure A N) := ⟨fun {σ τ} h => AlgEquiv.ext fun x => by
    obtain ⟨b, d, -, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A N) x
    have h' (b : integralClosure A N) : σ b = τ b := congrArg Subtype.val (h b)
    rw [map_div₀, map_div₀]
    exact congrArg₂ _ (h' b) (h' d)⟩
  have : IsGalois M N := IsGalois.tower_top_of_isGalois K M N
  have : FiniteDimensional M N := FiniteDimensional.right K M N
  have hker (g : Gal(N/M)) : g.restrictScalars K ∈ (AlgEquiv.restrictNormalHom (F := K) M).ker :=
    AlgEquiv.ext fun m => (algebraMap M N).injective
      ((AlgEquiv.restrictNormal_commutes (g.restrictScalars K) M m).trans (g.commutes m))
  have : IsGaloisGroup (AlgEquiv.restrictNormalHom (F := K) (K₁ := N) M).ker (integralClosure A M)
      (integralClosure A N) :=
    { faithful := inferInstance
      commutes := ⟨fun σ c b => by
        rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
        congr 1
        refine (hcomp σ c).trans ?_
        rw [show AlgEquiv.restrictNormalHom M σ.1 = 1 from σ.2, one_smul]⟩
      isInvariant := ⟨fun b hb => by
        obtain ⟨m, hm⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed (F := M)
          (b : N)).2 fun g => congrArg Subtype.val (hb ⟨_, hker g⟩))
        refine ⟨⟨m, ?_⟩, Subtype.ext hm⟩
        rw [mem_integralClosure_iff, ← isIntegral_algHom_iff
          ((IsScalarTower.toAlgHom K M N).restrictScalars A) (algebraMap M N).injective]
        exact hm ▸ b.2⟩ }
  rw [radical_map_maximalIdeal A K N] at hσ
  rw [radical_map_maximalIdeal A K M]
  exact map_mem_upperRamificationGroup_of_tower (A := A)
    (AlgEquiv.restrictNormalHom_surjective N) hcomp hσ

end ComplementaryLemmas.UpperNumbering

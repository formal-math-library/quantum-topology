import Canon.Lemmas.ComplementaryLemmas.LocalGalois.HenselianClosure
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.Herbrand
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.Infinite
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.Monogenic

/-!
# The upper numbering is compatible with quotients

Let `A` be a henselian discrete valuation ring with perfect residue field and fraction field `K`.
Its integral closure in a finite Galois extension is a discrete valuation ring, and for a Galois
extension `L/K` and a finite Galois `M/K` in `L` the group `Gal(L/K)^v` maps onto `Gal(M/K)^v`.
-/

open Set Ideal IsLocalRing

namespace ComplementaryLemmas.LocalGalois

/-- If the integral closure `B` of `A` in `M` is local, its maximal ideal is `rad(𝔪_A B)`. -/
theorem radical_map_maximalIdeal (A M : Type*) [CommRing A] [IsLocalRing A] [Field M] [Algebra A M]
    [IsLocalRing (integralClosure A M)] :
    ((maximalIdeal A).map (algebraMap A (integralClosure A M))).radical =
      maximalIdeal (integralClosure A M) := by
  refine le_antisymm ?_ ?_
  · refine (Ideal.IsPrime.radical_le_iff inferInstance).2 (Ideal.map_le_iff_le_comap.2 ?_)
    exact (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A)
      (maximalIdeal (integralClosure A M)))).ge
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP => ?_
    have := hP.2
    have h1 : (maximalIdeal A) = P.comap (algebraMap A _) :=
      (maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
        (Ideal.map_le_iff_le_comap.1 hP.1)
    exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) P
      (h1 ▸ maximalIdeal.isMaximal A))).ge

section Finite

variable (A K : Type*) (M : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [HenselianLocalRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Field M] [Algebra K M]
  [Algebra A M] [IsScalarTower A K M] [FiniteDimensional K M] [IsGalois K M]

include K

omit [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A] [FiniteDimensional K M]
  [IsGalois K M] in
/-- `A` acts faithfully on its integral closure in `M`. -/
theorem faithfulSMul_base : FaithfulSMul A (integralClosure A M) :=
  (faithfulSMul_iff_algebraMap_injective A _).2 fun a b h => IsFractionRing.injective A K
    ((algebraMap K M).injective (by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact congrArg Subtype.val h))

omit [HenselianLocalRing A] in
/-- `Gal(M/K)` is the Galois group of the integral closure of `A` in `M` over `A`. -/
theorem isGaloisGroup_integralClosure : IsGaloisGroup Gal(M/K) A (integralClosure A M) := by
  have : IsFractionRing (integralClosure A M) M :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K M _
  exact IsGaloisGroup.of_isFractionRing Gal(M/K) A (integralClosure A M) K M

/-- The integral closure of a henselian discrete valuation ring in a finite Galois extension is a
discrete valuation ring. -/
theorem isDiscreteValuationRing_integralClosure :
    IsDiscreteValuationRing (integralClosure A M) := by
  have := isGaloisGroup_integralClosure A K M
  have : IsLocalRing (integralClosure A M) :=
    isLocalRing_of_isInvariant A (integralClosure A M) Gal(M/K)
  have : IsDedekindDomain (integralClosure A M) := integralClosure.isDedekindDomain A K M
  have := faithfulSMul_base A K M
  have : IsPrincipalIdealRing (integralClosure A M) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (integralClosure A M)).out 2 0 :
      IsDedekindDomain (integralClosure A M) ↔ _).1 inferInstance
  exact
    { not_a_field' := fun h => IsDiscreteValuationRing.not_isField A
        (isField_of_isIntegral_of_isField
          (FaithfulSMul.algebraMap_injective A _) (isField_iff_maximalIdeal_eq.2 h)) }

/-- **Herbrand's theorem**: for finite Galois extensions `K ⊆ M ⊆ N` the restriction maps
`Gal(N/K)^v` onto `Gal(M/K)^v`. -/
theorem map_restrictNormalHom [PerfectField (ResidueField A)] (N : Type*) [Field N] [Algebra K N]
    [Algebra M N] [IsScalarTower K M N] [Algebra A N] [IsScalarTower A K N] [FiniteDimensional K N]
    [IsGalois K N] (v : ℝ) :
    (upperRamificationGroup Gal(N/K)
      ((maximalIdeal A).map (algebraMap A (integralClosure A N))).radical v).map
        (AlgEquiv.restrictNormalHom M) =
      upperRamificationGroup Gal(M/K)
        ((maximalIdeal A).map (algebraMap A (integralClosure A M))).radical v := by
  have := isDiscreteValuationRing_integralClosure A K M
  have := isDiscreteValuationRing_integralClosure A K N
  have hAMN : IsScalarTower A M N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K N, IsScalarTower.algebraMap_apply A K M,
      ← IsScalarTower.algebraMap_apply K M N]
  rw [radical_map_maximalIdeal, radical_map_maximalIdeal]
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := N) M
  -- `Gal(N/K)` acts on `M` and on the integral closure of `A` in `M`
  let : MulSemiringAction Gal(N/K) M := MulSemiringAction.compHom M r
  have : SMulCommClass Gal(N/K) A M := ⟨fun g a x => smul_comm (r g) a x⟩
  have hr : ∀ (g : Gal(N/K)) (x : M), algebraMap M N (r g x) = g (algebraMap M N x) := fun g x =>
    AlgEquiv.restrictNormal_commutes g M x
  let : Algebra (integralClosure A M) (integralClosure A N) :=
    (AlgHom.mapIntegralClosure (IsScalarTower.toAlgHom A M N)).toAlgebra
  have h1 : SMulDistribClass Gal(N/K) (integralClosure A M) (integralClosure A N) :=
    ⟨fun g b c => Subtype.ext (by
      show g (algebraMap M N b * c) = algebraMap M N (r g b) * g c
      rw [map_mul, hr])⟩
  have hker : r.ker = fixingSubgroup Gal(N/K) (Set.range (algebraMap M N)) := by
    ext g
    rw [MonoidHom.mem_ker, mem_fixingSubgroup_iff, AlgEquiv.ext_iff, forall_mem_range]
    exact forall_congr' fun x => by
      rw [← (algebraMap M N).injective.eq_iff, hr]
      rfl
  have h2 : IsGaloisGroup r.ker M N := hker ▸ IsGaloisGroup.of_isScalarTower Gal(N/K) K N M
  have h3 : IsScalarTower A (integralClosure A M) (integralClosure A N) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext (IsScalarTower.algebraMap_apply A M N a)
  have h4 : IsScalarTower (integralClosure A M) (integralClosure A N) N :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  have : IsFractionRing (integralClosure A M) M :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K M _
  have : IsFractionRing (integralClosure A N) N :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K N _
  have : Algebra.IsIntegral (integralClosure A M) (integralClosure A N) :=
    Algebra.IsIntegral.tower_top A
  have h5 : IsGaloisGroup r.ker (integralClosure A M) (integralClosure A N) :=
    IsGaloisGroup.of_isFractionRing r.ker _ _ M N
  have : Module.Finite A (integralClosure A N) := IsIntegralClosure.finite A K N _
  have : Module.Finite A (integralClosure A M) := IsIntegralClosure.finite A K M _
  have : Module.Finite (integralClosure A M) (integralClosure A N) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have := faithfulSMul_base A K M
  have := faithfulSMul_base A K N
  have : FaithfulSMul (integralClosure A M) (integralClosure A N) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => Subtype.ext
      ((algebraMap M N).injective (congrArg Subtype.val h))
  have : PerfectField (ResidueField (integralClosure A M)) :=
    Algebra.IsAlgebraic.perfectField (K := ResidueField A)
  have : FaithfulSMul Gal(N/K) (integralClosure A N) :=
    (isGaloisGroup_integralClosure A K N).faithful
  obtain ⟨x, hx⟩ := exists_adjoin_eq_top A (integralClosure A N)
  have h6 := upperRamificationGroup_eq_sup (G := Gal(N/K)) (B := integralClosure A M) r.ker hx v
  have hsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective N
  rw [upperRamificationGroup_eq_comap (Q := Gal(M/K)) _ r hsurj fun g b => rfl] at h6
  rw [← Subgroup.map_comap_eq_self_of_surjective hsurj
    (upperRamificationGroup Gal(M/K) (maximalIdeal (integralClosure A M)) v), h6, Subgroup.map_sup,
    (Subgroup.map_eq_bot_iff _).2 le_rfl, sup_bot_eq]

end Finite

section Infinite

variable {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [HenselianLocalRing A] [PerfectField (ResidueField A)] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L]

/-- For finite Galois extensions `M ⊆ N` of `K` in `L`, the elements of `Gal(L/K)` that restrict to
`Gal(N/K)^v` map onto `Gal(M/K)^v`. -/
theorem map_comap_restrictNormalHom {M N : IntermediateField K L} (h : M ≤ N)
    [FiniteDimensional K M] [IsGalois K M] [FiniteDimensional K N] [IsGalois K N] (v : ℝ) :
    ((Ideal.upperRamificationGroup Gal(N/K) (levelIdeal A K L N) v).comap
      (AlgEquiv.restrictNormalHom N)).map (AlgEquiv.restrictNormalHom (K₁ := L) M) =
      Ideal.upperRamificationGroup Gal(M/K) (levelIdeal A K L M) v := by
  let : Algebra M N := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : AlgEquiv.restrictNormalHom (K₁ := L) M =
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := N) M).comp (AlgEquiv.restrictNormalHom N) := by
    refine MonoidHom.ext fun g => AlgEquiv.ext fun x => Subtype.ext ?_
    have h2 := congrArg (fun y : N => (y : L))
      (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictNormalHom N g) M x)
    exact (AlgEquiv.restrictNormalHom_apply M g x).trans
      ((AlgEquiv.restrictNormalHom_apply N g _).symm.trans h2.symm)
  rw [h1, ← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective
    (AlgEquiv.restrictNormalHom_surjective L)]
  exact map_restrictNormalHom A K M N v

/-- **The upper numbering is compatible with quotients**: `Gal(L/K)^v` maps onto `Gal(M/K)^v` for a
finite Galois extension `M/K` in `L`. -/
theorem map_upperNumbering (M : IntermediateField K L) [FiniteDimensional K M] [IsGalois K M]
    (v : ℝ) : (InfiniteGalois.upperRamificationGroup A K L v).map (AlgEquiv.restrictNormalHom M) =
      Ideal.upperRamificationGroup Gal(M/K) (levelIdeal A K L M) v := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun σ hσ =>
    mem_upperRamificationGroup.1 hσ M inferInstance inferInstance) fun σ hσ => ?_
  -- the elements over `σ` with the right restriction to `N` form a nonempty closed set
  let t : FiniteGaloisIntermediateField K L → Set Gal(L/K) := fun N =>
    {g | AlgEquiv.restrictNormalHom N.toIntermediateField g ∈
      Ideal.upperRamificationGroup Gal(N/K) (levelIdeal A K L N.toIntermediateField) v ∧
        AlgEquiv.restrictNormalHom M g = σ}
  have hsub : ∀ N N' : FiniteGaloisIntermediateField K L, N ≤ N' → t N' ⊆ t N :=
    fun N N' h g hg => ⟨by
      rw [← map_comap_restrictNormalHom (A := A) (N := N'.toIntermediateField) h v]
      exact ⟨g, hg.1, rfl⟩, hg.2⟩
  have hclosed : ∀ N, IsClosed (t N) := fun N =>
    (isClosed_comap_restrictNormalHom N.toIntermediateField
      (Ideal.upperRamificationGroup Gal(N/K) (levelIdeal A K L N.toIntermediateField) v)).inter
      ((isClosed_discrete {σ}).preimage (InfiniteGalois.restrictNormalHom_continuous M))
  let M' : FiniteGaloisIntermediateField K L :=
    { toIntermediateField := M, finiteDimensional := inferInstance, isGalois := inferInstance }
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun N N' => ⟨N ⊔ N', hsub _ _ le_sup_left, hsub _ _ le_sup_right⟩)
    (fun N => by
      rw [← map_comap_restrictNormalHom (A := A) (M := M) (N := (N ⊔ M').toIntermediateField)
        (le_sup_right : M' ≤ N ⊔ M') v] at hσ
      obtain ⟨g, hg, hgσ⟩ := hσ
      exact ⟨g, hsub _ _ le_sup_left ⟨hg, hgσ⟩⟩)
    (fun N => (hclosed N).isCompact) hclosed
  rw [mem_iInter] at hg
  exact ⟨g, mem_upperRamificationGroup.2 fun N hN hf =>
    (hg { toIntermediateField := N, finiteDimensional := hf, isGalois := hN }).1, (hg M').2⟩

end Infinite

end ComplementaryLemmas.LocalGalois

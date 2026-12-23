import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothCodifferential

/-!
# The singularities of the target of a smooth map

Along a map `f : A ⟶ B` of quasi-smooth algebras of finite type, flat and smooth on `H₀`, the
singular codifferential is an isomorphism.  So the functions on the singularities of `A` pull back
to those of `B`, each point of the singularities of `B` lies over one of those of `A`, and every
evaluation of the singularity ring of `A` extends along every compatible one of `H₀(B)`.

## Main results

* `DerivedGeometry.DG.singularCodifferential_bijective`: the isomorphism.
* `DerivedGeometry.DG.exists_pullbackHom`: the map of singularity rings and the extension of
  evaluations.
* `DerivedGeometry.DG.isPullbackLocus_iff`: the pullback of a subset.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

/-- A module embeds in its symmetric algebra. -/
private theorem symmetricAlgebra_ι_injective_aux {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] : Function.Injective (SymmetricAlgebra.ι R M) := by
  letI : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsCentralScalar R M := ⟨fun r m => rfl⟩
  intro x y hxy
  have h := congrArg (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R M)) hxy
  simp only [SymmetricAlgebra.lift_ι_apply] at h
  exact TrivSqZeroExt.inr_injective h

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {A B : CommDGAlgCat.{u} k}
  [Fact (IsSemifree A)] [Fact (IsSemifree B)] (hA : IsSemifree A) (hB : IsSemifree B)
  [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k B.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqB : IsQuasiSmoothAlgebra ⟨B, hB⟩)
  {f : A ⟶ B} (hflat : IsFlatMap f) (hs : (zeroHomologyMap f).toRingHom.Smooth)
include hA hB hqA hqB hflat hs

/-- Along a smooth map, the relation of classes is the graph of a semilinear map. -/
private theorem isRelatedClass_graph_of_smooth :
    ∃ φ : DegreeTwoClass A →ₛₗ[(zeroHomologyMap f).toRingHom] DegreeTwoClass B,
      ∀ ξ η, IsRelatedClass f ξ η ↔ φ ξ = η := by
  have h := tangentClassMap_bijective hA hB hqA hqB hflat hs
  exact ⟨LinearMap.comp (σ₁₂ := (zeroHomologyMap f).toRingHom)
    (LinearEquiv.ofBijective (tangentClassMap f) h).symm.toLinearMap _, fun ξ η => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
        LinearEquiv.ofBijective_apply]
      refine Iff.trans ?_ eq_comm
      first
      | exact isRelatedClass_iff ..
      | (unfold IsRelatedClass
         rw [singularCodifferential_ι, singularityProjection_ι]
         exact symmetricAlgebra_ι_injective_aux.eq_iff)
      | (unfold IsRelatedClass singularCodifferential singularityProjection
         try simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
         exact symmetricAlgebra_ι_injective_aux.eq_iff)⟩

/-- **The singular codifferential of a smooth map is an isomorphism.** -/
theorem singularCodifferential_bijective : Function.Bijective (singularCodifferential f) :=
  bijective_singularCodifferential (tangentClassMap_bijective hA hB hqA hqB hflat hs)

/-- **The map of singularity rings.** A point of the singularities of `B` lies over its image
alone, and evaluations extend along the map. -/
theorem exists_pullbackHom :
    ∃ Φ : SingularityRing A →+* SingularityRing B,
      (∀ a, Φ (algebraMap A.zeroHomology (SingularityRing A) a) =
        algebraMap B.zeroHomology (SingularityRing B) (zeroHomologyMap f a)) ∧
      (∀ ξ η, IsRelatedClass f ξ η →
        Φ (SymmetricAlgebra.ι _ _ ξ) = SymmetricAlgebra.ι _ _ η) ∧
      (∀ q p, LiesOver f q p ↔ PrimeSpectrum.comap Φ q = p) ∧
      ∀ {L : Type u} [CommRing L] (ev : SingularityRing A →+* L) (w : B.zeroHomology →+* L),
        w.comp (zeroHomologyMap f).toRingHom = ev.comp (algebraMap A.zeroHomology _) →
          ∃ ev' : SingularityRing B →+* L, ev'.comp Φ = ev ∧
            ev'.comp (algebraMap B.zeroHomology _) = w := by
  have h := tangentClassMap_bijective hA hB hqA hqB hflat hs
  refine ⟨singularityMap h, singularityMap_algebraMap h, fun ξ η => singularityMap_ι h,
    fun q p => liesOver_iff h, fun ev w hw => ?_⟩
  obtain ⟨ev', h₁, h₂⟩ := exists_singularityRingAlong_eval hA hB hqA f ev w hw
  refine ⟨ev'.comp (singularCodifferential f).toRingHom, ?_, ?_⟩
  · rw [← h₁, RingHom.comp_assoc]
    exact congrArg ev'.comp (RingHom.ext fun s => (singularityMap_eq_iff h).1 rfl)
  · rw [RingHom.comp_assoc, ← h₂]
    exact congrArg ev'.comp (RingHom.ext fun b => (singularCodifferential f).commutes b)

/-- **The pullback of a subset along a smooth map** consists of the points that lie over it. -/
theorem isPullbackLocus_iff {N : Set (PrimeSpectrum (SingularityRing A))}
    {N' : Set (PrimeSpectrum (SingularityRing B))} :
    IsPullbackLocus f N N' ↔ ∀ q p, LiesOver f q p → (q ∈ N' ↔ p ∈ N) :=
  isPullbackLocus_iff_liesOver (tangentClassMap_bijective hA hB hqA hqB hflat hs)

end DerivedGeometry.DG

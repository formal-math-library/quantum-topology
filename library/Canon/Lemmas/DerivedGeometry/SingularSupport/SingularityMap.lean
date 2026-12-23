import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.DegreeTwoClass

/-!
# Singularities along maps with bijective codifferential

Let `f : A ⟶ B` be a map of semifree algebras, a map `Z' → Z` of affine dg schemes.  If
`T(Z') → f*T(Z)` is bijective on first cohomology, as it is for smooth `f`, the singular
codifferential identifies the singularities of `Z` over `Z'` with those of `Z'`, so that these map
to the singularities of `Z`.  The points and the subsets of the singularities of `Z'` that
correspond to those for `Z` are then the ones over them along this map.

## Main definitions

* `DerivedGeometry.DG.singularityMap h`: the map of singularities, on functions.

## Main results

* `DerivedGeometry.DG.bijective_singularCodifferential`: the codifferential is an isomorphism.
* `DerivedGeometry.DG.liesOver_iff`: the points over a point.
* `DerivedGeometry.DG.isPullbackLocus_iff_eq_preimage`,
  `DerivedGeometry.DG.isPullbackLocus_iff_liesOver`: the pullback of a subset.
-/

noncomputable section

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} [Fact (IsSemifree A)]

/-- The projection to the singularities of the source on functions of degree zero. -/
theorem singularityProjection_algebraMap (f : A ⟶ B) (a : A.zeroHomology) :
    singularityProjection f (algebraMap _ _ a) = algebraMap _ _ (zeroHomologyMap f a) :=
  letI : Algebra A.zeroHomology (SingularityRingAlong f) :=
    ((algebraMap B.zeroHomology (SingularityRingAlong f)).comp
      (zeroHomologyMap f).toRingHom).toAlgebra
  AlgHom.commutes (SymmetricAlgebra.lift _ : SingularityRing A →ₐ[A.zeroHomology]
    SingularityRingAlong f) a

variable [Fact (IsSemifree B)] {f : A ⟶ B}

/-- Corresponding functions vanish together at corresponding points. -/
theorem mem_iff_of_liesOver {q : PrimeSpectrum (SingularityRing B)}
    {p : PrimeSpectrum (SingularityRing A)} (h : LiesOver f q p) {s : SingularityRing A}
    {t : SingularityRing B} (e : singularCodifferential f t = singularityProjection f s) :
    s ∈ p.asIdeal ↔ t ∈ q.asIdeal := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact iff_of_eq (congrArg (· ∈ x.asIdeal) e.symm)

variable (h : Function.Bijective (tangentClassMap f))

include h in
/-- Each class has a related one. -/
theorem exists_isRelatedClass_of_bijective (ξ : DegreeTwoClass A) : ∃ η, IsRelatedClass f ξ η :=
  (h.2 (pullbackClass f ξ)).imp fun _ hη => (isRelatedClass_iff_tangentClassMap f).2 hη

/-- The singular codifferential is an isomorphism if `T(Z') → f*T(Z)` is one on first
cohomology. -/
def singularCodifferentialEquiv : SingularityRing B ≃ₐ[B.zeroHomology] SingularityRingAlong f :=
  AlgEquiv.ofAlgHom (singularCodifferential f)
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι _ _ ∘ₗ
      (LinearEquiv.ofBijective (tangentClassMap f) h).symm.toLinearMap))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ζ => by
      obtain ⟨η, rfl⟩ := h.2 ζ
      simp [singularCodifferential_ι, LinearEquiv.ofBijective_symm_apply_apply]))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun η => by
      simp [singularCodifferential_ι, LinearEquiv.ofBijective_symm_apply_apply]))

include h in
/-- The singular codifferential is an isomorphism if `T(Z') → f*T(Z)` is one on first
cohomology. -/
theorem bijective_singularCodifferential : Function.Bijective (singularCodifferential f) :=
  (singularCodifferentialEquiv h).bijective

/-- The map from the singularities of `B` to those of `A`, on functions, for a map with bijective
codifferential. -/
def singularityMap : SingularityRing A →+* SingularityRing B :=
  (singularCodifferentialEquiv h).symm.toRingEquiv.toRingHom.comp (singularityProjection f)

/-- It is determined by the codifferential. -/
theorem singularityMap_eq_iff {s : SingularityRing A} {t : SingularityRing B} :
    singularityMap h s = t ↔ singularCodifferential f t = singularityProjection f s :=
  ((singularCodifferentialEquiv h).symm_apply_eq (x := singularityProjection f s)).trans eq_comm

theorem singularityMap_algebraMap (a : A.zeroHomology) :
    singularityMap h (algebraMap _ _ a) = algebraMap _ _ (zeroHomologyMap f a) :=
  (singularityMap_eq_iff h).2
    (((singularCodifferential f).commutes _).trans (singularityProjection_algebraMap f a).symm)

/-- It takes classes to related ones. -/
theorem singularityMap_ι {ξ : DegreeTwoClass A} {η : DegreeTwoClass B}
    (hξ : IsRelatedClass f ξ η) :
    singularityMap h (SymmetricAlgebra.ι _ _ ξ) = SymmetricAlgebra.ι _ _ η :=
  (singularityMap_eq_iff h).2 hξ

/-- A point of the singularities of `B` lies over its image alone. -/
theorem liesOver_iff {q : PrimeSpectrum (SingularityRing B)}
    {p : PrimeSpectrum (SingularityRing A)} :
    LiesOver f q p ↔ PrimeSpectrum.comap (singularityMap h) q = p := by
  constructor
  · exact fun hq => PrimeSpectrum.ext (Ideal.ext fun s =>
      (mem_iff_of_liesOver hq ((singularityMap_eq_iff h).1 rfl)).symm)
  · rintro rfl
    refine ⟨PrimeSpectrum.comap (singularCodifferentialEquiv h).symm.toRingEquiv.toRingHom q,
      PrimeSpectrum.ext (Ideal.ext fun t => iff_of_eq (congrArg (· ∈ q.asIdeal)
        ((singularCodifferentialEquiv h).symm_apply_apply t))), rfl⟩

/-- The pullback of a subset is its inverse image under the map. -/
theorem isPullbackLocus_iff_eq_preimage {N : Set (PrimeSpectrum (SingularityRing A))}
    {N' : Set (PrimeSpectrum (SingularityRing B))} :
    IsPullbackLocus f N N' ↔ N' = PrimeSpectrum.comap (singularityMap h) ⁻¹' N := by
  refine iff_of_eq (congrArg (N' = ·) (Set.ext fun q => ⟨?_, fun hq => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact (congrArg (· ∈ N) ((liesOver_iff h).1 ⟨x, rfl, rfl⟩)).mpr hx
  · obtain ⟨x, hx, hp⟩ := (liesOver_iff h).2 (rfl : _ = PrimeSpectrum.comap (singularityMap h) q)
    exact ⟨x, (congrArg (· ∈ N) hp).mpr hq, hx⟩

include h in
/-- The pullback of a subset consists of the points that lie over it. -/
theorem isPullbackLocus_iff_liesOver {N : Set (PrimeSpectrum (SingularityRing A))}
    {N' : Set (PrimeSpectrum (SingularityRing B))} :
    IsPullbackLocus f N N' ↔ ∀ q p, LiesOver f q p → (q ∈ N' ↔ p ∈ N) := by
  rw [isPullbackLocus_iff_eq_preimage h]
  simp only [liesOver_iff h, forall_eq', Set.ext_iff, Set.mem_preimage]

end DerivedGeometry.DG

end

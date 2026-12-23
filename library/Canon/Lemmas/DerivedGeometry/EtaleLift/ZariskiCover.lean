/-
Zariski covers of commutative dg algebras.
-/
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardModel
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ChartCover
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization

/-!
# Zariski covers as faithfully flat étale maps

Elements generating the unit ideal of `H₀(A)` give a map `A → E` that is faithfully flat and
étale on `H₀`, with `H₀(E)` the product of the localisations: descent along étale maps includes
descent along Zariski covers.

## Main results

* `PrimeSpectrum.comap_pi_away_surjective`, `Module.FaithfullyFlat.pi_away`: the product of the
  localisations is faithfully flat.
* `CommDGAlgCat.exists_zariskiCover`: the maps of dg algebras.
* `CommDGAlgCat.exists_chartCover`: for a point of a scheme over the reduced quotient of `H₀(A)`
  there is such a map with each factor landing in a member of an open cover.
-/

universe u

open CategoryTheory AlgebraicGeometry

/-- The primes of the localisations at generators of the unit ideal cover the primes. -/
theorem PrimeSpectrum.comap_pi_away_surjective {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤) :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap R (∀ i, Localization.Away (f i)))) := fun p ↦ by
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
    by_contra h
    push Not at h
    exact p.isPrime.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h)))
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (f i)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f i)) (f i)]
    exact hi
  obtain ⟨q, rfl⟩ := hp
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i ↦ Localization.Away (f i)) i) q,
    PrimeSpectrum.ext rfl⟩

/-- The product of the localisations at generators of the unit ideal is faithfully flat. -/
theorem Module.FaithfullyFlat.pi_away {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤) :
    Module.FaithfullyFlat R (∀ i, Localization.Away (f i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Module.Flat R (∀ i, Localization.Away (f i)) :=
    Module.Flat.of_linearEquiv DFinsupp.linearEquivFunOnFintype.symm
  exact .of_comap_surjective (PrimeSpectrum.comap_pi_away_surjective f hf)

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

/-- A faithfully flat étale algebra over `H₀(A)` is `H₀` of a faithfully flat map out of `A`. -/
theorem exists_faithfullyFlat_model {C : Type u} [CommRing C] [Algebra A.homologyZero C]
    [Module.FaithfullyFlat A.homologyZero C] (hC : (algebraMap A.homologyZero C).Etale) :
    ∃ (E : CommDGAlgCat.{u} k) (F : A ⟶ E) (e : C ≃+* E.homologyZero),
      (∀ c, e (algebraMap _ _ c) = homologyZeroMap F c) ∧ IsFaithfullyFlatMap F ∧
        (homologyZeroMap F).Etale := by
  obtain ⟨n, g, E, F, e, he, hflat, -, -⟩ := exists_standard_model _ hC
  have hF : homologyZeroMap F = e.toRingHom.comp (algebraMap A.homologyZero C) :=
    RingHom.ext fun c ↦ (he c).symm
  refine ⟨E, F, e, he, ⟨?_, hflat.2⟩, ?_⟩
  · rw [hF]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance) (.of_bijective e.bijective)
  · rw [hF]
    exact RingHom.Etale.stableUnderComposition _ _ hC (.of_bijective e.bijective)

/-- **Zariski covers.** Generators of the unit ideal of `H₀(A)` give a faithfully flat map out
of `A`, étale on `H₀`, whose `H₀` is the product of the localisations. -/
theorem exists_zariskiCover {ι : Type} [Finite ι] (f : ι → A.homologyZero)
    (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ (E : CommDGAlgCat.{u} k) (F : A ⟶ E)
      (e : (∀ i, Localization.Away (f i)) ≃+* E.homologyZero),
      (∀ c, e (algebraMap _ _ c) = homologyZeroMap F c) ∧ IsFaithfullyFlatMap F ∧
        (homologyZeroMap F).Etale :=
  have := Module.FaithfullyFlat.pi_away f hf
  exists_faithfullyFlat_model (RingHom.etale_algebraMap.2 inferInstance)

/-- **Chart covers.** For a point `x` of a scheme over the reduced quotient of `H₀(A)` and an
open cover, a faithfully flat map out of `A`, étale on `H₀`, splits `H₀` into localisations on each
of which `x` lies in one of the opens. -/
theorem exists_chartCover {X : AlgebraicGeometry.Scheme.{u}}
    (x : AlgebraicGeometry.Spec (CommRingCat.of (A.homologyZero ⧸ nilradical A.homologyZero)) ⟶ X)
    {κ : Type*} (U : κ → X.Opens) (hU : ∀ p, ∃ j, p ∈ U j) :
    ∃ (n : ℕ) (f : Fin n → A.homologyZero) (E : CommDGAlgCat.{u} k) (F : A ⟶ E)
      (e : (∀ i, Localization.Away (f i)) ≃+* E.homologyZero),
      (∀ c, e (algebraMap _ _ c) = homologyZeroMap F c) ∧ IsFaithfullyFlatMap F ∧
        (homologyZeroMap F).Etale ∧
        ∀ i, ∃ j, PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (f i)) ≤ x ⁻¹ᵁ U j := by
  obtain ⟨s, hs, hsU⟩ := AlgebraicGeometry.exists_span_eq_top_basicOpen_le_preimage x U hU
  choose g hg using fun a : s ↦
    Ideal.Quotient.mk_surjective (I := nilradical A.homologyZero) a.1
  let f : Fin s.card → A.homologyZero := fun i ↦ g (s.equivFin.symm i)
  have hf : Ideal.span (Set.range f) = ⊤ :=
    Ideal.span_eq_top_of_span_image_quotient_eq_top (le_refl (nilradical A.homologyZero)) <| by
      refine top_le_iff.1 (hs.symm.trans_le (Ideal.span_mono fun a ha ↦ ?_))
      exact ⟨g ⟨a, ha⟩, ⟨s.equivFin ⟨a, ha⟩, by simp [f]⟩, hg _⟩
  obtain ⟨E, F, e, he, hF, hF'⟩ := exists_zariskiCover f hf
  refine ⟨_, f, E, F, e, he, hF, hF', fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hsU _ (s.equivFin.symm i).2
  exact ⟨j, by rw [hg]; exact hj⟩

end CommDGAlgCat

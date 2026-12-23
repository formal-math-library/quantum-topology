import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Points of reduced schemes and the loci of an immersion

A map from a reduced scheme factors through an immersion as soon as its image lies in the
immersed subset.  For a separated scheme of finite type over a Noetherian base, the preimage of an
open subset under a point with values in a ring is cut out by finitely many elements of that
ring, which then decide where every further point lands.

## Main results

* `AlgebraicGeometry.exists_lift_of_range_subset`: the factorisation.
* `AlgebraicGeometry.exists_finset_point_locus`: the finitely many elements.
-/

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

/-- A map from a reduced scheme with image in the range of an immersion factors through it. -/
theorem exists_lift_of_range_subset {Z X T : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    [IsReduced T] (s : T ⟶ X) (h : Set.range s ⊆ Set.range i) : ∃ t : T ⟶ Z, t ≫ i = s := by
  have hs : Surjective (pullback.snd i s) := ⟨Set.range_eq_univ.1 (by
    rw [Scheme.Pullback.range_snd]
    exact Set.eq_univ_of_forall fun x => h ⟨x, rfl⟩)⟩
  have : IsClosedImmersion (pullback.snd i s) := .of_isPreimmersion _
    ((Set.range_eq_univ.2 hs.surj).symm ▸ isClosed_univ)
  have : IsIso (pullback.snd i s) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd i s) ≫ pullback.fst i s, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- A map over a base with image in the range of an immersion over that base factors through it
over the base, when its source is reduced. -/
theorem exists_lift_over_of_range_subset {S : Scheme.{u}} {Z X T : Over S} (i : Z ⟶ X)
    [IsImmersion i.left] [IsReduced T.left] (s : T ⟶ X)
    (h : Set.range s.left ⊆ Set.range i.left) : ∃ t : T ⟶ Z, t ≫ i = s := by
  obtain ⟨t, ht⟩ := exists_lift_of_range_subset i.left s.left h
  exact ⟨Over.homMk t (by rw [← Over.w i, reassoc_of% ht, Over.w s]), Over.OverMorphism.ext ht⟩

/-- For a compact open subset of a spectrum there are finitely many elements that decide, for
every further ring map, whether the spectrum lands in the open or in its complement. -/
theorem exists_finset_comap_locus {R : Type u} [CommRing R] {U : Set (PrimeSpectrum R)}
    (hc : IsCompact U) (ho : IsOpen U) :
    ∃ t : Finset R, ∀ (S : Type u) [CommRing S] (φ : R →+* S),
      (Set.range (PrimeSpectrum.comap φ) ⊆ U ↔ Ideal.span (φ '' ↑t) = ⊤) ∧
        (Set.range (PrimeSpectrum.comap φ) ⊆ Uᶜ ↔ ∀ a ∈ t, IsNilpotent (φ a)) := by
  obtain ⟨t, rfl⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨hc, ho⟩
  refine ⟨t, fun S _ φ => ⟨?_, ?_⟩⟩
  · rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
      Set.range_subset_iff, Set.eq_empty_iff_forall_notMem,
      ← PrimeSpectrum.preimage_comap_zeroLocus]
    rfl
  · rw [compl_compl, ← Set.preimage_eq_univ_iff, PrimeSpectrum.preimage_comap_zeroLocus,
      PrimeSpectrum.zeroLocus_eq_univ_iff, Set.image_subset_iff]
    exact ⟨fun h a ha => mem_nilradical.1 (h ha), fun h a ha => mem_nilradical.2 (h a ha)⟩

/-- A point with values in a ring of a separated scheme of finite type over a Noetherian base
pulls an open subset back to one cut out by finitely many elements, which decide where every
further point lands. -/
theorem exists_finset_point_locus {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian S] {U : Set X} (hU : IsOpen U)
    (R : CommRingCat.{u}) (s : Spec R ⟶ X) :
    ∃ t : Finset R, ∀ (R' : CommRingCat.{u}) (φ : R ⟶ R'),
      (Set.range (Spec.map φ ≫ s) ⊆ U ↔ Ideal.span (φ.hom '' ↑t) = ⊤) ∧
        (Set.range (Spec.map φ ≫ s) ⊆ Uᶜ ↔ ∀ a ∈ t, IsNilpotent (φ.hom a)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : QuasiCompact (s ≫ f) := inferInstance
  have : QuasiCompact s := QuasiCompact.of_comp s f
  obtain ⟨t, ht⟩ := exists_finset_comap_locus
    (s.isSpectralMap.isCompact_preimage_of_isOpen hU (NoetherianSpace.isCompact U))
    (hU.preimage s.continuous)
  have key : ∀ (R' : CommRingCat.{u}) (φ : R ⟶ R') (V : Set X),
      Set.range (Spec.map φ ≫ s) ⊆ V ↔ Set.range (PrimeSpectrum.comap φ.hom) ⊆ s ⁻¹' V :=
    fun R' φ V => by
      rw [Set.range_subset_iff, Set.range_subset_iff]
      rfl
  exact ⟨t, fun R' φ => ⟨(key R' φ U).trans (ht R' φ.hom).1,
    (key R' φ Uᶜ).trans (ht R' φ.hom).2⟩⟩

end AlgebraicGeometry

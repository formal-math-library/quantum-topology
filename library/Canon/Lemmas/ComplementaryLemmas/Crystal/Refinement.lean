import Canon.Lemmas.ComplementaryLemmas.Crystal.Topology
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Determined
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Étale neighbourhoods on the crystalline site
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

namespace ComplementaryLemmas.Crystal

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k} (T : X.Crystalline π)

/-- The preimage of `(S, Ŝ)` in `Spec R` étale over `Ŝ`. -/
def preimage {R : CommRingCat.{u}} (f : T.obj.ring ⟶ R) (hf : f.hom.Etale) : X.Crystalline π where
  obj :=
    { ring := R
      structureMap := T.obj.structureMap ≫ f
      ideal := T.obj.ideal.map f.hom
      toX := Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ f.hom Ideal.le_comap_map)) ≫
        T.obj.toX
      quasiFinite := MorphismProperty.comp_mem _ _ _ (HasRingHomProperty.Spec_iff.2
        (quasiFinite_quotientMap Ideal.le_comap_map (UpperShriek.quasiFinite_of_etale hf)))
          T.obj.quasiFinite
      finiteType := MorphismProperty.comp_mem _ _ _ (HasRingHomProperty.Spec_iff.2
        (finiteType_quotientMap Ideal.le_comap_map (UpperShriek.finiteType_of_etale hf)))
          T.obj.finiteType
      ideal_fg := T.obj.ideal_fg.map _
      toX_comp_π := by
        rw [Category.assoc, T.obj.toX_comp_π, ← Spec.map_comp]
        rfl }
  property := IsNilpotent.map T.property (Ideal.mapHom f.hom)

/-- The projection of the preimage. -/
def preimageHom {R : CommRingCat.{u}} (f : T.obj.ring ⟶ R) (hf : f.hom.Etale) :
    preimage T f hf ⟶ T :=
  ⟨⟨f, rfl, Ideal.le_comap_map, UpperShriek.quasiFinite_of_etale hf,
    UpperShriek.finiteType_of_etale hf, rfl⟩⟩

variable {T}

/-- A family covers if it is étale, jointly surjective and cuts down to the preimages. -/
theorem mem_covering_iff {ι : Type*} {Y : ι → X.Crystalline π} {f : ∀ i, Y i ⟶ T} :
    Presieve.ofArrows Y f ∈ covering X π T ↔
      (∀ p : PrimeSpectrum T.obj.ring, ∃ i,
          p ∈ Set.range (PrimeSpectrum.comap (f i).hom.ringHom.hom)) ∧
        (∀ i, (f i).hom.ringHom.hom.Etale) ∧ ∀ i, cartesian X π (f i) := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · have h1 := h.1
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at h1
    have h2 := (ofArrows_mem_precoverage_iff @Etale).1 h1
    exact ⟨h2.1, fun i => HasRingHomProperty.Spec_iff.1 (h2.2 i), fun i => h.2 ⟨i⟩⟩
  · rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    exact (ofArrows_mem_precoverage_iff @Etale).2
      ⟨h.1, fun i => HasRingHomProperty.Spec_iff.2 (h.2.1 i)⟩
  · rintro _ _ ⟨i⟩
    exact h.2.2 i

/-- A covering has a finite refinement by étale neighbourhoods on which given functions, one for
each point and not vanishing there, are invertible. -/
theorem exists_refinement {ι : Type*} {Y : ι → X.Crystalline π} {f : ∀ i, Y i ⟶ T}
    (hf : Presieve.ofArrows Y f ∈ covering X π T)
    (g : ∀ i, PrimeSpectrum (Y i).obj.ring → (Y i).obj.ring)
    (hg : ∀ i q, g i q ∉ q.asIdeal) :
    ∃ (ι' : Type u) (_ : Finite ι') (Z : ι' → X.Crystalline π) (α : ι' → ι)
      (q : ∀ j, PrimeSpectrum (Y (α j)).obj.ring) (p : ∀ j, Z j ⟶ Y (α j)),
      Presieve.ofArrows Z (fun j => p j ≫ f (α j)) ∈ covering X π T ∧
        ∀ j, IsUnit ((p j).hom.ringHom.hom (g (α j) (q j))) := by
  obtain ⟨hs, he, hc⟩ := mem_covering_iff.1 hf
  choose i q hq using hs
  let φ (p : PrimeSpectrum T.obj.ring) : (Y (i p)).obj.ring ⟶
      CommRingCat.of (Localization.Away (g (i p) (q p))) := CommRingCat.ofHom (algebraMap _ _)
  have hφ (p) : (φ p).hom.Etale :=
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (g (i p) (q p)))
  have hφ' (p) : ((f (i p)).hom.ringHom ≫ φ p).hom.Etale := 
    RingHom.Etale.stableUnderComposition _ _ (he (i p)) (hφ p)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun p => Set.range (PrimeSpectrum.comap ((f (i p)).hom.ringHom ≫ φ p).hom)) fun p => by
      have : Etale (Spec.map ((f (i p)).hom.ringHom ≫ φ p)) := HasRingHomProperty.Spec_iff.2 (hφ' p)
      refine (Spec.map ((f (i p)).hom.ringHom ≫ φ p)).isOpenMap.isOpen_range.mem_nhds ?_
      obtain ⟨q', hq'⟩ : q p ∈ Set.range (PrimeSpectrum.comap (φ p).hom) := by
        rw [show Set.range (PrimeSpectrum.comap (φ p).hom) = _ from
          PrimeSpectrum.localization_away_comap_range _ (g (i p) (q p))]
        exact hg _ _
      exact ⟨q', (congrArg (PrimeSpectrum.comap (f (i p)).hom.ringHom.hom) hq').trans (hq p)⟩
  refine ⟨{p // p ∈ t}, inferInstance, fun j => preimage (Y (i j)) (φ j) (hφ j), fun j => i j,
    fun j => q j, fun j => preimageHom (Y (i j)) (φ j) (hφ j), mem_covering_iff.2 ⟨fun p => ?_,
      fun j => hφ' j, fun j => (cartesian X π).comp_mem _ _ rfl (hc (i j))⟩,
    fun j => IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g (i j) (q j))) _⟩
  have hp : p ∈ (⊤ : Set _) := trivial
  rw [← ht] at hp
  obtain ⟨p', hp', h⟩ := Set.mem_iUnion₂.1 hp
  exact ⟨⟨p', hp'⟩, h⟩

end ComplementaryLemmas.Crystal

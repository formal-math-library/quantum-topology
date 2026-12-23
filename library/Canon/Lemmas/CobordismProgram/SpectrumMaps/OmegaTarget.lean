import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.CobordismProgram.SpectrumMaps.SmashParameters
import Canon.Lemmas.CobordismProgram.SpectrumMaps.TargetInvariance
import Canon.Lemmas.CobordismProgram.WeakEquivalenceClasses
import Canon.Lemmas.StableHomotopy.Basic

/-!
# Spaces of maps into an Ω-spectrum of Kan complexes

For an Ω-spectrum `F` of Kan complexes the canonical map from `F` to the stabilisation of its
realisation is a level equivalence.  So the homotopy classes of maps from a simplicial set `P` to
the space of maps `E → F` are the maps `|E ∧ P₊| → |F|` of `ho S`, and the space does not change
when the source is changed in finitely many levels only.

## Main definitions

* `CobordismProgram.coherentMapsSpace.toStabilised F`: the map from `F` to `L|F|`.
* `CobordismProgram.coherentMapsSpace.omegaClassesEquiv`: components are maps of `ho S`.
* `CobordismProgram.SpectrumSmash.omegaMapsEquiv`: the same with parameters.

## Main statements

* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction_of_isIso_above`: only the
  high levels of the source matter.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open SequentialSpectrum (toHomotopyCategory HomotopyClasses weakEquivalences)

noncomputable section

namespace CobordismProgram

namespace coherentMapsSpace

variable {E E' F F' : SSet.Spectrum.{0}}

/-- The canonical map from a spectrum of simplicial sets to the stabilisation of its
realisation. -/
def toStabilised (F : SSet.Spectrum.{0}) :
    F ⟶ simplicialStabilisation.obj (spectrumRealisation.obj F) :=
  realisationUnit.app F ≫ simplicialStabilisationUnit.app (spectrumRealisation.obj F)

/-- The map to the stabilisation of the realisation is natural. -/
theorem toStabilised_naturality (g : F ⟶ F') :
    toStabilised F ≫ simplicialStabilisation.map (spectrumRealisation.map g) =
      g ≫ toStabilised F' := by
  have h₁ := simplicialStabilisationUnit.naturality (spectrumRealisation.map g)
  have h₂ := realisationUnit.naturality g
  simp only [toStabilised, Category.assoc]
  rw [← h₁, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h₂.symm

/-- For an Ω-spectrum of Kan complexes it is a level equivalence. -/
theorem isWeakEquivalence_toStabilised (hF : SSet.Spectrum.IsOmegaSpectrum F) (n : ℕ) :
    IsWeakEquivalence ((toStabilised F).app n) := by
  have e : toStabilised F = SimplicialStabilisation.unit F ≫
      SimplicialStabilisation.functor.map (realisationUnit.app F) :=
    SimplicialStabilisation.unitNat.naturality (realisationUnit.app F)
  rw [e]
  exact (SimplicialStabilisation.isWeakEquivalence_unit F (fun m => (hF m).1)
      (fun m => isWeakEquivalence_of_sSet (hF m).2) n).comp
    (SimplicialStabilisation.isWeakEquivalence_map (realisationUnit.app F) (fun m => (hF m).1)
      (fun m => TopCat.kanComplex_toSSet_obj _)
      (fun m => Realization.isWeakEquivalence_sSetTopAdj_unit (F.X m)) n)

/-- In `ho S` the realisation of the map to the stabilisation undoes `|L|F|| → |F|`. -/
theorem map_toStabilised_fromStabilised (F : SSet.Spectrum.{0}) :
    realisationHo.map (toStabilised F) ≫ fromStabilised (spectrumRealisation.obj F) = 𝟙 _ :=
  (homotopyMap_ofHom (toStabilised F)).symm.trans (homotopyMap_universalComponent F)

/-- The map in `ho S` of a component of the space of maps. -/
def omegaHomotopyMap (c : SSet.π₀ (coherentMapsSpace E F)) :
    HomotopyClasses (spectrumRealisation.obj E) (spectrumRealisation.obj F) :=
  homotopyMap (SSet.mapπ₀ (map E (toStabilised F)) c)

/-- For an Ω-spectrum of Kan complexes it is bijective. -/
theorem bijective_omegaHomotopyMap (hF : SSet.Spectrum.IsOmegaSpectrum F) :
    Function.Bijective (omegaHomotopyMap (E := E) (F := F)) :=
  (bijective_homotopyMap E (spectrumRealisation.obj F)).comp
    (bijective_mapπ₀_map E (toStabilised F) (fun m => (hF m).1)
      (kanComplex_simplicialStabilisation _) (isWeakEquivalence_toStabilised hF))

/-- **Components of maps into an Ω-spectrum of Kan complexes are maps of `ho S`.** -/
def omegaClassesEquiv (E : SSet.Spectrum.{0}) (hF : SSet.Spectrum.IsOmegaSpectrum F) :
    SSet.π₀ (coherentMapsSpace E F) ≃
      HomotopyClasses (spectrumRealisation.obj E) (spectrumRealisation.obj F) :=
  Equiv.ofBijective _ (bijective_omegaHomotopyMap hF)

/-- A map of spectra goes to the class of its realisation. -/
theorem omegaHomotopyMap_ofHom (f : E ⟶ F) :
    omegaHomotopyMap (SSet.π₀.mk (ofHom f)) = realisationHo.map f := by
  have h : SSet.mapπ₀ (map E (toStabilised F)) (SSet.π₀.mk (ofHom f)) =
      SSet.π₀.mk (ofHom (f ≫ toStabilised F)) :=
    congrArg SSet.π₀.mk (postcomp_ofHom f (toStabilised F))
  rw [omegaHomotopyMap, h, homotopyMap_ofHom, Functor.map_comp, Category.assoc,
    map_toStabilised_fromStabilised, Category.comp_id]

/-- It is natural in the source. -/
theorem omegaHomotopyMap_restriction (h : E ⟶ E') (c : SSet.π₀ (coherentMapsSpace E' F)) :
    omegaHomotopyMap (SSet.mapπ₀ (restriction h F) c) =
      realisationHo.map h ≫ omegaHomotopyMap c := by
  rw [omegaHomotopyMap, omegaHomotopyMap, ← SSet.mapπ₀_comp_apply, restriction_map,
    SSet.mapπ₀_comp_apply, homotopyMap_restriction]

/-- It is natural in the target. -/
theorem omegaHomotopyMap_map (g : F ⟶ F') (c : SSet.π₀ (coherentMapsSpace E F)) :
    omegaHomotopyMap (SSet.mapπ₀ (map E g) c) = omegaHomotopyMap c ≫ realisationHo.map g := by
  have h : map E (toStabilised F) ≫
      map E (simplicialStabilisation.map (spectrumRealisation.map g)) =
        map E g ≫ map E (toStabilised F') := by
    change (coherentMapsFunctor E).map _ ≫ (coherentMapsFunctor E).map _ =
      (coherentMapsFunctor E).map _ ≫ (coherentMapsFunctor E).map _
    rw [← Functor.map_comp, ← Functor.map_comp, toStabilised_naturality]
  rw [omegaHomotopyMap, omegaHomotopyMap, ← SSet.mapπ₀_comp_apply, ← h, SSet.mapπ₀_comp_apply,
    homotopyMap_map]
  rfl

end coherentMapsSpace

/-- **A map of spectra that is a weak equivalence from some level on realises to a weak
equivalence of spectra.** -/
theorem weakEquivalences_spectrumRealisation_map_of_le {E E' : SSet.Spectrum.{0}} (f : E ⟶ E')
    (N : ℕ) (hf : ∀ n, N ≤ n → IsWeakEquivalence (f.app n)) :
    weakEquivalences (spectrumRealisation.map f) := by
  refine SequentialSpectrum.weakEquivalences_of_bijective_of_le _ N fun k m _ hk _ => ?_
  obtain ⟨g, h₁, h₂⟩ := Realization.isHomotopyEquiv_toTop_map (hf k hk)
  let e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (E.X k)) (SSet.toTop.obj (E'.X k)) :=
    ⟨(SSet.toTop.map (f.app k)).hom, g, h₁, h₂⟩
  suffices h : ∀ (q : SSet.toTop.obj (E'.X k)) (hq : e.toFun (realisedBase E k) = q),
      Function.Bijective (DeltaGeneratedQuillen.piMap e.toFun hq m) from
    h _ ((spectrumRealisation.map f).app_base k)
  rintro q rfl
  exact (HomotopyFinite.isPiBijective_of_homotopyEquiv e).2 m _

namespace SpectrumSmash

open coherentMapsSpace

variable {E E' F F' : SSet.Spectrum.{0}} {P P' : SSet.{0}}

/-- Smashing with `P₊` keeps the levels in which a map is an isomorphism. -/
theorem isIso_map_app (g : E ⟶ E') (n : ℕ) [IsIso (g.app n)] :
    IsIso ((map g (𝟙 P)).app n) := by
  have hl : ∀ k (x : (E.X n).obj k), (inv (g.app n)).app k ((g.app n).app k x) = x :=
    fun k x => congrArg (fun φ : E.X n ⟶ E.X n => φ.app k x) (IsIso.hom_inv_id (g.app n))
  have hr : ∀ k (x : (E'.X n).obj k), (g.app n).app k ((inv (g.app n)).app k x) = x :=
    fun k x => congrArg (fun φ : E'.X n ⟶ E'.X n => φ.app k x) (IsIso.inv_hom_id (g.app n))
  have : ∀ k, IsIso (((map g (𝟙 P)).app n).app k) := fun k => by
    refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2 ?_)
    refine ⟨Quot.map (Sum.map (fun p : (E'.X n ⊗ P : SSet.{0}).obj k =>
      ((inv (g.app n)).app k p.1, p.2)) id) fun _ _ h => ?_, ?_, ?_⟩
    · obtain ⟨x, rfl, rfl⟩ := h
      refine ⟨x, congrArg (fun y => Sum.inl (y, x)) ?_, rfl⟩
      rw [← CoherentSpectrumMap.hom_base_apply g n k, hl]
    · rintro ⟨⟨x, y⟩ | a⟩
      · exact congrArg (fun z => Quot.mk _ (Sum.inl (z, y))) (hl k x)
      · rfl
    · rintro ⟨⟨x, y⟩ | a⟩
      · exact congrArg (fun z => Quot.mk _ (Sum.inl (z, y))) (hr k x)
      · rfl
  exact NatIso.isIso_of_isIso_app _

/-- **The adjunction (6.7) at an Ω-spectrum of Kan complexes**: homotopy classes of maps from `P`
to the space of maps from `E` to `F` are the maps from `|E ∧ P₊|` to `|F|` in `ho S`. -/
def omegaMapsEquiv (E : SSet.Spectrum.{0}) (hF : SSet.Spectrum.IsOmegaSpectrum F) (P : SSet.{0}) :
    HomotopyClass P (coherentMapsSpace E F) ≃
      HomotopyClasses (spectrumRealisation.obj (obj E P)) (spectrumRealisation.obj F) :=
  classEquiv.symm.trans (omegaClassesEquiv _ hF)

/-- The adjunction is natural in `P` and in the source. -/
theorem omegaMapsEquiv_restriction (hF : SSet.Spectrum.IsOmegaSpectrum F) (g : E ⟶ E')
    (ψ : P ⟶ P') (c : HomotopyClass P' (coherentMapsSpace E' F)) :
    omegaMapsEquiv E hF P (HomotopyClass.postcomp P (restriction g F)
        (HomotopyClass.precomp ψ _ c)) =
      realisationHo.map (map g ψ) ≫ omegaMapsEquiv E' hF P' c := by
  obtain ⟨d, rfl⟩ := classEquiv.surjective c
  refine Eq.trans ?_ ((omegaHomotopyMap_restriction (map g ψ) d).trans
    (congrArg (_ ≫ ·) (congrArg omegaHomotopyMap (classEquiv.symm_apply_apply d)).symm))
  exact congrArg omegaHomotopyMap (classEquiv.injective
    ((classEquiv.apply_symm_apply _).trans (classEquiv_restriction g ψ d).symm))

/-- The adjunction is natural in the target. -/
theorem omegaMapsEquiv_map (hF : SSet.Spectrum.IsOmegaSpectrum F)
    (hF' : SSet.Spectrum.IsOmegaSpectrum F') (g : F ⟶ F')
    (c : HomotopyClass P (coherentMapsSpace E F)) :
    omegaMapsEquiv E hF' P (HomotopyClass.postcomp P (coherentMapsSpace.map E g) c) =
      omegaMapsEquiv E hF P c ≫ realisationHo.map g := by
  obtain ⟨d, rfl⟩ := classEquiv.surjective c
  refine Eq.trans ?_ ((omegaHomotopyMap_map g d).trans
    (congrArg (· ≫ _) (congrArg omegaHomotopyMap (classEquiv.symm_apply_apply d)).symm))
  exact congrArg omegaHomotopyMap (classEquiv.injective
    ((classEquiv.apply_symm_apply _).trans (classEquiv_map g d).symm))

end SpectrumSmash

/-- **Into an Ω-spectrum of Kan complexes only the high levels of the source matter**: restriction
along a map of sources that is an isomorphism from some level on is a weak equivalence. -/
theorem coherentMapsSpace.isWeakEquivalence_restriction_of_isIso_above
    {E E' F : SSet.Spectrum.{0}} (hF : SSet.Spectrum.IsOmegaSpectrum F) (g : E ⟶ E') (N : ℕ)
    (hg : ∀ n, N ≤ n → IsIso (g.app n)) :
    IsWeakEquivalence (restriction g F) := by
  have hbij : ∀ P : SSet.{0},
      Function.Bijective (HomotopyClass.postcomp P (restriction g F)) := fun P => by
    have : IsIso (realisationHo.map (SpectrumSmash.map g (𝟙 P))) :=
      Localization.inverts toHomotopyCategory weakEquivalences _
        (weakEquivalences_spectrumRealisation_map_of_le _ N fun n hn =>
          have := hg n hn
          have := SpectrumSmash.isIso_map_app (P := P) g n
          isWeakEquivalence_of_isIso _)
    refine ((SpectrumSmash.omegaMapsEquiv E hF P).comp_bijective _).1 ?_
    have h : ⇑(SpectrumSmash.omegaMapsEquiv E hF P) ∘
        HomotopyClass.postcomp P (restriction g F) =
          (realisationHo.map (SpectrumSmash.map g (𝟙 P)) ≫ ·) ∘
            ⇑(SpectrumSmash.omegaMapsEquiv E' hF P) := funext fun c => by
      obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
      refine Eq.trans ?_ (SpectrumSmash.omegaMapsEquiv_restriction hF g (𝟙 P) (HomotopyClass.mk f))
      exact congrArg (SpectrumSmash.omegaMapsEquiv E hF P ∘ HomotopyClass.postcomp P _)
        (congrArg HomotopyClass.mk (Category.id_comp f)).symm
    rw [h]
    exact (asIso (realisationHo.map (SpectrumSmash.map g (𝟙 P)))).symm.homFromEquiv.bijective.comp
      (SpectrumSmash.omegaMapsEquiv E' hF P).bijective
  obtain ⟨c, hc⟩ := (hbij _).2 (HomotopyClass.mk (𝟙 _))
  obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
  refine isWeakEquivalence_of_homotopyInverse _ f ((hbij _).1 ?_) hc
  rw [HomotopyClass.postcomp_mk, HomotopyClass.postcomp_mk, Category.assoc, Category.id_comp]
  simpa using HomotopyClass.mk_comp_congr_right (restriction g F) hc

end CobordismProgram

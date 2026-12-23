import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.HigherFusion.Condensation.Proofs.HoHom
import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Condensation.Proofs.RawKar.Comparison
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts
import Canon.Lemmas.HigherFusion.Condensation.FreeModels
import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap

/-!
# Condensation completions and extensions

A fully faithful functor into a condensation complete category whose objects are condensates of
the image is a condensation completion, and every completion is one followed by an equivalence.
Thus what is known of such functors holds of completions: composition with one is bijective on
functors into a condensation complete category.

## Main results

* `HigherFusion.Condensation.isCondensationEnvelope_map`
* `HigherFusion.Condensation.exists_iso_of_isCondensationEnvelope`
* `HigherFusion.Condensation.bijective_comp_of_isCondensationEnvelope`
* `HigherFusion.Condensation.isNCategory_of_iso`,
  `HigherFusion.Condensation.isCondensationComplete_of_iso`: invariance along isomorphisms of
  the homotopy category.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat
open HigherCat.NUpleSimplicialSpace (homSpaceMap_id)

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- An isomorphism of the homotopy category is a span of levelwise weak equivalences. -/
theorem exists_cospan_of_iso {K K' : InftyNCat.{u} n}
    (e : (levelwiseWeakEquivalences.{u} n).Q.obj K ≅
      (levelwiseWeakEquivalences.{u} n).Q.obj K') :
    ∃ (g : K ⟶ fibrantObj K'), levelwiseWeakEquivalences n g ∧
      levelwiseWeakEquivalences n (toFibrant K') := by
  obtain ⟨g, hg⟩ := exists_map_fibrantObj (hoHomEquiv K K' e.hom)
  have h : e.hom = (levelwiseWeakEquivalences.{u} n).Q.map g ≫
      (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
        (levelwiseWeakEquivalences.{u} n) (toFibrant K') (toFibrant_mem K')).inv :=
    ((hoHomEquiv K K').symm_apply_apply e.hom).symm.trans (ofCoherent_eq g hg)
  have : IsIso ((levelwiseWeakEquivalences.{u} n).Q.map g) := by
    have h' : (levelwiseWeakEquivalences.{u} n).Q.map g = e.hom ≫
        (Localization.isoOfHom (levelwiseWeakEquivalences.{u} n).Q
          (levelwiseWeakEquivalences.{u} n) (toFibrant K') (toFibrant_mem K')).hom := by
      rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h']
    infer_instance
  exact ⟨g, InftyNCat.mem_levelwiseWeakEquivalences_of_isIso_Q_map g, toFibrant_mem K'⟩

/-- An isomorphism of the homotopy category preserves being an n-category. -/
theorem isNCategory_of_iso {K K' : InftyNCat.{u} n}
    (e : (levelwiseWeakEquivalences.{u} n).Q.obj K ≅
      (levelwiseWeakEquivalences.{u} n).Q.obj K') (h : IsNCategory K.obj) :
    IsNCategory K'.obj := by
  obtain ⟨g, hg, hw⟩ := exists_cospan_of_iso e
  exact (isTruncatedMap_id_iff_isNCategory K'.property).1
    (isTruncatedMap_id_of_levelwise (toFibrant K').hom (kanComplex_space_obj _)
      (kanComplex_space_obj _) (fun J => hw J.unop)
      (isTruncatedMap_id_map_of_levelwise g.hom (kanComplex_space_obj _)
        (kanComplex_space_obj _) (fun J => hg J.unop)
        ((isTruncatedMap_id_iff_isNCategory K.property).2 h)))

/-- An isomorphism of the homotopy category preserves condensation completeness. -/
theorem isCondensationComplete_of_iso {K K' : InftyNCat.{u} n}
    (e : (levelwiseWeakEquivalences.{u} n).Q.obj K ≅
      (levelwiseWeakEquivalences.{u} n).Q.obj K') (h : IsCondensationComplete K.obj) :
    IsCondensationComplete K'.obj := by
  obtain ⟨g, hg, hw⟩ := exists_cospan_of_iso e
  exact (isCondensationComplete_iff_of_levelwise (toFibrant K').hom K'.property
    (fibrantObj K').property fun J => hw J.unop).2
      ((isCondensationComplete_iff_of_levelwise g.hom K.property (fibrantObj K').property
        fun J => hg J.unop).1 h)

variable {C K K' D : InftyNCat.{u} (n + 1)}

/-- The identity is fully faithful and every object is a condensate of itself. -/
theorem isFullyFaithful_condensatesExhaust_id (K : NUpleSimplicialSpace.{u} (n + 1)) :
    IsFullyFaithful (𝟙 K) ∧ CondensatesExhaust (𝟙 K) :=
  ⟨fun x x' => homSpaceMap_id (X := K) x x' ▸ isDwyerKanEquivalence_id_hom _,
    fun z => ⟨z, condenses_refl K z⟩⟩

/-- **An extension is a completion.** -/
theorem isCondensationEnvelope_map (hU : RestrictionEquivalence.{u} n) (f : C ⟶ K)
    (hloc : IsLocallyCondensationComplete C.obj)
    (hf : IsFullyFaithful f.hom) (he : CondensatesExhaust f.hom)
    (cK : IsCondensationComplete K.obj) :
    IsCondensationEnvelope ((levelwiseWeakEquivalences (n + 1)).Q.map f) := by
  obtain ⟨Y, c, hc⟩ := exists_isCompletion
    (isNFoldSegal_monadsAndBimodules hU C.property K.property hf cK)
  let h₁ := isCompleteNFoldSegal_mapsFrom_representable (N := n + 1) C.property
  let h₂ := isCompleteNFoldSegal_mapsFrom_cells C.property
  have hr := levelwiseWeakEquivalences_cellsUnit C
  obtain ⟨e, he'⟩ := exists_iso_completion f hU hf he cK ⟨Y, hc.2.1⟩ c hc h₁ h₂ hr
  exact ⟨hloc, ⟨Y, hc.2.1⟩, c, e, hc, he'.symm⟩

/-- **A completion is an extension followed by an equivalence.** -/
theorem exists_iso_of_isCondensationEnvelope (hU : RestrictionEquivalence.{u} n) (f : C ⟶ K)
    (hf : IsFullyFaithful f.hom) (he : CondensatesExhaust f.hom)
    (cK : IsCondensationComplete K.obj)
    {ι : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
      (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'} (hι : IsCondensationEnvelope ι) :
    ∃ e : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ≅
        (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K',
      ι = (levelwiseWeakEquivalences (n + 1)).Q.map f ≫ e.hom := by
  obtain ⟨-, T, c, e, hc, rfl⟩ := hι
  obtain ⟨e', he'⟩ := exists_iso_completion f hU hf he cK T c hc
    (isCompleteNFoldSegal_mapsFrom_representable C.property)
    (isCompleteNFoldSegal_mapsFrom_cells C.property) (levelwiseWeakEquivalences_cellsUnit C)
  refine ⟨e'.symm ≪≫ e, ?_⟩
  rw [← he']
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- **Composition with an extension is bijective** on functors into a condensation complete
category. -/
theorem bijective_map_comp (hU : RestrictionEquivalence.{u} n) (f : C ⟶ K)
    (hf : IsFullyFaithful f.hom) (he : CondensatesExhaust f.hom)
    (cD : IsCondensationComplete D.obj) :
    Function.Bijective fun G : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
        (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj D =>
      (levelwiseWeakEquivalences (n + 1)).Q.map f ≫ G :=
  (bijective_Q_map_comp_iff f D).2
    (hU _ _ _ f.hom C.property K.property D.property cD hf he).bijective_mapπ₀

/-- Composition with a completion is bijective on functors into a condensation complete
category, when an extension exists. -/
theorem bijective_comp_of_isCondensationEnvelope (hU : RestrictionEquivalence.{u} n) (f : C ⟶ K)
    (hf : IsFullyFaithful f.hom) (he : CondensatesExhaust f.hom)
    (cK : IsCondensationComplete K.obj)
    {ι : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
      (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'} (hι : IsCondensationEnvelope ι)
    (cD : IsCondensationComplete D.obj) :
    Function.Bijective fun G : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K' ⟶
        (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj D => ι ≫ G := by
  obtain ⟨e, rfl⟩ := exists_iso_of_isCondensationEnvelope hU f hf he cK hι
  simp only [Category.assoc]
  exact (bijective_map_comp hU f hf he cD).comp (e.homFromEquiv.symm.bijective)

/-- A completion of a condensation complete category is an equivalence. -/
theorem isIso_of_isCondensationEnvelope (hU : RestrictionEquivalence.{u} n)
    (cK : IsCondensationComplete K.obj)
    {ι : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
      (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'} (hι : IsCondensationEnvelope ι) :
    IsIso ι := by
  obtain ⟨hi, hi'⟩ := isFullyFaithful_condensatesExhaust_id K.obj
  obtain ⟨e, rfl⟩ := exists_iso_of_isCondensationEnvelope hU (𝟙 K) hi hi' cK hι
  infer_instance

/-- From extensions and restriction: a completion of an (n+1)-category is a condensation
complete (n+1)-category, and so its own completion exists and is an equivalence. -/
theorem idempotent_of_extension (hU : RestrictionEquivalence.{u} n) (f : C ⟶ K)
    (hf : IsFullyFaithful f.hom) (he : CondensatesExhaust f.hom)
    (cK : IsCondensationComplete K.obj) (hK : IsNCategory K.obj)
    {ι : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
      (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'} (hι : IsCondensationEnvelope ι) :
    IsNCategory K'.obj ∧ IsCondensationComplete K'.obj ∧
      IsLocallyCondensationComplete K'.obj ∧
      (∃ (L : InftyNCat.{u} (n + 1))
          (ι' : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K' ⟶
            (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj L),
          IsCondensationEnvelope ι') ∧
        ∀ (L : InftyNCat.{u} (n + 1))
          (ι' : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K' ⟶
            (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj L),
          IsCondensationEnvelope ι' → IsIso ι' := by
  obtain ⟨e, -⟩ := exists_iso_of_isCondensationEnvelope hU f hf he cK hι
  have cK' := isCondensationComplete_of_iso e cK
  obtain ⟨hi, hi'⟩ := isFullyFaithful_condensatesExhaust_id K'.obj
  exact ⟨isNCategory_of_iso e hK, cK', cK'.1,
    ⟨K', _, isCondensationEnvelope_map hU (𝟙 K') cK'.1 hi hi' cK'⟩,
    fun _ _ h => isIso_of_isCondensationEnvelope hU cK' h⟩

end HigherFusion.Condensation

import Canon.Lemmas.DerivedGeometry.SimplicialModules.FamilyTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LocalReplacement
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.FibreColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PushAdjunction
import Canon.Lemmas.DerivedGeometry.SimplicialModules.RestrictionAdjoint
import Canon.Lemmas.InfinityCat.AdjunctionAcrossEquivalence
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# Restriction along maps of simplicial algebras is conservative and preserves colimits

On localisations at the total quasi-isomorphisms, restriction of complexes of simplicial modules
is left adjoint to derived coinduction, so it preserves colimits, and as it keeps the underlying
totalizations it is conservative.  So base change in the family of modules over simplicial
algebras has right adjoints that are conservative and preserve small colimits (Ben-Zvi, Francis
and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.SimplicialModuleTuple.preservesColimitsOfShape_and_isConservative_restrict`.
* `DerivedGeometry.exists_rightAdjoint_familyAt_simplicialModuleFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  CobordismGeneral.Localisation SimplicialDifferential

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B)

/-- **Restriction between the localisations of complexes preserves colimits and is
conservative.** -/
theorem preservesColimitsOfShape_and_isConservative_restrict {DA DB : SSet.QCat.{u + 1}}
    {a : nerve (ModuleComplex (algebraRing A)) ⟶ DA.obj}
    {b : nerve (ModuleComplex (algebraRing B)) ⟶ DB.obj}
    (ha : IsLocalizationAt (nerveEdges (totalQuasiIsos (algebraRing A))) a)
    (hb : IsLocalizationAt (nerveEdges (totalQuasiIsos (algebraRing B))) b) {R : DB ⟶ DA}
    (hR : AreNaturallyEquivalent (b ≫ R.hom) (nerveMap (restrictComplex φ) ≫ a)) :
    (∀ K, PreservesColimitsOfShape K R.hom) ∧ IsConservative R.hom := by
  have : Quasicategory DA.obj := DA.property
  have : Quasicategory DB.obj := DB.property
  refine ⟨?_, fun x y e he => ?_⟩
  · obtain ⟨C, c, hfib, hc, hC, hcC⟩ := exists_localReplacement (algebraRing A)
    obtain ⟨r, adj, hr⟩ := exists_rightAdjoint_restrictComplex φ
    obtain ⟨L, G, hL, -, ⟨adj'⟩⟩ := exists_adjunction_of_replacements
      (R := 𝟭 (ModuleComplex (algebraRing B))) (M := 𝟭 (ModuleComplex (algebraRing B)))
      (LA := DB) (LB := DA) (i := ObjectProperty.homMk b) (j := ObjectProperty.homMk a) hb ha adj
      (𝟙 _) (𝟙 _) c (fun _ => MorphismProperty.id_mem _ _) (fun _ => MorphismProperty.id_mem _ _)
      hc (fun _ _ _ hf => totalQuasiIsos_restrictComplex_map φ hf)
      (fun _ _ f hf => quasiIso_le_totalQuasiIsos _ (hr _ (hfib _) (hfib _) (hC f hf)))
      (fun _ => totalQuasiIsos_restrictComplex_map φ (MorphismProperty.id_mem _ _))
      (fun _ => totalQuasiIsos_restrictComplex_map φ (MorphismProperty.id_mem _ _))
      (fun _ => quasiIso_le_totalQuasiIsos _ (hr _ (hfib _) (hfib _) (hcC _)))
    rw [Functor.id_comp] at hL
    have hLR : AreNaturallyEquivalent L.hom R.hom :=
      areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hb DA.property
        (natEquiv_trans (areNaturallyEquivalent_iff_natEquiv.1 hL)
          (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 hR))))
    exact fun K h z hh =>
      (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hLR hh.1).1 (adj'.isColimitCocone_comp hh)
  · let LA := nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map a)
    let LB := nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map b)
    let RH := Truncated.mapHomotopyCategory ((truncation 2).map R.hom)
    obtain ⟨η⟩ := hR.nonempty_iso_hoFunctor
    rw [hoFunctor.map_comp, hoFunctor.map_comp] at η
    let i : LB ⋙ RH ≅ restrictComplex φ ⋙ LA := Functor.isoWhiskerLeft nerveToHo η ≪≫
      Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap (restrictComplex φ)))
        (Truncated.mapHomotopyCategory ((truncation 2).map a))
    obtain ⟨M, N, f, ⟨α⟩⟩ :=
      exists_arrowMk_iso_map hb (Truncated.HomotopyCategory.homMk e.toTruncated)
    have he' : IsIso (RH.map (Truncated.HomotopyCategory.homMk e.toTruncated)) :=
      (SSet.isInvertibleEdge_iff_isIso_homMk (e.map R.hom)).1 ((isInvertibleEdge_iff_edge _).1 he)
    have h₁ : IsIso (RH.map (LB.map f)) :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (RH.mapArrow.mapIso α)).2 he'
    have h₂ : IsLocalizationAt (nerveEdges (totalQuasiIsos (algebraRing A))) a := ha
    have hf : totalQuasiIsos (algebraRing B) f :=
      totalQuasiIsos_of_isIso h₂ ((restrictComplex φ).map f)
        ((NatIso.isIso_map_iff i f).1 h₁)
    have := isLocalization_nerveToHo_comp hb
    refine (isInvertibleEdge_iff_edge e).2 ((SSet.isInvertibleEdge_iff_isIso_homMk e).2 ?_)
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff α).1
      (Localization.inverts LB _ f hf)

end DerivedGeometry.SimplicialModuleTuple

namespace DerivedGeometry

open SimplicialModuleTuple

attribute [local instance] TwoCells.homCategoryQCat

/-- A retraction `r` up to arrows that `R` and a localisation `i` invert, in composites of maps of
nerves. -/
theorem natEquiv_nerveMap_comp_of_retraction {A B C D : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] [Category.{u} C] [Category.{u} D] {s : A ⥤ B} {r : B ⥤ A} {R : A ⥤ C}
    {t : C ⥤ D} {L : SSet.{u + 1}} [Quasicategory L] {i : nerve D ⟶ L} {W : MorphismProperty C}
    (hi : ∀ e, nerveEdges W e → L.IsInvertibleEdge ((nerveMap t ≫ i).app _ e)) (η : s ⋙ r ⟶ 𝟭 A)
    (hη : ∀ a, W (R.map (η.app a))) :
    NatEquiv (nerveMap s ≫ nerveMap (r ⋙ R ⋙ t) ≫ i) (nerveMap R ≫ nerveMap t ≫ i) := by
  have h : nerveMap s ≫ nerveMap (r ⋙ R ⋙ t) = nerveMap ((s ⋙ r) ⋙ R) ≫ nerveMap t := rfl
  rw [← Category.assoc, h, Category.assoc]
  exact natEquiv_nerveMap_comp_of_app hi (Functor.whiskerRight η R) hη

variable (k : Type u) [CommRing k]

/-- **Base change along maps of simplicial algebras has conservative right adjoints that preserve
small colimits.** -/
theorem exists_rightAdjoint_familyAt_simplicialModuleFamilyProj
    {A B : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌} (φ : Edge A B)
    (hs : Quasicategory
      (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) A : SSet.{u + 1}))
    (ht : Quasicategory
      (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) B : SSet.{u + 1})) :
    ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩) (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
      IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) φ F.hom ∧
        Nonempty (InfinityCat.Adjunction F G) ∧
        (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L G.hom) ∧
        IsConservative G.hom := by
  have hcol := fun L hL => hasColimitsOfShape_fibre_familyAt_simplicialModuleFamilyProj k L hL A
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective B
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective φ
  obtain ⟨DA, DB, i, j, F, eA, eB, hA, hB, hP, hF⟩ := exists_isAssociatedFunctor_pushFunctor k φ
  have : Quasicategory DA.obj := DA.property
  have : Quasicategory DB.obj := DB.property
  have := hs
  have := ht
  obtain ⟨L, R, hL, hR, ⟨adj⟩⟩ := exists_adjunction_pushFunctor φ hA hB
  have hLF : AreNaturallyEquivalent L.hom F :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hA DB.property
      (natEquiv_trans (areNaturallyEquivalent_iff_natEquiv.1 hL)
        (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 hP))))
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent (g := ObjectProperty.homMk F) hLF
  obtain ⟨adj₁⟩ := (Adjunction.nonempty_iff_bicategory L R).1 ⟨adj⟩
  obtain ⟨adj₂⟩ := (Adjunction.nonempty_iff_bicategory (ObjectProperty.homMk F) R).2
    (adj₁.nonempty_of_isoLeft θ)
  -- restriction of tuples, read on complexes
  have hR' : AreNaturallyEquivalent ((nerveMap (fibreResolution B) ≫ j.hom) ≫ R.hom)
      (nerveMap (restrictComplex φ) ≫ nerveMap (fibreResolution A) ≫ i.hom) := by
    have h := natEquiv_nerveMap_comp_of_retraction
      (isLocalizationAt_nerveMap_fibreResolution_comp A hA).1 (resolutionCounit B)
      (fun K => totalQuasiIsos_restrictComplex_map φ
        (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit K)))
    refine Eq.mpr (congrArg (fun f => AreNaturallyEquivalent f _) (Category.assoc _ _ _)) ?_
    exact (hR.comp_left (nerveMap (fibreResolution B))).trans (areNaturallyEquivalent_of_natEquiv h)
  obtain ⟨hRcol, hRcons⟩ := preservesColimitsOfShape_and_isConservative_restrict φ
    (isLocalizationAt_nerveMap_fibreResolution_comp A hA)
    (isLocalizationAt_nerveMap_fibreResolution_comp B hB) hR'
  let T : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩ := ObjectProperty.homMk (eA.hom ≫ F ≫ eB.hom)
  obtain ⟨G, adjG, hGcol, hGcons⟩ := exists_rightAdjoint_across_equivalences.{u} T adj₂
    (DA := ObjectProperty.homMk eA.inv) (DB := ObjectProperty.homMk eB.hom)
    (isEquivalence_of_isIso_map eA.inv) (isEquivalence_of_isIso_map eB.hom)
    (Iso.inv_hom_id_assoc eA (F ≫ eB.hom))
  refine ⟨T, G, hF, ⟨adjG⟩, fun K hK => ?_, hGcons hRcons⟩
  exact (preservesSmallColimits_iff G.hom).1 (hGcol (isCocomplete_of_hasColimitsOfShape hcol)
    ((preservesSmallColimits_iff R.hom).2 fun K _ => hRcol K)) K hK

end DerivedGeometry

end

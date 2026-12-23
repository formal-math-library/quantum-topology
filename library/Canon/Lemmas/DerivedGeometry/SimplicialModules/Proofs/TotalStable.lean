import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Stable
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.InfinityCat.DerivedCategory.Proofs.Rectification
import Canon.Lemmas.Algebra.SimplicialModules.Grothendieck
import Canon.Lemmas.Algebra.SimplicialModules.HomotopyConstantCone
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.ColimitsOfReplacement
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Complexes of simplicial modules form a stable infinity-category

The objects of the derived infinity-category of presheaves of modules over a simplicial ring
whose homology presheaves have bijective operators span a stable full subcategory.  The
replacement by the total complex of the cotensors identifies every localisation of the complexes
at the total quasi-isomorphisms with it, so such a localisation is stable.

## Main results

* `SimplicialDifferential.isStableCategory_homotopyConstant`.
* `SimplicialDifferential.exists_reflection_totalQuasiIsos_localisation`.
* `SimplicialDifferential.isStableCategory_totalQuasiIsos_localisation`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  CobordismGeneral.Localisation EnrichedDGCategory
open InfinityCat.DerivedHo

namespace SimplicialDifferential

variable (A : SimplicialObject CommRingCat.{u})

/-- The objects of the derived infinity-category with homotopy-constant homology. -/
def homotopyConstant :
    Set ((derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌) :=
  {x | ∀ n, HasBijectiveOperators ((derivedUnderlying _ x).homology n)}

variable {A}

theorem mem_homotopyConstant_iff_complexOf
    (x : (derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌) :
    x ∈ homotopyConstant A ↔ ∀ i, HasBijectiveOperators ((complexOf x).homology i) :=
  ⟨fun h i => HasBijectiveOperators.of_iso (homologyReindexIso _ i (-i) rfl).symm (h (-i)),
    fun h n => HasBijectiveOperators.of_iso (homologyReindexIso _ (-n) n (neg_neg n)) (h (-n))⟩

theorem homotopyConstant_of_iso
    {x y : (derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌}
    (e : hoObj x ≅ hoObj y) (hx : x ∈ homotopyConstant A) : y ∈ homotopyConstant A :=
  fun n => HasBijectiveOperators.of_iso (nonempty_homology_iso ⟨e⟩ n).some (hx n)

theorem homotopyConstant_of_isZeroVertex
    {x : (derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌}
    (hx : IsZeroVertex (derivedInfinityCategory
      (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) x) :
    x ∈ homotopyConstant A := by
  refine (mem_homotopyConstant_iff_complexOf x).2 fun i p p' θ => ?_
  have hz := (exactAt_of_isZeroVertex hx i).isZero_homology
  have : ∀ q, Subsingleton (((complexOf x).homology i).obj q) := fun q =>
    ModuleCat.subsingleton_of_isZero ((PresheafOfModules.evaluation.{u}
      (A ⋙ forget₂ CommRingCat RingCat) q).map_isZero hz)
  exact ⟨fun a b _ => Subsingleton.elim (h := this p) a b,
    fun b => ⟨0, Subsingleton.elim (h := this p') _ b⟩⟩

variable (A) in
/-- **The homotopy-constant objects span a stable infinity-category.** -/
theorem isStableCategory_homotopyConstant :
    IsStableCategory (InfinityCat.fullSubcomplex _ (homotopyConstant A) : SSet.{u + 1}) := by
  have : IsGrothendieckAbelian.{u}
      (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    isGrothendieckAbelian _
  have hS := isStableCategory_derivedInfinityCategory
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
  have := hS.quasicategory
  obtain ⟨v, hv⟩ := hS.exists_zero
  have hcone : ∀ (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ derivedInfinityCategory
      (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))),
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      ∃ φ : complexOf (z.app _ (unitSquareVertex 0 0)) ⟶
          complexOf (z.app _ (unitSquareVertex 1 0)),
        ∀ i, Nonempty ((complexOf (z.app _ (unitSquareVertex 1 1))).homology i ≅
          (CochainComplex.mappingCone φ).homology i) := by
    intro z hz hpo
    obtain ⟨φ, hφ⟩ := exists_eq_chainEdge ((unitSquareEdge 0 0 1 0).map z)
    obtain ⟨z', htop, hz', hpo', hiso⟩ := hasConeCofibres_derived _
      ((unitSquareEdge 0 0 1 0).map z) φ hφ
    obtain ⟨e⟩ := nonempty_iso_corner_of_isPushoutSquare hz hz' htop hpo hpo'
    exact ⟨φ, fun i => ⟨homologyReindexIso _ i (-i) rfl ≪≫
      (nonempty_homology_iso ⟨e⟩ (-i)).some ≪≫ (homologyReindexIso _ i (-i) rfl).symm ≪≫
        (hiso i).some⟩⟩
  refine isStableCategory_fullSubcomplex hS ⟨v, homotopyConstant_of_isZeroVertex hv, hv⟩
    (fun e => homotopyConstant_of_iso e) (fun z hz hpo h₀ h₁ => ?_) fun z hz hpb h₁ h₂ => ?_
  · obtain ⟨φ, hi⟩ := hcone z hz hpo
    exact (mem_homotopyConstant_iff_complexOf _).2 fun i =>
      HasBijectiveOperators.of_iso (hi i).some.symm
        (hasBijectiveOperators_homology_mappingCone φ
          ((mem_homotopyConstant_iff_complexOf _).1 h₀)
          ((mem_homotopyConstant_iff_complexOf _).1 h₁) i)
  · obtain ⟨φ, hi⟩ := hcone z hz ((isPullbackSquare_iff_isPushoutSquare hS z hz).1 hpb)
    exact (mem_homotopyConstant_iff_complexOf _).2 fun i =>
      hasBijectiveOperators_homology_of_mappingCone φ
        ((mem_homotopyConstant_iff_complexOf _).1 h₁)
        (fun i => HasBijectiveOperators.of_iso (hi i).some
          ((mem_homotopyConstant_iff_complexOf _).1 h₂ i)) i

/-- **A localisation of complexes of simplicial modules at total quasi-isomorphisms is the
reflective subcategory of the objects with homotopy-constant homology**: the right adjoint is
fully faithful with these objects as essential image, and the left adjoint sends a replacement of
a complex to the image of the complex. -/
theorem exists_reflection_totalQuasiIsos_localisation {D : SSet.QCat.{u + 1}}
    {j : nerve (ModuleComplex A) ⟶ D.obj}
    (hj : IsLocalizationAt (nerveEdges (totalQuasiIsos A)) j) :
    ∃ (hq : Quasicategory (derivedInfinityCategory
        (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))))
      (L : (⟨derivedInfinityCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)),
          hq⟩ : SSet.QCat.{u + 1}) ⟶ D)
      (G : D ⟶ (⟨derivedInfinityCategory
        (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)), hq⟩ : SSet.QCat.{u + 1})),
      (∃ adj : InfinityCat.Adjunction L G, IsIso adj.homotopyCategoryAdjunction.counit) ∧
      (∀ x, x ∈ homotopyConstant A ↔ ∃ d, Nonempty (hoObj (G.hom.app _ d) ≅ hoObj x)) ∧
      ∀ M : ModuleComplex A, ∃ (x : (derivedInfinityCategory
          (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))) _⦋0⦌)
        (i : reindexUp _ M ⟶ complexOf x),
        QuasiIso i ∧ Nonempty (hoObj (L.hom.app _ x) ≅ hoObj (j.app _ (ComposableArrows.mk₀ M))) := by
  have : IsGrothendieckAbelian.{u}
      (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    isGrothendieckAbelian _
  let P := PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} P
  let q : nerve (ModuleComplex A) ⟶ derivedInfinityCategory P := nerveMap R ≫ derivedOfFibrant P
  have hloc := isLocalizationAt_derivedOfFibrant P
  have hq : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso P (ComplexShape.down ℤ))) q := by
    let β : 𝟭 (IsFibrantComplex P).FullSubcategory ⟶ (IsFibrantComplex P).ι ⋙ R :=
      { app := fun X ↦ ObjectProperty.homMk (η.app X.obj)
        naturality := fun X Y f ↦ by ext : 1; exact η.naturality f.hom }
    refine isLocalizationAt_nerveMap_comp_of_deformation hloc R (IsFibrantComplex P).ι
      (fun X Y f hf => ?_) (fun _ _ _ h ↦ h) η (fun M ↦ (hη M).2) β (fun X ↦ (hη X.obj).2)
    have := (hη X).2
    have := (hη Y).2
    have : QuasiIso f := hf
    have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
    have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
    exact (quasiIso_of_comp_left (η.app X) (R.map f).hom :)
  have := (isStableCategory_derivedInfinityCategory P).quasicategory
  let LA : SSet.QCat.{u + 1} := ⟨derivedInfinityCategory P, inferInstance⟩
  have h₁ := fun K => (HomologicalComplex.mem_quasiIso_iff _).2
    (quasiIso_toCotensorTotal_cotensorTotal (A := A) K)
  have h₂ := fun (K L : ModuleComplex A) (f : K ⟶ L) (hf : totalQuasiIsos A f) =>
    (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_cotensorTotal_map hf)
  obtain ⟨L, G, hL, hG, ⟨adj⟩⟩ := exists_adjunction_of_replacements (R := 𝟭 (ModuleComplex A))
    (M := 𝟭 (ModuleComplex A)) (LA := LA) (LB := D) (i := ObjectProperty.homMk q)
    (j := ObjectProperty.homMk j) hq hj Adjunction.id (𝟙 _) (𝟙 _) (toCotensorTotal A)
    (fun a => MorphismProperty.id_mem _ a) (fun a => MorphismProperty.id_mem _ a)
    totalQuasiIsos_toCotensorTotal (fun x y f hf => quasiIso_le_totalQuasiIsos _ hf) h₂
    (fun a => quasiIso_le_totalQuasiIsos _ (MorphismProperty.id_mem _ a))
    (fun a => quasiIso_le_totalQuasiIsos _ (MorphismProperty.id_mem _ a)) h₁
  have : Quasicategory D.obj := D.property
  have hid : AreNaturallyEquivalent (G.hom ≫ L.hom) (𝟙 D.obj) := by
    refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hj D.property ?_)
    have e₁ := natEquiv_comp_right (areNaturallyEquivalent_iff_natEquiv.1 hG) L.hom
    have e₂ := natEquiv_comp_left (nerveMap (cotensorTotal A ⋙ 𝟭 (ModuleComplex A)))
      (areNaturallyEquivalent_iff_natEquiv.1 hL)
    have e₃ := natEquiv_nerveMap_comp_of_app (loc := j) hj.1 (toCotensorTotal A)
      totalQuasiIsos_toCotensorTotal
    exact natEquiv_trans e₁ (natEquiv_trans e₂ (natEquiv_symm e₃))
  obtain ⟨m⟩ := hid.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at m
  have hc : IsIso adj.homotopyCategoryAdjunction.counit :=
    adj.homotopyCategoryAdjunction.isIso_counit_of_iso m
  -- the values of the right adjoint
  have hval : ∀ M : ModuleComplex A,
      Nonempty (hoObj (G.hom.app _ (j.app _ (ComposableArrows.mk₀ M))) ≅
        hoObj (q.app _ (ComposableArrows.mk₀ ((cotensorTotal A).obj M)))) := fun M => by
    obtain ⟨e⟩ := vertexIso_app_of_areNaturallyEquivalent (A := nerve (ModuleComplex A)) hG
      (ComposableArrows.mk₀ M)
    have h : (nerveMap (cotensorTotal A ⋙ 𝟭 (ModuleComplex A))).app (op ⦋0⦌) (ComposableArrows.mk₀ M) =
        ComposableArrows.mk₀ ((cotensorTotal A).obj M) := ComposableArrows.ext₀ rfl
    exact ⟨e ≪≫ eqToIso (congrArg (fun z => hoObj (q.app _ z)) h)⟩
  have hhom : ∀ (M : ModuleComplex A) (n : ℤ), Nonempty (M.homology n ≅
      (derivedUnderlying P (q.app _ (ComposableArrows.mk₀ M))).homology n) := fun M n =>
    have : QuasiIso (η.app M) := (hη M).2
    have := (quasiIsoAt_iff_isIso_homologyMap (η.app M) n).1 inferInstance
    ⟨@asIso _ _ _ _ (HomologicalComplex.homologyMap (η.app M) n) this⟩
  have hmem : ∀ d, G.hom.app _ d ∈ homotopyConstant A := by
    intro d
    obtain ⟨x, ⟨e⟩⟩ := exists_vertexIso_of_isLocalizationAt hj d
    obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨e'⟩ := hval M
    refine homotopyConstant_of_iso ((SSet.hoFunctor.map G.hom).toFunctor.mapIso e) (homotopyConstant_of_iso
      e'.symm fun n => HasBijectiveOperators.of_iso (hhom _ n).some ?_)
    exact hasBijectiveOperators_homology_iff.2
      (fun _ _ θ => isHomologyEquiv_cotensorTotal_map M θ) n
  refine ⟨_, L, G, ⟨adj, hc⟩, fun x => ⟨fun hx => ?_, fun ⟨d, ⟨e⟩⟩ => ?_⟩, fun M => ?_⟩
  · let M := derivedUnderlying P x
    let M' : (IsFibrantComplex P).FullSubcategory :=
      ⟨M, isFibrantComplex_derivedUnderlying x⟩
    have hM : (derivedOfFibrant P).app (op ⦋0⦌) (nerveEquiv.symm M') = x := vertex_ext rfl
    have : QuasiIso (η.app M) := (hη M).2
    let f : Edge (X := nerve (IsFibrantComplex P).FullSubcategory) (nerveEquiv.symm M')
        (nerveEquiv.symm (R.obj M)) := nerve.edgeMk (ObjectProperty.homMk (η.app M))
    obtain ⟨e₁⟩ := nonempty_hoIso_of_edge (f.map (derivedOfFibrant P))
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (f.map (derivedOfFibrant P)).edge) rfl
        (isInvertibleEdge_mk' (hloc.1 f.edge (hη M).2)))
    have hu : QuasiIso ((toCotensorTotal A).app M) := quasiIso_toCotensorTotal hx
    let g := (nerve.edgeMk ((toCotensorTotal A).app M)).map q
    obtain ⟨e₂⟩ := nonempty_hoIso_of_edge g
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' g.edge) rfl
        (isInvertibleEdge_mk' (hq.1 _ hu)))
    obtain ⟨e₀⟩ := hval M
    have hR : q.app (op ⦋0⦌) (nerveEquiv.symm M) =
        (derivedOfFibrant P).app (op ⦋0⦌) (nerveEquiv.symm (R.obj M)) :=
      congrArg ((derivedOfFibrant P).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl : (nerveMap R).app (op ⦋0⦌) (nerveEquiv.symm M) =
          nerveEquiv.symm (R.obj M))
    have e : hoObj (G.hom.app _ (j.app _ (ComposableArrows.mk₀ M))) ≅ hoObj x :=
      e₀ ≪≫ e₂.symm ≪≫ eqToIso (congrArg hoObj hR) ≪≫ e₁.symm ≪≫ eqToIso (congrArg hoObj hM)
    exact ⟨_, ⟨e⟩⟩
  · exact homotopyConstant_of_iso e (hmem d)
  · exact ⟨q.app _ (ComposableArrows.mk₀ M),
      (ChainComplex.cochainComplexEquivalence P).functor.map (η.app M),
      (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη M).2,
      vertexIso_app_of_areNaturallyEquivalent (A := nerve (ModuleComplex A)) hL
        (ComposableArrows.mk₀ M)⟩

/-- **A localisation of complexes of simplicial modules at total quasi-isomorphisms is stable.** -/
theorem isStableCategory_totalQuasiIsos_localisation {D : SSet.QCat.{u + 1}}
    {j : nerve (ModuleComplex A) ⟶ D.obj}
    (hj : IsLocalizationAt (nerveEdges (totalQuasiIsos A)) j) : IsStableCategory D.obj := by
  let P := PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)
  obtain ⟨hq, L, G, ⟨adj, _⟩, hmem, -⟩ := exists_reflection_totalQuasiIsos_localisation hj
  have : Quasicategory D.obj := D.property
  let F : D.obj ⟶ (InfinityCat.fullSubcomplex (derivedInfinityCategory P)
      (homotopyConstant A) : SSet.{u + 1}) :=
    Subcomplex.lift G.hom (range_le_fullSubcomplex G.hom fun d => (hmem _).2 ⟨d, ⟨Iso.refl _⟩⟩)
  have hQ := isStableCategory_homotopyConstant A
  have := hQ.quasicategory
  have hF : IsEquivalence F := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj
      (isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcomplex_ι _)
        ((Subcomplex.lift_ι G.hom _).symm ▸
          adj.isFullyFaithful_of_iso (asIso adj.homotopyCategoryAdjunction.counit))) fun x => ?_
    obtain ⟨d, ⟨e⟩⟩ := (hmem x.1).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)
    obtain ⟨i⟩ := vertexIso_fullSubcomplex (a := F.app _ d) (b := x) ⟨e⟩
    exact ⟨_, exists_isInvertibleEdge_of_iso i⟩
  obtain ⟨_, _, Ψ, h₁, h₂⟩ := hF
  exact isStableCategory_of_isEquivalence ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩ hQ

end SimplicialDifferential

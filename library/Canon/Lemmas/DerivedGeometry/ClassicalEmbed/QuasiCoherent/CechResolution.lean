import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafExact
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.OpenPart
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The Čech resolution of a complex of modules

For a finite family of opens `U i` covering a scheme, a complex `K` of modules maps by a
quasi-isomorphism to the total alternating complex of its parts over the intersections of the
members: restricted to `U j`, the transition maps along the index `j` are isomorphisms, so the
augmentation is a quasi-isomorphism there.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.cechDiagram`: the diagram of parts over the intersections;
* `toCech`: the natural map to the Čech complex;
* `quasiIso_toCech`: it is a quasi-isomorphism for a cover.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)

/-- The intersection of the members of the family indexed by a finite set; `⊤` for the empty
set. -/
abbrev interOpen (s : Finset ι) : X.Opens := s.inf U

omit [LinearOrder ι] [Fintype ι] in
lemma interOpen_anti {s t : Finset ι} (h : s ⊆ t) : interOpen U t ≤ interOpen U s :=
  Finset.inf_mono h

omit [Fintype ι] in
lemma interOpen_insert (j : ι) (s : Finset ι) :
    interOpen U (insert j s) = U j ⊓ interOpen U s :=
  Finset.inf_insert

/-- The parts of complexes over the intersections. -/
def partDiagram : Finset ι ⥤ CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ where
  obj s := (openPart (interOpen U s)).mapHomologicalComplex _
  map f := NatTrans.mapHomologicalComplex (openPartRes (interOpen_anti U (leOfHom f))) _
  map_id s := (congrArg (NatTrans.mapHomologicalComplex · _) (openPartRes_id _)).trans
    (NatTrans.mapHomologicalComplex_id _ _)
  map_comp f g := (congrArg (NatTrans.mapHomologicalComplex · _)
    (openPartRes_comp (interOpen_anti U (leOfHom f)) (interOpen_anti U (leOfHom g))).symm).trans
    (NatTrans.mapHomologicalComplex_comp _ _ _)

/-- The diagram of parts of a complex over the intersections, naturally in the complex. -/
def cechDiagram : CochainComplex X.Modules ℤ ⥤ (Finset ι ⥤ CochainComplex X.Modules ℤ) :=
  (partDiagram U).flip

omit [LinearOrder ι] [Fintype ι] in
lemma cechDiagram_obj_map_f (K : CochainComplex X.Modules ℤ) {s t : Finset ι} (f : s ⟶ t)
    (n : ℤ) :
    (((cechDiagram U).obj K).map f).f n =
      (openPartRes (interOpen_anti U (leOfHom f))).app (K.X n) := rfl

/-- The map of a complex to its part over the empty intersection. -/
def toPartEmpty (K : CochainComplex X.Modules ℤ) : K ⟶ ((cechDiagram U).obj K).obj ∅ where
  f n := (toOpenPart (interOpen U ∅)).app (K.X n)
  comm' i j _ := ((toOpenPart (interOpen U ∅)).naturality (K.d i j)).symm

omit [LinearOrder ι] [Fintype ι] in
lemma isIso_toPartEmpty (K : CochainComplex X.Modules ℤ) : IsIso (toPartEmpty U K) := by
  have (n : ℤ) : IsIso ((toPartEmpty U K).f n) := isIso_toOpenPart_top_app (K.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The natural map of a complex to the total complex of its parts. -/
def toCech : 𝟭 _ ⟶ cechDiagram U ⋙ AlternatingCech.cech ι X.Modules where
  app K := toPartEmpty U K ≫ AlternatingCech.augmentation ((cechDiagram U).obj K)
  naturality K L φ := by
    have h : φ ≫ toPartEmpty U L = toPartEmpty U K ≫ ((cechDiagram U).map φ).app ∅ :=
      HomologicalComplex.hom_ext _ _ fun n ↦ (toOpenPart (interOpen U ∅)).naturality (φ.f n)
    simp only [Functor.id_map, Functor.comp_map, Category.assoc,
      AlternatingCech.augmentation_naturality, reassoc_of% h]

/-- An augmentation commutes with an additive functor. -/
lemma map_augmentation {B : Type*} [Category B] [Abelian B] (F : X.Modules ⥤ B) [F.Additive]
    [PreservesFiniteProducts F] (G : Finset ι ⥤ CochainComplex X.Modules ℤ) :
    (F.mapHomologicalComplex _).map (AlternatingCech.augmentation G) ≫
        (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) G).hom =
      AlternatingCech.augmentation (G ⋙ F.mapHomologicalComplex _) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ AlternatingCech.hom_ext fun s _ p _ ↦ ?_
  change (F.map (AlternatingCech.augHom G n) ≫ (AlternatingCech.mapObjIso F _ G n).hom) ≫ _ =
    AlternatingCech.augHom (G ⋙ F.mapHomologicalComplex _) n ≫ _
  rw [Category.assoc, AlternatingCech.mapObjIso_hom_proj, AlternatingCech.augHom_proj]
  erw [← F.map_comp, AlternatingCech.augHom_proj]
  by_cases h : s.card = 1 ∧ p = n
  · obtain ⟨hc, rfl⟩ := h
    rw [AlternatingCech.augComp_of_card_one _ hc, AlternatingCech.augComp_of_card_one _ hc]
    rfl
  · rw [AlternatingCech.augComp_eq_zero _ h, AlternatingCech.augComp_eq_zero _ h, F.map_zero]
    rfl

omit [LinearOrder ι] [Fintype ι] in
/-- A map of modules is invertible if its restrictions to the members of an open cover are. -/
theorem isIso_of_restrict {M N : X.Modules} (φ : M ⟶ N) (hU : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsIso ((restrictFunctor (U i).ι).map φ)) : IsIso φ := by
  have : Mono φ := Preadditive.mono_of_isZero_kernel φ <| isZero_of_restrict _ U hU fun i ↦
    (isZero_kernel_of_mono ((restrictFunctor (U i).ι).map φ)).of_iso
      (PreservesKernel.iso (restrictFunctor (U i).ι) φ)
  have : Epi φ := Preadditive.epi_of_isZero_cokernel φ <| isZero_of_restrict _ U hU fun i ↦
    (isZero_cokernel_of_epi ((restrictFunctor (U i).ι).map φ)).of_iso
      (PreservesCokernel.iso (restrictFunctor (U i).ι) φ)
  exact isIso_of_mono_of_epi φ

omit [LinearOrder ι] [Fintype ι] in
/-- A map of complexes is a quasi-isomorphism if its restrictions to the members of an open cover
are. -/
theorem quasiIso_of_restrict {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    (hU : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, QuasiIso (((restrictFunctor (U i).ι).mapHomologicalComplex _).map φ)) :
    QuasiIso φ := by
  refine ⟨fun n ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine isIso_of_restrict U _ hU fun i ↦ ?_
  have := h i
  exact (NatIso.isIso_map_iff
    (((HomologicalComplex.shortComplexFunctor X.Modules (ComplexShape.up ℤ) n).isoWhiskerLeft
      (ShortComplex.homologyFunctorIso (restrictFunctor (U i).ι))).symm) φ).2
    (show IsIso (HomologicalComplex.homologyMap
      (((restrictFunctor (U i).ι).mapHomologicalComplex _).map φ) n) from inferInstance)

omit [Fintype ι] in
/-- Restricted to `U j`, the transition maps along the index `j` are isomorphisms. -/
lemma isIso_restrict_openPartRes (j : ι) (s : Finset ι) (M : X.Modules) :
    IsIso ((restrictFunctor (U j).ι).map
      ((openPartRes (interOpen_anti U (Finset.subset_insert j s))).app M)) := by
  refine Hom.isIso_iff_isIso_app.2 fun O ↦ ?_
  change IsIso (((openPartRes (interOpen_anti U (Finset.subset_insert j s))).app M).app
    ((U j).ι ''ᵁ O))
  rw [openPartRes_app_app]
  have e : partOpen (interOpen U s) ((U j).ι ''ᵁ O) =
      partOpen (interOpen U (insert j s)) ((U j).ι ''ᵁ O) := by
    rw [partOpen_eq, partOpen_eq, interOpen_insert, inf_assoc, inf_left_comm,
      inf_eq_right.2 ((U j).ι_image_le O)]
  have : IsIso (homOfLE e.ge) := ⟨homOfLE e.le, rfl, rfl⟩
  exact Functor.map_isIso M.presheaf _

/-- **Čech resolution**: for a finite open cover, a complex of modules maps quasi-isomorphically
to the total complex of its parts over the intersections. -/
theorem quasiIso_toCech (hU : ∀ x : X, ∃ i, x ∈ U i) (K : CochainComplex X.Modules ℤ) :
    QuasiIso ((toCech U).app K) := by
  have := isIso_toPartEmpty U K
  suffices QuasiIso (AlternatingCech.augmentation ((cechDiagram U).obj K)) by
    change QuasiIso (toPartEmpty U K ≫ AlternatingCech.augmentation ((cechDiagram U).obj K))
    infer_instance
  refine quasiIso_of_restrict U _ hU fun j ↦ ?_
  let F := restrictFunctor (U j).ι
  let G := (cechDiagram U).obj K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)
  have : QuasiIso (AlternatingCech.augmentation G) := by
    refine AlternatingCech.quasiIso_augmentation G j fun s _ ↦ ?_
    have (n : ℤ) : IsIso ((FinsetComplex.trans G (Finset.subset_insert j s)).f n) :=
      isIso_restrict_openPartRes U j s (K.X n)
    have := HomologicalComplex.Hom.isIso_of_components
      (FinsetComplex.trans G (Finset.subset_insert j s))
    infer_instance
  rw [← quasiIso_iff_comp_right _
    (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) _).hom,
    map_augmentation]
  exact this

end AlgebraicGeometry.Scheme.Modules

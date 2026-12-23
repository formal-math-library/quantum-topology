import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Ampleness
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.PointModules
import Canon.Lemmas.DerivedGeometry.SectionPointClasses
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.Operators.UnitEdge
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Sections over the affine points come from the scheme

Let the affine points of a scheme `X` map to a simplicial set `Y` over the dg algebras, and let `Λ`
take tuples of complexes on `X` to coCartesian sections over `Y` with the same values at the affine
points.  An edge from the empty tuple to the section that a line bundle `N` defines is then given by
a section of `N`: at each affine point that lands in an affine open, the edge is coCartesian exactly
when the section has no zero on the point.

## Main definitions and results

* `DerivedGeometry.sectionClasses`, `affinePointClass`: the sections of complexes and their values
  at an affine point, on homotopy categories.
* `DerivedGeometry.nonempty_sectionClasses_iso`: the values are the inverse images.
* `DerivedGeometry.exists_section_of_edge`: the section.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  AlgebraicGeometry InfinityCat.RelativeLocalization
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

open Scheme (lineComplex lineComplexMap)
open Scheme.Modules (multiples nonvanishingLocus)

section Points

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x y : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements}

variable (x) in
/-- The algebra of an affine point. -/
theorem schemePointAlgebras_vertex : (schemePointAlgebras X).app (op ⦋0⦌) (nerveEquiv.symm x) =
    algebraVertex (affineResolved x.1) :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The map of algebras of a map of affine points. -/
theorem schemePointAlgebras_edge (f : x ⟶ y) :
    (schemePointAlgebras X).app (op ⦋1⦌) (nerve.edgeMk f).edge =
      (algebraEdge (R := affineResolved x.1) (S := affineResolved y.1)
        (resolutionMap ((degreeZeroAlgebras k).map f.1))).edge :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end Points

section Tuples

variable {k : Type u} [Field k] {X : (qcsSchemes k).FullSubcategory}

variable (X) in
/-- The position of single complexes. -/
theorem singleTuples_comp_tuplePositions :
    singleTuples X ≫ tuplePositions X = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d σ
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The edge of a map of complexes. -/
theorem singleTuples_edge {K L : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (φ : K ⟶ L) : (singleTuples X).app (op ⦋1⦌) (nerve.edgeMk φ).edge =
      (nerveFamilyFibreIso (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)) X).hom.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (overSchemeHom ((Scheme.KFlatTuple.single X).map φ) rfl)) :=
  congrArg ((nerveFamilyFibreIso (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)) X).hom.app
    (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end Tuples

variable {k : Type u} [Field k] [CharZero k]
  {c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k))}
  {X : (qcsSchemes k).FullSubcategory} {Y : SSet.{u + 1}} {a : Y ⟶ DGAlgebra k}
  {g : Y ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}} (hg : a ▷ NFin.{u + 1} = g)
  {t : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶ Y}
  (ht : t ≫ a = schemePointAlgebras X.obj)
  {Λ : kFlatFibre X ⟶ (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1})}
  (h₀ : Λ ≫ coCartesianSectionsProj (moduleFamilyProj k) g = tuplePositions X)
  {x y : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements}

/-- The sections of single complexes. -/
def singleSections : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
    (MarkedPair.sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  Subcomplex.lift (singleTuples X ≫ Λ) (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg (singleTuples X ≫ ·) h₀).trans (singleTuples_comp_tuplePositions X))))

/-- The sections of complexes, on homotopy categories. -/
abbrev sectionClasses := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (singleSections h₀))

include ht in
variable (x) in
/-- The algebra at the image of an affine point. -/
theorem algebra_affinePoint : a.app (op ⦋0⦌) (t.app (op ⦋0⦌) (nerveEquiv.symm x)) =
    algebraVertex (affineResolved x.1) := by
  rw [← schemePointAlgebras_vertex, ← ht]
  rfl

variable (x) in
/-- The value of sections at an affine point, on homotopy categories. -/
abbrev affinePointClass := sectionPointClass hg (algebra_affinePoint ht x)

/-- Maps of sections that agree at an affine point agree at its images. -/
theorem affinePointClass_map_eq [Quasicategory Y] (f : x ⟶ y) {A B} {α β : A ⟶ B}
    (h : (affinePointClass hg ht x).map α = (affinePointClass hg ht x).map β) :
    (affinePointClass hg ht y).map α = (affinePointClass hg ht y).map β := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g) :=
    (isCoCartesianFibration_moduleFamilyProj k).isCoCartesianFibration_familiesProj
  have := hp.1
  have : Quasicategory (MarkedPair.sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  have := quasicategory_moduleCategory (affineResolved y.1)
  have hf : a.app (op ⦋1⦌) ((nerve.edgeMk f).map t).edge =
      (algebraEdge (R := affineResolved x.1) (S := affineResolved y.1)
        (resolutionMap ((degreeZeroAlgebras k).map f.1))).edge := by
    rw [← schemePointAlgebras_edge f, ← ht]
    rfl
  obtain ⟨η⟩ := (areNaturallyEquivalent_sectionPointValue hg _ (algebra_affinePoint ht x)
    (algebra_affinePoint ht y) ((nerve.edgeMk f).map t) hf).nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at η
  refine (NatIso.naturality_2 η α).symm.trans (Eq.trans ?_ (NatIso.naturality_2 η β))
  exact congrArg (fun γ => η.hom.app A ≫ (mapHomotopyCategory ((truncation 2).map
    (moduleCategoryBaseChange _))).map γ ≫ η.inv.app B) h

/-- **At an affine point the sections of complexes are their inverse images.** -/
theorem nonempty_sectionClasses_iso (h₁ : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g (t.app _ (nerveEquiv.symm x)))
      (lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫ tupleValues c X)) :
    Nonempty (sectionClasses h₀ ⋙ affinePointClass hg ht x ≅ pointClasses x) := by
  let v := sectionPointValue hg (algebra_affinePoint ht x)
  have h : AreNaturallyEquivalent (singleSections h₀ ≫ v) (pointModules x) := by
    refine areNaturallyEquivalent_of_moduleCategoryIncl ?_
    have e : (singleSections h₀ ≫ v) ≫ moduleCategoryIncl (affineResolved x.1) =
        singleTuples X ≫ Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g
          (t.app _ (nerveEquiv.symm x)) := by
      refine (Category.assoc _ _ _).trans ((congrArg (singleSections h₀ ≫ ·)
        (sectionPointValue_incl_eq_eval _ _)).trans ?_)
      rw [singleSections, Subcomplex.lift_ι_assoc, Category.assoc]
    rw [e]
    exact CatTransfer.areNaturallyEquivalentOver_trans
      (isCoCartesianFibration_moduleFamilyProj k)
      (CatTransfer.areNaturallyEquivalentOver_comp_left (singleTuples X) h₁)
      (areNaturallyEquivalentOver_pointModules c x)
  have := quasicategory_moduleCategory (affineResolved x.1)
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at η
  refine ⟨Functor.isoWhiskerLeft nerveToHo η ≪≫ eqToIso ?_⟩
  refine (congrArg (· ⋙ mapHomotopyCategory ((truncation 2).map (nerveToModules _)))
    (nerveToHo_comp_nerveMap (pointPullback x ⋙ affineResolution x.1))).trans ?_
  exact (congrArg ((pointPullback x ⋙ affineResolution x.1) ⋙ ·)
    (nerveToHo_nerveToModules (affineResolved x.1))).trans (Functor.assoc _ _ _)

variable {N : X.obj.left.Modules} (hN : N.IsInvertible)
  (hO : (Scheme.Modules.structureModule X.obj.left).IsInvertible)

/-- The class of a section at an affine point is an isomorphism when the section has no zero on the
point. -/
theorem isIso_affinePointClass_multiples_iff
    (h₁ : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g (t.app _ (nerveEquiv.symm x)))
      (lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫ tupleValues c X)) (σ : Γ(N, ⊤)) :
    IsIso ((affinePointClass hg ht x).map ((sectionClasses h₀).map
      (lineComplexMap (hM := hO) (hN := hN) (multiples σ)))) ↔
        x.2.left ⁻¹ᵁ nonvanishingLocus N σ = ⊤ := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine (isIso_sectionPointClass_map_iff _ _ ((nerve.edgeMk _).map (singleSections h₀))).trans ?_
  let φ := lineComplexMap (hM := hO) (hN := hN) (multiples σ)
  let e := (nerveFamilyFibreIso (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)) X).hom.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (overSchemeHom ((Scheme.KFlatTuple.single X).map φ) rfl))
  have e₁ : ((nerve.edgeMk φ).map (singleSections h₀)).edge.1 = Λ.app _ e :=
    congrArg (Λ.app (op ⦋1⦌)) (singleTuples_edge φ)
  rw [e₁]
  refine (h₁.isCoCartesianEdge_app_iff hq e).trans ?_
  rw [NatTrans.comp_app_apply]
  refine isCoCartesianEdge_tupleValues_multiples_iff c hN hO σ x _ ?_ ?_
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include hg ht in
/-- **An edge from the empty tuple to the section of a line bundle is given by a section** of the
line bundle. -/
theorem exists_section_of_edge [Quasicategory Y]
    (h₁ : ∀ x, AreNaturallyEquivalentOver (moduleFamilyProj k)
      (Λ ≫ coCartesianSectionsEval (moduleFamilyProj k) g (t.app _ (nerveEquiv.symm x)))
      (lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫ tupleValues c X)) {n : ℕ}
    {v : Fin n → (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}) _⦋0⦌}
    (hO' : IsTensorOf (coCartesianSectionsProj (moduleFamilyProj k) g) ![]
      ((singleSections h₀).app (op ⦋0⦌) (nerveEquiv.symm (lineComplex _ hO))).1)
    (hN' : IsTensorOf (coCartesianSectionsProj (moduleFamilyProj k) g) v
      ((singleSections h₀).app (op ⦋0⦌) (nerveEquiv.symm (lineComplex N hN))).1)
    {s : (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}) _⦋1⦌}
    (hs : (coCartesianSectionsProj (moduleFamilyProj k) g).app _ s = (NFin.fold.{u + 1} 0).edge)
    (hs' : IsTensorOf (coCartesianSectionsProj (moduleFamilyProj k) g) v
      ((coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}).δ 0 s)) :
    ∃ σ : Γ(N, ⊤), ∀ x (U : X.obj.left.Opens), IsAffineOpen U → x.2.left ⁻¹ᵁ U = ⊤ →
      (IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval (moduleFamilyProj k) g
        (t.app _ (nerveEquiv.symm x))).app _ s) ↔ x.2.left ⁻¹ᵁ nonvanishingLocus N σ = ⊤) := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := X.property.2
  have : X.obj.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from X.obj.hom]
    infer_instance⟩
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨coCartesianSections (moduleFamilyProj k) g, coCartesianSectionsProj (moduleFamilyProj k) g,
      hg ▸ (isCoCartesianFamily_moduleFamilyProj k).isSymmetricMonoidal_sections a⟩
  obtain ⟨γ, hγ⟩ := Operators.exists_hom_of_edge (C := C) hs hs' hO' hN'
  obtain ⟨φ, hφ⟩ := exists_hom_value_eq (F := sectionClasses h₀) (V := affinePointClass hg ht)
    (fun x => (nonempty_sectionClasses_iso hg ht h₀ (h₁ x)).some) (affinePointClass_map_eq hg ht)
    (N := lineComplex N hN) (fun n hn => HomologicalComplex.isZero_single_obj_X _ _ _ _ hn) γ
  obtain ⟨σ, rfl⟩ := Scheme.exists_eq_lineComplexMap_multiples φ
  refine ⟨σ, fun x U hU hx => ?_⟩
  have h₂ := hγ hq.1 (coCartesianSectionsEval (moduleFamilyProj k) g
    (t.app _ (nerveEquiv.symm x))) (fun e he =>
      (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (coCartesianSectionsEval_app_one _ _)).mpr
        ((hq.isCoCartesianEdge_familiesProj_iff e).1 he _)) (affinePointClass hg ht x)
    (isIso_sectionPointClass_map_iff _ _)
  refine h₂.symm.trans ((iff_of_eq (congrArg (fun f => IsIso f) (hφ x U hU hx))).symm.trans ?_)
  exact isIso_affinePointClass_multiples_iff hg ht h₀ hN hO (h₁ x) σ

end DerivedGeometry

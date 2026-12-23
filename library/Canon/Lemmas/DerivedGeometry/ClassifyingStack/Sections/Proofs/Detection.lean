import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.SectionsTensor
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Underlying
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.ConservativeReflection
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# The value at the origin detects the structure of sections

Every trivial torsor receives a map from the trivial torsor over the field, so coCartesian
sections over the trivial torsors are detected by their value there: the sections form a
symmetric monoidal infinity-category, the value is a symmetric monoidal functor, and it detects
symmetric monoidal functors, invertible edges and the preservation of colimits.

## Main results

* `DerivedGeometry.TrivialTorsors.isSymMonFunctor_sectionsValue`,
  `isSymMonFunctor_of_comp_sectionsValue`;
* `DerivedGeometry.TrivialTorsors.isInvertibleEdge_iff_sectionsValueUnderlying`;
* `DerivedGeometry.TrivialTorsors.preservesColimitsOfShape_of_comp_sectionsValueUnderlying`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.TrivialTorsors

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

omit [CharZero k] in
/-- Every trivial torsor receives an edge from the trivial torsor over the field. -/
theorem nonempty_edge_originVertex (x : (nerve (TrivialTorsors k H) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Edge (originVertex k H) x) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  exact ⟨nerve.edgeMk
    { base := CommAlgCat.ofHom (Algebra.ofId k a.base), elem := 1, act_map := rfl }⟩

/-- The value at the origin is a symmetric monoidal functor. -/
theorem isSymMonFunctor_sectionsValue :
    IsSymMonFunctor (sectionsProj k H) (modProj (algebraVertex (resolvedGround k)))
      (sectionsValue k H) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine ⟨sectionsValue_proj k H, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod _) ?_
  change IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval _ _ _).app _ e)
  rw [coCartesianSectionsEval_app_one]
  exact ((isCoCartesianFamily_moduleFamilyProj k).1.isCoCartesianEdge_familiesProj_iff e).1 he _

variable {k H}

/-- A map over pointed finite sets into the sections is a symmetric monoidal functor if its value
at the origin is one. -/
theorem isSymMonFunctor_of_comp_sectionsValue {C : SSet.{u + 1}} {p : C ⟶ NFin.{u + 1}}
    {F : C ⟶ (sections k H : SSet.{u + 1})} (hF : F ≫ sectionsProj k H = p)
    (h : IsSymMonFunctor p (modProj (algebraVertex (resolvedGround k)))
      (F ≫ sectionsValue k H)) :
    IsSymMonFunctor p (sectionsProj k H) F := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hM.1
  refine ⟨hF, fun e he => (hM.isCoCartesianEdge_familiesProj_iff (F.app _ e)).2 fun x => ?_⟩
  have h₀ : IsCoCartesianEdge (moduleFamilyProj k)
      ((coCartesianSectionsEval (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1})
        (originVertex k H)).app _ (F.app _ e)) :=
    hM.isCoCartesianEdge_app_of_isPullback (Prestack.isPullback_mod _) (h.2 e he)
  have h₁ := isCoCartesianEdge_eval_of_edge (Edge.mk' (F.app _ e))
    (nonempty_edge_originVertex k H x).some h₀
  rw [coCartesianSectionsEval_app_one] at h₁
  exact h₁

/-- An edge of objects of the sections is invertible exactly when its value at the origin is. -/
theorem isInvertibleEdge_iff_sectionsValueUnderlying
    {x y : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge e ↔ IsInvertibleEdge (e.map (sectionsValueUnderlying k H)) := by
  refine ⟨fun he => he.map _, fun he => ?_⟩
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hM.1
  have hp := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have := hp.1
  have hε : (sectionsProj k H).app _ e.edge.1 = NFin.σ 0 (NFin.pt.{u + 1} 1) := by
    refine (congrArg (fun φ : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
      φ.app (op ⦋1⦌) e.edge) (fibre_ι_comp (sectionsProj k H) _)).trans ?_
    exact const_app_one _ _
  have h₀ := ((he.map (underlying (modProj (algebraVertex (resolvedGround k)))).ι).map
    (Mod (algebraVertex (resolvedGround k))).ι)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have h₁ : (sections k H : SSet.{u + 1}).IsInvertibleEdge e.edge.1 :=
    isInvertibleEdge_coCartesianFamilies_of_eval (nonempty_edge_originVertex k H)
      (e.map (underlying (sectionsProj k H)).ι) hε
      ((isInvertibleEdge_iff_edge _).1 h₀)
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (Straightening.isInvertibleEdge_fibre hp e.edge
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _) h₁))

/-- The value at the origin, as a value of sections of modules. -/
theorem sectionsValueUnderlying_ι :
    sectionsValueUnderlying k H ≫ (underlying (modProj (algebraVertex (resolvedGround k)))).ι ≫
        (Mod (algebraVertex (resolvedGround k))).ι =
      (underlying (sectionsProj k H)).ι ≫ coCartesianSectionsEval (moduleFamilyProj k)
        (resolutionsMap k H ▷ NFin.{u + 1}) (originVertex k H) :=
  rfl

variable (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
  ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)

include hpres

/-- The value at the origin preserves small colimits. -/
theorem preservesColimitsOfShape_sectionsValueUnderlying {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) :
    PreservesColimitsOfShape L (sectionsValueUnderlying k H) := by
  intro d x hd
  have h := (isColimitCocone_moduleSections_iff (resolutionsMap k H) hpres hL hd.1).1 hd
    (originVertex k H)
  have key : ∀ (R R' : (DGAlgebra k) _⦋0⦌)
      (a : (moduleSectionsUnderlying (resolutionsMap k H) : SSet.{u + 1}) ⟶
        underlying (modProj R))
      (b : (moduleSectionsUnderlying (resolutionsMap k H) : SSet.{u + 1}) ⟶
        underlying (modProj R')), R = R' →
      a ≫ (underlying _).ι ≫ (Mod R).ι = b ≫ (underlying _).ι ≫ (Mod R').ι →
      InfinityCat.IsColimitCocone (d ≫ a) (a.app _ x) →
        InfinityCat.IsColimitCocone (d ≫ b) (b.app _ x) := by
    rintro R _ a b rfl hab h
    rwa [← (cancel_mono ((underlying _).ι ≫ (Mod R).ι)).1 hab]
  exact key _ _ _ _ (resolutionsMap_origin k H)
    ((moduleSectionsEval_ι (resolutionsMap k H) (originVertex k H)).trans
      (sectionsValueUnderlying_ι (k := k) (H := H)).symm) h

/-- Objects of the sections have small colimits. -/
theorem hasColimitsOfShape_underlying_sections {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) :
    HasColimitsOfShape L (underlying (sectionsProj k H) : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨Ψ, -⟩ := exists_moduleSectionsIso hM (resolutionsMap k H)
  exact HasColimitsOfShape.of_iso Ψ (hasColimitsOfShape_coCartesianSections (L := L)
    (hM.of_isPullback isPullback_moduleOneProj) rfl
    (fun v => hasColimitsOfShape_moduleOne hpres v hL) fun f =>
      let ⟨G, hG, hGc, _⟩ := exists_isAssociatedFunctor_moduleOne_field hpres f
      ⟨G, hG, hGc L hL⟩)

/-- A map into the objects of the sections preserves colimits of a small shape if its value at
the origin does. -/
theorem preservesColimitsOfShape_of_comp_sectionsValueUnderlying {C L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n))
    {F : C ⟶ (underlying (sectionsProj k H) : SSet.{u + 1})}
    (hF : PreservesColimitsOfShape L (F ≫ sectionsValueUnderlying k H)) :
    PreservesColimitsOfShape L F := by
  intro c x hc
  have := (isStableCategory_moduleSectionsUnderlying (resolutionsMap k H) hpres).quasicategory
  have := quasicategory_moduleCategory (resolvedGround k)
  obtain ⟨h, a, hd, hh⟩ := hasColimitsOfShape_underlying_sections (H := H) hpres hL (ι₀ ≫ c ≫ F)
  refine IsColimitCocone.of_comp_of_reflects
    (fun e => (isInvertibleEdge_iff_sectionsValueUnderlying e).2) hh
    (preservesColimitsOfShape_sectionsValueUnderlying hpres hL _ _ hh) hd.symm
    (ι₁_comp_comp_eq_const F hc.1) ?_
  rw [Category.assoc]
  exact hF _ _ hc

end DerivedGeometry.TrivialTorsors

end

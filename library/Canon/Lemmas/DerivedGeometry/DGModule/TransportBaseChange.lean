import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.SectionPointValues
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTransportUnique

/-!
# The transport of modules is base change on single modules

Along a map of semifree algebras every symmetric monoidal functor associated to its edge is
equivalent, on single modules, to base change: both are ends of coCartesian transports.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_underlyingMap_baseChange`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **On single modules the transport along a map of algebras is base change.** -/
theorem areNaturallyEquivalent_underlyingMap_baseChange (φ : R.1 ⟶ S.1)
    {F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S)}
    (hF : IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F)
    (hFm : IsSymMonFunctor (modProj (algebraVertex R)) (modProj (algebraVertex S)) F) :
    AreNaturallyEquivalent (InfinityCat.underlyingMap F hFm.1) (moduleCategoryBaseChange φ) := by
  have := quasicategory_dgAlgebra k
  let E : moduleCategory R ⟶ (Mod (algebraVertex R) : SSet.{u + 1}) :=
    (underlying (modProj (algebraVertex R))).ι
  let E' : moduleCategory R ⟶ (Mod (algebraVertex S) : SSet.{u + 1}) :=
    moduleCategoryBaseChange φ ≫ (underlying (modProj (algebraVertex S))).ι
  let h : moduleCategory R ⊗ Δ[1] ⟶ moduleFamily k :=
    (modulePointIso R).inv ▷ Δ[1] ≫ baseChangeTransport φ
  have hp : h ≫ moduleFamilyProj k =
      snd _ _ ≫ lift (SSet.yonedaEquiv.symm (algebraEdge φ).edge) (SSet.const (NFin.pt 1)) := by
    rw [Category.assoc, baseChangeTransport_comp_proj, whiskerRight_snd_assoc]
  have h₁ : ι₁ ≫ h = moduleCategoryBaseChange φ ≫ moduleCategoryIncl S := by
    rw [ι₁_comp_assoc, ← fibreBaseChange_ι, ← modulePointIso_hom_incl]
    simp only [modulePointIso, fibreBaseChange, moduleCategoryBaseChange, Iso.trans_inv,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  have hover : AreNaturallyEquivalentOver (modProj (algebraVertex S)) (E ≫ F) E' := by
    refine (isCoCartesianFibration_moduleFamilyProj k).areNaturallyEquivalentOver_comp_of_transport
      hF hFm h ?_ ?_ ?_ (h₁.trans (Category.assoc _ _ _).symm) fun x => ?_
    · have h' := hp =≫ fst _ _
      simp only [moduleFamilyProj, Category.assoc, lift_fst] at h'
      exact h'
    · have h' := hp =≫ snd _ _
      simp only [moduleFamilyProj, Category.assoc, lift_snd, comp_const] at h'
      exact h'.trans (Eq.symm ((congrArg (fst _ _ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))
    · rw [ι₀_comp_assoc, ι₀_comp_baseChangeTransport, modulePointIso_inv_ι]
      rfl
    · rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact isCoCartesianEdge_baseChangeTransport φ _
  -- both lie over one position
  have hE' : E' ≫ modProj (algebraVertex S) = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  have hEF : (E ≫ F) ≫ modProj (algebraVertex S) = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hFm.1).trans (fibre_ι_comp _ _))
  let j : moduleCategory R ⟶ (fibre (SSet.const (NFin.pt.{u + 1} 1) :
      (moduleCategory R : SSet.{u + 1}) ⟶ NFin.{u + 1}) (NFin.pt 1) : SSet.{u + 1}) :=
    Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _ (Category.id_comp _))
  have hj := (AreNaturallyEquivalentOver.fibreMap (hF := hEF) (hG := hE') hover
    (NFin.pt 1)).comp_left j
  have h₀' : j ≫ InfinityCat.fibreMap (E ≫ F) hEF (NFin.pt 1) =
      InfinityCat.underlyingMap F hFm.1 := by
    rw [← cancel_mono (underlying (modProj (algebraVertex S))).ι, InfinityCat.underlyingMap_ι]
    simp [j, Straightening.fibreMap_ι, E]
  have h₁' : j ≫ InfinityCat.fibreMap E' hE' (NFin.pt 1) = moduleCategoryBaseChange φ := by
    rw [← cancel_mono (underlying (modProj (algebraVertex S))).ι]
    simp [j, Straightening.fibreMap_ι, E']
  rwa [h₀', h₁'] at hj

end DerivedGeometry

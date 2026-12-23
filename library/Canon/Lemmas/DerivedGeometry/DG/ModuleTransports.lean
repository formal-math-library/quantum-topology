import Canon.InfinityCat.ExchangeMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Modules over semifree algebras as a family of stable presentable infinity-categories

The modules over semifree algebras are the fibres of a coCartesian fibration over the
infinity-category of semifree algebras.  When base change is left adjoint to restriction of
scalars, every transport of it preserves colimits and zero objects.

## Main results

* `DerivedGeometry.moduleFibreIso`: the fibres are the categories of modules.
* `DerivedGeometry.exists_isFinalCone_moduleOne`: their pullbacks.
* `DerivedGeometry.exists_isAssociatedFunctor_moduleOne`: the cocontinuous transports.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The modules over semifree algebras, mapped to their algebras. -/
noncomputable abbrev moduleOneProj :
    (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι ≫ moduleFamilyToAlgebra k

/-- The modules over one algebra as a fibre. -/
noncomputable abbrev moduleFibreIso (v : (DGAlgebra k) _⦋0⦌) :
    (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) ≅
      (underlying (modProj v) : SSet.{u + 1}) :=
  fibreFibreIso (moduleFamilyToAlgebra k) (moduleFamilyToNFin k) v (NFin.pt.{u + 1} 1)

/-- The modules over semifree algebras are the base change of the module family. -/
theorem isPullback_moduleOneProj :
    IsPullback (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι (moduleOneProj k)
      (moduleFamilyProj k) (lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1))) :=
  isPullback_fibre_snd _ _ _

variable (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)

include hpres

/-- The fibres are quasicategories. -/
theorem quasicategory_moduleOne (v : (DGAlgebra k) _⦋0⦌) :
    Quasicategory (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨hq, -⟩ := hpres R
  exact @quasicategory_of_iso _ _ (moduleFibreIso _).symm hq

/-- The fibres are presentable. -/
theorem isPresentable_moduleOne (v : (DGAlgebra k) _⦋0⦌) :
    ∃ h : Quasicategory (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}),
      @IsPresentable.{u} (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) h := by
  have hv := quasicategory_moduleOne hpres v
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨hq, hp⟩ := hpres R
  exact ⟨hv, (isEquivalence_of_isIso_map
    (moduleFibreIso (algebraVertex R)).hom).isPresentable_iff.2 hp⟩

/-- The fibres have small colimits. -/
theorem hasColimitsOfShape_moduleOne (v : (DGAlgebra k) _⦋0⦌) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) :=
  let ⟨_, hp⟩ := isPresentable_moduleOne hpres v
  hp.hasColimitsOfShape hK

/-- The fibres have pullbacks. -/
theorem exists_isFinalCone_moduleOne (v : (DGAlgebra k) _⦋0⦌) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n))
    (d : K ⟶ (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1})) :
    ∃ (h : K ⊗ Δ[1] ⟶ (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}))
      (x : (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x := by
  obtain ⟨_, hp⟩ := isPresentable_moduleOne hpres v
  obtain ⟨c, hc⟩ := hp.hasSmallLimits K hK d
  exact ⟨coneCylinder c, coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
    (isLimitCone_iff_isFinalCone c).1 hc⟩

omit hpres in
/-- The fibres are stable. -/
theorem isStableCategory_moduleOne
    (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
    (v : (DGAlgebra k) _⦋0⦌) :
    IsStableCategory (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  exact isStableCategory_of_iso (moduleFibreIso _).symm (hst R)

/-- Along every edge of algebras there is a transport that preserves small colimits and zero
objects. -/
theorem exists_isAssociatedFunctor_moduleOne [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
    (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
        (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
        IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
          F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
            (underlying (modProj (algebraVertex R))).ι ≫ F ∧
          ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
            Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
              (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
                (InducedCategory.homMk G)))
    {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t) :
    ∃ F₂ : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) ⟶
        InfinityCat.fibre (moduleOneProj k) t,
      IsAssociatedFunctor (moduleOneProj k) f F₂ ∧
        (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → PreservesColimitsOfShape K F₂) ∧
        ∀ v, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) v →
          IsZeroVertex (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) (F₂.app _ v) := by
  have := quasicategory_moduleOne hpres s
  have := quasicategory_moduleOne hpres t
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq t
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  obtain rfl : algebraEdge φ = f := Edge.ext hφ
  obtain ⟨F, F₁, G, hF, hF₁, hR, hS, ⟨adj⟩⟩ := hadj R S φ
  obtain ⟨F₂, hF₂, hE⟩ := exists_isAssociatedFunctor_fibre_one hM (algebraEdge φ) hF hF₁
  let eR := moduleFibreIso (algebraVertex R)
  let eS := moduleFibreIso (algebraVertex S)
  have hF₁c : ∀ K : SSet.{u + 1}, PreservesColimitsOfShape K F₁ := fun K h x hh =>
    adj.isColimitCocone_comp hh
  obtain ⟨W, W₀, W₁, hW⟩ := hE
  have hcol : ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
      PreservesColimitsOfShape K F₂ := fun K hK c x hc => by
    obtain ⟨h, z, hp, hh⟩ := hasColimitsOfShape_moduleOne hpres (algebraVertex S) hK
      (ι₀ ≫ c ≫ ι₁ ≫ W)
    rw [← W₁]
    refine IsColimitCocone.of_invertibleTransformation hc.1 W hW ?_ hh hp
    rw [W₀]
    exact (hF₁c K).iso_comp_iso eR eS.symm c x hc
  refine ⟨F₂, hF₂, hcol, fun v hv => ?_⟩
  let E : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have hE₀ : ∀ n, IsEmpty (E.obj n) := fun n => ⟨fun z => z.2.elim⟩
  have := hE₀ (op ⦋0⦌)
  have : IsEmpty ((E ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (E _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := E ⊗ Δ[1])
    (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1})
  refine isZeroVertex_of_isStronglyInitial (isStableCategory_moduleOne hst _).exists_zero
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty (h ≫ F₂) _).1 (hcol E ?_ h v
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty h v).2
        (isStronglyInitial_of_isHomInitial hv.1))))
  intro n
  have := hE₀ n
  infer_instance

end DerivedGeometry

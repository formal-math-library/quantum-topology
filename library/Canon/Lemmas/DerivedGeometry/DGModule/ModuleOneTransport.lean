import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeTransport

/-!
# Base change as a transport of single modules

The fibre over an algebra `R` of the single modules over semifree algebras is the fibre of the
family of modules over `R` and one position.  So base change along a map of algebras is a
transport of single modules over its edge.

## Main definitions and results

* `DerivedGeometry.moduleOneFibreIso R`: the fibres agree.
* `DerivedGeometry.moduleOneTransport φ`: the transport, with `moduleOneTransport_comp_proj`,
  `ι₀_comp_moduleOneTransport` and `isCoCartesianEdge_moduleOneTransport`.
* `DerivedGeometry.moduleOneBaseChange φ`: its end.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Single modules over `R` are modules of the family over `R` and one position. -/
def moduleOneFibreIso : (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) ≅
    (fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) where
  hom := SSet.Subcomplex.lift
    (SSet.Subcomplex.lift (fibre (moduleFamilyProj k) (modulePoint R)).ι
      (range_le_fibre _ _ _ (by
        have h := fibre_ι_comp (moduleFamilyProj k) (modulePoint R) =≫ snd _ _
        simp only [moduleFamilyProj, Category.assoc, lift_snd, const_comp] at h
        exact h)))
    (range_le_fibre _ _ _ (by
      have h := fibre_ι_comp (moduleFamilyProj k) (modulePoint R) =≫ fst _ _
      simp only [moduleFamilyProj, Category.assoc, lift_fst, const_comp] at h
      exact h))
  inv := SSet.Subcomplex.lift
    ((fibre (moduleOneProj k) (algebraVertex R)).ι ≫
      (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι)
    (range_le_fibre _ _ _ (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [moduleFamilyProj, Category.assoc, lift_fst, const_comp]
        exact fibre_ι_comp (moduleOneProj k) (algebraVertex R)
      · simp only [moduleFamilyProj, Category.assoc, lift_snd, const_comp, fibre_ι_comp, comp_const]
        rfl))
  hom_inv_id := (cancel_mono (fibre _ _).ι).1 (by simp)
  inv_hom_id := (cancel_mono (fibre _ _).ι).1 ((cancel_mono (fibre _ _).ι).1 (by simp))

@[reassoc]
theorem moduleOneFibreIso_inv_ι :
    (moduleOneFibreIso R).inv ≫ (fibre (moduleFamilyProj k) (modulePoint R)).ι =
      (fibre (moduleOneProj k) (algebraVertex R)).ι ≫
        (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι := by
  simp [moduleOneFibreIso]

variable {R} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

/-- Base change of single modules, as a transport. -/
def moduleOneTransport : (fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⊗ Δ[1] ⟶
    (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift ((moduleOneFibreIso R).inv ▷ Δ[1] ≫ baseChangeTransport φ)
    (range_le_fibre _ _ _ (by
      have h := baseChangeTransport_comp_proj φ =≫ snd _ _
      simp only [moduleFamilyProj, Category.assoc, lift_snd, comp_const] at h
      rw [Category.assoc]
      exact (congrArg ((moduleOneFibreIso R).inv ▷ Δ[1] ≫ ·) h).trans (comp_const _ _)))

/-- The transport, in the family of modules. -/
@[reassoc]
theorem moduleOneTransport_ι :
    moduleOneTransport φ ≫ (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      (moduleOneFibreIso R).inv ▷ Δ[1] ≫ baseChangeTransport φ :=
  Subcomplex.lift_ι _ _

/-- The transport lies over the edge of the map. -/
theorem moduleOneTransport_comp_proj :
    moduleOneTransport φ ≫ moduleOneProj k =
      snd _ _ ≫ SSet.yonedaEquiv.symm (algebraEdge φ).edge := by
  have h := baseChangeTransport_comp_proj φ =≫ fst _ _
  simp only [moduleFamilyProj, Category.assoc, lift_fst] at h
  rw [moduleOneTransport_ι_assoc]
  exact (congrArg ((moduleOneFibreIso R).inv ▷ Δ[1] ≫ ·) h).trans (whiskerRight_snd_assoc _ _ _)

/-- The transport starts at the inclusion. -/
theorem ι₀_comp_moduleOneTransport :
    ι₀ ≫ moduleOneTransport φ = (fibre (moduleOneProj k) (algebraVertex R)).ι := by
  rw [← cancel_mono (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι, Category.assoc,
    moduleOneTransport_ι, ι₀_comp_assoc, ι₀_comp_baseChangeTransport, moduleOneFibreIso_inv_ι]

/-- The components of the transport are coCartesian. -/
theorem isCoCartesianEdge_moduleOneTransport [Algebra ℚ k]
    (x : (fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge (moduleOneProj k)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ moduleOneTransport φ)) := by
  refine IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj ?_
  rw [← SSet.yonedaEquiv_comp, Category.assoc, moduleOneTransport_ι, lift_whiskerRight_assoc,
    const_comp]
  exact isCoCartesianEdge_baseChangeTransport φ _

/-- Base change of single modules. -/
def moduleOneBaseChange : (fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
    (fibre (moduleOneProj k) (algebraVertex S) : SSet.{u + 1}) :=
  (moduleOneFibreIso R).inv ≫ fibreBaseChange φ ≫ (moduleOneFibreIso S).hom

/-- The transport ends at base change. -/
theorem moduleOneBaseChange_ι :
    moduleOneBaseChange φ ≫ (fibre (moduleOneProj k) (algebraVertex S)).ι =
      ι₁ ≫ moduleOneTransport φ := by
  rw [← cancel_mono (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι, Category.assoc,
    Category.assoc ι₁, moduleOneTransport_ι, ι₁_comp_assoc, ← fibreBaseChange_ι]
  simp [moduleOneBaseChange, moduleOneFibreIso]

/-- Base change commutes with the identifications of the fibres. -/
theorem moduleOneFibreIso_hom_comp_moduleOneBaseChange :
    (moduleOneFibreIso R).hom ≫ moduleOneBaseChange φ =
      fibreBaseChange φ ≫ (moduleOneFibreIso S).hom :=
  Iso.hom_inv_id_assoc _ _

end DerivedGeometry

end

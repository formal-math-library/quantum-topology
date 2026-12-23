import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.InfinityCat.Stable.TStructureTransfer
import Canon.Lemmas.InfinityCat.StableSections.TStructure

/-!
# The t-structure on sections of modules along flat maps

Let `g : K ⟶ DGAlgebra k` be a diagram of semifree algebras over a field of characteristic zero
whose edges are flat.  The sections of modules with values without homology in negative degrees,
and those with values without homology in positive degrees, form a t-structure: the base changes
along the edges keep both halves.

## Main results

* `DerivedGeometry.isTStructure_moduleSectionsUnderlying`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The value of a section of modules at a vertex, as a tuple. -/
noncomputable abbrev valueTupleAt {K : SSet.{u + 1}} (g : K ⟶ DGAlgebra k)
    (x : (moduleSectionsUnderlying g : SSet.{u + 1}) _⦋0⦌) (a : K _⦋0⦌) : SemifreeTuple k :=
  tupleOf (((moduleSectionsUnderlying g).ι ≫
    coCartesianSectionsEval (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a).app _ x)

/-- The modules over one algebra without homology in negative degrees and those without homology
in positive degrees form a t-structure on the fibre of the single modules over the algebra. -/
theorem isTStructure_moduleOne (v : (DGAlgebra k) _⦋0⦌) :
    IsTStructure (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1})
      (fibreMembers (moduleOneProj k) (connectiveSingleModules k) v)
      (fibreMembers (moduleOneProj k) (coconnectiveSingleModules k) v) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have h := isTStructure_moduleCategory R
  have := h.isStableCategory.quasicategory
  have := quasicategory_of_iso (moduleFibreIso (algebraVertex R)).symm
  have hT := h.preimage (isEquivalence_of_isIso_map (moduleFibreIso (algebraVertex R)).hom)
  have key : ∀ z, (moduleCategoryIncl R).app (op ⦋0⦌)
      ((moduleFibreIso (algebraVertex R)).hom.app _ z) = z.1.1 := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibreFibreIso_hom_ι (moduleFamilyToAlgebra k)
      (moduleFamilyToNFin k) (algebraVertex R) (NFin.pt.{u + 1} 1)) (op ⦋0⦌)) z
  refine Eq.mp ?_ hT
  refine congrArg₂ (IsTStructure _) (Set.ext fun z => ?_) (Set.ext fun z => ?_) <;>
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [key]

variable {K : SSet.{u + 1}} (g : K ⟶ DGAlgebra k)
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)

include hpres in
/-- **The t-structure on sections of modules along flat maps.** -/
theorem isTStructure_moduleSectionsUnderlying
    (hflat : ∀ a : K _⦋1⦌, animatedAlgebras.IsFlat ((toAnimated k).app _ (g.app _ a))) :
    IsTStructure (moduleSectionsUnderlying g : SSet.{u + 1})
      {x | ∀ a, ∀ b, ∀ n : ℤ, n < 0 →
        ((valueTupleAt g x a).obj b).toDGModule.HomologyVanishes n}
      {x | ∀ a, ∀ b, ∀ n : ℤ, 0 < n →
        ((valueTupleAt g x a).obj b).toDGModule.HomologyVanishes n} := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := hq.1
  have : Quasicategory (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) :
      SSet.{u + 1}) := quasicategory_of_innerFibration (moduleOneProj k)
  obtain ⟨Ψ, hΨ⟩ := exists_moduleSectionsIso hM g
  have h := isTStructure_coCartesianSections (P := connectiveSingleModules k)
    (Q := coconnectiveSingleModules k) (M := g) hq (fun a => isTStructure_moduleOne _)
    (connective_of_isCoCartesianEdge hM)
    (fun e a he hea => coconnective_of_isCoCartesianEdge hM e he (hea ▸ hflat a))
    (isStableCategory_moduleOne isStableCategory_moduleCategory)
    (fun v => exists_isFinalCone_moduleOne hpres v (small_horn_two 2))
    (fun v => hasColimitsOfShape_moduleOne hpres v (small_horn_two 0))
    (fun f => by
      obtain ⟨F, hF, hFc, hF₀⟩ := exists_isAssociatedFunctor_moduleOne_field hpres f
      exact ⟨F, hF, hFc _ (small_horn_two 0), hF₀⟩)
    (fun a => Ψ.hom ≫ moduleSectionsEval g a ≫ (moduleFibreIso _).inv) hΨ
  have := h.isStableCategory.quasicategory
  have := (isStableCategory_moduleSectionsUnderlying g hpres).quasicategory
  have key : ∀ x a,
      (((Ψ.hom ≫ moduleSectionsEval g a ≫ (moduleFibreIso _).inv).app (op ⦋0⦌)
        (Ψ.inv.app (op ⦋0⦌) x)).1).1 = ((moduleSectionsUnderlying g).ι ≫
          coCartesianSectionsEval (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a).app _ x := fun x a => by
    have e : Ψ.inv ≫ (Ψ.hom ≫ moduleSectionsEval g a ≫ (moduleFibreIso _).inv) ≫
        (InfinityCat.fibre (moduleOneProj k) _).ι ≫
          (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
        (moduleSectionsUnderlying g).ι ≫
          coCartesianSectionsEval (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a := by
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← moduleSectionsEval_ι,
        ← fibreFibreIso_hom_ι]
      exact congrArg (moduleSectionsEval g a ≫ ·) (Iso.inv_hom_id_assoc _ _)
    rw [← e, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    generalize (Ψ.hom ≫ moduleSectionsEval g a ≫ (moduleFibreIso _).inv).app (op ⦋0⦌)
      (Ψ.inv.app (op ⦋0⦌) x) = w
    rfl
  refine Eq.mp ?_ (h.preimage (isEquivalence_of_isIso_map Ψ.inv))
  refine congrArg₂ (IsTStructure _) (Set.ext fun x => ?_) (Set.ext fun x => ?_) <;>
  · refine forall_congr' fun a => ?_
    simp only [Set.mem_ofPred_eq]
    rw [key]

end DerivedGeometry

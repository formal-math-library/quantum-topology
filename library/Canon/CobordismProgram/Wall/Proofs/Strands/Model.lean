import Canon.CobordismProgram.Wall.Proofs.Strands.Mixed
import Canon.CobordismProgram.Wall.Proofs.Strands.Straighten

/-!
# Strands are points with classes

Labelling strands by classes is a weak equivalence at every index: standard strands of slices at
the middle are an inverse up to homotopy.  So the strands and the regraded bordisms of dimension
zero have the same theories.

## Main results

* `CobordismProgram.Strands.isWeakEquivalence_toClasses_app`, `isLocal_toClasses`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon Canon.Bordism MonoidalCategory
open CobordismLow.Local (Index)
open CobordismGeneral.DimensionZero (bordDiagram)

noncomputable section

namespace CobordismProgram.Strands

/-- A simplex of the strands, as a family. -/
abbrev strandFamily {d : Index 1} {L : SimplexCategoryᵒᵖ} (x : (strandSub.toDiagram.obj d).obj L) :
    StructuredFamily (fieldStructure (frameType 1 1)) (CobordismLow.Semiadditive.rank d.1)
      (fun i ↦ (d.2.unop i).len) L.unop :=
  x.1

/-- It is a family of strands. -/
theorem isStrandFamily_strandFamily {d : Index 1} {L : SimplexCategoryᵒᵖ}
    (x : (strandSub.toDiagram.obj d).obj L) : IsStrandFamily (strandFamily x) :=
  mem_strandSub_iff.1 x.2

/-- A change of parameters of a simplex of the strands. -/
theorem strandFamily_map {d : Index 1} {L L' : SimplexCategoryᵒᵖ} (v : L ⟶ L')
    (x : (strandSub.toDiagram.obj d).obj L) :
    strandFamily ((strandSub.toDiagram.obj d).map v x) =
      (strandFamily x).reindex some (fun _ ↦ OrderHom.id) v.unop :=
  rfl

/-- Straightening, as a homotopy at an index. -/
def stageHomotopy (d : Index 1) : strandSub.toDiagram.obj d ⊗ Δ[1] ⟶ strandSub.toDiagram.obj d where
  app L := ↾fun x ↦ ⟨(stageCurves (isStrandFamily_strandFamily x.1) (edgeParam x.2)).family,
    mem_strandSub_iff.2 (isStrandFamily_stageCurves _ _)⟩
  naturality L L' v := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext (Eq.trans ?_ (stageCurves_reindex (isStrandFamily_strandFamily x.1)
      (edgeParam x.2) v.unop (strandFamily_map v x.1 ▸ isStrandFamily_strandFamily _)).symm)
    change (stageCurves (isStrandFamily_strandFamily ((strandSub.toDiagram.obj d).map v x.1))
      (edgeParam ((Δ[1] : SSet.{0}).map v x.2))).family = _
    rw [edgeParam_map]
    rfl

/-- Classes followed by standard strands of slices are homotopic to the identity. -/
theorem toClasses_app_comp_standard (d : Index 1) :
    HomotopyClass.mk (toClasses.app d ≫ ofRising d ≫ toStandard d) = HomotopyClass.mk (𝟙 _) := by
  refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _)
    (g := toClasses.app d ≫ ofRising d ≫ toStandard d)
    { h := stageHomotopy d
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }).symm
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (family_stageCurves_zero (isStrandFamily_strandFamily x)
        (edgeParam ((SSet.ι₀ : strandSub.toDiagram.obj d ⟶ _).app L x).2)
        fun s ↦ edgeParam_ι₀ x s)
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (family_stageCurves_one (isStrandFamily_strandFamily x)
        (edgeParam ((SSet.ι₁ : strandSub.toDiagram.obj d ⟶ _).app L x).2)
        (fun i ↦ ((classIndex.obj d).2.unop i).len) fun s ↦ edgeParam_ι₁ x s)
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Labelling strands by classes is a weak equivalence at every index.** -/
theorem isWeakEquivalence_toClasses_app (d : Index 1) :
    HigherCat.IsWeakEquivalence (toClasses.app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ (ofRising d ≫ toStandard d)
    (toClasses_app_comp_standard d) ?_
  rw [Category.assoc]
  exact (HomotopyClass.mk_comp_congr_right (ofRising d) (toStandard_comp_toClasses_app d)).trans
    (ofRising_comp_toRising_app d)

/-- **Labelling strands by classes is local.** -/
theorem isLocal_toClasses : CobordismLow.Local.IsLocal toClasses :=
  CobordismLow.Local.isLocal_of_levelwise isWeakEquivalence_toClasses_app

end CobordismProgram.Strands

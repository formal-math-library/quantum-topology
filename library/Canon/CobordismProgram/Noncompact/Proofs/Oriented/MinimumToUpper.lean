import Canon.CobordismProgram.Noncompact.Proofs.Assembly.Chain
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapOrbits
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.EquivariantComponents
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.UpperLocality

/-!
# From the surfaces meeting their upper cuts to minima, with structure

Restriction along the inclusion of the surfaces with minima only into the labelled surfaces meeting
their upper cuts is equivariant for turning the frames and a weak equivalence onto the theories
with a universal cap.  So with a structure, given by a principal bundle, theories on the surfaces
meeting their upper cuts are the theories on the orbits of minima whose cap at every frame is
universal.

## Main definitions

* `CobordismProgram.Oriented.minimumToLabelledUpper`: the inclusion.
* `CobordismProgram.Oriented.minimumOrbitsToUpper P`: the orbits of minima among the surfaces
  with classes meeting their upper cuts.

## Main results

* `CobordismProgram.Oriented.liftsTo_precomp_minimumToLabelledUpper`
* `CobordismProgram.Oriented.liftsTo_precomp_minimumOrbitsToUpper`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.DimensionTwo.Generation (minimumSub minimumSub_le saddleSub_le birthSub)
open CobordismLow.Local (Sub capClasses classesOver)
open CobordismLow.Sites (cornerCap)
open CobordismLow.Slices (directionSimplices)
open CobordismProgram.Noncompact (upperSub risingSub LiftsTo liftsTo_comp_iff)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  minimumModObj minimumIsModHom upperModObj upperIsModHom

/-- Surfaces with minima only meet their upper cuts. -/
theorem minimumSub_le_upperSub :
    minimumSub ≤ upperSub (CobordismGeneral.labelType 2 (ℝ × ℝ)) :=
  (minimumSub_le.trans saddleSub_le).trans
    (Noncompact.birthSub_le_risingSub.trans (Noncompact.risingSub_le_upperSub labelType))

/-- The surfaces with minima only among the labelled surfaces meeting their upper cuts. -/
def minimumToLabelledUpper :
    minimumSub.toDiagram ⟶ (upperSub (CobordismGeneral.labelType 2 (ℝ × ℝ))).toDiagram :=
  Sub.homOfLE minimumSub_le_upperSub

/-- The inclusion commutes with turning. -/
theorem isModHom_minimumToLabelledUpper (d : Local.Index 2) :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (minimumToLabelledUpper.app d) :=
  (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) _ _ _).2 fun _ _ _ ↦ rfl

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The theories on minima with a universal cap. -/
def universalCapClasses (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌) :
    Set (SSet.π₀ (coherentNat minimumSub.toDiagram (Functor.uncurry.obj C))) :=
  SSet.mapπ₀ (Bridge.coherentNatIso minimumSub.toDiagram (Functor.uncurry.obj C)).inv ''
    classesOver (cornerCap s) (capClasses hC)

/-- Restriction from the labelled surfaces meeting their upper cuts to minima, in maps of
diagrams. -/
theorem liftsTo_precomp_minimum_model
    (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌)
    (h : minimumSub ≤ upperSub labelType) :
    LiftsTo (classesOver (cornerCap s) (capClasses hC))
      (Canon.mapSpace.precomp (Sub.homOfLE h) (Local.model C)) := by
  rw [← Sub.homOfLE_comp (minimumSub_le.trans saddleSub_le)
    (Noncompact.birthSub_le_risingSub.trans (Noncompact.risingSub_le_upperSub labelType)),
    Canon.mapSpace.precomp_comp]
  exact (liftsTo_comp_iff
    ((Noncompact.isLocal_birthSub_risingSub.homOfLE_trans
      (Noncompact.isLocal_homOfLE_risingSub_upperSub labelType)).isWeakEquivalence
        (Local.isTarget_of_isSymmetricMonoidalComplete hC)) _).2
      (Noncompact.exists_isWeakEquivalence_minimumTheories hC s)

/-- **Theories on the labelled surfaces meeting their upper cuts are theories on minima with a
universal cap**. -/
theorem liftsTo_precomp_minimumToLabelledUpper
    (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌) :
    LiftsTo (universalCapClasses hC s)
      (coherentNat.precomp minimumToLabelledUpper (Functor.uncurry.obj C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have := Local.kanComplex_mapSpace_model hT minimumSub.toDiagram
  have := Bridge.kanComplex_coherentNat minimumSub.toDiagram (G := Functor.uncurry.obj C) hT.kan
  rw [Bridge.precomp_eq]
  exact (liftsTo_comp_iff (Canon.IsWeakEquivalence.of_isIso _) _).2
    ((liftsTo_precomp_minimum_model hC s minimumSub_le_upperSub).postcomp
      (Canon.IsWeakEquivalence.of_isIso _))

attribute [local instance] isModHom_minimumToLabelledUpper

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) P]

variable (P) in
/-- The orbits of the pairs of a surface with minima only and a point, among the surfaces with
classes meeting their upper cuts. -/
def minimumOrbitsToUpper :
    PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) minimumSub.toDiagram
        (extComplex P) ⟶
      (upperSub (labelledClassType P (ℝ × ℝ))).toDiagram :=
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (𝟙 (extComplex P)) :=
    isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) minimumToLabelledUpper
    (𝟙 (extComplex P)) ≫ upperFieldMap P (ℝ × ℝ)

/-- **Theories on the surfaces meeting their upper cuts, with structure.**  For a principal
bundle over a CW complex they are, by restriction, the theories on the orbits of minima whose
values at all the points of the bundle have a universal cap. -/
theorem liftsTo_precomp_minimumOrbitsToUpper {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {π : C(P, X)}
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 2) ℝ) π)
    (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌) :
    letI := coherentNat.modObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
      minimumSub.toDiagram (Functor.uncurry.obj C)
    LiftsTo (SSet.mapπ₀ (PairOrbit.toEquivariant (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ))
        minimumSub.toDiagram (extComplex P) (Functor.uncurry.obj C)) ⁻¹'
          valueClasses (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (extComplex P)
            (universalCapClasses hC s))
      (coherentNat.precomp (minimumOrbitsToUpper P) (Functor.uncurry.obj C)) := by
  have : IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) (𝟙 (extComplex P)) :=
    isModHom_id
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hw : Canon.IsWeakEquivalence
      (coherentNat.precomp (upperFieldMap P (ℝ × ℝ)) (Functor.uncurry.obj C)) :=
    (Bridge.isWeakEquivalence_iff _).2 (isLocal_upperFieldMap (L := ℝ × ℝ) h C hT)
  refine Eq.mpr (congrArg (LiftsTo _) (coherentNat.precomp_comp
    (PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) minimumToLabelledUpper
      (𝟙 (extComplex P))) (upperFieldMap P (ℝ × ℝ)) (Functor.uncurry.obj C))) ?_
  exact (liftsTo_comp_iff hw _).2 (liftsTo_precomp_orbits
    (fun c p ↦ smulApp_extSing_injective h c p) minimumToLabelledUpper _ hT.kan
    (liftsTo_precomp_minimumToLabelledUpper hC s))

end CobordismProgram.Oriented

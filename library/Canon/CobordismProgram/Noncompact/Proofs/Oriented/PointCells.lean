import Canon.CobordismProgram.Noncompact.Proofs.Oriented.Rotations

/-!
# Rotations act on the surfaces without critical points

The rotations act on the labelled surfaces without critical points as orthogonal matrices, by
turning the frames.

## Main definitions

* `CobordismProgram.Oriented.rotNoCriticalModObj`: rotations act on the surfaces without critical
  points.
-/

open CategoryTheory Opposite Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.DimensionTwo.Generation (noCriticalSub)
open CobordismLow.Local (Index)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom

/-- A map equivariant for the orthogonal matrices is equivariant for the rotations. -/
theorem isModHom_compHom_rotations {X Y : SSet.{0}}
    [ModObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) X]
    [ModObj (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) Y] (f : X ⟶ Y)
    [IsModHom (extComplex (Matrix.orthogonalGroup (Fin 2) ℝ)) f] :
    letI := extSing.compHom (Matrix.rotationGroup.inclusion 2) X
    letI := extSing.compHom (Matrix.rotationGroup.inclusion 2) Y
    IsModHom (extComplex SO₂) f := by
  let _ := extSing.compHom (Matrix.rotationGroup.inclusion 2) X
  let _ := extSing.compHom (Matrix.rotationGroup.inclusion 2) Y
  refine (isModHom_iff_smulApp (extComplex SO₂) X Y f).2 fun c g x ↦ ?_
  exact CobordismLow.app_smulApp f
    ((extSing.map ((Matrix.rotationGroup.inclusion 2 : _ →ₜ* _) :
      C(SO₂, Matrix.orthogonalGroup (Fin 2) ℝ))).app c g) x

/-- The rotations act on the surfaces without critical points by turning the frames. -/
abbrev rotNoCriticalModObj (d : Index 2) :
    ModObj (extComplex SO₂) (noCriticalSub.toDiagram.obj d) :=
  extSing.compHom (Matrix.rotationGroup.inclusion 2) _

attribute [local instance] rotNoCriticalModObj

/-- The maps of the surfaces without critical points commute with rotations. -/
theorem rotNoCriticalIsModHom (d d' : Index 2) (f : d ⟶ d') :
    IsModHom (extComplex SO₂) (noCriticalSub.toDiagram.map f) :=
  haveI := noCriticalIsModHom d d' f
  isModHom_compHom_rotations _

end CobordismProgram.Oriented

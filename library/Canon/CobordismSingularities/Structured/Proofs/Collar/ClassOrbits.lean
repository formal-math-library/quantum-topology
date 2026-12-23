import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPairing
import Canon.CobordismSingularities.Structured.Proofs.Collar.ConfigRotation
import Canon.CobordismSingularities.Structured.Proofs.Descent.Orbits

/-!
# Class configurations from orbits of configurations and points

Rotating the values of a configuration and moving a simplex of points by the same matrices gives
the same classes, so pairing factors through the orbits of configurations and simplices of `P`.

## Main definitions

* `CobordismSingularities.Collar.configOrbits`, `lowerOrbits`: the orbits.
* `CobordismSingularities.Collar.classOrbitMap`, `classLowerOrbitMap`: the maps out of them.

## Main results

* `CobordismSingularities.Collar.classPairing_invariant`, `classLowerPairing_invariant`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon Canon.Bordism HigherCat
open HigherBord CobordismLow
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityShape n (k + 1)} (hX : IsRotationStable X)
  (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

/-- Pairs moved by the same matrices give the same classes. -/
theorem classPairing_invariant (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj c)
    (x : ((configSub X).toDiagram.obj d).obj c) (u : (extComplex P).obj c) :
    letI := configModObj hX
    (classPairing P hX d).app c
        (smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) _ g x,
          smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) _ g u) =
      (classPairing P hX d).app c (x, u) :=
  Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ classMk_pointRotate _ _ _)

/-- Pairs without wall moved by the same matrices give the same classes. -/
theorem classLowerPairing_invariant (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj c)
    (x : ((lowerSub (X := X)).toDiagram.obj d).obj c) (u : (extComplex P).obj c) :
    letI := lowerModObj hX
    (classLowerPairing P hX d).app c
        (smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) _ g x,
          smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) _ g u) =
      (classLowerPairing P hX d).app c (x, u) :=
  Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ classMk_pointRotate _ _ _)

/-- The orbits of configurations and simplices of `P`. -/
abbrev configOrbits : Local.Diagram n :=
  letI := configModObj hX
  haveI := configIsModHom hX
  Descent.orbits (d := n - (k + 1)) (configSub X).toDiagram P

/-- The orbits of configurations without wall and simplices of `P`. -/
abbrev lowerOrbits : Local.Diagram n :=
  letI := lowerModObj hX
  haveI := lowerIsModHom hX
  Descent.orbits (d := n - (k + 1)) (lowerSub (X := X)).toDiagram P

/-- **The map out of the orbits** into class configurations. -/
def classOrbitMap : configOrbits hX P ⟶ (classConfigSub X P).toDiagram :=
  letI := configModObj hX
  haveI := configIsModHom hX
  PairOrbit.desc (classPairing P hX) (classPairing_natural hX) (classPairing_invariant hX P)

/-- The map out of the orbits without wall. -/
def classLowerOrbitMap : lowerOrbits hX P ⟶ (classLowerSub X P).toDiagram :=
  letI := lowerModObj hX
  haveI := lowerIsModHom hX
  PairOrbit.desc (classLowerPairing P hX) (classLowerPairing_natural hX)
    (classLowerPairing_invariant hX P)

end CobordismSingularities.Collar

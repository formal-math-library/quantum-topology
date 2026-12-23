import Canon.Lemmas.Bordism.Higher.StructurePresheaf

/-!
# The point as a cartesian space

The space `ℝ^0` is a terminal cartesian space, so it is initial in the opposite category, over
which the homotopy colimit of a presheaf is formed; and every cartesian space has a point.

## Main definitions

* `CobordismGeneral.isInitialPointSpace`: `ℝ^0` is initial in the opposite of the cartesian spaces.
-/

open CategoryTheory Limits Opposite HigherBord

namespace CobordismGeneral

/-- A cartesian space has a point. -/
theorem nonempty_carrier (U : CartesianSpace) : Nonempty U.carrier :=
  U.diffeomorphic.elim fun φ => ⟨φ.symm 0⟩

/-- The point of `ℝ^0`. -/
noncomputable def pointSpaceOrigin : (wholeSpace 0).carrier :=
  ⟨0, trivial⟩

/-- The cartesian space `ℝ^0` is terminal. -/
noncomputable def isTerminalPointSpace : IsTerminal (wholeSpace 0) :=
  IsTerminal.ofUniqueHom (fun U => constMap U (wholeSpace 0) pointSpaceOrigin) fun _ _ =>
    ContMDiffMap.ext fun _ => Subtype.ext (Subsingleton.elim _ _)

/-- The cartesian space `ℝ^0` is initial in the opposite category. -/
noncomputable def isInitialPointSpace : IsInitial (op (wholeSpace 0)) :=
  initialOpOfTerminal isTerminalPointSpace

end CobordismGeneral

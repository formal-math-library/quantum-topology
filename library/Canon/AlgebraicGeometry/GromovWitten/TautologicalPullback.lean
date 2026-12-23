/-
The pull back of the tautological line of the projective line to a curve.
-/
import Canon.ClassicalLanglands.ProjectiveLine
import Canon.ClassicalLanglands.ChernClass.CocycleLine

/-!
# Pull backs of the tautological line

For a morphism `φ` to the projective line over a field, the pull back of `O(-1)` is given by its
frames over the preimages of the two standard charts.

## Main definitions

* `GromovWitten.pullbackTautologicalLine φ`: the sheaf `φ^* O(-1)`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GromovWitten

variable (k : Type) [Field k]

/-- The chart where the coordinate `X i` does not vanish. -/
def standardChart (i : Fin 2) : (projectiveLine k).left.Opens :=
  Proj.basicOpen (homogeneousSubmodule (Fin 2) k) (X i)

/-- The ratio `x j / x i` of homogeneous coordinates on the chart `i`. -/
def coordinateRatio (i j : Fin 2) : Γ((projectiveLine k).left, standardChart k i) :=
  Proj.awayToSection (homogeneousSubmodule (Fin 2) k) (X i)
    (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin 2) k)
      ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k i)) 1 (X j)
      (by simpa using (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k j)))

variable {k} {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- The transition function `x j / x i` of the tautological line, pulled back to `C`. -/
def tautologicalTransition (i j : Fin 2) :
    Γ(C, φ ⁻¹ᵁ standardChart k i ⊓ φ ⁻¹ᵁ standardChart k j) :=
  C.presheaf.map (homOfLE inf_le_left).op (φ.app (standardChart k i) (coordinateRatio k i j))

/-- The **pull back of `O(-1)`** along a morphism to the projective line: a section is a pair of
functions `s i` on the preimages of the standard charts with `s j = (x j / x i) * s i`, standing
for the vector `s i * (x 0 / x i, x 1 / x i)` of the tautological line.

See more: faber-pandharipande-hodge-integrals-gromov p.3 -/
def pullbackTautologicalLine : C.Modules :=
  ClassicalLanglands.cocycleLine (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ)

end GromovWitten

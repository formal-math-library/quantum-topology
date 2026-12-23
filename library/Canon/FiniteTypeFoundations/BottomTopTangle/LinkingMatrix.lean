/-
The linking matrix of a bottom-top tangle, after Cheptea–Habiro–Massuyeau, A functorial LMO
invariant for Lagrangian cobordisms, §2.3.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The linking matrix of a bottom-top tangle

In a homology cube the meridians form a basis of the first homology of the exterior, and the
coordinates of the longitudes in this basis are the linking numbers of the components closed by
small arcs in the complement of the cube.

## Main definitions

* `FiniteTypeFoundations.BottomTopTangle.IsLinkingMatrix`: the linking matrix of a tangle.
* `FiniteTypeFoundations.Cobordism.IsLinkingMatrix`: the linking matrix of a cobordism.
-/

open AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangle

variable {g f : ℕ} (T : BottomTopTangle g f)

/-- The class of a loop in the first integral homology of the exterior. -/
def exteriorClass {x : T.exterior} (γ : Path x x) :
    firstHomology T.exterior :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- The integral matrix `L`, indexed by the components, is the **linking matrix** of the
bottom-top tangle: in the first homology of its exterior the oriented longitude of the component
`b` is `∑ₐ L a b` times the oriented meridian of `a`.

See more: chm-functorial-lmo-invariant p.13
Convention: stated as the expansion of longitudes in meridians used in the proof of the lemma following the source's definition, which is the linking matrix in the recapped homology sphere of the components closed by small arcs; for a homology cube the matrix exists and is unique. -/
def IsLinkingMatrix (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) : Prop :=
  ∀ b, T.exteriorClass (T.longitude b) = ∑ a, L a b • T.exteriorClass (T.meridian a)

end FiniteTypeFoundations.BottomTopTangle

/-- The matrix `L` is the **linking matrix** of the cobordism `M`: that of a bottom-top tangle in a
homology cube which presents `M`.

See more: chm-functorial-lmo-invariant p.14
Convention: stated for every cobordism; one that is presented in a homology cube has it, as the Lagrangian ones of the source do, and then it is unique, the presenting tangle being unique up to equivalence. -/
def FiniteTypeFoundations.Cobordism.IsLinkingMatrix {g f : ℕ} (M : Cobordism g f)
    (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) : Prop :=
  ∃ T : BottomTopTangle g f,
    T.toCobordism.IsHomologyCube ∧ T.Presents M ∧ T.IsLinkingMatrix L

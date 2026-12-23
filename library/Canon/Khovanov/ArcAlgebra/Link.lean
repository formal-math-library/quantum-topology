/-
The complex of a link diagram as the complex of a tangle diagram without end points.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex
import Canon.Lemmas.Tangle.LinkCode
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Link diagrams as tangle diagrams

An oriented link diagram is an oriented tangle diagram without end points, and its complex is a
complex of graded bimodules over the ring `H⁰`, that is, of graded abelian groups.

## Main definitions

* `KhovanovArc.linkTangle`, `KhovanovArc.linkTangleOrientation`: the tangle diagram.
* `KhovanovArc.linkTangleComplex D o j`: the part of one internal degree of its complex.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

/-- A link diagram code as the code of a tangle diagram with no end points on either line.

See more: khovanov-functor-valued-tangles p.4 -/
def linkTangle (D : Diagram.PD) : PD (2 * 0) (2 * 0) :=
  PD.ofLinkCode D

/-- An orientation of a link diagram code as one of the tangle diagram code.

See more: khovanov-functor-valued-tangles p.4 -/
def linkTangleOrientation {D : Diagram.PD} (o : D.Orientation) : (linkTangle D).Orientation where
  out := Sum.elim o.out (Sum.elim Fin.elim0 Fin.elim0)
  out_edge := by
    rintro (x | i | i)
    · exact o.out_edge x
    · exact i.elim0
    · exact i.elim0
  out_opp x := o.out_opp x
  loopDir := o.loopDir

variable {A B : Type} [Ring A] [Ring B] {𝒜 : ℤ → Submodule ℤ A} {ℬ : ℤ → Submodule ℤ B}

/-- The piece of one degree of a graded bimodule over graded rings, as an abelian group. -/
noncomputable def pieceFunctor (z : ℤ) : GradedBimodule 𝒜 ℬ ℤ ⥤ ModuleCat.{0} ℤ where
  obj G := ModuleCat.of ℤ (G.deg z)
  map f := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    ((f.1.comp (AddSubgroup.subtype _)).codRestrict _ fun x => f.2.2.2 z x.1 x.2))

instance (z : ℤ) : (pieceFunctor (𝒜 := 𝒜) (ℬ := ℬ) z).Additive where

/-- The complex `F(D)` of an oriented link diagram, viewed as a tangle diagram without end points,
in one internal degree `j` for the grading of Khovanov's link homology, `deg 1 = 1` and
`deg X = -1`.

See more: khovanov-functor-valued-tangles p.4
See more: khovanov-functor-valued-tangles p.9
Convention: the tangle complex uses the inverted grading `deg 1 = -1`, `deg X = 1` of the tangle paper, so this is its part of degree `-j`. -/
noncomputable def linkTangleComplex (D : Diagram.PD) (o : D.Orientation) (j : ℤ) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ((pieceFunctor (-j)).mapHomologicalComplex _).obj
    (tangleComplex (linkTangle D) (linkTangleOrientation o))

end KhovanovArc

/-
The operation of a drawn planar arc diagram on formal complexes of embedded cobordisms.
-/
import Canon.BarNatan.Bracket.DiskBracket
import Canon.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.DiskCob3.LocalRelations

/-!
# Planar arc diagrams act on formal complexes of embedded cobordisms

A drawing of a planar arc diagram acts on smoothings and on cobordisms embedded in cylinders, which
are placed into its holes.  By linearity in every hole it acts on formal combinations of cobordisms
modulo the local relations, and then on formal complexes, in the manner of a tensor product.

## Main definitions

* `BarNatan.PlanarArcDiagram.Drawing.coblOp`: the operation on the categories `Cob³/l`.
* `BarNatan.PlanarArcDiagram.Drawing.complexOp`: the operation on formal complexes.
-/

open CategoryTheory

noncomputable section

namespace BarNatan.PlanarArcDiagram.Drawing

variable {ι : Type} [Fintype ι] {ks : ι → ℕ} {k : ℕ}

/-- The operation of a drawing of a planar arc diagram on the categories `Cob³/l`: smoothings are
placed into its holes, and formal combinations of cobordisms into the cylinders over its holes, with
linearity in every hole.

See more: bar-natan-tangles-cobordisms p.23 -/
def coblOp [DecidableEq ι] {D : PlanarArcDiagram ι ks k} (P : D.Drawing) :
    (∀ i, DiskCob3l (circlePoints (ks i))) ⥤ DiskCob3l (circlePoints k) :=
  multiLift _ _ (ArcPicture.killsRel_act P.isCollared)

/-- The **operation of a planar arc diagram on formal complexes of cobordisms**, `D(Ω₁, …, Ω_d)`,
for a drawing of `D`.  It is formed like a tensor product of complexes.

* The chain object in degree `r` is the formal direct sum of the objects `D(Ω₁^{r₁}, …, Ω_d^{r_d})`
  over all multidegrees with `r₁ + ⋯ + r_d = r`, where `D` is applied to formal direct sums summand
  by summand.
* On the summand of multidegree `(r₁, …, r_d)` the differential is the sum over the holes `i` of
  `(-1)^(r₁ + ⋯ + r_{i-1})` times `D` applied to the differential of `Ω i` in the hole `i` and to
  identities in the other holes, where `D` is applied to matrices entry by entry.

Convention: multidegrees in which some chain object is a zero object are left out of the sums.

See more: bar-natan-tangles-cobordisms p.24 -/
def complexOp [LinearOrder ι] {D : PlanarArcDiagram ι ks k} (P : D.Drawing)
    (Ω : ∀ i, DiskKob (ks i)) : DiskKob k :=
  complexOperation P.coblOp Ω

end BarNatan.PlanarArcDiagram.Drawing

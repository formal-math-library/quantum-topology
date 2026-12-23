/-
The Khovanov bracket of a drawn tangle diagram, with cobordisms embedded in the cylinder.
-/
import Canon.BarNatan.Bracket.DiskCob3l
import Canon.BarNatan.Bracket.DiskCrossing
import Canon.BarNatan.PlanarArcDiagram.Drawing
import Canon.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.CubeMatrix
import Canon.Lemmas.BarNatan.FunctorCube

/-!
# The Khovanov bracket with embedded cobordisms

A tangle diagram is drawn in the unit disc, with small round discs around its crossings.  Every
state of the diagram then gives a curve in the disc, which has the chosen smoothings in the small
discs, and every edge of the cube of states gives a surface embedded in the cylinder over the disc,
with a saddle over one of the small discs and vertical elsewhere.  The formal complex of this cube
is the Khovanov bracket of the diagram over the category `BarNatan.DiskCob3` of embedded cobordisms.

## Main definitions

* `BarNatan.TangleDiagram.Drawing T`: the drawings of the tangle diagram `T`.
* `BarNatan.diskBracket T P lo so`: the Khovanov bracket of the oriented tangle diagram `T`, drawn
  by `P`.
* `BarNatan.DiskKob k`, `BarNatan.DiskKobH k`: the categories of formal complexes of cobordisms
  modulo the local relations.
* `BarNatan.toDiskKob k`: the functor that takes the cobordisms of a formal complex modulo the local
  relations.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace TangleDiagram

variable {k : ℕ}

/-- A **drawing** of the tangle diagram `T` in the unit disc: a drawing of the planar arc diagram
that is left of `T` when a disc around every crossing is deleted.  In these discs, which are the
holes of the drawing, the two strands of the crossing are the diameters between opposite marked
points.

See more: bar-natan-tangles-cobordisms p.25 -/
abbrev Drawing (T : TangleDiagram k) : Type :=
  (PlanarArcDiagram.mk T.outside).Drawing

namespace Drawing

variable {T : TangleDiagram k} (P : T.Drawing)

/-- The smoothing of a drawn tangle diagram in the state `s`: every crossing is replaced by the
smoothing that `s` prescribes. -/
def smoothing (s : T.State) : DiskCob3 (circlePoints k) :=
  P.cobOp.obj fun c => DiskCob3.crossing (T.oddOver c) (s c)

/-- The cobordism between the smoothings of a drawn tangle diagram in two states: a saddle over the
disc around each crossing at which the states differ, and vertical elsewhere. -/
def cubeCob (s s' : T.State) : P.smoothing s ⟶ P.smoothing s' :=
  P.cobOp.map fun c => DiskCob3.crossingCob (T.oddOver c) (s c) (s' c)

/-- The square faces of the cube of a drawn tangle diagram commute. -/
theorem isCommCube_cubeCob : IsCommCube P.cubeCob :=
  isCommCube_map P.cobOp (fun c => DiskCob3.crossingCob (T.oddOver c))
    fun c => DiskCob3.crossingCob_self (T.oddOver c)

/-- The square faces of the cube of a drawn tangle diagram commute also in the category of formal
combinations of cobordisms. -/
theorem isCommCube_map_cubeCob :
    IsCommCube fun s s' => (Free.embedding ℤ (DiskCob3 (circlePoints k))).map (P.cubeCob s s') :=
  fun s s₁ s₂ t h₁ h₂ h₃ h₄ => by
    rw [← Functor.map_comp, ← Functor.map_comp, P.isCommCube_cubeCob s s₁ s₂ t h₁ h₂ h₃ h₄]

end Drawing

end TangleDiagram

/-- The **Khovanov bracket** `[[T]]` of the oriented tangle diagram `T` that is drawn in the unit
disc by `P`: the formal complex over the category of formal `ℤ`-linear combinations of cobordisms
embedded in the cylinder that the cube of smoothings and cobordisms of `T` gives. Up to isomorphism
it depends neither on the drawing nor on the orders of the crossings and of the states
(`BarNatan.nonempty_diskBracket_iso`).

* The chain object in degree `r - n₋`, where `n₋` is the number of negative crossings of `T`, is the
  formal direct sum of the smoothings of `T` in the states with `r` crossings smoothed by their
  `1`-smoothing, arranged in a column in the order `so` of the states.
* The entry of the differential from a state to the state in which one more crossing `c` has its
  `1`-smoothing is the cobordism with a saddle at `c`, multiplied by `(-1)^m`, where `m` is the
  number of crossings before `c`, in the order `lo` of the crossings, that have their `1`-smoothing.
  All other entries are zero.

When the embedding of the cobordisms is forgotten, the complex becomes `BarNatan.khovanovBracket`:
this is `BarNatan.nonempty_forget_diskBracket_iso`.

Convention: the complex depends on the drawing and on the auxiliary orders `lo` of the crossings and `so` of the states.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.11
See more: bar-natan-tangles-cobordisms p.12 -/
def diskBracket {s : List Bool} (T : OrientedTangleDiagram s) (P : T.Drawing)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Kom (Mat_ (Free ℤ (DiskCob3 (circlePoints s.length)))) :=
  ⟨cubeComplex _ P.isCommCube_map_cubeCob lo so T.numNegative,
    finiteLength_cubeComplex _ P.isCommCube_map_cubeCob lo so _⟩

/-- The category `Kob(k)` of the formal complexes of finite length over the additive closure of
`Cob³/l(Bₖ)`, where `Bₖ` consists of `k` equally spaced points of the unit circle. -/
abbrev DiskKob (k : ℕ) : Type 1 := Kom (Mat_ (DiskCob3l (circlePoints k)))

/-- The category `Kob/h(k)`, which has the objects of `Kob(k)` and, as morphisms, the chain maps up
to homotopy. -/
abbrev DiskKobH (k : ℕ) : Type 1 := KomH (Mat_ (DiskCob3l (circlePoints k)))

/-- The functor that regards a formal complex of cobordisms within `Kob(k)`: the entries of the
differentials and of the chain maps are taken modulo the local relations.

See more: bar-natan-tangles-cobordisms p.12
See more: bar-natan-tangles-cobordisms p.14 -/
def toDiskKob (k : ℕ) : Kom (Mat_ (Free ℤ (DiskCob3 (circlePoints k)))) ⥤ DiskKob k :=
  let F := CategoryTheory.Quotient.functor
    (Preadditive.idealRel (DiskCob3.LocalRelation (circlePoints k)))
  (finiteLength _).lift ((finiteLength _).ι ⋙ F.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ))
    fun K => K.property.imp fun _ => Exists.imp fun _ h i hi => F.mapMat_.map_isZero (h i hi)

end BarNatan

/-
The operation of an oriented planar arc diagram on formal complexes of cobordisms.
-/
import Canon.BarNatan.ComplexOperation
import Canon.BarNatan.OrientedPlanarArcDiagram

/-!
# Oriented planar arc diagrams act on formal complexes

The planar arc diagrams of Bar-Natan's planar algebras carry directed arcs.  The formal complexes
over the additive closures of the categories `Cob3l k` form a planar algebra without directions,
which is regarded as an oriented one: the complexes of a string of in and out symbols are those
of its length, and a diagram acts as it does when the directions of its arcs are forgotten.

## Main definitions

* `BarNatan.OrientedPlanarArcDiagram.complexOp`: the complex `D(Ω₁, …, Ω_d)` that an oriented
  planar arc diagram makes of formal complexes, formed in the manner of a tensor product of
  complexes.
-/

open CategoryTheory

namespace BarNatan

/-- The **complex `D(Ω₁, …, Ω_d)` that a planar arc diagram makes of formal complexes of
cobordisms**.  The diagram `D` has `d` inputs and directed arcs; the string `ss i` of in and out
symbols is read along its `i`-th input disk, which so carries `(ss i).length` arc ends, and the
string `s` along its outer boundary, which carries `s.length` arc ends.  For formal complexes
`Ω i` over the additive closures `Mat_ (Cob3l (ss i).length)`, one for every input, the complex
`D(Ω₁, …, Ω_d)` is the following formal complex over `Mat_ (Cob3l s.length)`.

* Its chain object in degree `r` is the formal direct sum of the objects
  `D(Ω₁^{r₁}, …, Ω_d^{r_d})` over all `d`-tuples of integers with `r₁ + ⋯ + r_d = r`, where `D`
  is applied to formal direct sums summand by summand, placing smoothings into its input disks;
  the closed arcs of `D` are closed curves of every summand.
* On the summand of multidegree `(r₁, …, r_d)` its differential is the sum over the inputs `i`
  of `(-1)^(r₁ + ⋯ + r_{i-1})` times `D` applied to the differential of `Ω i` in the position
  `i` and to identities in the other positions, where `D` is applied to matrices of morphisms
  entry by entry.

It is the complex that the diagram without the directions of its arcs makes of the same
complexes, `BarNatan.PlanarArcDiagram.complexOp`.

Convention: multidegrees with a zero chain object are left out of the sums; the directions of the arcs of D play no role: the complexes of a string of in and out symbols are those of its length, and D acts as the diagram without directions does, the formal complexes being a planar algebra without directions.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.24 -/
noncomputable def OrientedPlanarArcDiagram.complexOp {d : ℕ} {ss : Fin d → List Bool}
    {s : List Bool} (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) : Kom (Mat_ (Cob3l s.length)) :=
  D.toPlanarArcDiagram.complexOp Ω

end BarNatan

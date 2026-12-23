/-
The cobordisms `S^i_j` between collections of circles.
-/
import Canon.BarNatan.Cobordism

/-!
# The cobordisms `S^i_j`

A cobordism between two closed one-dimensional manifolds, `j` circles and `i` circles, is a
compact oriented surface bounded by them, taken up to homeomorphism relative to the boundary.
Such cobordisms are the cobordisms of `BarNatan.Cobordism` between smoothings without boundary
points: a surface is recorded by the distribution of the boundary circles among its components,
by the genera of these components and by the genera of its components without boundary.

The cobordism `S^i_j` is the connected one of genus `0` from `j` circles to `i` circles.  Among
these are the pair of pants `S^1_2` from two circles to one, the cup `S^1_0` from no circle to
one, the cap `S^0_1` from one circle to none, the cylinder `S^1_1` and the sphere `S^0_0`.

## Main definitions

* `BarNatan.Smoothing.circles`: the collection of `n` circles.
* `BarNatan.Cobordism.elementary`: the cobordism `S^i_j`.
-/

namespace BarNatan

/-- The closed one-dimensional manifold made of `n` circles: the smoothing without boundary
points whose loops are numbered from `0` to `n - 1`. -/
def Smoothing.circles (n : ℕ) : Smoothing 0 :=
  ⟨fun q => q, fun q => q.elim0, fun q => q.elim0, fun q => q.elim0, Fin n⟩

namespace Cobordism

/-- The cobordism `S^i_j`: the connected cobordism of the smallest possible genus, which is
`0`, whose incoming boundary consists of `j` circles and whose outgoing boundary consists of
`i` circles.  All the `j + i` boundary circles lie on one component, which has genus `0`, and
there is no component without boundary; for `i = j = 0`, when there is no boundary circle, the
surface is the sphere, one component without boundary of genus `0`.

See more: khovanov-functor-valued-tangles p.8
See more: khovanov-functor-valued-tangles p.8
Convention: the lower index `j` counts the incoming circles and the upper index `i` the outgoing ones; a surface is given up to homeomorphism relative to the boundary, by its components and their genera. -/
def elementary (i j : ℕ) : Cobordism (Smoothing.circles j) (Smoothing.circles i) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun q => q.elim0
  rel_pair' := fun q => q.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := if i + j = 0 then {0} else 0

end Cobordism

end BarNatan

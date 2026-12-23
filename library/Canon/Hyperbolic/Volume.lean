/-
The hyperbolic volume of a topological space.
-/
import Canon.Hyperbolic.Manifold

/-!
# The hyperbolic volume of a space

A complete hyperbolic structure on a space `X` has a volume.  On a 3-manifold that carries a
complete hyperbolic structure of finite volume all such structures are isometric (Mostow–Prasad
rigidity), so that their common volume is an invariant of the space `X` alone: the hyperbolic
volume of `X`.  This file defines it for every topological space, without a choice of structure.

## Main definitions

* `Hyperbolic.volume X`: the hyperbolic volume of the space `X`.
-/

open scoped ENNReal

namespace Hyperbolic

/-- The hyperbolic volume of the topological space `X`: the infimum of the volumes of the complete
hyperbolic structures on `X`, an element of `[0, ∞]`.  It is finite exactly when `X` carries a
complete hyperbolic structure of finite volume, the case in which the sources define it.  It is
`⊤` when every complete hyperbolic structure on `X` has infinite volume, as for hyperbolic
3-space, and when `X` has none, as for the 3-sphere; the real number
`(Hyperbolic.volume X).toReal` is then `0`.  The sources consider orientable manifolds, and on
them every complete hyperbolic structure has a group of Möbius transformations; the definition is
applied to non-orientable spaces as well, where it extends the notion of the sources.

See more: detcherry-kalfagianni-gromov-norm p.2
See more: kashaev-hyperbolic-volume-conjecture p.2
Convention: `X` carries the metric (the interior of source 1's compact `M`; 2's open knot complement); infimum over complete hyperbolic structures, all equal if one is finite (Mostow, not used); `⊤` if there is none; wider: non-orientable `X` allowed, with orientation-reversing groups; none on orientable `X`. -/
protected noncomputable def volume (X : Type*) [TopologicalSpace X] : ℝ≥0∞ :=
  ⨅ S : CompleteStructure X, S.volume

end Hyperbolic

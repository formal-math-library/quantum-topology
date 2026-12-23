/-
The two sides of a wall.
-/
import Canon.DefectTQFT.Bord.Spheres

/-!
# The two sides of a wall

In three dimensions the sphere around a surface stratum consists of two points, a negative one in
the region that the normal leaves and a positive one in the region that it enters.

## Main definitions

* `DefectTQFT.RTDefect.LeadsBetween x a b`: walls labelled `x` have the source `a` and the target
  `b`.
-/

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3}

/-- **Source and target of a wall**: surfaces with the label `x` lead from regions of label `a`, on
their negative side, to regions of label `b`, on their positive side.

Every label of surfaces has exactly one source and one target.  An arrow into the target, followed
by a positive frame of the surface, is a positive frame: `DefectTQFT.RTDefect.exists_sourceTarget`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
Convention: a relation in place of the maps s and t: a = s(x) and b = t(x), read off the pair of points around a positive stratum. -/
def LeadsBetween (x : D.Label 2) (a b : D.Label 3) : Prop :=
  D.adjacency 2 x 1 = StratifiedComplex.Class.mk (twoPointSphere a b)

end DefectTQFT.RTDefect

end

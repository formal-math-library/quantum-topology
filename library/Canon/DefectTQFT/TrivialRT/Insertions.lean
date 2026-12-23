import Canon.DefectTQFT.TrivialRT.Multimodule

/-!
# Point insertions on surfaces and regions

A defect theory may be evaluated with invertible point insertions on its surfaces and regions.  In
the trivial Reshetikhin–Turaev theory these are invertible central elements of the algebras of the
surfaces and invertible scalars.

## Main definitions

* `FurtherTheory.TrivialRT.Insertions k`: a choice of point insertions.
-/

universe u

open DefectTQFT

noncomputable section

namespace FurtherTheory.TrivialRT

/-- Point insertions for the trivial Reshetikhin–Turaev defect theory: for regions an invertible
element of the space of the sphere without defects, that is a non-zero scalar, and for the surfaces
with the label `A` one of the space of the sphere with the equator `A`, that is an invertible
element of the centre of `A`.  They are inserted into each region and surface as often as its
symmetric Euler characteristic says.

See more: crs-orbifolds-reshetikhin-turaev p.12
See more: crs-orbifolds-reshetikhin-turaev p.15 -/
structure Insertions (k : Type u) [Field k] where
  /-- The insertion in regions. -/
  region : kˣ
  /-- The insertions on surfaces. -/
  surface : ∀ A : SurfaceAlgebra k, (Subalgebra.center k A.carrier)ˣ

namespace Insertions

variable {k : Type u} [Field k]

/-- No insertions. -/
instance : One (Insertions k) :=
  ⟨⟨1, fun _ => 1⟩⟩

/-- The label of the surfaces `A` with their insertion and those of the regions beside them. -/
def label (w : Insertions k) (A : SurfaceAlgebra k) : SurfaceLabel k where
  toSurfaceAlgebra := A
  euler := w.surface A
  source := w.region
  target := w.region

end Insertions

end FurtherTheory.TrivialRT

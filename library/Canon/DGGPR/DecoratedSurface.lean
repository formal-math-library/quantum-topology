/-
Decorated surfaces for a category of colours.
-/
import Canon.Bordism.Extended

/-!
# Decorated surfaces coloured by a category

A decorated surface is a closed oriented surface with finitely many framed signed points coloured
by objects of a category and a Lagrangian subspace of its first real homology.

## Main definitions

* `DGGPR.MarkedPoint C S`: a framed signed coloured point of the surface `S`.
* `DGGPR.DecoratedSurface C`: decorated surfaces; `empty` and `sum` are the unit and the disjoint
  union.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

universe u

namespace DGGPR

/-- A marked point of the closed oriented surface `S` coloured by `C`: a position, a sign, a
non-zero tangent vector, its framing, and an object of `C`, its colour. In the identity cobordism
`Σ × I` the ribbon over a marked point has its colour, runs upwards for the sign `+` and downwards
for `-`, and is framed by a positive multiple of its framing:
`DGGPR.exists_eq_of_mem_verticalFigure`. Cobordisms do not see the length of this vector: one into a
surface gives one with the same figure into the surface with framings of other lengths
(`DefectTQFT.MappingCylinder.figure_reframeOut`).

See more: rggpr-3-dimensional-tqfts p.26
Convention: the framing is a tangent vector at the point; `true` stands for the sign `+`. -/
structure MarkedPoint (C : Type u) (S : ClosedOrientedManifold 2) where
  /-- The point of the surface. -/
  pt : S.carrier
  /-- The sign: `true` for `+`. -/
  positive : Bool
  /-- The framing. -/
  vec : TangentSpace (𝓡 2) pt
  /-- The framing is not zero. -/
  vec_ne_zero : vec ≠ 0
  /-- The colour. -/
  colour : C

namespace MarkedPoint

variable {C : Type u} {S S' : ClosedOrientedManifold 2}

/-- A marked point of `S`, seen in `S ⊔ S'`. -/
def inl (p : MarkedPoint C S) : MarkedPoint C (S.sum S') where
  pt := Sum.inl p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour

/-- A marked point of `S'`, seen in `S ⊔ S'`. -/
def inr (p : MarkedPoint C S') : MarkedPoint C (S.sum S') where
  pt := Sum.inr p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour

end MarkedPoint

/-- A decorated surface coloured by `C`: a closed oriented surface with a Lagrangian subspace of
its first real homology and a finite set of marked points at distinct positions. By Poincaré duality
these are exactly the closed oriented surfaces with a Lagrangian subspace of the first homology, for
the intersection form, and marked points: `DGGPR.DecoratedSurface.exists_bijOn_homology`.

See more: rggpr-3-dimensional-tqfts p.27
Convention: the Lagrangian subspace is given by its Poincaré dual in the first real cohomology, as in `BordismB.ExtendedSurface`; the set of points, discrete in a closed surface, is finite. -/
structure DecoratedSurface (C : Type u) extends ExtendedSurface where
  /-- The marked points. -/
  marks : Set (MarkedPoint C surface)
  /-- There are finitely many marked points. -/
  finite_marks : marks.Finite
  /-- Distinct marked points are at distinct positions. -/
  injOn_pt : Set.InjOn MarkedPoint.pt marks

namespace DecoratedSurface

variable {C : Type u}

/-- The empty decorated surface, the unit of disjoint union, and the only one up to isomorphism
whose surface is empty (`DGGPR.DecoratedSurface.tfae_empty`). Every decorated surface without points
has exactly one diffeomorphism to it: `DGGPR.DecoratedSurface.existsUnique_diffeomorph_empty`.

See more: rggpr-3-dimensional-tqfts p.27 -/
def empty : DecoratedSurface C where
  toExtendedSurface := ExtendedSurface.empty
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _

/-- The surface of the empty decorated surface has no point. -/
@[instance] theorem isEmpty_surface_empty : IsEmpty (empty (C := C)).surface.carrier :=
  inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier)

/-- The disjoint union `(Σ ⊔ Σ', P ⊔ P', L ⊕ L')` of two decorated surfaces. Under Poincaré duality
the Lagrangian subspace of the union is the direct sum `L ⊕ L'` in the first homology:
`DGGPR.DecoratedSurface.map_lagrangian_sum`.

See more: rggpr-3-dimensional-tqfts p.27
Convention: the first summand comes first; the source's union is strict. -/
def sum (S S' : DecoratedSurface C) : DecoratedSurface C where
  toExtendedSurface := S.toExtendedSurface.sum S'.toExtendedSurface
  marks := MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' S'.marks
  finite_marks := (S.finite_marks.image _).union (S'.finite_marks.image _)
  injOn_pt := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) h
    · rw [S.injOn_pt hp hq (Sum.inl_injective h)]
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · rw [S'.injOn_pt hp hq (Sum.inr_injective h)]

end DecoratedSurface

end DGGPR

end

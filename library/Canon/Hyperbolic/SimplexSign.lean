/-
Orientations of simplices and of maps of hyperbolic 3-manifolds.
-/
import Canon.Hyperbolic.Manifold
import Canon.TopManifold.OrientationPreserving
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Orientation signs in hyperbolic space

Hyperbolic space carries the standard orientation of the coordinates `(Re z, Im z, t)`. An
embedded tetrahedron with ordered vertices is positive when the orientation by the order of the
vertices agrees with it, and a map of oriented hyperbolic 3-manifolds preserves orientation when
a lift to hyperbolic space does.

## Main definitions

* `Hyperbolic.simplexSign σ`: the sign of a singular tetrahedron of `ℝ³` embedded on its interior.
* `Hyperbolic.CompleteStructure.PreservesOrientation`: orientation-preserving homeomorphisms.
-/

noncomputable section

open TopManifold

namespace Hyperbolic

/-- The coordinates `(Re z, Im z, t)` of a point of hyperbolic space. -/
def UpperHalfSpace.coordinates (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.z.re, p.z.im, p.t]

/-- The map `g` of `ℝ³` preserves on `U` each orientation of `ℝ³`, which is to say the standard
one: it is continuous and injective there and has local degree `1` at each point. -/
def PreservesStandardOrientation (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ o : Orientation 3 (EuclideanSpace ℝ (Fin 3)), o.PreservesOn o g U

/-- The open tetrahedron in the coordinates given by the vertices `1, 2, 3`: positive coordinates
of sum less than `1`. The vertex `0` is the origin and the vertex `i` the `i`-th unit vector. -/
def openSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

/-- The barycentric coordinates `(1 - u₀ - u₁ - u₂, u₀, u₁, u₂)` of a point of the open
tetrahedron. -/
def openSimplex.toStdSimplex (u : openSimplex) : stdSimplex ℝ (Fin 4) :=
  ⟨Fin.cons (1 - ∑ i, u.1 i) (fun i => u.1 i), fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using u.2.2.le
      · simpa using (u.2.1 i).le,
    by rw [Fin.sum_univ_succ]; simp⟩

open Classical in
/-- The sign of a singular tetrahedron of `ℝ³` that is embedded on its interior: `+1` if it carries
the orientation by the order of the vertices, in which the edge vectors from the vertex `0` to the
vertices `1`, `2`, `3` form a positive frame, to the standard orientation of `ℝ³`, and `-1` if to
the opposite one.  On a lift to hyperbolic space of a tetrahedron that triangulates an oriented
manifold `H³/Γ` it compares the order of the vertices with the orientation of the manifold.

See more: standard textbooks
Convention: the two orientations are compared in local homology, so the tetrahedron need be neither straight nor smooth; one not embedded on its interior, outside the domain, gets `-1`. -/
def simplexSign (σ : stdSimplex ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3)) : ℤ :=
  if PreservesStandardOrientation
      (fun u => if h : u ∈ openSimplex then σ (openSimplex.toStdSimplex ⟨u, h⟩) else u) openSimplex
  then 1 else -1

namespace CompleteStructure

/-- The hyperbolic manifold is oriented by the standard orientation of hyperbolic space: every
element of the group of its structure is the isometry of a Möbius transformation.

See more: purcell-hyperbolic-knot-theory p.99
Convention: orientation-preserving isometries of hyperbolic space are those in the image of `SL(2, ℂ)`. -/
def IsOriented {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) : Prop :=
  S.Γ ≤ moebius.range

/-- The map `h` between oriented hyperbolic 3-manifolds, with the orientations coming from the
standard orientation of hyperbolic space, preserves orientation: the structures are oriented, and
a continuous lift of `h` to hyperbolic space is, near every point, injective and of local degree
`1` for the standard orientation.  Neither the lift nor `h` need be injective.

See more: standard textbooks
Convention: read on a lift to hyperbolic space, which exists for every continuous map; it is false unless both groups consist of orientation-preserving isometries, as the orientation of the manifold is otherwise not defined, and with such groups the lifts of `h` differ by orientation-preserving isometries. -/
inductive PreservesOrientation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : CompleteStructure X) (T : CompleteStructure Y) (h : X → Y) : Prop
  /-- A lift `f` of `h` preserves the standard orientation, and both structures are oriented. -/
  | intro (f : C(UpperHalfSpace, UpperHalfSpace))
      (proj_lift : ∀ p, T.proj (f p) = h (S.proj p))
      (preserves : ∀ p : UpperHalfSpace, ∃ U ⊆ Set.range UpperHalfSpace.coordinates,
        IsOpen U ∧ p.coordinates ∈ U ∧ PreservesStandardOrientation
          (Function.extend UpperHalfSpace.coordinates (fun p => (f p).coordinates) id) U)
      (isOriented_source : S.IsOriented) (isOriented_target : T.IsOriented)

/-- The group of the structure `T` is a conjugate of that of `S` by the isometry of a Möbius
transformation, as for two identifications of one oriented manifold with a quotient of hyperbolic
space.

See more: standard textbooks
Convention: only the two groups are compared; the conjugating isometry preserves orientation. -/
def IsConjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (S : CompleteStructure X)
    (T : CompleteStructure Y) : Prop :=
  ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
    T.Γ = S.Γ.map (MulAut.conj (moebius g)).toMonoidHom

end CompleteStructure

end Hyperbolic

end

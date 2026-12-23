/-
Pictures of stratified polyhedra in space.
-/
import Canon.DefectTQFT.Bord.Complex
import Mathlib.Topology.Homeomorph.Defs

/-!
# Marked subsets of space

A decorated complex of dimension at most three is described by a subset of space, the mark of
each of its points and, at each point, the vectors that complete a frame of the stratum to one
of the marked stratum in space. An isomorphism of a complex onto such a picture is an isomorphism
with a complex that has this picture when it is drawn straight.

In the pictures used here the surfaces are graphs over the plane of the last two coordinates and
the lines rise or fall strictly in the last coordinate, so that orientations are given by signs.

## Main definitions

* `DefectTQFT.Mark L`: what is drawn at a point, and when a frame is positive for it.
* `DefectTQFT.cubeBoundary`, `DefectTQFT.cubeOutward`: the boundary of the unit cube.
* `DefectTQFT.StratifiedComplex.IsDrawnAs`: the complexes that a picture shows.
* `DefectTQFT.StratifiedComplex.PictureIso P S mark normal`: the isomorphisms of a complex onto a
  picture.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- The possible decorations of a point of a picture in space, an auxiliary type for drawing cubes:
the label of the stratum through the point and, for points, lines and planes, the orientation that
is prescribed or chosen for them; a fold of a plane, which only diagrams with duals have, is a point
of that surface stratum at which the plane turns back. Each of the four sets of labels can be
drawn, although the cubes of 2-morphisms and of the compositions hold no points: there the
vertices of 3-morphisms are cut out. Sources, targets and foldings are conditions on whole
diagrams rather than on one point, and are imposed by the words and the sequences that are drawn.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.30
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.39

Convention: bulk regions of a cube have its standard orientation, as on p.30, so store no sign; the sign of a point is its orientation; at a fold the orientation of the surface is that of its two sides and is not read off again. -/
inductive Mark (L : Fin 4 → Type u) : Type u where
  /-- A point of a bulk region. -/
  | bulk (u : L 3)
  /-- A point of a surface that is a graph over the plane of the last two coordinates. With the
  sign `1` the unit vectors of the last and of the middle coordinate form a positive frame. -/
  | surface (x : L 2 × ℤˣ)
  /-- A point at which a surface turns back, so that no frame is read off. -/
  | crease (x : L 2)
  /-- A point of a line, which with the sign `1` rises in the last coordinate. -/
  | line (X : L 1) (σ : ℤˣ)
  /-- A labelled point stratum with its sign. -/
  | point (P : L 0) (σ : ℤˣ)

namespace Mark

/-- The index and label of the stratum of a marked point. -/
def stratum : Mark L → Σ i, L i
  | .bulk u => ⟨3, u⟩
  | .surface x => ⟨2, x.1⟩
  | .crease x => ⟨2, x⟩
  | .line X _ => ⟨1, X⟩
  | .point P _ => ⟨0, P⟩

/-- A number of the sign of the orientation of a frame in the stratum of a marked point; it is
zero for frames of the wrong length and at creases, and the sign for the empty frame of a point. -/
def orientValue : Mark L → List (Fin 3 → ℝ) → ℝ
  | .bulk _, [a, b, c] => (Matrix.of ![a, b, c]).det
  | .surface x, [a, b] => ((x.2 : ℤ) : ℝ) * (a 2 * b 1 - a 1 * b 2)
  | .line _ σ, [a] => ((σ : ℤ) : ℝ) * a 2
  | .point _ σ, [] => ((σ : ℤ) : ℝ)
  | _, _ => 0

end Mark

/-- The outward unit normal of the unit cube at a point of its boundary; where several faces
meet, the horizontal faces and then those of the middle coordinate have priority. -/
def cubeOutward (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if q 2 = 1 then Pi.single 2 1
  else if q 2 = 0 then -Pi.single 2 1
  else if q 1 = 1 then Pi.single 1 1
  else if q 1 = 0 then -Pi.single 1 1
  else if q 0 = 1 then Pi.single 0 1
  else -Pi.single 0 1

/-- The boundary of the unit cube. -/
def cubeBoundary : Set (Fin 3 → ℝ) :=
  {q | (∀ i, q i ∈ Set.Icc 0 1) ∧ ∃ i, q i = 0 ∨ q i = 1}

namespace StratifiedComplex

variable {c : ℕ}

/-- The complex `Q`, drawn straight in space with its vertices at the points `g`, is shown by the
marks `mark` and the vectors `normal`: the mark of every point is one of the stratum of that point,
and inside a simplex that is top in its stratum the edges from the first vertex to the others,
followed by the vectors `normal`, form a frame that has for the mark the sign of the simplex. -/
def IsDrawnAs (Q : StratifiedComplex L c) (g : ℕ → Fin 3 → ℝ) (mark : (Fin 3 → ℝ) → Mark L)
    (normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)) : Prop :=
  ∀ (x : Q.Space) (q : Fin 3 → ℝ), q = ∑ v ∈ Q.vertexFinset, x.1 v • g v →
    Q.labelAt x = some (mark q).stratum ∧
      ∀ (k : ℕ) (hk : (Q.support x.1).card = k + 1), Q.IsTop (Q.support x.1) →
        0 < ((Q.orient (Q.support x.1) : ℤ) : ℝ) * (mark q).orientValue
          ((List.ofFn fun a : Fin k => g ((Q.support x.1).orderEmbOfFin hk a.succ) -
            g ((Q.support x.1).orderEmbOfFin hk 0)) ++ normal q)

/-- An isomorphism of a decorated stratified manifold, given by the complex `P` that triangulates
it, with one that is drawn in space: a homeomorphism of the realisation of `P` with the subset `S`
that is an isomorphism of `P` with a complex `Q` followed by the straight drawing of `Q`. The
strata, decorations and orientations of the drawing are those shown by the marks `mark` of the
points of `S` and the vectors `normal` there, which complete a frame of the stratum to a frame of
space for the mark.

Three-manifolds have no normal vectors, surfaces the outward one and circles one more. The spheres
and balls of the Gray category of a defect theory are given by pictures on the boundary of the unit
cube and in boxes, and so are the neighbourhoods of points and lines, the star-like discs and the
books over them.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.13
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.11
Convention: isomorphisms are piecewise linear; boundary parametrisations are no part of them and are compared where bordisms are (as in `IsBall`); the target lies in space, triangulated by `Q` and shown by marks and normal vectors; signs orient surfaces, graphs over the last two axes, by (e₃,e₂) and lines by e₃; surfaces turn at creases. So pictures are polyhedra: curved lines and surfaces are drawn as broken ones. -/
structure PictureIso (P : StratifiedComplex L c) (S : Set (Fin 3 → ℝ))
    (mark : (Fin 3 → ℝ) → Mark L) (normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)) where
  /-- The homeomorphism with the subset of space. -/
  toHomeomorph : P.Space ≃ₜ S
  exists_iso : ∃ (Q : StratifiedComplex L c) (g : ℕ → Fin 3 → ℝ) (e : P.Iso Q),
    Q.IsDrawnAs g mark normal ∧
      ∀ x, (toHomeomorph x).1 = ∑ v ∈ Q.vertexFinset, (e.toHomeomorph x).1 v • g v

end StratifiedComplex

end DefectTQFT

end

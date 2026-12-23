/-
The spheres around points of theories with surface defects and their punctures.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.Punctured
import Canon.FurtherNotions.RTDefect.LineMultimodule
import Mathlib.Data.List.Cycle

/-!
# Decorated spheres with punctures

The sphere of regions, walls and lines around a point becomes a sphere with punctures at the points
of the lines and at some points of the walls.  At the punctures there are objects of the product of
the regions: the multimodules of the lines and the algebras of the walls.

## Main definitions

* `DefectTQFT.RTDefect.defectSpheres P E`: the classes of spheres around points.
* `DefectTQFT.RTDefect.IsPuncture S τ p X v ε ends`: the punctures of the surface `R(S, τ)`.
* `DefectTQFT.RTDefect.StrandLabel.obj X`: the objects at the punctures.
* `DefectTQFT.RTDefect.SphereDrawing P E`: the surfaces `R(S, τ)` of these spheres.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Strands

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The crossing at which a strand of `A` moves to the right past `X`, behind it or in front of it:
a braiding `β_ Y Z` carries `Y` in front. -/
def strandCrossing (behind : Bool) (A X : B) : A ⊗ X ⟶ X ⊗ A :=
  if behind then (β_ X A).inv else (β_ A X).hom

/-- The action of the algebra of a wall on itself at one of the two ends of the wall at a point of
it: multiplication from the left at the positive end and from the right at the negative one, which
the strand reaches behind the algebra at the first end, after a turn back, and in front of it at the
second. -/
def regularAct (θ : 𝟭 B ≅ 𝟭 B) (first : Bool) (sign : ℤˣ) (A : Mon B) : A.X ⊗ A.X ⟶ A.X :=
  if sign = 1 then μ
  else (if first then θ.inv.app A.X else 𝟙 A.X) ▷ A.X ≫ strandCrossing first A.X A.X ≫ μ

end Strands

section Combinatorics

variable {L : Fin 4 → Type u} (S : StratifiedComplex L 1)

/-- The edge between `v` and `u` points to `v`. -/
def IsInward (v u : ℕ) : Prop :=
  S.orient {v, u} = shuffleSign {u} {v}

/-- `u` and `w` are joined by an edge in a wall. -/
def IsWallEdge (u w : ℕ) : Prop :=
  u ≠ w ∧ ∃ c, S.label {u, w} = some ⟨2, c⟩

/-- `l` lists neighbours of `v` in their order around it, the positive one if `ε` is `1`, among
them all that an edge in a wall joins to `v`. -/
def IsAround (v : ℕ) (ε : ℤˣ) (l : List ℕ) : Prop :=
  (∀ u, IsWallEdge S v u → u ∈ l) ∧ ∃ star : List ℕ, l.Sublist star ∧ star.Nodup ∧
    (∀ u, u ∈ star ↔ u ≠ v ∧ {v, u} ∈ S.faces) ∧
    Cycle.Chain (fun u w => {v, u, w} ∈ S.faces ∧
      S.orient {v, u, w} * shuffleSign {v} {u} * shuffleSign {v, u} {w} = ε) star

/-- A piece of wall: a path of edges in walls that never turns back, with marks exactly at its two
ends, which may be the same mark. -/
def IsPiece (marks : Set ℕ) (l : List ℕ) : Prop :=
  l.IsChain (IsWallEdge S) ∧ (∀ u w, ¬ [u, w, u] <:+: l) ∧
    ∀ i (h : i < l.length), l[i] ∈ marks ↔ i = 0 ∨ i + 1 = l.length

end Combinatorics

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The labels of regions, walls and lines alone. -/
abbrev HigherLabel : Fin 4 → Type (v + 1) :=
  rtLabels P E PEmpty.{v + 2}

/-- The spheres of the labels of regions, walls and lines. -/
abbrev higherAdjacency : ∀ i : Fin 3, HigherLabel P E i.castSucc → ℤˣ →
    StratifiedComplex.Class (HigherLabel P E) (i + 1) :=
  rtAdjacency P E fun x => x.elim

/-- The classes of decorated spheres that may surround a point: exactly the classes of decorated
bordisms `∅ → ∅` with smooth strata whose underlying manifold is the sphere
(`DefectTQFT.RTDefect.existsUnique_equiv_defectSpheres`), each given by the complexes that
triangulate its bordisms. Their strata of dimension two, one and zero are regions, walls and points
of lines, each of the latter two with the neighbourhood that its label prescribes. In the category
of defect bordisms of regions, walls and lines they are the classes of those objects whose
underlying surface is a sphere (`DefectTQFT.RTDefect.mem_defectSpheres_iff`); beside a wall are its
source and its target, and the walls that end at a point of a line are those of the line
(`DefectTQFT.RTDefect.label_incident_of_mem_defectSpheres`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.13
See more: crs-orbifolds-reshetikhin-turaev p.12
Convention: classes of triangulated complexes up to piecewise linear homeomorphism, as for defect data; the labels are those of `WallLabel` and `LineLabel`: regions from a family, algebras in C⊠D^rev as the result states (CRS's A in one C as A⊠1). -/
def defectSpheres : Set (StratifiedComplex.Class (rtLabels P E PEmpty.{v + 2}) 1) :=
  {c | ∃ S, StratifiedComplex.Class.mk S = c ∧
    StratifiedComplex.IsDefectSphere (higherAdjacency P E) (i := 0) S}

/-- What labels the strand that ends at a puncture of a surface with the regions `I`: a line, or a
wall, with the sign `1` if the tangent vector is its normal and `-1` if it points against it. -/
abbrev StrandLabel (I : Finset ι) : Type (v + 1) :=
  {x : LineLabel P E // loopRegions x.region ⊆ I} ⊕ WallAmong P I × ℤˣ

variable {P E}

/-- The walls at a strand in their order from the tangent vector on, with their signs.  At a point
of a wall they are its two ends. -/
def StrandLabel.walls {I : Finset ι} : StrandLabel P E I → List (WallLabel P × ℤˣ)
  | .inl x => List.ofFn fun i => ((x.1.wall i).1, x.1.sign i)
  | .inr (w, s) => [(w.1, -s), (w.1, s)]

/-- `p` is a puncture of the surface `R(S, τ)` and decorated with the triple `(X, v, ε)`.

The punctures are the points of lines on `S` and the oriented points `τ` chosen on its walls
(`FurtherNotions.RTDefect.exists_isPuncture_iff`, where no triangle at `p` has two edges on walls).  At
a line `X` is its multimodule and at a wall its algebra, among regions `I` that contain those of
`S`. The next vertex `v` stands for a tangent vector, which points into a region, and `ε` is the
orientation of `p`.  From `v` on, the walls of `X` are met at `p` in their order, on the edges to
the vertices `ends`.

See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: v is given, up to turns across no wall, by the walls from it on, in order, which the source's ribbons use; v is either normal of a wall; several categories, so X, which the label stands for, is an object of their product (`StrandLabel.obj`); A ≅ A* by symmetry. -/
structure IsPuncture {I : Finset ι} (S : StratifiedComplex (HigherLabel P E) 1) (τ : Set (ℕ × ℤˣ))
    (p : ℕ) (X : StrandLabel P E I) (v : ℕ) (ε : ℤˣ) (ends : List ℕ) : Prop where
  /-- The point is a point of the line with its orientation, or one of the points of the wall. -/
  label_point : match X with
    | .inl x => S.label {p} = some ⟨1, x.1⟩ ∧ S.orient {p} = ε
    | .inr w => S.label {p} = some ⟨2, w.1.1⟩ ∧ (p, ε) ∈ τ
  /-- The tangent vector points into a region. -/
  exists_region : ∃ c, S.label {p, v} = some ⟨3, c⟩
  /-- From the tangent vector on, the walls are met in this order. -/
  isAround : IsAround S p ε (v :: ends)
  /-- They are the walls of `X`, and their signs say whether they run into the point. -/
  label_ends : List.Forall₂ (fun u w => S.label {p, u} = some ⟨2, w.1⟩ ∧
    (IsInward S p u ↔ w.2 = ε)) ends X.walls

variable (E) in
/-- The algebra of a wall in the product of the regions. -/
abbrev WallAmong.mon {I : Finset ι} (w : WallAmong P I) : Mon (regionProduct E I).carrier :=
  (wallFunctor P E I w.2.1 w.2.2).mapMon.obj ⟨w.1.surface.obj⟩

/-- The object `X` of a strand, which decorates the puncture where the strand ends: the multimodule
of a line or the algebra of a wall.  The algebra `Y ⊠ Z` of a wall is `Y ⊗ Z` in the product of the
regions (`DefectTQFT.RTDefect.StrandLabel.nonempty_obj_wall_iso`).

See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: the source has one category, of which X is an object; here X is an object of the product of the categories of the regions on the surface: the multimodule M of a line, or for a wall the image of its algebra A under the functor from C⊠D^rev that carries X⊠Y to X⊗Y. -/
def StrandLabel.obj {I : Finset ι} : StrandLabel P E I → (regionProduct E I).carrier
  | .inl x => (FurtherNotions.RTDefect.lineMultimodule x.1 x.2).1.1
  | .inr w => (w.1.mon E).X

variable (P E)

/-- The surface `R(S, τ)` of a decorated sphere `S`: this sphere with its punctures, which are the
points of its lines and the oriented points `τ` chosen on its walls
(`DefectTQFT.RTDefect.SphereDrawing.exists_realise`).  Conversely, every decorated sphere with
oriented points `τ` on its walls has such a surface with exactly these punctures
(`Supplements.exists_sphereDrawing`).  Every wall is divided into open intervals between
punctures, and every puncture is decorated with a triple `(X, v, ε)`.  The space of labels of a
point does not depend on the surface chosen for the sphere around it
(`DefectTQFT.RTDefect.PointLabel.exists_equiv`).

See more: cmrss-reshetikhin-turaev-tqfts p.14
See more: cmrss-reshetikhin-turaev-tqfts p.16
See more: bakalov-kirillov-lego-teichmuller-game p.4
Convention: of the surfaces Σ only the spheres around points; triangulated, so v is the direction of an edge; the n negative punctures and the m positive ones are listed as X₁, …, Xₙ and Y₁, …, Yₘ; several categories, so the objects lie in the product of those of the regions on S; A ≅ A* by symmetry. -/
structure SphereDrawing where
  /-- The decorated sphere, oriented as the sphere around a positive point. -/
  sphere : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1
  /-- It is a sphere that may surround a point. -/
  mem_defectSpheres : StratifiedComplex.Class.mk sphere ∈ defectSpheres P E
  /-- The regions on the sphere. -/
  regions : Finset ι
  mem_regions : ∀ i, i ∈ regions ↔ ∃ s, sphere.label s = some ⟨3, i⟩
  /-- The punctures: the negative ones and the positive ones. -/
  marks : Bool → List ℕ
  nodup_marks : (marks false ++ marks true).Nodup
  /-- All points of lines are punctures, with their orientations. -/
  mem_marks : ∀ v x, sphere.label {v} = some ⟨1, x⟩ → v ∈ marks (decide (sphere.orient {v} = 1))
  /-- From every edge in a wall one comes to a puncture along the wall. -/
  exists_mark : ∀ u w, IsWallEdge sphere u w →
    ∃ p b, p ∈ marks b ∧ Relation.ReflTransGen (IsWallEdge sphere) u p
  /-- The line or wall at every puncture. -/
  strand : ∀ b, Fin (marks b).length → StrandLabel P E regions
  /-- The next vertex in the direction of the tangent vector. -/
  tangent : ∀ b, Fin (marks b).length → ℕ
  /-- The next vertices in the walls around every puncture, from the tangent vector on. -/
  around : ∀ b, Fin (marks b).length → List ℕ
  isPuncture : ∀ b i, IsPuncture sphere {q | q.1 ∈ marks (decide (q.2 = 1))} (marks b)[i]
    (strand b i) (tangent b i) (if b then 1 else -1) (around b i)
  /-- The surface with the punctures, an object of the category of ribbon bordisms coloured by the
  product of the regions. -/
  surface : DGGPR.DecoratedSurface (regionProduct E regions).carrier
  isPunctured : Supplements.IsPunctured surface sphere
    (Set.range fun q : Σ b, Fin (marks b).length =>
      ((marks q.1)[q.2], (strand q.1 q.2).obj, tangent q.1 q.2, q.1))

variable {P E}

/-- The walls at a strand with their signs and the actions of their algebras on its object.  The
algebra of a wall multiplies itself from both sides. -/
def StrandLabel.actions {I : Finset ι} : ∀ X : StrandLabel P E I,
    List (Σ w : WallAmong P I, ℤˣ × ((w.mon E).X ⊗ X.obj ⟶ X.obj))
  | .inl x => List.ofFn fun i => ⟨⟨(x.1.wall i).1, x.2 (x.1.wall i).2.1, x.2 (x.1.wall i).2.2⟩,
      x.1.sign i, (FurtherNotions.RTDefect.lineMultimodule x.1 x.2).1.2 i⟩
  | .inr w =>
    [⟨w.1, -w.2, regularAct (regionProduct E I).twist true (-w.2) _⟩,
      ⟨w.1, w.2, regularAct (regionProduct E I).twist false w.2 _⟩]

end DefectTQFT.RTDefect

end

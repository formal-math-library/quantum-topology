/-
Manifolds with corners as higher morphisms, with their sources and targets.
-/
import Canon.Manifold.OrientedManifold
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.SpinBoundary
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.CompactOpen

/-!
# Manifolds with corners as higher morphisms

In the cobordism `n`-category described by Baez and Dolan an object is a `0`-manifold and a
`k`-morphism is a `k`-manifold with corners from one `(k - 1)`-morphism to another, these two
having the same source and the same target. The definition is by recursion on `k`. Two parallel
`(k - 1)`-morphisms `S`, `T` determine the space to be filled: `S` at the bottom, `T` at the top,
and between them the product of a segment with their common boundary. A `k`-morphism from `S` to
`T` is a compact oriented `k`-manifold with corners whose boundary is this space.

The boundary spaces are not manifolds. Each carries instead the list of the manifolds with
corners of which it is made, so that a filling can ask smoothness and the induced orientation on
every one of them.

## Main definitions

* `Bordism.CornerPiece`, `Bordism.GluedSpace`: an oriented manifold with corners of any
  model, and a space glued from such pieces.
* `Bordism.CornerFilling k B`: a compact oriented `k`-manifold with corners with boundary `B`.
* `Bordism.CornerFrame k`: the possible boundaries of a `k`-morphism, by recursion on `k`.
* `Bordism.CornerMorphism n k`: the `k`-morphisms, for `k ≤ n`, with
  `Bordism.CornerMorphism.source` and `Bordism.CornerMorphism.target`.
* `Bordism.CornerMorphism.IsComposite`: composition by gluing along the common morphism.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Bordism

/-- A finite-dimensional model with corners together with an oriented manifold over it, so that
pieces of different models can stand in one list: the boundary of a corner morphism is made of
quadrant manifolds and of products of segments with them.

See more: standard textbooks -/
structure CornerPiece where
  /-- The model vector space. -/
  vectorSpace : Type
  [normedAddCommGroup : NormedAddCommGroup vectorSpace]
  [normedSpace : NormedSpace ℝ vectorSpace]
  [finiteDimensional : FiniteDimensional ℝ vectorSpace]
  /-- The model space. -/
  model : Type
  [modelTopology : TopologicalSpace model]
  /-- The model with corners. -/
  modelWithCorners : ModelWithCorners ℝ vectorSpace model
  /-- The oriented manifold over the model. -/
  manifold : Manifold.OrientedManifold.{0} modelWithCorners

instance (P : CornerPiece) : NormedAddCommGroup P.vectorSpace := P.normedAddCommGroup
instance (P : CornerPiece) : NormedSpace ℝ P.vectorSpace := P.normedSpace
instance (P : CornerPiece) : FiniteDimensional ℝ P.vectorSpace := P.finiteDimensional
instance (P : CornerPiece) : TopologicalSpace P.model := P.modelTopology

/-- The points of a piece. -/
abbrev CornerPiece.carrier (P : CornerPiece) : Type :=
  P.manifold.carrier

/-- The orientation of a piece. -/
abbrev CornerPiece.orientation (P : CornerPiece) :
    Manifold.Orientation P.modelWithCorners P.carrier :=
  P.manifold.orientation

/-- A space glued from pieces: oriented manifolds with corners with maps to the space whose images
cover it, the topology being the glued one, in which a set is open exactly when its preimage in
every piece is open. Points of one piece may be glued to each other, as the two ends of a segment
are in a circle. The boundaries of corner morphisms are presented in this way.

See more: standard textbooks
Convention: an auxiliary presentation of a space, wider than the boundaries of morphisms: maps of pieces need not be injective, pieces may have any dimension and number, seams carry no law; the boundary of a morphism is `CornerFrame.boundary`, and a filling restricts which spaces occur as boundaries. -/
structure GluedSpace where
  /-- The space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  /-- The names of the pieces. -/
  index : Type
  /-- The pieces. -/
  piece : index → CornerPiece
  /-- The maps of the pieces to the space. -/
  incl : ∀ i, (piece i).carrier → carrier
  /-- The pieces are mapped continuously. -/
  continuous_incl : ∀ i, Continuous (incl i)
  /-- The pieces cover the space. -/
  exists_incl_eq : ∀ p, ∃ i x, incl i x = p
  /-- The space is glued from the pieces: a set with open preimages in all pieces is open. -/
  isOpen_of_isOpen_preimage : ∀ U : Set carrier, (∀ i, IsOpen (incl i ⁻¹' U)) → IsOpen U

instance (B : GluedSpace) : TopologicalSpace B.carrier := B.topologicalSpace

/-- The empty space, with no pieces: the boundary of a `0`-manifold. -/
def GluedSpace.empty : GluedSpace where
  carrier := PEmpty
  index := PEmpty
  piece := PEmpty.elim
  incl i := i.elim
  continuous_incl i := i.elim
  exists_incl_eq p := p.elim
  isOpen_of_isOpen_preimage U _ := isOpen_discrete U

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- The orientation `o` of `M` at `x` is the one that `o'` induces through the map `j` of `M` to
the boundary of `W`, outward normal first. -/
def InducesAt (o : Manifold.Orientation I M) (j : M → W) (o' : Manifold.Orientation J W)
    (x : M) : Prop :=
  ∃ h : finrank ℝ E + 1 = finrank ℝ E',
    ∀ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
      (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (j x))),
      Manifold.IsOutwardPointing J (j x) (c (Fin.cast h 0)) →
        (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I J j x (b i)) →
          (b.orientation = o.toFun x ↔ c.orientation = o'.toFun (j x))

/-- The tangent vector `v` of `M` at `x` points into `M` or along its boundary: in the chart at
`x`, a short step in its direction stays in the model. -/
def IsInwardAt (I : ModelWithCorners ℝ E H) (x : M) (v : TangentSpace I x) : Prop :=
  ∃ t : ℝ, 0 < t ∧ extChartAt I x x + t • @id E v ∈ range I

/-- A compact oriented smooth `k`-manifold with corners whose boundary is the glued space `B`, with
its corners where the pieces of `B` have their boundaries and corners. The identification of `B`
with the boundary is a homeomorphism which is a smooth immersion on every piece, carries at the
interior points of a piece its orientation to the boundary orientation, and under which a tangent
vector of a piece points into the piece exactly when it points into the manifold.

It is the manifold of a `k`-morphism, without the source and the target: in
`Bordism.CornerMorphism`, which has them, `B` is glued from the source, the target and the product
of a segment with their common boundary.

See more: standard textbooks
Convention: a manifold with corners with prescribed boundary `B`, where manifolds with corners are on quadrants, compact, Hausdorff and oriented, the boundary is oriented outward normal first, and each piece of `B` is a face; any `B` and `k` are allowed. -/
structure CornerFilling (k : ℕ) (B : GluedSpace) where
  /-- The points of the manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanQuadrant k) carrier]
  [isManifold : IsManifold (modelWithCornersEuclideanQuadrant k) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The orientation of the manifold. -/
  orientation : Manifold.Orientation (modelWithCornersEuclideanQuadrant k) carrier
  /-- The identification of `B` with the boundary. -/
  boundaryMap : B.carrier → carrier
  /-- The identification is an embedding. -/
  isEmbedding_boundaryMap : Topology.IsEmbedding boundaryMap
  /-- The image of `B` is the whole boundary. -/
  range_boundaryMap : range boundaryMap = (modelWithCornersEuclideanQuadrant k).boundary carrier
  /-- The identification is smooth on every piece. -/
  contMDiff_boundaryMap : ∀ i, ContMDiff (B.piece i).modelWithCorners
    (modelWithCornersEuclideanQuadrant k) ∞ (boundaryMap ∘ B.incl i)
  /-- The identification is an immersion on every piece. -/
  injective_mfderiv_boundaryMap : ∀ i x, Function.Injective (mfderiv (B.piece i).modelWithCorners
    (modelWithCornersEuclideanQuadrant k) (boundaryMap ∘ B.incl i) x)
  /-- The pieces carry the boundary orientation. -/
  inducesAt_boundaryMap : ∀ i x, (B.piece i).modelWithCorners.IsInteriorPoint x →
    InducesAt (B.piece i).orientation (boundaryMap ∘ B.incl i) orientation x
  /-- Each piece is a face: it ends only at corners. -/
  isInwardAt_boundaryMap_iff : ∀ i x (v : TangentSpace (B.piece i).modelWithCorners x),
    IsInwardAt (B.piece i).modelWithCorners x v ↔
      IsInwardAt (modelWithCornersEuclideanQuadrant k) ((boundaryMap ∘ B.incl i) x)
        (mfderiv (B.piece i).modelWithCorners (modelWithCornersEuclideanQuadrant k)
          (boundaryMap ∘ B.incl i) x v)

instance {k : ℕ} {B : GluedSpace} (S : CornerFilling k B) : TopologicalSpace S.carrier :=
  S.topologicalSpace

instance {k : ℕ} {B : GluedSpace} (S : CornerFilling k B) :
    ChartedSpace (EuclideanQuadrant k) S.carrier :=
  S.chartedSpace

instance {k : ℕ} {B : GluedSpace} (S : CornerFilling k B) :
    IsManifold (modelWithCornersEuclideanQuadrant k) ∞ S.carrier :=
  S.isManifold

instance {k : ℕ} {B : GluedSpace} (S : CornerFilling k B) : CompactSpace S.carrier :=
  S.compactSpace

instance {k : ℕ} {B : GluedSpace} (S : CornerFilling k B) : T2Space S.carrier :=
  S.t2Space

/-- A filling as a piece of a boundary, with its orientation or, for `positive = false`, with the
opposite one. -/
def CornerFilling.toPiece {k : ℕ} {B : GluedSpace} (S : CornerFilling k B) (positive : Bool) :
    CornerPiece where
  vectorSpace := EuclideanSpace ℝ (Fin k)
  model := EuclideanQuadrant k
  modelWithCorners := modelWithCornersEuclideanQuadrant k
  manifold :=
    { carrier := S.carrier
      secondCountableTopology :=
        haveI : SecondCountableTopology (EuclideanQuadrant k) :=
          inferInstanceAs (SecondCountableTopology { x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i })
        ChartedSpace.secondCountable_of_sigmaCompact (EuclideanQuadrant k) S.carrier
      orientation := bif positive then S.orientation else -S.orientation }

/-- The product of the segment with a piece, segment first, with the opposite of the product
orientation. -/
def CornerPiece.side (P : CornerPiece) : CornerPiece where
  vectorSpace := EuclideanSpace ℝ (Fin 1) × P.vectorSpace
  model := ModelProd (EuclideanHalfSpace 1) P.model
  modelWithCorners := (𝓡∂ 1).prod P.modelWithCorners
  manifold :=
    { carrier := Icc (0 : ℝ) 1 × P.carrier
      orientation := -(Manifold.Orientation.icc 0 1).prod P.orientation }

namespace GluedSpace

variable {k : ℕ} {B : GluedSpace} (S T : CornerFilling k B)

/-- The identifications in the boundary between `S` and `T`: the two ends of the segment times
`B` are the boundaries of `S` and of `T`. -/
def DoubleRel (p q : (S.carrier ⊕ T.carrier) ⊕ Icc (0 : ℝ) 1 × B.carrier) : Prop :=
  ∃ x : B.carrier, (p = .inr (0, x) ∧ q = .inl (.inl (S.boundaryMap x))) ∨
    (p = .inr (1, x) ∧ q = .inl (.inr (T.boundaryMap x)))

/-- The boundary of a morphism from `S` to `T`: the source `S` with its orientation reversed,
the target `T`, and the segment times their common boundary `B` between them. -/
def double : GluedSpace where
  carrier := Quot (DoubleRel S T)
  index := Bool ⊕ B.index
  piece
    | .inl false => S.toPiece false
    | .inl true => T.toPiece true
    | .inr i => (B.piece i).side
  incl
    | .inl false => fun x => Quot.mk _ (.inl (.inl x))
    | .inl true => fun x => Quot.mk _ (.inl (.inr x))
    | .inr i => fun p => Quot.mk _ (.inr (p.1, B.incl i p.2))
  continuous_incl
    | .inl false => continuous_quot_mk.comp (continuous_inl.comp continuous_inl)
    | .inl true => continuous_quot_mk.comp (continuous_inl.comp continuous_inr)
    | .inr i => continuous_quot_mk.comp
        (continuous_inr.comp (continuous_fst.prodMk ((B.continuous_incl i).comp continuous_snd)))
  exists_incl_eq p := by
    induction p using Quot.ind with
    | _ a =>
      rcases a with (x | x) | ⟨t, x⟩
      · exact ⟨.inl false, x, rfl⟩
      · exact ⟨.inl true, x, rfl⟩
      · obtain ⟨i, y, rfl⟩ := B.exists_incl_eq x
        exact ⟨.inr i, (t, y), rfl⟩
  isOpen_of_isOpen_preimage U hU := by
    refine isQuotientMap_quot_mk.isOpen_preimage.1
      (isOpen_sum_iff.2 ⟨isOpen_sum_iff.2 ⟨hU (.inl false), hU (.inl true)⟩, ?_⟩)
    -- in the segment times `B` openness is tested on the segment times the pieces
    let W : Set (Icc (0 : ℝ) 1 × B.carrier) :=
      Sum.inr ⁻¹' (Quot.mk (DoubleRel S T) ⁻¹' U)
    let q : (Σ i, (B.piece i).carrier) → B.carrier := fun x => B.incl x.1 x.2
    have hq : Topology.IsQuotientMap q :=
      ⟨.of_isOpen_preimage_iff_isOpen fun V => ⟨fun h => B.isOpen_of_isOpen_preimage V
          fun i => isOpen_sigma_iff.1 h i,
        (continuous_sigma B.continuous_incl).isOpen_preimage V⟩,
      fun p => let ⟨i, x, h⟩ := B.exists_incl_eq p; ⟨⟨i, x⟩, h⟩⟩
    have hg : Continuous ((fun p => p ∈ W) ∘
        fun p : Icc (0 : ℝ) 1 × Σ i, (B.piece i).carrier => (p.1, q p.2)) := by
      refine continuous_Prop.2 (((Homeomorph.prodComm _ _).trans
        Homeomorph.sigmaProdDistrib).symm.isOpen_preimage.1 (isOpen_sigma_iff.2 fun i => ?_))
      exact (hU (.inr i)).preimage continuous_swap
    exact continuous_Prop.1 (hq.continuous_lift_prod_right (g := fun p => p ∈ W) hg)

/-- A point of the source, in the boundary between `S` and `T`. -/
def bottomPoint (x : S.carrier) : (double S T).carrier :=
  Quot.mk _ (.inl (.inl x))

/-- A point of the target, in the boundary between `S` and `T`. -/
def topPoint (x : T.carrier) : (double S T).carrier :=
  Quot.mk _ (.inl (.inr x))

/-- A point of the sides, in the boundary between `S` and `T`. -/
def sidePoint (t : Icc (0 : ℝ) 1) (x : B.carrier) : (double S T).carrier :=
  Quot.mk _ (.inr (t, x))

end GluedSpace

/-- The possible boundaries of the `k`-morphisms, each with its space: nothing for `k = 0`, and
for `k + 1` a pair of `k`-morphisms with the same boundary. -/
def cornerStage : ℕ → Σ F : Type 1, F → GluedSpace
  | 0 => ⟨PUnit, fun _ => GluedSpace.empty⟩
  | k + 1 =>
    ⟨Σ F : (cornerStage k).1,
        CornerFilling k ((cornerStage k).2 F) × CornerFilling k ((cornerStage k).2 F),
      fun G => GluedSpace.double G.2.1 G.2.2⟩

/-- The source and target data of a `k`-morphism: nothing for `k = 0`, two parallel
`(k - 1)`-morphisms for `k ≥ 1`. -/
def CornerFrame (k : ℕ) : Type 1 :=
  (cornerStage k).1

/-- The boundary that a frame prescribes. -/
def CornerFrame.boundary {k : ℕ} (F : CornerFrame k) : GluedSpace :=
  (cornerStage k).2 F

/-- A `k`-morphism of the cobordism `n`-category, for `k ≤ n`. An object (`k = 0`) is a compact
oriented `0`-manifold. For `k ≥ 1` a morphism has a source and a target, two `(k - 1)`-morphisms
with the same source and the same target, and is a compact oriented smooth `k`-manifold with
corners whose boundary is made of the source with the opposite orientation, the target, and,
between them, a segment times the boundary they share. Thus a `1`-morphism is a `1`-manifold
with boundary between its two `0`-manifolds, and a `2`-morphism is a surface with corners between
two `1`-manifolds with the same ends.

See more: baez-dolan-higher-dimensional-algebra-tqft p.9
See more: baez-dolan-higher-dimensional-algebra-tqft p.22
See more: baez-dolan-higher-dimensional-algebra-tqft p.9
Convention: the source leaves the class of manifolds with corners open; here they are modelled on quadrants, compact, Hausdorff and oriented (p. 22 asks for orientations), the common boundary of source and target is carried by a product with a segment, and the boundary is oriented outward normal first. -/
structure CornerMorphism (n k : ℕ) where
  /-- The degree of a morphism is at most the dimension of the category. -/
  le : k ≤ n
  /-- The source and the target. -/
  frame : CornerFrame k
  /-- The manifold with corners. -/
  filling : CornerFilling k frame.boundary

namespace CornerMorphism

variable {n k : ℕ}

/-- The source of a morphism. -/
def source (X : CornerMorphism n (k + 1)) : CornerMorphism n k :=
  ⟨Nat.le_of_succ_le X.le, X.frame.1, X.frame.2.1⟩

/-- The target of a morphism. -/
def target (X : CornerMorphism n (k + 1)) : CornerMorphism n k :=
  ⟨Nat.le_of_succ_le X.le, X.frame.1, X.frame.2.2⟩

end CornerMorphism

open GluedSpace in
/-- The filling `h` from `S` to `T` is glued from `f` from `S` to `M` and `g` from `M` to `T`:
two orientation-preserving smooth embeddings cover it, meet exactly in the copy of `M`, and
carry the source of `f`, the target of `g` and the two sides, run at double speed, to the
source, the target and the sides of `h`. -/
def CornerFilling.IsGlued {k : ℕ} {B : GluedSpace} {S M T : CornerFilling k B}
    (f : CornerFilling (k + 1) (double S M)) (g : CornerFilling (k + 1) (double M T))
    (h : CornerFilling (k + 1) (double S T)) : Prop :=
  ∃ (a : f.carrier → h.carrier) (b : g.carrier → h.carrier),
    ContMDiff (modelWithCornersEuclideanQuadrant (k + 1))
        (modelWithCornersEuclideanQuadrant (k + 1)) ∞ a ∧
      ContMDiff (modelWithCornersEuclideanQuadrant (k + 1))
        (modelWithCornersEuclideanQuadrant (k + 1)) ∞ b ∧
      Topology.IsEmbedding a ∧ Topology.IsEmbedding b ∧
      f.orientation.Preserves h.orientation a ∧ g.orientation.Preserves h.orientation b ∧
      range a ∪ range b = univ ∧
      (∀ p q, a p = b q ↔ ∃ x,
        p = f.boundaryMap (topPoint S M x) ∧ q = g.boundaryMap (bottomPoint M T x)) ∧
      (∀ x, a (f.boundaryMap (bottomPoint S M x)) = h.boundaryMap (bottomPoint S T x)) ∧
      (∀ x, b (g.boundaryMap (topPoint M T x)) = h.boundaryMap (topPoint S T x)) ∧
      ∀ (s t : Icc (0 : ℝ) 1) (x : B.carrier),
        ((t : ℝ) = s / 2 → a (f.boundaryMap (sidePoint S M s x)) =
          h.boundaryMap (sidePoint S T t x)) ∧
        ((t : ℝ) = (1 + s) / 2 → b (g.boundaryMap (sidePoint M T s x)) =
          h.boundaryMap (sidePoint S T t x))

/-- Composition of `(k + 1)`-morphisms along their common `k`-morphism, for every `k + 1 ≤ n`:
the morphism `Z` is a composite of `X` and `Y` when the target of `X` is the source of `Y` and
`Z`, from the source of `X` to the target of `Y`, is obtained by gluing the two manifolds with
corners along that common part of their boundaries. It is a relation, since a glued smooth
structure is determined only up to diffeomorphism.

See more: baez-dolan-higher-dimensional-algebra-tqft p.9
Convention: composites are in the order first `X`, then `Y`, along the common `k`-morphism; the sides of the two parts fill the lower and the upper half of the side of the composite. -/
def CornerMorphism.IsComposite {n k : ℕ} (X Y Z : CornerMorphism n (k + 1)) : Prop :=
  ∃ (F : CornerFrame k) (S M T : CornerFilling k F.boundary)
    (f : CornerFilling (k + 1) (GluedSpace.double S M))
    (g : CornerFilling (k + 1) (GluedSpace.double M T))
    (h : CornerFilling (k + 1) (GluedSpace.double S T)),
    X = ⟨X.le, ⟨F, S, M⟩, f⟩ ∧ Y = ⟨Y.le, ⟨F, M, T⟩, g⟩ ∧ Z = ⟨Z.le, ⟨F, S, T⟩, h⟩ ∧
      CornerFilling.IsGlued f g h

end Bordism

import Canon.Geometry.Manifold.Bordism.FramedTwo
import Canon.CategoryTheory.Monoidal.Fusion.InternalHom

open Matrix unitInterval Manifold CategoryTheory
open scoped ContDiff Topology

noncomputable section

universe u v w

namespace Bordism

/-- A family of intervals in the bordism category coloured with a boundary theory: as
`OrthoFramedArcs`, but an end may also be coloured, recorded as `none`. -/
structure ColoredFramedArcs (m : Type) [Fintype m] [DecidableEq m] where
  /-- The set of intervals. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The framing along each interval. -/
  frame : ι → C(I, orthogonalGroup m ℝ)
  /-- Each end is incoming, outgoing or coloured. -/
  kind : ι → Bool → Option ArcEnd

/-- The intervals of a family of coloured arcs are finitely many. -/
instance ColoredFramedArcs.instFintype {m : Type} [Fintype m] [DecidableEq m]
    (A : ColoredFramedArcs m) : Fintype A.ι :=
  A.fintype

/-- The arc `b_+ : ∅⁰ → +`: coloured at `0`, outgoing at `1`, constantly framed. -/
def boundaryArcPos : ColoredFramedArcs (Fin 2) :=
  ⟨Unit, fun _ => rotationPath 0, fun _ b => if b then some .outgoing else none⟩

/-- The arcs `A` are a 1-morphism of `Bord^fr_{2,B}`: at each coloured end `b` of an arc `i`, `f₁`
lies along `ℝ_{-1}` and `f₂` is the inward normal (`outward i b = false`: a boundary theory
`1 → τ≤2F`) or the outward one (`true`: `τ≤2F → 1`); inward is `+d/dt` at `0`, `-d/dt` at `1`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.6, unnumbered.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
def ColoredFramedArcs.IsColoredFramed (A : ColoredFramedArcs (Fin 2))
    (outward : A.ι → Bool → Bool) : Prop :=
  ∀ i b, A.kind i b = none →
    (A.frame i (if b then 1 else 0) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
      (A.frame i (if b then 1 else 0) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        if b = outward i b then 1 else -1

/-- The strata of a 2-morphism `Y` of the framed bordism 2-category with a part of its boundary
coloured by a boundary theory, with their arrows of time and the constancy data:

* the edges and the corners of `Y`, and the coloured ones among them.  The coloured edges are a
  union of components of the edges, the coloured corners are the corners that bound them, and
  together they are a 1-manifold with these corners as its boundary;
* the arrows of time at a point that are normal to its stratum, each inward (incoming) or outward
  (outgoing): one on an uncoloured edge and at a coloured corner, two at an uncoloured corner, none
  on a coloured edge.  The arrow of an edge is constant along it, and it is the first one at the
  corners that bound it;
* a free involution of the uncoloured corners and disjoint segments in the edges, from each such
  corner to its partner, along which both arrows of the corner are constant.  The second arrow is
  normal to the segment.  The first one runs along it: it is inward at one end and outward at the
  other.

See more: standard textbooks
See more: freed-teleman-gapped-boundary-3d p.13
Convention: stated for a topological space with chosen edges and corners; `Bordism.ColoredSurface` reads them off the charts. -/
structure ColoredStrata (Y : Type*) [TopologicalSpace Y] where
  /-- The edges of `Y`. -/
  edges : Set Y
  /-- The corners of `Y`. -/
  corners : Set Y
  /-- The coloured edges. -/
  coloredEdges : Set Y
  /-- The coloured corners. -/
  coloredCorners : Set Y
  coloredEdges_subset : coloredEdges ⊆ edges
  /-- The coloured edges are a union of components of the edges. -/
  isClopen_coloredEdges : IsClopen ((↑) ⁻¹' coloredEdges : Set edges)
  /-- The coloured corners are exactly the corners bounding a coloured edge. -/
  coloredCorners_eq : coloredCorners = corners ∩ closure coloredEdges
  /-- The coloured part is a 1-manifold with boundary at each coloured corner: the corner has a
  neighbourhood in it homeomorphic to `[0, 1)`, the corner going to `0`. -/
  exists_homeomorph_Ico : ∀ y ∈ coloredCorners, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∃ e : ↥(U ∩ (coloredEdges ∪ coloredCorners)) ≃ₜ Set.Ico (0 : ℝ) 1,
      ∀ hy : y ∈ U ∩ (coloredEdges ∪ coloredCorners), (e ⟨y, hy⟩ : ℝ) = 0
  /-- The arrows of time normal to the stratum of a point, by increasing codimension: inward
  `false`, outward `true`. -/
  arrows : Y → List Bool
  arrows_interior : ∀ y ∉ edges ∪ corners, arrows y = []
  arrows_colored : ∀ y ∈ coloredEdges, arrows y = []
  length_arrows_edges : ∀ y ∈ edges \ coloredEdges, (arrows y).length = 1
  /-- A coloured corner carries one arrow of time, one fewer than the two of an uncoloured one. -/
  arrows_coloredCorners : ∀ y ∈ coloredCorners, (arrows y).length = 1
  length_arrows_corners : ∀ y ∈ corners \ coloredCorners, (arrows y).length = 2
  /-- The constancy data on the uncoloured corners: the arrow normal to a segment is constant. -/
  constancy : ConstancyData (corners \ coloredCorners) edges fun y => (arrows y).getLast?
  /-- The arrow that runs along a segment is constant: inward at one end, outward at the other. -/
  head_arrows_swap : ∀ c : ↥(corners \ coloredCorners),
    (arrows (constancy.swap c)).head? = (arrows c).head?.map not
  /-- Off the segments the arrow of an uncoloured edge is constant along it, and it is the first
  arrow at the corners that bound the edge. -/
  eventually_arrows : ∀ y ∈ edges \ coloredEdges ∪ corners,
    ∀ᶠ z in 𝓝[(edges \ coloredEdges) \ ⋃ c, Set.range (constancy.path c)] y,
      arrows z = (arrows y).take 1

/-- A 2-morphism of the framed bordism 2-category with a part of its boundary coloured by a boundary
theory: a compact smooth surface with corners `Y`, with the edges and corners that its charts give,
coloured edges and corners, arrows of time and constancy data as in `Bordism.ColoredStrata`, and a
framing `(f₁, f₂)` of the tangent bundle of `Y`.  On a coloured edge `f₁` is tangent to the edge,
and `f₂` points inward for a boundary theory `1 → F` (`outward = false`) and outward for a boundary
theory `F → 1` (`outward = true`).

See more: standard textbooks
See more: freed-teleman-gapped-boundary-3d p.13
Convention: the arrows of time are recorded as inward or outward; the source and the target, the 1-morphisms on the incoming and on the outgoing edges, are not part of the data. -/
structure ColoredSurface (outward : Bool) where
  /-- The surface `Y`. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [compact : CompactSpace carrier]
  /-- `Y` is Hausdorff, as a manifold is. -/
  [t2 : T2Space carrier]
  [charted : ChartedSpace (EuclideanQuadrant 2) carrier]
  [isManifold : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ carrier]
  /-- The strata. -/
  strata : ColoredStrata carrier
  corners_eq : strata.corners =
    {y | ∀ k, (extChartAt (modelWithCornersEuclideanQuadrant 2) y y : EuclideanSpace ℝ (Fin 2)) k = 0}
  edges_eq : strata.edges =
    {y | ∃ k, (extChartAt (modelWithCornersEuclideanQuadrant 2) y y : EuclideanSpace ℝ (Fin 2)) k = 0} \
      strata.corners
  /-- The framing `(f₁, f₂)` of `TY`, in the chart at each point. -/
  frame : Fin 2 → carrier → EuclideanSpace ℝ (Fin 2)
  continuous_frame : ∀ j, Continuous fun y =>
    (⟨y, frame j y⟩ : TangentBundle (modelWithCornersEuclideanQuadrant 2) carrier)
  linearIndependent_frame : ∀ y, LinearIndependent ℝ fun j => frame j y
  frame_colored : ∀ y ∈ strata.coloredEdges, ∃ k,
    (extChartAt (modelWithCornersEuclideanQuadrant 2) y y : EuclideanSpace ℝ (Fin 2)) k = 0 ∧
      frame 0 y k = 0 ∧
        if outward then frame 1 y k < 0
        else 0 < frame 1 y k

instance ColoredSurface.instTopologicalSpace {o : Bool} (S : ColoredSurface o) : TopologicalSpace S.carrier := S.top

instance ColoredSurface.instCompactSpace {o : Bool} (S : ColoredSurface o) : CompactSpace S.carrier := S.compact

instance ColoredSurface.instT2Space {o : Bool} (S : ColoredSurface o) : T2Space S.carrier := S.t2

instance ColoredSurface.instChartedSpace {o : Bool} (S : ColoredSurface o) : ChartedSpace (EuclideanQuadrant 2) S.carrier :=
  S.charted

instance ColoredSurface.instIsManifold {o : Bool} (S : ColoredSurface o) :
    IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ S.carrier :=
  S.isManifold

/-- The 3-framing `(f₀, f₁, f₂)` of the new picture `I × X` at a point of `X` framed by `F`, row by
row: `inl 0`, `inr 0`, `inr 1` number the frame vectors `f₀, f₁, f₂` (rows) and the directions
`0, 1, 2` (columns). `f₀` and `f₂` are the two vectors of `F`, in the directions `0` and `2` of `X`;
`f₁ = ∂_s` lies along the arrow of `I`, the direction `1`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.7, unnumbered.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
def newPictureFrame (F : orthogonalGroup (Fin 2) ℝ) : orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ :=
  ⟨(inflateFrame F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ).submatrix
      (Equiv.swap (.inl 0) (.inr 0)) (Equiv.swap (.inl 0) (.inr 0)), by
    rw [mem_orthogonalGroup_iff' _ _, transpose_submatrix, submatrix_mul_equiv,
      (mem_orthogonalGroup_iff' _ _).1 (inflateFrame F).2, submatrix_one_equiv]⟩

/-- The new picture `I × P` of an object `P`: one interval per point, 3-framed by
`newPictureFrame`, constantly along `I`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.7, unnumbered.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
def OrthoFramedPoints.newPicture (P : OrthoFramedPoints (Fin 2)) (p : P.carrier) :
    C(I, orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ) :=
  .const I (newPictureFrame (P.frame p))

/-- The new picture `I × A` of a 1-morphism `A`: the square `I × [0,1]` over each arc, framed at
`(s, t)` by `newPictureFrame` of the arc's framing at `t`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.7, unnumbered.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
def OrthoFramedArcs.newPicture (A : OrthoFramedArcs (Fin 2)) (i : A.ι) :
    C(I × I, orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ) :=
  ⟨fun q => newPictureFrame (A.frame i q.2), Continuous.subtype_mk
    ((continuous_subtype_val.comp
      ((A.inflate.frame i).continuous.comp continuous_snd)).matrix_submatrix _ _)
    fun q => (newPictureFrame (A.frame i q.2)).2⟩

/-- The quarter turn `R` of the `f₁f₂`-plane with `R f₁ = -f₂`, `R f₂ = f₁`, as the matrix acting on
frames on the left: frame vectors are rows, and its rows are the images of `f₁`, `f₂`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.7, unnumbered (three
numbered steps).
Catalogue: qt-con-algorithm-converting-the-new-picture-i-x-into-a-morphism-of. -/
def quarterTurn : orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], (mem_orthogonalGroup_iff _ _).2 (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, cons_val_one, transpose_apply, Fin.sum_univ_two,
        mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_zero, neg_neg, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, one_apply_eq, one_apply_ne])⟩

/-- Steps (1) and (3) of the algorithm on a 3-framing with the rows `(f₀, f₁, f₂)`: `k = 1` sends it
to `(f₀, -f₂, f₁)` (step 1), `k = -1` to `(f₀, f₂, -f₁)` (step 3, the inverse rotation).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.7, unnumbered (three
numbered steps).
Catalogue: qt-con-algorithm-converting-the-new-picture-i-x-into-a-morphism-of. -/
def rotateFrame (F : orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ) (k : ℤ) :
    orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ :=
  inflateFrame (quarterTurn ^ k) * F

/-- Figure 17: the 1-framed interval `∅⁰ → ∅⁰`, left end coloured by `β`, right end by `β^R`, with
the 2-framing induced by its 1-framing (`f₂ = d/dt` throughout).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §3.1, eq. (3.5), within the
proof of Lemma 3.4.
Catalogue: qt-con-dimensional-reduction. -/
def reductionArc : ColoredFramedArcs (Fin 2) := ⟨Unit, fun _ => rotationPath 0, fun _ _ => none⟩

/-- `P × L` for an object `P` of `Bord^fr_2` and `L = reductionArc`: a 1-morphism of
`Bord^fr_{3,B}`, one arc per point, 3-framed by `F_p ⊕ d/dt` (`P`'s directions first, `L` last);
the dimensional reduction is `F̲(P) := F(P × L)`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §3.1, eq. (3.5), within the
proof of Lemma 3.4.
Catalogue: qt-con-dimensional-reduction. -/
def OrthoFramedPoints.reductionProduct (P : OrthoFramedPoints (Fin 2)) :
    ColoredFramedArcs (Fin 2 ⊕ Fin 1) :=
  ⟨P.carrier, fun p => .const I ⟨fromBlocks (P.frame p) 0 0 1, (mem_orthogonalGroup_iff _ _).2 (by
    rw [fromBlocks_transpose, fromBlocks_multiply, (mem_orthogonalGroup_iff _ _).1 (P.frame p).2]
    simp only [transpose_zero, Matrix.mul_zero, add_zero, transpose_one, Matrix.mul_one,
      Matrix.zero_mul, mul_one, zero_add, fromBlocks_one])⟩, fun _ _ => none⟩

end Bordism

namespace CategoryTheory.Bicategory

/-- The tensor category `Φ := EndR(β(+))` of Definition 3.1, for `β(+) = F̃(b_+) : 1 → F(+)` a
1-morphism of a bicategory `M` (the homotopy 2-category of `C`): an algebra in `M(1, 1)` as in
eq. (2.13), the homotopy-bicategory shadow of Definition 3.1, for any `βpos`.
Not claimed: that `Φ` is an algebra object in `Cat_C`, a tensor category (p. 19); that needs the
associator of the monoidal 2-category `ΩC`, which is not built here.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition 3.1.
Catalogue: qt-def-the-tensor-category. -/
abbrev boundaryTensorCategory {M : Type u} [Bicategory.{w, v} M] {one Fpos : M}
    (βpos : one ⟶ Fpos) [(postcomp one βpos).IsLeftAdjoint] : Mon (one ⟶ one) :=
  rightInternalEnd βpos

end CategoryTheory.Bicategory

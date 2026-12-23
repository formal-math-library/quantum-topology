import Canon.Bordism.Higher.ChiralValue
import Canon.Bordism.Higher.FramedPoint
import Canon.FactorizationHomology.ChiralHomology.Sanity
import Canon.FactorizationHomology.IteratedAlgebra.Sanity
import Canon.FactorizationHomology.FramedPiece.Sanity
import Canon.FactorizationHomology.Models.CubeMonoidColimit
import Canon.FactorizationHomology.Models.CubeMonoidComposite
import Canon.FactorizationHomology.Models.CubeMonoidGrid
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.CirclePieces
import Canon.Lemmas.Bordism.Higher.DiskProduct
import Canon.Lemmas.Bordism.Higher.DiskProductExamples
import Canon.Lemmas.Bordism.Higher.PointPieces
import Canon.Lemmas.FactorizationHomology.FramingGraph
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.TruthValuesComposite
import Canon.Lemmas.InfinityCat.TruthValuesConstAlg

/-!
# Tests for the chiral homology of the pieces of a framed bordism

## The pieces of a framed bordism

* `leftEnd_point`, `rightEnd_point`, `mem_pieceGraph_point_iff`: the interval of the point is
  `[0, 1]`, and its part over a set `B` is the part of `ℝ^n` with its standard framing over
  the intersection of `B` with the open unit cube.
* `mem_support_pieceGraph_iff`, `mem_support_pieceGraph_univ_iff`: the manifold of the part of
  a bordism over `B` consists of the points of the manifold of the bordism over `B`.
* `index_pieces_map`, `pieces_comp_indexFunctor`, `pieces_map_eq_inr`: the family of the
  pieces for a grid is indexed by the cells of the grid, and a morphism of grids gives the
  inclusions of the pieces in the pieces of the covering cells.

## Products with disks

* `isProductWithDisk_self`, `isProductWithDisk_point`, `IsProductWithDisk.mono`: every bordism
  is the product of itself with the disk of dimension zero, and the point is the product of a
  point with the open cube of every dimension.
* `mem_support_pieceGraph_iff_of_isProductWithDisk`: in a product with a disk the manifold of
  a piece depends on the disk coordinates only through membership in the box.
* `isProductWithDisk_iff_exists_image2`: that `M` has the coordinate `0` in the directions of the
  disk is no condition on the bordism.
* `crossSection_eq`: the manifold `M` is determined by the product `M × D`.
* `not_isProductWithDisk_tiltedPiece`, `not_isProductWithDisk_idPoint`: a tilted line over one
  interval, and the identity of the point with its two intervals, are no products of a manifold
  of dimension zero with an interval.
* `isChiralHomologyBimodule_productWithDisk`: these examples, with the fact that chiral
  homology is formed only of products with disks of dimension at most `n`.

## Algebras that are chiral homology as bimodules

* `isChiralHomologyFunctor_and_isDeltaAlg_of_isChiralHomologyBimodule`,
  `comp_eq_nerveMap_cells_of_isChiralHomologyBimodule`: the map on framed manifolds is
  topological chiral homology, and the algebra lies over the maps of cells.
* `areNaturallyEquivalentOver_edge_of_isChiralHomologyBimodule`: for every morphism of grids
  the map of the algebra is the map induced by the inclusions of the pieces.
* `isChiralHomologyBimodule_point_cubes`: for every target, the chiral homology of the point
  agrees on the grids in the cube with the coefficient algebra, naturally in the grid:
  `∫_pt 𝔸 ≃ 𝔸`.
* `isChiralHomologyBimodule_constAlg_iff`: in the truth values under disjunction, the algebra
  constant at `b` is the chiral homology of a bordism, for the map of an invariant `P` and its
  algebra on the cubes, exactly when the map of `P` is chiral homology as a functor and every
  piece has the property `P` exactly when `b` holds.
* `isChiralHomologyBimodule_boxAlg`: the criterion for an algebra given by a predicate on the
  cuts at which a box starts and ends.
* `isChiralHomologyBimodule_framedCircle`,
  `not_isChiralHomologyBimodule_framedCircle_constAlg`: with coefficients in the algebra
  `True`, the framed circle, a bordism from the empty set to the empty set, has the bimodule
  that is `True` on the boxes that reach from one end to the other, over the unit on the
  collars, and no constant algebra.
* `isChiralHomologyBimodule_empty_false`, `not_isChiralHomologyBimodule_empty_true`: the empty
  bordism, of every dimension, has the unit as its chiral homology.
* `IsChiralHomologyBimodule.mono`, `not_isChiralHomologyBimodule_idPoint`: the chiral homology
  of `M × D` is that of `M × D'` as well for a disk of smaller dimension, and the identity of
  the point, a bordism of dimension one, is not the thickening of a manifold of dimension zero.
* `nonempty_emb1_cube_piece_point`, `isChiralHomologyBimodule_point_true`,
  `not_isChiralHomologyBimodule_point_false`: every piece of the point contains a cube, so the
  algebra constant at `True` is the chiral homology of the point with coefficients in the
  algebra `True`, and the one constant at `False` is not.
* `isChiralHomologyBimodule_unit`, `not_isChiralHomologyBimodule_unit_point_true`: the unit
  algebra, on every framed bordism, and an algebra with the wrong values on the point.
* `not_isChiralHomologyBimodule_of_not_isCutPullback`: an algebra with the right values whose
  target is not the pullback along the cut functor.
* `not_isChiralHomologyBimodule_of_not_isChiralHomologyFunctor`: a map that is not chiral
  homology.
* `not_isChiralHomologyBimodule_point_other_coefficients`: the map of the algebra `True` is not
  chiral homology with coefficients in the unit algebra.
* `not_isChiralHomologyBimodule_of_lt`, `not_isChiralHomologyBimodule_tiltedPiece`: no chiral
  homology of a manifold of dimension above `n`, nor of one whose thickening is no product
  with a disk.
* `nonempty_pts_piece_point`: every piece of the point has a point.
* `isChiralHomologyBimodule_point_monoid`, `isChiralHomologyBimodule_idPoint_monoid`: in sets
  with the cartesian product, whose mapping spaces are sets of functions, the chiral homology
  of the point with coefficients in a commutative monoid `A` is `A` with all multiplications
  the addition, and that of the identity of the point is the identity bimodule of `A`.
* `nonempty_addEquiv_of_isChiralHomologyBimodule_point`,
  `not_isChiralHomologyBimodule_point_nat_int`: no other monoid structure is the value, since
  the comparison is natural in the grids: the integers are not the value for the natural
  numbers, although the two sets are in bijection.
-/

namespace HigherBord

namespace PBordFrGamma

universe w

open CategoryTheory Opposite Bundle InfinityCat FactorizationHomology
open scoped Simplicial unitInterval

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-! ### The pieces of a framed bordism -/

/-- The intervals of the point start at `0`. -/
theorem leftEnd_point (d : Fin n) (j : Fin ((⦋0⦌ : SimplexCategory).len + 1)) :
    leftEnd (K := fun _ => ⦋0⦌) (point n) d j = 0 := rfl

/-- The intervals of the point end at `1`. -/
theorem rightEnd_point (d : Fin n) (j : Fin ((⦋0⦌ : SimplexCategory).len + 1)) :
    rightEnd (K := fun _ => ⦋0⦌) (point n) d j = 1 := rfl

/-- The part of the point over a set `B` is the part of `ℝ^n`, placed at the origin of `ℝ^∞`
with its standard framing, over the intersection of `B` with the open unit cube. -/
theorem mem_pieceGraph_point_iff (B : Set (Fin n → ℝ)) (g : Inf n × Inf n × (Fin n → ℝ)) :
    g ∈ pieceGraph (K := fun _ => ⦋0⦌) (point n) B ↔
      g ∈ FrGraph.lin 1 ∧ g.1.2 ∈ B ∧ ∀ i, 0 < g.1.2 i ∧ g.1.2 i < 1 :=
  mem_pieceGraph_point B g

/-- The manifold of the part of a framed bordism over a set `B` consists of the points of the
manifold of the bordism whose coordinates in `ℝ^n` lie in `B`. -/
theorem mem_support_pieceGraph_iff (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (B : Set (Fin n → ℝ)) (y : Inf n) :
    y ∈ (pieceGraph x B).support ↔ y ∈ (pieceGraph x Set.univ).support ∧ y.2 ∈ B :=
  ⟨fun h => ⟨support_mono x (Set.subset_univ B) h, snd_mem_of_mem_support x h⟩,
    fun h => mem_support_of_mem x h.1 h.2⟩

/-- The manifold of the part of a framed bordism over all of `ℝ^n` is the manifold of the
bordism. -/
theorem mem_support_pieceGraph_univ_iff
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (y : Inf n) :
    y ∈ (pieceGraph x Set.univ).support ↔
      ∃ s, (y.1, y.2, s) ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (x.1.2 0) := by
  constructor
  · rintro ⟨u, v, z, hz, -, hg⟩
    cases hg
    exact ⟨z.1.1.2.2, z, hz, rfl⟩
  · rintro ⟨s, z, hz, hy⟩
    have hy1 : y = (z.1.1.1, z.1.1.2.1) := by
      have h1 : z.1.1 = (y.1, y.2, s) := hy
      rw [h1]
    exact ⟨z.1.2, WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from z.2.2), z, hz, trivial,
      by rw [hy1]⟩

/-- The family of the pieces of a framed bordism for a grid has one member for each cell of
the grid, and the morphism of a morphism of grids sends the piece of a cell to the piece of
the cell that covers it. -/
theorem index_pieces_map (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    {g g' : Grid.{w} K (leftEnd x) (rightEnd x)} (f : g ⟶ g') :
    FrFam.Hom.index ((pieces x).map f) = Grid.cells.map f :=
  funext fun i => FrFam.Slot.index_ofOption _ _ fun i' h he => by
    obtain ⟨e, he'⟩ := exists_incl?_eq_some x f h
    rw [he'] at he
    exact Option.some_ne_none _ he

/-- Followed by the functor that sends a family to its index set, the functor of the pieces
of a framed bordism is the functor that sends a grid to the set of its cells. -/
theorem pieces_comp_indexFunctor (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    pieces.{w} x ⋙ FrFam.indexFunctor n = Grid.cells :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun g g' f => by
    refine (index_pieces_map x f).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The morphism of a morphism of grids is given by inclusions: the piece of a cell is embedded
in the piece of the cell that covers it by the inclusion of subsets of `ℝ^∞ × ℝ^n`. -/
theorem pieces_map_eq_inr (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    {g g' : Grid.{w} K (leftEnd x) (rightEnd x)} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    (h : Grid.cells.map f i = some i') :
    ∃ e : Emb1 (Sum.inr (pieceManifold x (g.isOpen_box i)) : Piece n)
        (Sum.inr (pieceManifold x (g'.isOpen_box i'))),
      ((pieces x).map f).1 i = Sum.inr ⟨i', e⟩ ∧
        ∀ y : (pieceGraph x (g.box i)).support, ((e.map y : (pieceGraph x (g'.box i')).support) :
          Inf n) = y := by
  obtain ⟨e, he⟩ := exists_incl?_eq_some x f h
  refine ⟨e, ?_, fun y => Emb1.incl?_map_coe he y⟩
  change FrFam.Slot.ofOption (Y := pieceFam x g') (Grid.cells.map f i) _ = _
  rw [h]
  exact FrFam.Slot.ofOption_some_of_eq_some (Y := pieceFam x g') he

/-! ### Products with disks -/

/-- Every framed bordism is the product of itself with a disk of dimension zero. -/
theorem isProductWithDisk_self (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    IsProductWithDisk n x := by
  refine isProductWithDisk_of_forall_mem (fun d hd => absurd d.2 hd.not_gt) fun z hz y hy _ => ?_
  have h : y = z.1.1.2.1 := funext fun d => hy d d.2
  rw [h]
  exact hz

/-- A product `M × D` with a disk is the product of `M × D'` with a disk of smaller dimension. -/
theorem IsProductWithDisk.mono {x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {m m' : ℕ} (h : IsProductWithDisk m x) (hm : m ≤ m') : IsProductWithDisk m' x :=
  isProductWithDisk_of_forall_mem (fun d hd => h.1 d (hm.trans hd)) fun z hz y hy hy' =>
    h.mem hz y (fun d hd => hy d (hd.trans_le hm)) fun d hd => by
      by_cases hd' : (d : ℕ) < m'
      · rw [hy d hd']
        exact snd_mem_disk_of_mem h.1 hz d hd
      · exact hy' d (not_lt.1 hd')

/-- The point is the product of a point with the open cube, and so a product with a disk of
every dimension up to `n`. -/
theorem isProductWithDisk_point (m : ℕ) :
    IsProductWithDisk (K := fun _ => ⦋0⦌) m (point n) := by
  refine isProductWithDisk_of_forall_mem (fun _ _ => rfl) fun z hz y hy hy' => ?_
  obtain ⟨h1, h2, h3, h4⟩ := (mem_point_graph n z).1 hz
  refine (mem_point_graph n _).2 ⟨h1, fun i => ?_, h3, h4⟩
  by_cases hi : (i : ℕ) < m
  · change 0 < y i ∧ y i < 1
    rw [hy i hi]
    exact h2 i
  · have h5 := hy' i (not_lt.1 hi)
    rw [leftEnd_point, rightEnd_point] at h5
    exact h5

/-- The manifold `M` of a product `M × D` can be moved to the coordinate `0` in the directions of
the disk, so its position there is no condition. -/
theorem isProductWithDisk_iff_exists_image2 {m : ℕ}
    {x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} :
    IsProductWithDisk m x ↔ (∀ d : Fin n, m ≤ (d : ℕ) → (K d).len = 0) ∧
      ∃ M, x.1.2 0 = Set.image2 (diskShift m) M (disk m x) := by
  refine ⟨fun h => ⟨h.1, h.2.imp fun M hM => hM.2⟩, ?_⟩
  rintro ⟨h0, M, hM⟩
  refine ⟨h0, (diskShift m · 0) '' M, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩ d hd
    exact if_neg (not_lt.2 hd)
  · rw [hM, Set.image2_image_left]
    refine Set.image2_congr fun z _ y _ => ?_
    simp only [diskShift]
    congr 4
    ext d
    split_ifs <;> rfl

/-- In a product `M × D` a point lies in the piece over a box exactly when it lies in the box
and the point with any other coordinates in `D` lies on the manifold: the piece over a box is
the product of a part of `M` with a part of `D`. -/
theorem mem_support_pieceGraph_iff_of_isProductWithDisk {m : ℕ}
    {x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} (h : IsProductWithDisk m x)
    (B : Set (Fin n → ℝ)) (v : ℕ → ℝ) (y y' : Fin n → ℝ)
    (he : ∀ d : Fin n, (d : ℕ) < m → y d = y' d)
    (hy : ∀ d : Fin n, m ≤ (d : ℕ) → leftEnd x d 0 < y d ∧ y d < rightEnd x d 0)
    (hy' : ∀ d : Fin n, m ≤ (d : ℕ) → leftEnd x d 0 < y' d ∧ y' d < rightEnd x d 0) :
    (v, y) ∈ (pieceGraph x B).support ↔
      (v, y') ∈ (pieceGraph x Set.univ).support ∧ y ∈ B := by
  have key : ∀ a b : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < m → b d = a d) →
      (∀ d : Fin n, m ≤ (d : ℕ) → leftEnd x d 0 < b d ∧ b d < rightEnd x d 0) →
      (v, a) ∈ (pieceGraph x Set.univ).support → (v, b) ∈ (pieceGraph x Set.univ).support := by
    rintro a b hab hb ⟨u, w, z, hz, -, hg⟩
    have hv : v = z.1.1.1 := congrArg (fun g => g.1.1) hg
    have ha : a = z.1.1.2.1 := congrArg (fun g => g.1.2) hg
    subst hv ha
    exact ⟨z.1.2, WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from z.2.2),
      (((z.1.1.1, b, z.1.1.2.2), z.1.2), z.2), h.mem hz b hab hb, trivial, rfl⟩
  constructor
  · intro hp
    exact ⟨key y y' (fun d hd => (he d hd).symm) hy'
      (support_mono x (Set.subset_univ B) hp), snd_mem_of_mem_support x hp⟩
  · rintro ⟨hp, hB⟩
    exact mem_support_of_mem x (key y' y he hy hp) hB

/-- The manifold `M` of a product `M × D` is determined by the product: it is the product moved
to the coordinate `0` in the directions of the disk. -/
theorem crossSection_eq {m : ℕ} {x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (hne : (disk m x).Nonempty)
    {M : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0)}
    (hM : ∀ z ∈ M, ∀ d : Fin n, m ≤ (d : ℕ) → z.1.1.2.1 d = 0)
    (hG : x.1.2 0 = Set.image2 (diskShift m) M (disk m x)) :
    M = (fun z => diskShift m z 0) '' x.1.2 0 := by
  have key : ∀ w ∈ M, ∀ y : Fin n → ℝ, diskShift m (diskShift m w y) 0 = w := by
    intro w hw y
    have e : (fun d : Fin n => if (d : ℕ) < m then (diskShift m w y).1.1.2.1 d else
        (0 : Fin n → ℝ) d) = w.1.1.2.1 := by
      funext d
      split_ifs with hd
      · exact if_pos hd
      · exact (hM w hw d (not_lt.1 hd)).symm
    change (((w.1.1.1, fun d : Fin n => if (d : ℕ) < m then (diskShift m w y).1.1.2.1 d else
      (0 : Fin n → ℝ) d, w.1.1.2.2), w.1.2), w.2) = w
    rw [e]
  obtain ⟨y₀, hy₀⟩ := hne
  ext w
  constructor
  · intro hw
    exact ⟨diskShift m w y₀, hG ▸ Set.mem_image2_of_mem hw hy₀, key w hw y₀⟩
  · rintro ⟨z, hz, rfl⟩
    rw [hG] at hz
    obtain ⟨v, hv, y, -, rfl⟩ := hz
    change diskShift m (diskShift m v y) 0 ∈ M
    rw [key v hv y]
    exact hv

/-- The tilted line over one interval is not the product of a point with an interval: its
coordinate in `ℝ^∞` changes along the interval. -/
theorem not_isProductWithDisk_tiltedPiece :
    ¬ IsProductWithDisk (K := fun _ => ⦋0⦌) 0 tiltedPiece := by
  intro h
  have hs : ∀ (j : Fin 2) (s), cupIntervals.a j s = ![0, 3/4] j ∧
      cupIntervals.b j s = ![1/4, 1] j := by
    intro j s
    fin_cases j <;> exact ⟨rfl, rfl⟩
  let x₀ : Total 1 1 0 := (fun _ => -(3/8), fun _ => 1/8, ExtSimplex.vertex 0)
  have hx₀ : x₀ ∈ tiltedSet (1/2) := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [x₀]
  have hl : ∀ j, (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom j = 0 := by decide
  have hz : (((x₀.toInf, (extendZero 1 (fun _ : Fin 1 => (0 : ℝ)), (fun _ => (0 : ℝ)))),
      ⟨PUnit.unit, tiltedFraming (fun _ => 0, fun _ => 0)⟩) :
        GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          1 0) ∈ tiltedPiece.1.2 0 :=
    ⟨(StrSimplex.mem_graphInf_tilted _ _).2 ⟨x₀, (fun _ => 0, fun _ => 0), hx₀, rfl, rfl⟩,
      fun i => ⟨by
      change cupIntervals.a ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) x₀.2.2 < (1/8 : ℝ)
      rw [hl, (hs _ _).1]; norm_num, by
      change (1/8 : ℝ) < cupIntervals.b ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.last 0))
        x₀.2.2
      rw [hl, (hs _ _).2]; norm_num⟩⟩
  have h' := h.mem hz (fun _ => 3/16) (fun d hd => absurd hd (Nat.not_lt_zero _)) fun d _ =>
    ⟨by change cupIntervals.a ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)
          (ExtSimplex.vertex 0) < (3/16 : ℝ)
        rw [hl, (hs _ _).1]; norm_num,
     by change (3/16 : ℝ) < cupIntervals.b ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)
          (ExtSimplex.vertex 0)
        rw [hl, (hs _ _).2]; norm_num⟩
  obtain ⟨x, u, ⟨hx, -, -⟩, -, he⟩ := (StrSimplex.mem_graphInf_tilted _ _).1 h'.1
  have h1 := congrArg (fun z => z.1.1.1 0) he
  have h2 := congrArg (fun z => z.1.1.2.1 0) he
  simp [Total.toInf, x₀, extendZero] at h1 h2
  linarith

/-- The identity of the point is not the product of a manifold of dimension zero with an
interval: it has two intervals in its one direction. -/
theorem not_isProductWithDisk_idPoint : ¬ IsProductWithDisk (K := fun _ => ⦋1⦌) 0 idPoint :=
  fun h => absurd (h.1 0 le_rfl) Nat.one_ne_zero

/-! ### Composite algebras with the values of chiral homology -/

section General

variable {V C : SSet.{w}} {q : V ⟶ NFin.{w}} {p : C ⟶ NDelta.{w} n} {t : C ⟶ V}
  {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V} {F : FrOp.{w} n ⟶ V}
  {m : ℕ} {x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {𝒜 : NDelta.over.{w} K ⟶ C}

/-- An algebra is the chiral homology of a bordism as a bimodule only if the map on framed
manifolds is topological chiral homology as a functor and the algebra is an algebra of the
shape of the bordism. -/
theorem isChiralHomologyFunctor_and_isDeltaAlg_of_isChiralHomologyBimodule
    (h : IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜) :
    (IsSymMonFunctor (FrOp.proj n) q F ∧
        ∃ F₁ : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying q : SSet.{w}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁) ∧
      IsDeltaAlg (NDelta.overProj K) p 𝒜 :=
  ⟨h.2.2.1.2.1, h.2.2.2.1⟩

/-- If an algebra is formed by the chiral homology of the pieces of a bordism, its
value at the shape of a grid has one factor for each cell of the grid, and its maps lie over
the maps of cells. -/
theorem comp_eq_nerveMap_cells_of_isChiralHomologyBimodule
    (h : IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜) :
    nerveMap Grid.toOver ≫ 𝒜 ≫ t ≫ q =
      nerveMap (Grid.cells : Grid.{w} K (leftEnd x) (rightEnd x) ⥤ _) := by
  have h1 := EquivalentOverSanity.comp_eq_of_areNaturallyEquivalentOver h.2.2.2.2
  simp only [Category.assoc] at h1
  rw [h1, h.2.2.1.2.1.1.1, ← pieces_comp_indexFunctor x]
  exact congrArg (nerveMap (pieces x) ≫ ·) (FrOp.ofNerve_comp_toNerve _)

/-- The chiral homology of `M × D` as a manifold of dimension `m` is its chiral homology as a
manifold of every larger dimension up to `n`. -/
theorem IsChiralHomologyBimodule.mono (h : IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜) {m' : ℕ}
    (hm : m ≤ m')
    (hm' : m' ≤ n) : IsChiralHomologyBimodule q p t 𝔸 F m' x 𝒜 :=
  ⟨hm', h.2.1.mono hm, h.2.2⟩

/-- In the chiral homology of a manifold of dimension `m` the directions from `m` on are not
cut, and a piece depends on the coordinates in them only through membership in its box. -/
theorem len_eq_zero_of_isChiralHomologyBimodule (h : IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜)
    (d : Fin n)
    (hd : m ≤ (d : ℕ)) : (K d).len = 0 :=
  h.2.1.1 d hd

/-- Only manifolds of dimension at most `n` have chiral homology with coefficients in an
algebra with `n` multiplications. -/
theorem not_isChiralHomologyBimodule_of_lt
    (hm : n < m) : ¬ IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜 :=
  fun h => hm.not_ge h.1

end General

/-! ### Truth values -/

open SSet MonoidalCategory CartesianMonoidalCategory in
/-- Natural equivalences over a base can be restricted along a map. -/
theorem areNaturallyEquivalentOver_whiskerLeft {J L D S : SSet.{w}} {q : D ⟶ S} (φ : J ⟶ L)
    {F G : L ⟶ D} (h : AreNaturallyEquivalentOver q F G) :
    AreNaturallyEquivalentOver q (φ ≫ F) (φ ≫ G) := by
  have := h.innerFibration
  obtain ⟨η, h₀, h₁, hq, hinv⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation ((φ ▷ Δ[1]) ≫ η) ?_ ?_ ?_ fun k => ?_
  · rw [← h₀]; rfl
  · rw [← h₁]; rfl
  · rw [Category.assoc, hq]; rfl
  · have e : CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ (φ ▷ Δ[1]) ≫ η =
        CartesianMonoidalCategory.lift (const (φ.app _ k)) (𝟙 Δ[1]) ≫ η := by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, const_comp]
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg yonedaEquiv e.symm)
      (hinv (φ.app _ k))

/-! ### The maps of a chiral value -/

open SSet MonoidalCategory CartesianMonoidalCategory in
/-- Natural equivalences over a base stay so after a map over the base into the source of an
inner fibration. -/
theorem areNaturallyEquivalentOver_whiskerRight {J D E S : SSet.{w}} {q : D ⟶ S} {q' : E ⟶ S}
    [InnerFibration q'] (φ : D ⟶ E) (hφ : φ ≫ q' = q) {F G : J ⟶ D} (h : AreNaturallyEquivalentOver q F G) :
    AreNaturallyEquivalentOver q' (F ≫ φ) (G ≫ φ) := by
  obtain ⟨η, h₀, h₁, hq, hinv⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (η ≫ φ) (by rw [← Category.assoc, h₀])
    (by rw [← Category.assoc, h₁]) ?_ fun k => ?_
  · rw [Category.assoc, hφ, Category.assoc, hφ]
    exact hq
  · exact isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ η))).map φ) rfl ((hinv k).map φ)

section Maps

variable {V C : SSet.{w}} {q : V ⟶ NFin.{w}} {p : C ⟶ NDelta.{w} n} {t : C ⟶ V}
  {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V} {F : FrOp.{w} n ⟶ V} {m : ℕ}

/-- For every morphism of grids the map of the algebra is equivalent, over the map of
cells, to the map that `F` makes of the inclusions of the pieces. -/
theorem areNaturallyEquivalentOver_edge_of_isChiralHomologyBimodule
    {x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {𝒜 : NDelta.over.{w} K ⟶ C}
    (h : IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜) {g g' : Grid.{w} K (leftEnd x) (rightEnd x)}
    (f : g ⟶ g') :
    AreNaturallyEquivalentOver q
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve _) _⦋1⦌) ≫
        nerveMap Grid.toOver ≫ 𝒜 ≫ t)
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve _) _⦋1⦌) ≫
        nerveMap (pieces x) ≫ FrOp.ofNerve n ≫ F) :=
  areNaturallyEquivalentOver_whiskerLeft _ h.2.2.2.2

/-- The chiral homology of the point with coefficients in `𝔸` is `𝔸`, in every target: on the
grids in the standard cube, moved to the interval of the point, the value of the composite
algebra is the chiral homology of the pieces, this is the chiral homology of the cubes of the
grid, and this is the value of `𝔸`, all naturally in the grid and over pointed finite sets. -/
theorem isChiralHomologyBimodule_point_cubes {𝒜 : NDelta.over.{w} (fun _ : Fin n => ⦋0⦌) ⟶ C}
    (h : IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) q p t 𝔸 F m (point n) 𝒜) :
    AreNaturallyEquivalentOver q
        (nerveMap (Grid.toOver : CubeGrid.{w} n ⥤ _) ≫ 𝒜 ≫ t)
        (nerveMap (halfGrid ⋙ pieces (K := fun _ => ⦋0⦌) (point n)) ≫ FrOp.ofNerve n ≫ F) ∧
      AreNaturallyEquivalentOver q (nerveMap (CubeGrid.toCubes.{w} n) ≫ FrOp.ofNerve n ≫ F)
        (nerveMap (halfGrid ⋙ pieces (K := fun _ => ⦋0⦌) (point n)) ≫ FrOp.ofNerve n ≫ F) ∧
      AreNaturallyEquivalentOver q (nerveMap (CubeGrid.toCubes.{w} n) ≫ FrOp.ofNerve n ≫ F)
        (CubeGrid.toCubeFamilies n ≫ 𝔸) := by
  refine ⟨areNaturallyEquivalentOver_whiskerLeft (nerveMap halfGrid.{w}) h.2.2.2.2, ?_, ?_⟩
  · have := h.2.2.2.2.innerFibration
    refine areNaturallyEquivalentOver_whiskerRight (FrOp.ofNerve n ≫ F) ?_
      (areNaturallyEquivalentOver_nerveMap_of_natIso (FrFam.indexFunctor n)
        toCubesIsoPieces fun g => ⟨rfl, index_toCubesIsoPieces g⟩)
    rw [Category.assoc, h.2.2.1.2.1.1.1]
    exact FrOp.ofNerve_comp_toNerve _
  · have h' := areNaturallyEquivalentOver_whiskerLeft (CubeGrid.toCubeFamilies.{w} n) h.2.2.1.2.2
    have e := congrArg (fun φ => φ ≫ F) (toCubeFamilies_comp_ι.{w} (n := n))
    simp only [Category.assoc] at e
    rw [e] at h'
    exact h'

end Maps

/-- If the maps of two invariants of pieces are equivalent on the families of unions of cubes,
the invariants agree at one cube. -/
theorem iff_of_areNaturallyEquivalentOver_cubeFamilies (P P' : Piece n → Prop)
    (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)
    (hP' : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P' Q → P' R)
    (h : AreNaturallyEquivalentOver PropFam.proj.{w}
      ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) ((cubeFamilies n).ι ≫ FrOp.ofInvariant P' hP')) :
    P (Sum.inl 1) ↔ P' (Sum.inl 1) := by
  have hw := areNaturallyEquivalentOver_whiskerLeft (CubeGrid.toCubeFamilies.{w} n) h
  have e : ∀ (Q : Piece n → Prop) (hQ : ∀ ⦃A B : Piece n⦄, Emb1 A B → Q A → Q B),
      CubeGrid.toCubeFamilies.{w} n ≫ (cubeFamilies n).ι ≫ FrOp.ofInvariant Q hQ =
        nerveMap (CubeGrid.toCubes n ⋙ FrFam.invariantFunctor Q hQ) := fun Q hQ =>
    (congrArg (fun φ => φ ≫ FrOp.ofInvariant Q hQ) toCubeFamilies_comp_ι).trans
      (FrOp.nerveMap_comp_ofNerve_comp_ofInvariant Q hQ _)
  rw [e, e] at hw
  obtain ⟨η, hη⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff
    PropFam.index).1 hw
  let i : Fin (DeltaN.numCells (oneBox.{w} n).shape) :=
    Fin.cast (Grid.numCells_single _ _ _ _ _).symm 0
  obtain ⟨hg, hm⟩ := hη (oneBox n)
  have hm' : PropFam.index.map (η.inv.app (oneBox n)) = eqToHom hg.symm := by
    have h1 : PropFam.index.map (η.inv.app (oneBox n)) ≫
        PropFam.index.map (η.hom.app (oneBox n)) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]
      exact PropFam.index.map_id _
    rw [hm] at h1
    simpa using congrArg (· ≫ eqToHom hg.symm) h1
  have h3 : (η.hom.app (oneBox n)).1 i = some i :=
    (congrFun hm i).trans (FinPtd.eqToHom_apply hg _)
  have h4 : (η.inv.app (oneBox n)).1 i = some i :=
    (congrFun hm' i).trans (FinPtd.eqToHom_apply hg.symm i)
  exact ⟨fun hp => (η.hom.app (oneBox n)).2 i _ h3 hp,
    fun hp => (η.inv.app (oneBox n)).2 i _ h4 hp⟩

/-- Truth values: the algebra that is constant at the truth value `b` is formed by
the chiral homology of the pieces of a bordism `x`, for the map of an invariant `P` of pieces
and its algebra on the cubes, exactly when the map of `P` is topological chiral homology as a
functor and every piece of `x`, the part of `x` over a box of a grid, has the property `P`
exactly when `b` holds. -/
theorem isChiralHomologyBimodule_constAlg_iff {m : ℕ} (P : Piece n → Prop)
    (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R) (b : Prop)
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (hm : m ≤ n)
    (hx : IsProductWithDisk m x) :
    IsChiralHomologyBimodule PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
        ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) (FrOp.ofInvariant P hP) m x
        (NDelta.overProj K ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) b) ↔
      (IsSymMonFunctor (FrOp.proj.{w} n) PropFam.proj.{w} (FrOp.ofInvariant P hP) ∧
        ∃ F₁ : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying PropFam.proj : SSet.{w}),
          F₁ ≫ (underlying PropFam.proj).ι = (underlying (FrOp.proj n)).ι ≫ (FrOp.ofInvariant P hP) ∧
            IsChiralHomologyFunctor PropFam.proj ((cubeFamilies n).ι ≫ (FrOp.ofInvariant P hP)) F₁) ∧
        ∀ (g : Grid.{w} K (leftEnd x) (rightEnd x)) (i : Fin (DeltaN.numCells g.shape)),
          P (Sum.inr (pieceManifold x (g.isOpen_box i))) ↔ b := by
  have hc : nerveMap (Grid.toOver : Grid.{w} K (leftEnd x) (rightEnd x) ⥤ _) ≫
      (NDelta.overProj K ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) b) ≫
        PropFam.deltaFst n =
      (nerveMap ((Grid.toOver : Grid.{w} K (leftEnd x) (rightEnd x) ⥤ _) ⋙
        (Over.forget _).op) : nerve _ ⟶ NDelta.{w} n) ≫
        PropFam.constAlg (PropFam.isPullback_deltaProj n) b ≫ PropFam.deltaFst n := rfl
  constructor
  · rintro ⟨-, -, ⟨-, h, -⟩, -, hv⟩
    rw [hc] at hv
    exact ⟨h, fun g i => iff_of_areNaturallyEquivalentOver_constAlg_ofInvariant P hP
      (PropFam.isPullback_deltaProj n) _ (pieces x) b hv g i⟩
  · rintro ⟨h, hv⟩
    refine ⟨hm, hx, ⟨PropFam.isPullback_deltaProj n, h,
      EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _⟩,
      (PropFam.isComposite_overProj_comp_constAlg (PropFam.isPullback_deltaProj n) K b).2.2.1,
      ?_⟩
    rw [hc]
    exact FrOp.areNaturallyEquivalentOver_constAlg_ofInvariant (PropFam.isPullback_deltaProj n)
      P hP (Grid.toOver ⋙ (Over.forget _).op) (pieces x) (pieces_comp_indexFunctor x) b hv

/-- Truth values: the composite algebra of a monotone predicate on the pairs of cuts at which
a box starts and ends is formed by the chiral homology of the pieces of a bordism `x`, for the
map of an invariant `P` and its algebra on the cubes, when the map of `P` is topological chiral
homology as a functor, the predicate is composite and every piece of `x` has the property
`P` exactly when the predicate holds at the cuts of its box. -/
theorem isChiralHomologyBimodule_boxAlg {m : ℕ} (P : Piece n → Prop)
    (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)
    {Pval : (DeltaN.corolla.{w} n ⟶ DeltaN.of K) → Prop}
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')
    (hcomp : ∀ ξ : DeltaN.corolla.{w} n ⟶ DeltaN.of K, Pval ξ →
      ∃ (e : DeltaN.ActCell ξ) (c : DeltaN.Cell e.mid.shape),
        Pval (DeltaN.cellHom.{w} e.mid.shape c ≫ e.cell))
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (hm : m ≤ n)
    (hx : IsProductWithDisk m x)
    (hF : (IsSymMonFunctor (FrOp.proj.{w} n) PropFam.proj.{w} (FrOp.ofInvariant P hP) ∧
        ∃ F₁ : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying PropFam.proj : SSet.{w}),
          F₁ ≫ (underlying PropFam.proj).ι = (underlying (FrOp.proj n)).ι ≫ (FrOp.ofInvariant P hP) ∧
            IsChiralHomologyFunctor PropFam.proj ((cubeFamilies n).ι ≫ (FrOp.ofInvariant P hP)) F₁))
    (h : ∀ (g : Grid.{w} K (leftEnd x) (rightEnd x)) (i : Fin (DeltaN.numCells g.shape)),
      P (Sum.inr (pieceManifold x (g.isOpen_box i))) ↔ PropFam.boxFam K Pval (op g.over) i) :
    IsChiralHomologyBimodule PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
      ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) (FrOp.ofInvariant P hP) m x
      (PropFam.boxAlg (PropFam.isPullback_deltaProj n) K Pval hmono) := by
  refine ⟨hm, hx, ⟨PropFam.isPullback_deltaProj n, hF,
      EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _⟩,
    (PropFam.isComposite_boxAlg_of (PropFam.isPullback_deltaProj n) hmono hcomp).2.2.1, ?_⟩
  let Φ := Grid.toOver.{w} (a := leftEnd x) (b := rightEnd x) ⋙
    PropFam.famFunctor (Φ := DeltaN.cut n) (Over.forget (DeltaN.of.{w} K)).op
      (PropFam.boxFam K Pval) fun f a a' h => PropFam.boxFam_mono hmono f a a' h
  refine (congrArg₂ (AreNaturallyEquivalentOver PropFam.proj.{w})
    (show _ = nerveMap Φ from congrArg (nerveMap Grid.toOver ≫ ·)
      (PropFam.pullMap_comp_fst (Φ := DeltaN.cut n) (PropFam.isPullback_deltaProj n) _ _ _))
    (FrOp.nerveMap_comp_ofNerve_comp_ofInvariant P hP (pieces x))).mpr ?_
  refine areNaturallyEquivalentOver_nerveMap_of_natIso PropFam.index
    (NatIso.ofComponents (fun g => ⟨⟨fun i => some i, fun i i' e hb => ?_⟩,
      ⟨fun i => some i, fun i i' e hp => ?_⟩,
      PropFam.index_map_injective (funext fun _ => rfl),
      PropFam.index_map_injective (funext fun _ => rfl)⟩) fun {g g'} f => ?_) ?_
  · obtain rfl : i = i' := Option.some_inj.1 e
    exact (h g i).2 hb
  · obtain rfl : i = i' := Option.some_inj.1 e
    exact (h g i).1 hp
  · refine PropFam.index_map_injective ?_
    funext i
    change (Grid.cells.map f i).bind some = FrFam.Hom.index ((pieces x).map f) i
    rw [index_pieces_map]
    exact Option.bind_fun_some _
  · exact fun g => ⟨rfl, rfl⟩

/-- The unit algebra: the algebra that is constant at the unit is formed by the
chiral homology, with coefficients in the unit algebra, of the pieces of every framed
bordism. -/
theorem isChiralHomologyBimodule_unit (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj
    (op K)) _⦋0⦌) {m : ℕ}
    (hm : m ≤ n) (hx : IsProductWithDisk m x) :
    IsChiralHomologyBimodule PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
      (falseAlgebra n)
      (FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h) m x
      (NDelta.overProj K ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) False) :=
  (isChiralHomologyBimodule_constAlg_iff _ _ False x hm hx).2
    ⟨⟨FrOp.isSymMonFunctor_ofInvariant _ _ fun _ _ _ _ _ h => h.elim, _, underlyingMap_ι _ _,
      isChiralHomologyFunctor_false⟩, fun _ _ => Iff.rfl⟩

/-- A grid with one cell for the point: its box is the cube `(1/4, 3/4)^n`. -/
noncomputable def pointGrid (n : ℕ) :
    Grid.{w} (fun _ : Fin n => ⦋0⦌) (leftEnd (K := fun _ => ⦋0⦌) (point n))
      (rightEnd (K := fun _ => ⦋0⦌) (point n)) :=
  Grid.single _ _ (1 / 4) (3 / 4) fun d =>
    ⟨by rw [leftEnd_point]; norm_num, by norm_num, by rw [rightEnd_point]; norm_num⟩

/-- The algebra that is constant at `True` is not formed by the chiral homology,
with coefficients in the unit algebra, of the pieces of the point: the point has a piece, and
the chiral homology of this piece is the unit `False`. -/
theorem not_isChiralHomologyBimodule_unit_point_true :
    ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj n)
      (PropFam.deltaFst n) (falseAlgebra n)
      (FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h) 0 (point n)
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) True) := fun h =>
  (((isChiralHomologyBimodule_constAlg_iff _ _ True (point n) (Nat.zero_le n)
      (isProductWithDisk_point 0)).1 h).2 (pointGrid n)
    (Fin.cast (Grid.numCells_single _ _ _ _ _).symm 0)).2 trivial

/-- The algebra has to lie in the pullback along the cut functor: the shape of the point, with the
unit algebra as its map to the truth values, is an algebra over itself with the right values, but
it has no object `True`. -/
theorem not_isChiralHomologyBimodule_of_not_isCutPullback :
    ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (NDelta.overProj _)
      ((NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) False) ≫
        PropFam.deltaFst n) (falseAlgebra n)
      (FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h) 0 (point n) (𝟙 _) := by
  intro h
  have sq := h.2.2.1.1
  have hT := PropFam.constAlg_comp (PropFam.isPullback_deltaProj.{w} n) True
  have hF := PropFam.constAlg_comp (PropFam.isPullback_deltaProj.{w} n) False
  have hw : (PropFam.constAlg (PropFam.isPullback_deltaProj.{w} n) True ≫ PropFam.deltaFst n) ≫
      PropFam.proj.{w} = 𝟙 _ ≫ NDelta.cut.{w} n := by
    rw [Category.assoc, (PropFam.isPullback_deltaProj.{w} n).w, ← Category.assoc, hT]
  obtain ⟨s, h1, h2⟩ := IsPullback.exists_lift sq _ _ hw
  rw [Category.assoc, ← Category.assoc, h2, Category.id_comp] at h1
  have h3 := (PropFam.isPullback_deltaProj.{w} n).hom_ext h1 (hF.trans hT.symm)
  refine not_isChiralHomologyBimodule_unit_point_true.{w} (n := n) ?_
  rw [← h3]
  exact isChiralHomologyBimodule_unit (K := fun _ => ⦋0⦌) (point n) (Nat.zero_le n)
    (isProductWithDisk_point 0)

/-- A map on framed manifolds that is not topological chiral homology forms no composite
algebra: the map constant at `True` has the right values on the pieces of the point, but it
does not send disjoint unions to disjunctions. -/
theorem not_isChiralHomologyBimodule_of_not_isChiralHomologyFunctor :
    ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj n)
      (PropFam.deltaFst n)
      ((cubeFamilies n).ι ≫ FrOp.ofInvariant (fun _ : Piece n => True) fun _ _ _ h => h)
      (FrOp.ofInvariant (fun _ : Piece n => True) fun _ _ _ h => h) 0 (point n)
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) True) := fun h =>
  not_isChiralHomologyFunctor_const_true (by
    obtain ⟨hF, F₁, hF₁, hc⟩ := h.2.2.1.2.1
    rwa [eq_underlyingMap hF.1 hF₁] at hc)

/-- The unit map does not give chiral homology with coefficients in the algebra `True`: its
value at one cube is the unit. -/
theorem not_isChiralHomologyBimodule_point_other_coefficients :
    ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj n)
      (PropFam.deltaFst n) (trueAlgebra n)
      (FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h) 0 (point n)
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) False) := fun h =>
  (iff_of_areNaturallyEquivalentOver_cubeFamilies _ _ _ _ h.2.2.1.2.2).2 ⟨Emb1.id _⟩

/-- Every piece of the point for a grid has a point: the box of a cell of a grid subordinate
to the interval `[0, 1]` is a nonempty box inside the open unit cube. -/
theorem nonempty_pts_piece_point
    (g : Grid.{w} (fun _ : Fin n => ⦋0⦌) (leftEnd (K := fun _ => ⦋0⦌) (point n))
      (rightEnd (K := fun _ => ⦋0⦌) (point n))) (i : Fin (DeltaN.numCells g.shape)) :
    Nonempty (Piece.pts
      (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) (g.isOpen_box i)) : Piece n)) := by
  have hlt := g.cellLo_lt_cellHi i
  have h0 : ∀ d, 0 < g.cellLo i d := fun d => (g.2.1 d _).1
  have h1 : ∀ d, g.cellHi i d < 1 := fun d => (g.2.1 d _).2.2.2.1
  refine ⟨⟨(0, fun d => (g.cellLo i d + g.cellHi i d) / 2), (0, 0), 0,
    (mem_pieceGraph_point_iff _ _).2 ⟨⟨rfl, rfl, (map_zero _).symm⟩, fun d => ?_, fun d => ?_⟩⟩⟩
  · constructor <;> linarith [hlt d]
  · constructor <;> linarith [hlt d, h0 d, h1 d]

/-- Every piece of the point contains a cube: it has a point, and a framed manifold with a
point has a framed embedding of the cube around it. -/
theorem nonempty_emb1_cube_piece_point
    (g : Grid.{w} (fun _ : Fin n => ⦋0⦌) (leftEnd (K := fun _ => ⦋0⦌) (point n))
      (rightEnd (K := fun _ => ⦋0⦌) (point n))) (i : Fin (DeltaN.numCells g.shape)) :
    Nonempty (Emb1 (Sum.inl 1 : Piece n)
      (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) (g.isOpen_box i)))) :=
  (Emb1.nonempty_cube_iff _).2 (nonempty_pts_piece_point g i)

/-- The algebra `True`: the algebra that is constant at `True` is formed by the
chiral homology of the pieces of the point with coefficients in the algebra `True`, which
says whether a piece contains a cube.  So the field theory of the algebra `True` has the
value `True` at the point. -/
theorem isChiralHomologyBimodule_point_true {m : ℕ} (hm : m ≤ n) :
    IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj n)
      (PropFam.deltaFst n) (trueAlgebra n)
      (FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) m (point n)
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) True) :=
  (isChiralHomologyBimodule_constAlg_iff _ _ True (point n) hm
    (isProductWithDisk_point m)).2
    ⟨⟨FrOp.isSymMonFunctor_ofInvariant_cube, _, underlyingMap_ι _ _,
      isChiralHomologyFunctor_true⟩, fun g i => ⟨fun _ => trivial, fun _ =>
      nonempty_emb1_cube_piece_point g i⟩⟩

/-- The algebra that is constant at `False` is not formed by the chiral homology of
the pieces of the point with coefficients in the algebra `True`: the point has a piece, which
contains a cube. -/
theorem not_isChiralHomologyBimodule_point_false :
    ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj n)
      (PropFam.deltaFst n) (trueAlgebra n)
      (FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) 0 (point n)
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) False) := fun h =>
  (((isChiralHomologyBimodule_constAlg_iff _ _ False (point n) (Nat.zero_le n)
      (isProductWithDisk_point 0)).1 h).2 (pointGrid n)
    (Fin.cast (Grid.numCells_single _ _ _ _ _).symm 0)).1
      (nonempty_emb1_cube_piece_point _ _)

/-- The unit algebra is the chiral homology, with coefficients in the unit algebra,
of the tilted line over one interval as a manifold of dimension one, and is not its chiral
homology as the thickening of a manifold of dimension zero. -/
theorem not_isChiralHomologyBimodule_tiltedPiece :
    let 𝒜 := NDelta.overProj (fun _ : Fin 1 => ⦋0⦌) ≫
      PropFam.constAlg (PropFam.isPullback_deltaProj.{w} 1) False
    let F := FrOp.ofInvariant (fun _ : Piece 1 => False) fun _ _ _ h => h
    IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj 1)
        (PropFam.deltaFst 1)
        (falseAlgebra 1) F 1 tiltedPiece 𝒜 ∧
      ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj 1)
        (PropFam.deltaFst 1) (falseAlgebra 1) F 0
        tiltedPiece 𝒜 :=
  ⟨isChiralHomologyBimodule_unit tiltedPiece le_rfl (isProductWithDisk_self _),
    fun h => not_isProductWithDisk_tiltedPiece h.2.1⟩

/-! ### The empty bordism -/

/-- The empty bordism with the unit interval in every direction. -/
noncomputable def emptyBord (n : ℕ) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋0⦌)) _⦋0⦌ :=
  PBordStrGamma.empty (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1

/-- The pieces of the empty bordism contain no cube. -/
theorem not_nonempty_emb1_cube_piece_emptyBord {B : Set (Fin n → ℝ)} (hB : IsOpen B) :
    ¬ Nonempty (Emb1 (Sum.inl 1 : Piece n)
      (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (emptyBord n) hB))) := fun ⟨κ⟩ => by
  obtain ⟨u, v, z, hz, -⟩ := (κ.map ((0 : Fin 1), ⟨0, fun _ => by simp⟩)).2
  exact hz

/-- The empty bordism: with coefficients in the algebra `True` its chiral homology is the unit
`False`, whatever the dimension up to `n` it is given. -/
theorem isChiralHomologyBimodule_empty_false {m : ℕ} (hm : m ≤ n) :
    IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj n)
      (PropFam.deltaFst n) (trueAlgebra n)
      (FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) m (emptyBord n)
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) False) :=
  (isChiralHomologyBimodule_constAlg_iff _ _ False (emptyBord n) hm
    (isProductWithDisk_of_forall_mem (fun _ _ => rfl) fun _ hz => hz.elim)).2
    ⟨⟨FrOp.isSymMonFunctor_ofInvariant_cube, _, underlyingMap_ι _ _,
      isChiralHomologyFunctor_true⟩, fun _ _ =>
      iff_false_intro (not_nonempty_emb1_cube_piece_emptyBord (Grid.isOpen_box _ _))⟩

/-- The empty bordism: the algebra that is constant at the algebra `True` is not its
chiral homology. -/
theorem not_isChiralHomologyBimodule_empty_true :
    ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) PropFam.proj.{w} (PropFam.deltaProj n)
      (PropFam.deltaFst n) (trueAlgebra n)
      (FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) 0 (emptyBord n)
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj n) True) := fun h =>
  not_nonempty_emb1_cube_piece_emptyBord (Grid.isOpen_box _ _)
    ((((isChiralHomologyBimodule_constAlg_iff _ _ True (emptyBord n) (Nat.zero_le n) h.2.1).1 h).2
      (Grid.single _ _ (1 / 4) (3 / 4) fun d =>
        ⟨show (0 : ℝ) < 1 / 4 by norm_num, by norm_num, show (3 / 4 : ℝ) < 1 by norm_num⟩)
      (Fin.cast (Grid.numCells_single _ _ _ _ _).symm 0)).2 trivial)

/-! ### The identity of the point and the circle -/

/-- The identity of the point has the unit as its chiral homology with coefficients in the
unit algebra, as a bordism of dimension one, and is not the thickening of a manifold of
dimension zero. -/
theorem not_isChiralHomologyBimodule_idPoint :
    let 𝒜 := NDelta.overProj (fun _ : Fin 1 => ⦋1⦌) ≫
      PropFam.constAlg (PropFam.isPullback_deltaProj.{w} 1) False
    let F := FrOp.ofInvariant (fun _ : Piece 1 => False) fun _ _ _ h => h
    IsChiralHomologyBimodule (K := fun _ => ⦋1⦌) PropFam.proj.{w} (PropFam.deltaProj 1)
        (PropFam.deltaFst 1)
        (falseAlgebra 1) F 1 idPoint 𝒜 ∧
      ¬ IsChiralHomologyBimodule (K := fun _ => ⦋1⦌) PropFam.proj.{w} (PropFam.deltaProj 1)
        (PropFam.deltaFst 1) (falseAlgebra 1) F 0
        idPoint 𝒜 :=
  ⟨isChiralHomologyBimodule_unit idPoint le_rfl (isProductWithDisk_self _),
    fun h => not_isProductWithDisk_idPoint h.2.1⟩

/-- A box starts at the first cut of a bordism with two cuts and ends at the second. -/
def IsCrossing (ξ : DeltaN.corolla.{w} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌) : Prop :=
  (ξ 0).toOrderHom (0 : Fin 2) = (0 : Fin 2) ∧ (ξ 0).toOrderHom (1 : Fin 2) = (1 : Fin 2)

theorem isCrossing_of_boxLE (ξ ξ' : DeltaN.corolla.{w} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌)
    (h : DeltaN.BoxLE ξ ξ') (hξ : IsCrossing ξ) : IsCrossing ξ' := by
  obtain ⟨h1, h2⟩ := h 0
  have h0' : ((ξ 0).toOrderHom (0 : Fin 2) : ℕ) = 0 := congrArg Fin.val hξ.1
  have h1' : ((ξ 0).toOrderHom (1 : Fin 2) : ℕ) = 1 := congrArg Fin.val hξ.2
  have h3 : ((ξ' 0).toOrderHom (1 : Fin 2) : ℕ) < 2 := ((ξ' 0).toOrderHom (1 : Fin 2)).2
  refine ⟨Fin.ext (?_ : ((ξ' 0).toOrderHom (0 : Fin 2) : ℕ) = 0),
    Fin.ext (?_ : ((ξ' 0).toOrderHom (1 : Fin 2) : ℕ) = 1)⟩ <;>
    rw [Fin.le_def] at h1 h2 <;> omega

theorem leftEnd_framedCircle (d : Fin 1) (j : Fin ((⦋1⦌ : SimplexCategory).len + 1)) :
    leftEnd (K := fun _ => ⦋1⦌) framedCircle d j = ![0, 3 / 4] j := by
  change cupIntervals.a j (ExtSimplex.vertex 0) = _
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem rightEnd_framedCircle (d : Fin 1) (j : Fin ((⦋1⦌ : SimplexCategory).len + 1)) :
    rightEnd (K := fun _ => ⦋1⦌) framedCircle d j = ![1 / 4, 1] j := by
  change cupIntervals.b j (ExtSimplex.vertex 0) = _
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- A piece of the framed circle over a box that contains all heights of the circle contains a
cube. -/
theorem nonempty_emb1_cube_framedCircle {B : Set (Fin 1 → ℝ)} (hB : IsOpen B)
    (h : ∀ t : Fin 1 → ℝ, 3 / 8 ≤ t 0 → t 0 ≤ 5 / 8 → t ∈ B) :
    Nonempty (Emb1 (Sum.inl 1 : Piece 1)
      (Sum.inr (pieceManifold (K := fun _ => ⦋1⦌) framedCircle hB))) :=
  (Emb1.nonempty_cube_iff _).2 (nonempty_support_pieceGraph_framedCircle B h)

/-- A piece of the framed circle over a box without heights of the circle contains no cube. -/
theorem not_nonempty_emb1_cube_framedCircle {B : Set (Fin 1 → ℝ)} (hB : IsOpen B)
    (h : ∀ t ∈ B, t 0 < 3 / 8 ∨ 5 / 8 < t 0) :
    ¬ Nonempty (Emb1 (Sum.inl 1 : Piece 1)
      (Sum.inr (pieceManifold (K := fun _ => ⦋1⦌) framedCircle hB))) := fun hn =>
  (isEmpty_support_pieceGraph_framedCircle B h).false ((Emb1.nonempty_cube_iff _).1 hn).some

/-- The chiral homology of the framed circle with coefficients in the algebra `True`: the
bimodule of shape `[1]` that is `True` on the boxes that reach from the first cut to the
second, where the piece is the whole circle, and the unit `False` on the collars, which are
empty: the circle is a bordism from the empty set to the empty set. -/
theorem isChiralHomologyBimodule_framedCircle :
    IsChiralHomologyBimodule (K := fun _ => ⦋1⦌) PropFam.proj.{w} (PropFam.deltaProj 1)
        (PropFam.deltaFst 1)
      (trueAlgebra 1)
      (FrOp.ofInvariant (fun Q : Piece 1 => Nonempty (Emb1 (Sum.inl 1 : Piece 1) Q))
        fun _ _ e h => h.map e.comp) 1 framedCircle
      (PropFam.boxAlg (PropFam.isPullback_deltaProj 1) (fun _ => ⦋1⦌) IsCrossing
        isCrossing_of_boxLE) := by
  refine isChiralHomologyBimodule_boxAlg _ _ isCrossing_of_boxLE (fun ξ hξ => ?_) framedCircle
      le_rfl
    (isProductWithDisk_self _) ⟨FrOp.isSymMonFunctor_ofInvariant_cube, _, underlyingMap_ι _ _,
      isChiralHomologyFunctor_true⟩ fun g i => ?_
  · refine ⟨DeltaN.ActCell.padded ξ, fun k => ⟨((ξ k).toOrderHom (1 : Fin 2) : ℕ) -
      (ξ k).toOrderHom (0 : Fin 2), Nat.lt_succ_self _⟩, ?_⟩
    obtain ⟨h0, h1⟩ := hξ
    have h0' : ((ξ 0).toOrderHom (0 : Fin 2) : ℕ) = 0 := congrArg Fin.val h0
    have h1' : ((ξ 0).toOrderHom (1 : Fin 2) : ℕ) = 1 := congrArg Fin.val h1
    constructor <;> apply Fin.ext
    · change ((ξ 0).toOrderHom (0 : Fin 2) : ℕ) +
        (((SimplexCategory.mkOfSucc _).toOrderHom 0 : Fin _) - 1 : ℕ) = 0
      rw [SimplexCategory.mkOfSucc_homToOrderHom_zero]
      simp only [Fin.val_castSucc]
      omega
    · change ((ξ 0).toOrderHom (0 : Fin 2) : ℕ) +
        (((SimplexCategory.mkOfSucc _).toOrderHom 1 : Fin _) - 1 : ℕ) = 1
      rw [SimplexCategory.mkOfSucc_homToOrderHom_one]
      simp only [Fin.val_succ]
      omega
  · have hc := g.2.1 0 ((DeltaN.cellEquiv g.shape).symm i 0)
    have hb : PropFam.boxFam _ IsCrossing (op g.over) i ↔
        ((g.over.hom 0).toOrderHom ((DeltaN.cellEquiv g.shape).symm i 0).castSucc : Fin 2) = 0 ∧
          ((g.over.hom 0).toOrderHom ((DeltaN.cellEquiv g.shape).symm i 0).succ : Fin 2) = 1 := by
      rw [← SimplexCategory.mkOfSucc_homToOrderHom_zero,
        ← SimplexCategory.mkOfSucc_homToOrderHom_one]
      rfl
    rw [leftEnd_framedCircle, rightEnd_framedCircle, leftEnd_framedCircle,
      rightEnd_framedCircle] at hc
    refine Iff.trans ?_ hb.symm
    have hmono : ((g.over.hom 0).toOrderHom
        ((DeltaN.cellEquiv g.shape).symm i 0).castSucc : Fin 2) ≤
        (g.over.hom 0).toOrderHom ((DeltaN.cellEquiv g.shape).symm i 0).succ :=
      (g.over.hom 0).toOrderHom.monotone (Fin.castSucc_le_succ _)
    revert hc hmono
    generalize hu : ((g.over.hom 0).toOrderHom
      ((DeltaN.cellEquiv g.shape).symm i 0).castSucc : Fin 2) = u
    generalize hv : ((g.over.hom 0).toOrderHom
      ((DeltaN.cellEquiv g.shape).symm i 0).succ : Fin 2) = v
    intro hc hmono
    fin_cases u <;> fin_cases v
    · norm_num at hc
      exact iff_of_false (not_nonempty_emb1_cube_framedCircle (g.isOpen_box i) fun y hy =>
        Or.inl (lt_trans (hy 0).2 (lt_trans hc.2.2.2.1 (by norm_num))))
        fun h => absurd h.2 (by decide)
    · norm_num at hc
      refine iff_of_true (nonempty_emb1_cube_framedCircle (g.isOpen_box i) fun y h1 h2 d => ?_)
          ⟨rfl, rfl⟩
      obtain rfl : d = 0 := Subsingleton.elim _ _
      exact ⟨lt_of_lt_of_le (lt_trans hc.2.1 (by norm_num)) h1,
        lt_of_le_of_lt h2 (lt_trans (by norm_num) hc.2.2.1)⟩
    · exact absurd hmono (by decide)
    · norm_num at hc
      exact iff_of_false (not_nonempty_emb1_cube_framedCircle (g.isOpen_box i) fun y hy =>
        Or.inr (lt_trans (lt_trans (by norm_num) hc.1) (hy 0).1))
        fun h => absurd h.1 (by decide)

/-- A grid with one box for the framed circle, over the cuts `f 0` and `f 1`. -/
noncomputable def circleGrid (f : ⦋1⦌ ⟶ ⦋1⦌) (lo hi : ℝ)
    (h : (![0, 3 / 4] : Fin 2 → ℝ) (f.toOrderHom (0 : Fin 2)) < lo ∧
      lo < (![1 / 4, 1] : Fin 2 → ℝ) (f.toOrderHom (0 : Fin 2)) ∧
      (![0, 3 / 4] : Fin 2 → ℝ) (f.toOrderHom (1 : Fin 2)) < hi ∧
      hi < (![1 / 4, 1] : Fin 2 → ℝ) (f.toOrderHom (1 : Fin 2)) ∧ lo < hi) :
    Grid.{w} (fun _ : Fin 1 => ⦋1⦌) (leftEnd (K := fun _ => ⦋1⦌) framedCircle)
      (rightEnd (K := fun _ => ⦋1⦌) framedCircle) :=
  ⟨⟨Over.mk (show DeltaN.of.{w} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of (fun _ => ⦋1⦌) from
      fun _ => f), (fun _ _ => lo, fun _ _ => hi)⟩,
    fun d (l : Fin 1) => by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      rw [leftEnd_framedCircle, rightEnd_framedCircle, leftEnd_framedCircle,
        rightEnd_framedCircle]
      exact h,
    fun _ (l l' : Fin 1) hl => absurd hl (by
      rw [Subsingleton.elim l l']
      exact lt_irrefl _)⟩

/-- No constant algebra is the chiral homology of the framed circle with coefficients
in the algebra `True`: a piece over a box that reaches from one cut to the other contains a
cube, and a collar contains none. -/
theorem not_isChiralHomologyBimodule_framedCircle_constAlg (b : Prop) :
    ¬ IsChiralHomologyBimodule (K := fun _ => ⦋1⦌) PropFam.proj.{w} (PropFam.deltaProj 1)
      (PropFam.deltaFst 1) (trueAlgebra 1)
      (FrOp.ofInvariant (fun Q : Piece 1 => Nonempty (Emb1 (Sum.inl 1 : Piece 1) Q))
        fun _ _ e h => h.map e.comp) 1 framedCircle
      (NDelta.overProj _ ≫ PropFam.constAlg (PropFam.isPullback_deltaProj 1) b) := fun h => by
  have key := ((isChiralHomologyBimodule_constAlg_iff _ _ b framedCircle le_rfl
    (isProductWithDisk_self _)).1 h).2
  let g₁ := circleGrid.{w} (𝟙 _) (1 / 8) (7 / 8) (by simp; norm_num)
  let g₂ := circleGrid.{w} (SimplexCategory.const _ _ 0) (1 / 16) (1 / 8) (by simp; norm_num)
  have h1 : DeltaN.numCells g₁.shape = 1 := by change ∏ _k : Fin 1, 1 = 1; simp
  have h2 : DeltaN.numCells g₂.shape = 1 := by change ∏ _k : Fin 1, 1 = 1; simp
  refine not_nonempty_emb1_cube_framedCircle (g₂.isOpen_box _) (fun y hy => Or.inl ?_)
    ((key g₂ (Fin.cast h2.symm 0)).2 ((key g₁ (Fin.cast h1.symm 0)).1
      (nonempty_emb1_cube_framedCircle (g₁.isOpen_box _) fun y hlo hhi d => ?_)))
  · exact lt_trans (hy 0).2 (show (1 / 8 : ℝ) < 3 / 8 by norm_num)
  · obtain rfl : d = 0 := Subsingleton.elim _ _
    exact ⟨lt_of_lt_of_le (show (1 / 8 : ℝ) < 3 / 8 by norm_num) hlo,
      lt_of_le_of_lt hhi (show (5 / 8 : ℝ) < 7 / 8 by norm_num)⟩

/-! ### Commutative monoids -/

section Monoids

open Limits

/-- A piece of the point over a box inside `[0, 1]^n` has exactly one component. -/
theorem exists_forall_component_eq_point_box {lo hi : Fin n → ℝ}
    (h : ∀ d, 0 ≤ lo d ∧ lo d < hi d ∧ hi d ≤ 1)
    (hB : IsOpen ({y | ∀ d, lo d < y d ∧ y d < hi d} : Set (Fin n → ℝ))) :
    ∃ c : _root_.ConnectedComponents
      (Piece.pts (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) hB) : Piece n)),
      ∀ c', c' = c := by
  refine ⟨(cubeToBox h hB).componentsMap
    (ConnectedComponents.mk ((0 : Fin 1), ⟨0, fun d => by simp⟩)), fun c => ?_⟩
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have h' := congrArg (fun e => e.map p) (cubeToBox_comp_boxToCube h hB)
  exact (congrArg ConnectedComponents.mk h').symm.trans
    (congrArg (cubeToBox h hB).componentsMap
      (subsingleton_connectedComponents_cube.elim
        (ConnectedComponents.mk ((boxToCube h hB).map p)) _))

/-- A piece of the point has exactly one component: it is an open box. -/
theorem exists_forall_component_eq_piece_point
    (g : Grid.{1} (fun _ : Fin n => ⦋0⦌) (leftEnd (K := fun _ => ⦋0⦌) (point n))
      (rightEnd (K := fun _ => ⦋0⦌) (point n))) (i : Fin (DeltaN.numCells g.shape)) :
    ∃ c : _root_.ConnectedComponents
      (Piece.pts (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) (g.isOpen_box i)) : Piece
          n)),
      ∀ c', c' = c :=
  exists_forall_component_eq_point_box (fun d =>
    ⟨(g.2.1 d _).1.le, g.cellLo_lt_cellHi i d, (g.2.1 d _).2.2.2.1.le⟩) (g.isOpen_box i)

/-- The parts of the identity of the point are the parts of the point. -/
theorem pieceGraph_idPoint (B : Set (Fin 1 → ℝ)) :
    pieceGraph (K := fun _ => ⦋1⦌) idPoint B = pieceGraph (K := fun _ => ⦋0⦌) (point 1) B := by
  ext g
  constructor
  · rintro ⟨z, hz, hB, rfl⟩
    exact ⟨z, hz.1, hB, rfl⟩
  · rintro ⟨z, hz, hB, rfl⟩
    exact ⟨z, ⟨hz, fun i => ((mem_point_graph 1 z).1 hz).2.1 i⟩, hB, rfl⟩

/-- A piece of the identity of the point has exactly one component, whether it is a collar of
one of the two ends or reaches from one end to the other. -/
theorem exists_forall_component_eq_piece_idPoint
    (g : Grid.{1} (fun _ : Fin 1 => ⦋1⦌) (leftEnd (K := fun _ => ⦋1⦌) idPoint)
      (rightEnd (K := fun _ => ⦋1⦌) idPoint)) (i : Fin (DeltaN.numCells g.shape)) :
    ∃ c : _root_.ConnectedComponents
      (Piece.pts (Sum.inr (pieceManifold (K := fun _ => ⦋1⦌) idPoint (g.isOpen_box i)) : Piece 1)),
      ∀ c', c' = c := by
  rw [show pieceManifold (K := fun _ => ⦋1⦌) idPoint (g.isOpen_box i) =
    pieceManifold (K := fun _ => ⦋0⦌) (point 1) (g.isOpen_box i) from
      FramedManifold.ext (pieceGraph_idPoint _)]
  exact exists_forall_component_eq_point_box (fun d =>
    ⟨(g.2.1 d _).1.le, g.cellLo_lt_cellHi i d, (g.2.1 d _).2.2.2.1.le⟩) (g.isOpen_box i)

/-- If every piece of a bordism has exactly one component, then its pieces have one component
for each cell of the grid, naturally. -/
noncomputable def pointFamIsoOfConnected (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (hc : ∀ (g : Grid.{1} K (leftEnd x) (rightEnd x)) (i : Fin (DeltaN.numCells g.shape)),
      ∃ c : _root_.ConnectedComponents
        (Piece.pts (Sum.inr (pieceManifold x (g.isOpen_box i)) : Piece n)), ∀ c', c' = c) :
    pointFam (Grid.cells : Grid.{1} K (leftEnd x) (rightEnd x) ⥤ _) ≅
      pieces x ⋙ FrFam.componentsFunctor n :=
  NatIso.ofComponents (fun g =>
    { hom := ⟨(some, fun y => some ⟨y.1, (hc g y.1).choose⟩), fun _ => rfl⟩
      inv := ⟨(some, fun y => some ⟨y.1, PUnit.unit⟩), fun _ => rfl⟩
      hom_inv_id := TypeFam.hom_ext rfl (funext fun _ => rfl)
      inv_hom_id := TypeFam.hom_ext rfl (funext fun ⟨i, c⟩ => congrArg some (Sigma.ext rfl
        (heq_of_eq ((hc g i).choose_spec c).symm))) })
    fun {g g'} f => by
      have h := (index_pieces_map x f).symm
      refine TypeFam.hom_ext (funext fun i => ?_) (funext fun y => ?_)
      · exact (Option.bind_fun_some _).trans (congrFun h i)
      · have key : ∀ (y z : Option ((pieces x ⋙ FrFam.componentsFunctor n).obj g').total),
            y.map Sigma.fst = z.map Sigma.fst → y = z := by
          intro y z hyz
          rcases y with _ | ⟨i, c⟩ <;> rcases z with _ | ⟨i', c'⟩ <;>
            simp only [Option.map_none, Option.map_some] at hyz
          · rfl
          · cases hyz
          · cases hyz
          · obtain rfl := Option.some.inj hyz
            obtain ⟨c₀, hc'⟩ := hc g' i
            exact congrArg some (Sigma.ext rfl (heq_of_eq ((hc' c).trans (hc' c').symm)))
        refine key _ _ (((pointFam Grid.cells).map f ≫ _).2 y |>.trans ?_)
        refine Eq.trans ?_
          ((_ ≫ (pieces x ⋙ FrFam.componentsFunctor n).map f : _ ⟶ _).2 y).symm
        exact (Option.bind_fun_some _).trans (congrFun h y.1)

variable (A B : Type) [AddCommMonoid A] [AddCommMonoid B]

/-- The diagram of the values of a monoid with equal additions on the grids. -/
theorem nerveMap_toOver_monoidDeltaAlg
    {a b : ∀ _ : Fin n, Fin ((⦋0⦌ : SimplexCategory).len + 1) → ℝ} :
    nerveMap (Grid.toOver : Grid.{1} (fun _ => ⦋0⦌) a b ⥤ _) ≫
        (NDelta.overProj _ ≫ monoidDeltaAlg B n) ≫ pullback.fst _ _ =
      nerveMap (pointFam Grid.cells ⋙ TypeProd.free B) := by
  rw [Category.assoc, monoidDeltaAlg_fst]
  rfl

/-- The diagram of the chiral homology of a monoid on the pieces of the point. -/
theorem nerveMap_pieces_monoidMap :
    nerveMap (pieces (K := fun _ => ⦋0⦌) (point n)) ≫ FrOp.ofNerve.{1} n ≫ monoidMap A n =
      nerveMap (pieces (K := fun _ => ⦋0⦌) (point n) ⋙ monoidFunctor A n) :=
  congrArg (nerveMap (pieces (K := fun _ => ⦋0⦌) (point n)) ≫ ·)
    (FrOp.ofNerve_comp_toNerve (isConstantOnEdges_monoidFunctor A n))

/-- In sets with the cartesian product the chiral homology of the point, thickened to the cube,
with coefficients in a commutative monoid `A` is `A` with equal multiplications: the coefficient
algebra itself, in a target whose spaces of maps are not trivial. -/
theorem isChiralHomologyBimodule_point_monoid {m : ℕ} (hm : m ≤ n) :
    IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) TypeProd.proj
      (pullback.snd TypeProd.proj (NDelta.cut.{1} n))
      (pullback.fst TypeProd.proj (NDelta.cut.{1} n))
      (monoidAlgebra A n) (monoidMap A n) m (point n)
      (NDelta.overProj _ ≫ monoidDeltaAlg A n) := by
  refine ⟨hm, isProductWithDisk_point m, ⟨IsPullback.of_hasPullback _ _,
    ⟨isSymMonFunctor_monoidMap A n, _, underlyingMap_ι _ _,
      isChiralHomologyFunctor_monoidMap A n⟩, ?_⟩, (isComposite_overProj_monoidDeltaAlg A n).2.2.1, ?_⟩
  · rw [ι_comp_monoidMap]
    exact EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _
  · rw [nerveMap_toOver_monoidDeltaAlg, nerveMap_pieces_monoidMap]
    exact (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index).2
      ⟨Functor.isoWhiskerRight (pointFamIsoOfConnected _ exists_forall_component_eq_piece_point)
          (TypeProd.free A), fun g => ⟨rfl, rfl⟩⟩

variable {A B}

/-- For `n ≥ 1` a monoid `B` with equal multiplications is the chiral homology of the point with
coefficients in `A` only if `B` is isomorphic to `A`: the comparison on two boxes in a box and on
the empty grid makes the bijection additive. -/
theorem nonempty_addEquiv_of_isChiralHomologyBimodule_point (hn : 0 < n) {m : ℕ}
    (h : IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) TypeProd.proj
      (pullback.snd TypeProd.proj (NDelta.cut.{1} n))
      (pullback.fst TypeProd.proj (NDelta.cut.{1} n))
      (monoidAlgebra A n) (monoidMap A n) m (point n)
      (NDelta.overProj _ ≫ monoidDeltaAlg B n)) : Nonempty (B ≃+ A) := by
  have hgrid := (isChiralHomologyBimodule_point_cubes h).1
  rw [nerveMap_toOver_monoidDeltaAlg] at hgrid
  have hr : nerveMap (halfGrid.{1} ⋙ pieces (K := fun _ => ⦋0⦌) (point n)) ≫ FrOp.ofNerve n ≫
      monoidMap A n =
      nerveMap (halfGrid.{1} ⋙ pieces (K := fun _ => ⦋0⦌) (point n) ⋙ monoidFunctor A n) :=
    congrArg (nerveMap halfGrid.{1} ≫ ·) (nerveMap_pieces_monoidMap A (n := n))
  rw [hr] at hgrid
  obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff
    TypeProd.index).1 hgrid
  let ρ : gridPowers A n ≅
      halfGrid.{1} ⋙ pieces (K := fun _ => ⦋0⦌) (point n) ⋙ monoidFunctor A n :=
    Functor.isoWhiskerLeft halfGrid.{1}
      (Functor.isoWhiskerRight (pointFamIsoOfConnected _ exists_forall_component_eq_piece_point)
          (TypeProd.free A))
  refine nonempty_addEquiv_of_iso hn (e ≪≫ ρ.symm) fun g => ?_
  obtain ⟨ho, hm⟩ := he g
  refine funext fun i => ?_
  change ((e.hom.app g).index i).bind some = some i
  exact (Option.bind_fun_some _).trans ((congrFun hm i).trans (FinPtd.eqToHom_apply ho i))

/-- The integers are the value of the integers at the point and not the value of the natural
numbers, although the two sets are in bijection, so equal values on every grid do not suffice. -/
theorem not_isChiralHomologyBimodule_point_nat_int (hn : 0 < n) {m : ℕ} :
    Nonempty (ℤ ≃ ℕ) ∧ ¬ IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) TypeProd.proj
      (pullback.snd TypeProd.proj (NDelta.cut.{1} n))
      (pullback.fst TypeProd.proj (NDelta.cut.{1} n))
      (monoidAlgebra ℕ n) (monoidMap ℕ n) m (point n)
      (NDelta.overProj _ ≫ monoidDeltaAlg ℤ n) := by
  refine ⟨⟨Equiv.intEquivNat⟩, fun h => ?_⟩
  obtain ⟨φ⟩ := nonempty_addEquiv_of_isChiralHomologyBimodule_point hn h
  have h0 : φ (-1) + φ 1 = 0 := by
    rw [← map_add]
    simp
  have h1 : φ 1 = 0 := by omega
  exact one_ne_zero (φ.injective (h1.trans (map_zero φ).symm))

variable (A) in
/-- The identity of the point: with coefficients in a commutative monoid `A` its chiral
homology is `A` as the bimodule between `A` and `A` in which both ends act by the addition,
that is, the identity bimodule. -/
theorem isChiralHomologyBimodule_idPoint_monoid :
    IsChiralHomologyBimodule (K := fun _ => ⦋1⦌) TypeProd.proj
      (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
      (pullback.fst TypeProd.proj (NDelta.cut.{1} 1))
      (monoidAlgebra A 1) (monoidMap A 1) 1 idPoint
      (NDelta.overProj _ ≫ monoidDeltaAlg A 1) := by
  obtain ⟨h1, h2⟩ := isDeltaAlg_monoidDeltaAlg A 1
  refine ⟨le_rfl, isProductWithDisk_self _, ⟨IsPullback.of_hasPullback _ _,
    ⟨isSymMonFunctor_monoidMap A 1, _, underlyingMap_ι _ _,
      isChiralHomologyFunctor_monoidMap A 1⟩, ?_⟩,
    ⟨by rw [Category.assoc, h1, Category.comp_id], fun e _ hin =>
      h2 _ (InfinityCat.isCoCartesianEdge_of_isIso (𝟙 (NDelta.{1} 1)) _) hin⟩, ?_⟩
  · rw [ι_comp_monoidMap]
    exact EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _
  · rw [show nerveMap (Grid.toOver : Grid.{1} (fun _ => ⦋1⦌) (leftEnd (K := fun _ => ⦋1⦌) idPoint)
          (rightEnd (K := fun _ => ⦋1⦌) idPoint) ⥤ _) ≫
        (NDelta.overProj _ ≫ monoidDeltaAlg A 1) ≫ pullback.fst _ _ =
        nerveMap (pointFam Grid.cells ⋙ TypeProd.free A) by
          rw [Category.assoc, monoidDeltaAlg_fst]; rfl,
      show nerveMap (pieces (K := fun _ => ⦋1⦌) idPoint) ≫ FrOp.ofNerve.{1} 1 ≫ monoidMap A 1 =
        nerveMap (pieces (K := fun _ => ⦋1⦌) idPoint ⋙ monoidFunctor A 1) from
          congrArg (nerveMap (pieces (K := fun _ => ⦋1⦌) idPoint) ≫ ·)
            (FrOp.ofNerve_comp_toNerve (isConstantOnEdges_monoidFunctor A 1))]
    exact (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index).2
      ⟨Functor.isoWhiskerRight
        (pointFamIsoOfConnected _ exists_forall_component_eq_piece_idPoint) (TypeProd.free A),
        fun g => ⟨rfl, rfl⟩⟩

end Monoids

/-- The clause `M × D` of the notion on examples: the point is a product with a disk of every
dimension, every bordism one with a disk of dimension zero, the tilted line and the identity of
the point none with an open interval; chiral homology is formed only of such products. -/
theorem isChiralHomologyBimodule_productWithDisk :
    (∀ {n : ℕ} (m : ℕ), IsProductWithDisk (K := fun _ => ⦋0⦌) m (point n)) ∧
    (∀ {n : ℕ} {K : Fin n → SimplexCategory}
      (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌), IsProductWithDisk n x) ∧
    (∀ {n : ℕ} (d : Fin n) (j : Fin ((⦋0⦌ : SimplexCategory).len + 1)),
      leftEnd (K := fun _ => ⦋0⦌) (point n) d j = 0) ∧
    (¬ IsProductWithDisk (K := fun _ => ⦋0⦌) 0 tiltedPiece) ∧
    (¬ IsProductWithDisk (K := fun _ => ⦋1⦌) 0 idPoint) ∧
    ∀ {n m : ℕ} {K : Fin n → SimplexCategory} {V C : SSet.{0}} {q : V ⟶ InfinityCat.NFin.{0}}
      {p : C ⟶ InfinityCat.NDelta.{0} n} {t : C ⟶ V}
      {𝔸 : (FactorizationHomology.cubeFamilies.{0} n : SSet.{0}) ⟶ V}
      {F : FactorizationHomology.FrOp.{0} n ⟶ V}
      {x : LevelVertex K} {𝒜 : InfinityCat.NDelta.over.{0} K ⟶ C},
      IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜 → m ≤ n ∧ IsProductWithDisk m x :=
  ⟨fun m => isProductWithDisk_point m, fun x => isProductWithDisk_self x,
    fun d j => leftEnd_point d j, not_isProductWithDisk_tiltedPiece,
    not_isProductWithDisk_idPoint, fun h => ⟨h.1, h.2.1⟩⟩

end PBordFrGamma

end HigherBord

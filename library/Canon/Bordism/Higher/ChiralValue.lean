import Canon.Bordism.Higher.Framed
import Canon.FactorizationHomology.ChiralHomology
import Canon.FactorizationHomology.Grid
import Canon.InfinityCat.CompositeAlgebra
import Canon.InfinityCat.CutPullback
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.Bordism.Higher.FramingGraph

/-!
# The chiral homology of the pieces of a framed bordism

A vertex of a level `K` of the space of framed `n`-dimensional bordisms is a framed
`n`-manifold in `ℝ^∞ × ℝ^n` with `(K d).len + 1` ordered closed intervals in each of the `n`
directions, over which it is a product.  The part of the manifold over an open box of `ℝ^n` is
a framed manifold again.  A grid subordinate to the intervals, whose boxes start inside one
interval and end inside a later one in every direction, cuts the bordism into such pieces:
the bordisms between its cuts, with their collars.  A manifold `M` of dimension `m ≤ n` enters
as its product with an open disk of dimension `n - m`.  This file says when an algebra over
`Δⁿ_{/K}` is the topological chiral homology of `M` with coefficients in an algebra over the
little `n`-cubes, together with its multiplications from the disk and with the actions of the
chiral homology of the collars of the boundary.

## Main definitions

* `HigherBord.PBordFrGamma.pieceGraph x B`: the framing graph of the part over `B` of the
  manifold of `x`, and `HigherBord.PBordFrGamma.pieceManifold x hB`, for an open `B`, this part
  as a framed manifold.
* `HigherBord.PBordFrGamma.pieces x`: the functor from the grids subordinate to the intervals
  of `x` to families of framed manifolds.
* `HigherBord.PBordFrGamma.IsProductWithDisk m x`: the manifold of `x` is `M × D` for an
  `m`-dimensional `M` and the open disk `D` of dimension `n - m`.
* `HigherBord.PBordFrGamma.IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜`: the algebra `𝒜` is
  `∫_M 𝔸 = ∫_{M × D} 𝔸` with its `n - m` multiplications and the actions of the collars, the
  chiral homology being given by the map `F`.
-/

universe w

open CategoryTheory Opposite Bundle InfinityCat FactorizationHomology
open scoped Simplicial unitInterval

noncomputable section

namespace HigherBord

namespace PBordFrGamma

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The vertices of the level `K` of the framed `n`-dimensional bordisms: the framed
`n`-manifolds with their intervals in each of the `n` directions. -/
abbrev LevelVertex (K : Fin n → SimplexCategory) : Type _ :=
  (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌

/-- The left end point of the interval with the number `j` in the direction `d` of a vertex of
a level of the framed bordisms. -/
def leftEnd (x : LevelVertex K) (d : Fin n)
    (j : Fin ((K d).len + 1)) : ℝ :=
  (x.1.1 d).a j (ExtSimplex.vertex 0)

/-- The right end point of the interval with the number `j` in the direction `d` of a vertex
of a level of the framed bordisms. -/
def rightEnd (x : LevelVertex K) (d : Fin n)
    (j : Fin ((K d).len + 1)) : ℝ :=
  (x.1.1 d).b j (ExtSimplex.vertex 0)

/-- The framing graph of the part over a set `B` of `ℝ^n` of the manifold of a vertex `x` of a
level of the framed bordisms: the triples of a point of the manifold of `x` whose coordinates
in `ℝ^n` lie in `B`, a tangent vector at this point and the image of the vector under the
framing of `x`. -/
def pieceGraph (x : LevelVertex K)
    (B : Set (Fin n → ℝ)) : FrGraph n :=
  {g | ∃ z ∈ x.1.2 0, z.1.1.2.1 ∈ B ∧
    g = ((z.1.1.1, z.1.1.2.1), z.1.2, WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from z.2.2))}

theorem pieceGraph_mono (x : LevelVertex K)
    {B B' : Set (Fin n → ℝ)} (h : B ⊆ B') : pieceGraph x B ⊆ pieceGraph x B' := by
  rintro g ⟨z, hz, hB, rfl⟩
  exact ⟨z, hz, h hB, rfl⟩

theorem snd_mem_of_mem_support (x : LevelVertex K)
    {B : Set (Fin n → ℝ)} {y : Inf n} (hy : y ∈ (pieceGraph x B).support) : y.2 ∈ B := by
  obtain ⟨u, v, z, -, hB, hg⟩ := hy
  have : y = (z.1.1.1, z.1.1.2.1) := congrArg Prod.fst hg
  rw [this]
  exact hB

theorem mem_support_of_mem (x : LevelVertex K)
    {B B' : Set (Fin n → ℝ)} {y : Inf n} (hy : y ∈ (pieceGraph x B').support) (hB : y.2 ∈ B) :
    y ∈ (pieceGraph x B).support := by
  obtain ⟨u, v, z, hz, -, hg⟩ := hy
  have : y = (z.1.1.1, z.1.1.2.1) := congrArg Prod.fst hg
  refine ⟨u, v, z, hz, ?_, hg⟩
  rw [← (show y.2 = z.1.1.2.1 from congrArg Prod.snd this)]
  exact hB

theorem support_mono (x : LevelVertex K)
    {B B' : Set (Fin n → ℝ)} (h : B ⊆ B') :
    (pieceGraph x B).support ⊆ (pieceGraph x B').support := by
  rintro y ⟨u, v, hg⟩
  exact ⟨u, v, pieceGraph_mono x h hg⟩

/-- The framing graph of the part over an open set `B` of the manifold of a vertex `x` is the
graph of a framed manifold: an open part of the framed submanifold of `x`. -/
theorem isFramingGraph_pieceGraph (x : LevelVertex K)
    {B : Set (Fin n → ℝ)} (hB : IsOpen B) : IsFramingGraph (pieceGraph x B) := by
  obtain ⟨⟨r, h⟩, -⟩ := x.2
  obtain ⟨τ, -, hτ⟩ := h 0
  have h1 := τ.isFramingGraph_graphInf.inter_open
    (hB.preimage (continuous_snd (X := ℕ → ℝ) (Y := Fin n → ℝ)))
  rw [hτ] at h1
  convert h1 using 1
  ext g
  constructor
  · rintro ⟨z, hz, hzB, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hzB⟩
  · rintro ⟨⟨z, hz, rfl⟩, hzB⟩
    exact ⟨z, hz, hzB, rfl⟩

/-- The part over an open set `B` of `ℝ^n` of the manifold of a vertex `x` of a level of the
framed bordisms, as a framed manifold. -/
def pieceManifold (x : LevelVertex K)
    {B : Set (Fin n → ℝ)} (hB : IsOpen B) : FramedManifold n :=
  ⟨pieceGraph x B, isFramingGraph_pieceGraph x hB⟩

/-- The part of a framed bordism over an open set `B` is open in its part over a larger set. -/
theorem isOpenEmbedding_inclusion (x : LevelVertex K)
    {B B' : Set (Fin n → ℝ)} (h : B ⊆ B') (hB : IsOpen B) :
    Topology.IsOpenEmbedding (Set.inclusion (support_mono x h)) :=
  Topology.IsOpenEmbedding.inclusion (support_mono x h) (by
    have : (Subtype.val ⁻¹' (pieceGraph x B).support : Set (pieceGraph x B').support) =
        (fun y : (pieceGraph x B').support => (y : Inf n).2) ⁻¹' B := by
      ext y
      exact ⟨fun hy => snd_mem_of_mem_support x hy, fun hy => mem_support_of_mem x y.2 hy⟩
    rw [this]
    exact hB.preimage (continuous_snd.comp continuous_subtype_val))

/-- The part of a framed bordism over an open set `B` is included, as a piece, in its part over
a larger set. -/
theorem incl?_pieceManifold (x : LevelVertex K)
    {B B' : Set (Fin n → ℝ)} (h : B ⊆ B') (hB : IsOpen B) (hB' : IsOpen B') :
    ∃ e, Emb1.incl? (pieceManifold x hB) (pieceManifold x hB') = some e :=
  ⟨_, Emb1.incl?_eq_some (pieceGraph_mono x h) (isOpenEmbedding_inclusion x h hB)⟩

/-- The family of the parts of the manifold of a vertex `x` of a level of the framed bordisms
over the boxes of a grid. -/
abbrev pieceFam (x : LevelVertex K)
    (g : Grid.{w} K (leftEnd x) (rightEnd x)) : FrFam.{w} n :=
  ⟨⟨DeltaN.numCells g.shape⟩, fun i => Sum.inr (pieceManifold x (g.isOpen_box i))⟩

theorem exists_incl?_eq_some (x : LevelVertex K)
    {g g' : Grid.{w} K (leftEnd x) (rightEnd x)} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    (h : Grid.cells.map f i = some i') :
    ∃ e, Emb1.incl? (pieceManifold x (g.isOpen_box i))
          (pieceManifold x (g'.isOpen_box i')) = some e :=
  incl?_pieceManifold x (Grid.box_subset f h) (g.isOpen_box i) (g'.isOpen_box i')

theorem isDisjoint_pieces (x : LevelVertex K)
    {g g' : Grid.{w} K (leftEnd x) (rightEnd x)} (f : g ⟶ g') :
    FrFam.Slot.IsDisjoint (X := pieceFam x g) (Y := pieceFam x g') fun i =>
      FrFam.Slot.ofOption (Grid.cells.map f i) fun i' =>
        Emb1.incl? (pieceManifold x (g.isOpen_box i))
          (pieceManifold x (g'.isOpen_box i')) :=
  FrFam.Slot.isDisjoint_ofOption (X := pieceFam x g) (Y := pieceFam x g') _ _
    fun i₁ i₂ j e e' hne _ _ he he' => by
      rw [Set.disjoint_left]
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hp⟩
      let y₁ : (pieceGraph x (g.box i₁)).support := p₁
      let y₂ : (pieceGraph x (g.box i₂)).support := p₂
      have h3 : y₂.1 = y₁.1 := by
        have h4 := congrArg (fun y : (pieceGraph x (g'.box j)).support => y.1) hp
        exact (Emb1.incl?_map_coe he' p₂).symm.trans (h4.trans (Emb1.incl?_map_coe he p₁))
      have m₁ := snd_mem_of_mem_support x y₁.2
      have m₂ := snd_mem_of_mem_support x y₂.2
      rw [h3] at m₂
      exact Set.disjoint_left.1 (g.disjoint_box hne) m₁ m₂

/-- The morphism of families of framed manifolds given by a morphism of grids: the part of the
manifold of `x` over a box goes to the part over the box of the covering cell, if there is one,
by the inclusion. -/
def piecesMap (x : LevelVertex K)
    {g g' : Grid.{w} K (leftEnd x) (rightEnd x)} (f : g ⟶ g') : pieceFam x g ⟶ pieceFam x g' :=
  (⟨fun i => FrFam.Slot.ofOption (Grid.cells.map f i) fun i' =>
      Emb1.incl? (pieceManifold x (g.isOpen_box i))
          (pieceManifold x (g'.isOpen_box i')),
    isDisjoint_pieces x f⟩ : FrFam.Hom (pieceFam x g) (pieceFam x g'))

theorem piecesMap_id (x : LevelVertex K)
    (g : Grid.{w} K (leftEnd x) (rightEnd x)) : piecesMap x (𝟙 g) = 𝟙 (pieceFam x g) :=
  Subtype.ext (funext fun i => by
    have h : Grid.cells.map (𝟙 g) i = some i := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    change FrFam.Slot.ofOption (Y := pieceFam x g) (Grid.cells.map (𝟙 g) i) _ =
      Sum.inr ⟨i, Emb1.id _⟩
    rw [h]
    exact FrFam.Slot.ofOption_some_of_eq_some (Y := pieceFam x g)
      (Emb1.incl?_eq_some subset_rfl Topology.IsOpenEmbedding.id))

theorem piecesMap_comp (x : LevelVertex K)
    {g g' g'' : Grid.{w} K (leftEnd x) (rightEnd x)} (f : g ⟶ g') (f' : g' ⟶ g'') :
    piecesMap x (f ≫ f') = piecesMap x f ≫ piecesMap x f' :=
  Subtype.ext (funext fun i => by
    have hc : Grid.cells.map (f ≫ f') i = (Grid.cells.map f i).bind (Grid.cells.map f') := by
      rw [CategoryTheory.Functor.map_comp]
      rfl
    change FrFam.Slot.ofOption (Y := pieceFam x g'') (Grid.cells.map (f ≫ f') i) _ =
      FrFam.Slot.comp (Y := pieceFam x g') (Z := pieceFam x g'')
        (fun j => FrFam.Slot.ofOption (Grid.cells.map f' j) fun i'' =>
          Emb1.incl? (pieceManifold x (g'.isOpen_box j))
          (pieceManifold x (g''.isOpen_box i'')))
        (FrFam.Slot.ofOption (Grid.cells.map f i) fun i' =>
          Emb1.incl? (pieceManifold x (g.isOpen_box i))
          (pieceManifold x (g'.isOpen_box i')))
    rw [hc]
    refine (FrFam.Slot.comp_ofOption (Y := pieceFam x g') (Z := pieceFam x g'') _ _ _
      (fun j i'' => Emb1.incl? (pieceManifold x (g'.isOpen_box j))
          (pieceManifold x (g''.isOpen_box i''))) _
      (fun j m hj hm => ?_) (fun j hj _ he => ?_)).symm
    · obtain ⟨e, he⟩ := exists_incl?_eq_some x f hj
      obtain ⟨e', he'⟩ := exists_incl?_eq_some x f' hm
      rw [he, he']
      exact Emb1.incl?_comp he he'
    · obtain ⟨e, he'⟩ := exists_incl?_eq_some x f hj
      rw [he'] at he
      exact Option.some_ne_none _ he)

/-- The functor from the grids subordinate to the intervals of a vertex `x` of a level `K` of
the framed bordisms to families of framed manifolds: a grid goes to the family of the parts of
the manifold of `x` over its boxes, and a morphism of grids to the inclusions of the parts over
the boxes of the first grid in the parts over the boxes that contain them. -/
def pieces (x : LevelVertex K) :
    Grid.{w} K (leftEnd x) (rightEnd x) ⥤ FrFam.{w} n where
  obj := pieceFam x
  map := piecesMap x
  map_id := piecesMap_id x
  map_comp := piecesMap_comp x

/-- The triple `z` of a point of a bordism, a tangent vector at it and the value of the framing,
moved in the last `n - m` box coordinates: the point gets the coordinates of `y` there and keeps
the others, and the vector and its value stay. -/
def diskShift (m : ℕ)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0)
    (y : Fin n → ℝ) :
    GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0 :=
  (((z.1.1.1, fun d => if (d : ℕ) < m then z.1.1.2.1 d else y d, z.1.1.2.2), z.1.2), z.2)

/-- The open disk `D` of dimension `n - m` of a vertex `x`: the points whose coordinates in the
directions `d ≥ m` lie inside the first intervals of `x`; the other coordinates are free. -/
def disk (m : ℕ) (x : LevelVertex K) :
    Set (Fin n → ℝ) :=
  {y | ∀ d : Fin n, m ≤ (d : ℕ) → leftEnd x d 0 < y d ∧ y d < rightEnd x d 0}

/-- The framed `n`-manifold of a vertex `x` of a level `K` of the framed `n`-dimensional
bordisms is *the product of an `m`-dimensional manifold with an open disk* of dimension `n - m`:
in each direction `d ≥ m` there is a single interval, and the graph of the manifold with its
framing is `M × D` for a graph `M` whose points have the coordinate `0` in these directions,
with tangent vectors and their values under the framing constant along the open box `D` of
these intervals.  So the framing is given by an `n`-framing of `M`, an isomorphism of
`TM ⊕ ℝ^(n-m)` with `ℝ^n`.  For `m ≥ n` the condition is empty. -/
def IsProductWithDisk (m : ℕ)
    (x : LevelVertex K) : Prop :=
  (∀ d : Fin n, m ≤ (d : ℕ) → (K d).len = 0) ∧
    ∃ M : Set (GraphInf (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0),
      (∀ z ∈ M, ∀ d : Fin n, m ≤ (d : ℕ) → z.1.1.2.1 d = 0) ∧
        x.1.2 0 = Set.image2 (diskShift m) M (disk m x)

/-- The algebra `𝒜` over `Δⁿ_{/K}` *is the topological chiral homology `∫_M 𝔸` as a bimodule*:
for an `n`-framed manifold `M` of dimension `m ≤ n`, perhaps with boundary, it is
`∫_{M × D} 𝔸`, `D` the open disk of dimension `n - m`, together with the `n - m` multiplications
that it gets from the disk and the actions of the chiral homology of the collars of the
boundary.  The product `M × D` is given as a vertex `x` of the level `K` of the framed
`n`-dimensional bordisms, with the intervals of the cuts of `M` in the first `m` directions and
one interval in each of the others.  The symmetric monoidal ∞-category is presented by `q`, the
map `t` exhibits `p` as its pullback along the cut functor, and `F` is a symmetric monoidal
functor on families of framed manifolds and cubes that restricts to topological chiral homology
as a functor on manifolds with their embeddings, and to the algebra `𝔸` on the unions of cubes.

The algebra `𝒜` has to lie over `Δⁿ_{/K}`: for `K = ([0], …, [0])` it is an algebra with `n`
compatible multiplications, and for `K = ([1], [0], …, [0])` a bimodule between two algebras
with `n - 1` compatible multiplications left over.  Its values on the grids subordinate to the
intervals of `x`, followed by `t`, have to be naturally equivalent, over pointed finite sets,
to the chiral homology of the parts of `M × D` over the boxes, with the maps that the
inclusions of these parts induce.  In the directions of the disk the boxes are little cubes in
`D`, whose inclusions give the multiplications; in the directions of `M` the part over a box
inside one interval is a collar of a cut, and its inclusion in a part between two cuts gives
an action.  That `𝒜` glues along the cuts by relative tensor products is no part of this
notion.

For `m = n` the disk is a point and `x` is any framed bordism, for `m = 0` and `M` a point it is
the open cube.

See more: lurie-classification-tft-cobordism-hypothesis p.91
Convention: as a colimit ∫_M 𝔸 is an object up to equivalence, so it and its structure are given by the property of being it; the disk D is the open box of the single intervals of M × D in its last n − m directions, collars are the parts over intervals, and all grids are kept. -/
def IsChiralHomologyBimodule {V C : SSet.{w}} (q : V ⟶ NFin.{w}) (p : C ⟶ NDelta.{w} n)
    (t : C ⟶ V) (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V) (F : FrOp.{w} n ⟶ V) (m : ℕ)
    (x : LevelVertex K) (𝒜 : NDelta.over.{w} K ⟶ C) :
    Prop :=
  m ≤ n ∧ IsProductWithDisk m x ∧
    (IsCutPullback q p t ∧
      (IsSymMonFunctor (FrOp.proj n) q F ∧
        ∃ F₁ : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying q : SSet.{w}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁) ∧
      AreNaturallyEquivalentOver q ((cubeFamilies n).ι ≫ F) 𝔸) ∧
    IsDeltaAlg (NDelta.overProj K) p 𝒜 ∧
    AreNaturallyEquivalentOver q
      (nerveMap (Grid.toOver : Grid.{w} K (leftEnd x) (rightEnd x) ⥤ _) ≫ 𝒜 ≫ t)
      (nerveMap (pieces x) ≫ FrOp.ofNerve n ≫ F)

end PBordFrGamma

end HigherBord

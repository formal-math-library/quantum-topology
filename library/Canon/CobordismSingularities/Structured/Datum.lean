import Canon.CobordismSingularities.Datum
import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.CobordismSingularities.Structured.Shift
import Canon.Lemmas.CobordismSingularities.Structured.StrataCompact
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Singularity data

A singularity datum of length `k` in dimension `n` consists of a space with a vector bundle of
rank `n - j` with inner product for every codimension `j ≤ k` and, over the space of every
positive codimension `i + 1`, a bundle of closed manifolds of dimension `i` with singularities of
the datum of length `i`, each of codimension `ζ ⊕ ℝ`, for the fibre `ζ` at its point.

The fibres are recorded without a choice of frame: a point and a vector of a stratum of the fibre
over `x`, a radial component and a vector of the fibre of the bundle at `x` have an image in the
bundle of the stratum.  Read through an orthonormal frame at `x` this is a link as in
`Canon.CobordismSingularities.Datum`, a cylinder in the directions from `i` on.

## Main definitions

* `CobordismSingularities.StructuredSingularityDatum n k`: singularity data of length `k`.
* `CobordismSingularities.StructuredSingularityDatum.bord X`: the bordisms of `X`-manifolds.
* `CobordismSingularities.StructuredSingularityDatum.below X`: the shorter datum.
* `CobordismSingularities.StructuredSingularityDatum.inclusion X`: the manifolds with empty
  deepest stratum.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

namespace CobordismSingularities

namespace StructuredShape

variable {n k : ℕ} (X : StructuredShape n k)

/-- The fibre at a label is compact when it is a closed manifold of the shorter shape through
every frame: a frame exists there, and at a time of the box each of its strata is compact. -/
theorem isCompact_fibre (i : Fin k)
    (h : ∀ α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber, X.IsLinkFibre i α)
    (x : (X.bundle i.succ).Base) :
    IsCompact (⋃ j, {e : ℕ → ℝ | ∃ z ∈ X.link i j, z.1.2.2.proj = x ∧ z.1.1.1 = e}) := by
  refine isCompact_iUnion fun j => ?_
  let e' := (trivializationAt (EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1))))
    (X.bundle i.succ).Fiber x).linearEquivAt ℝ x (mem_baseSet_trivializationAt _ _ x)
  have : FiniteDimensional ℝ ((X.bundle i.succ).Fiber x) := e'.symm.finiteDimensional
  have hr : Module.finrank ℝ ((X.bundle i.succ).Fiber x) = n - ((i : ℕ) + 1) := by
    rw [e'.finrank_eq, finrank_euclideanSpace_fin]
  let B := (stdOrthonormalBasis ℝ ((X.bundle i.succ).Fiber x)).reindex (finCongr hr)
  let t : Fin n → ℝ := fun d => if (d : ℕ) = i then 7 / 8 else 1 / 2
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  have hh : ∀ d : Fin n, (d : ℕ) < i → t d = 1 / 2 := fun d hd => if_neg hd.ne
  have ht : (t, s) ∈ boxFamily (linkIntervals n i) := fun d => by
    rcases lt_trichotomy (d : ℕ) i with hd | hd | hd
    · have hl : (morphismIndex n i d).len = 1 := by
        rw [morphismIndex_of_lt hd, SimplexCategory.len_mk]
      simp [t, linkIntervals, hd, hd.ne, endIntervals, hl]
      norm_num
    · simp [t, linkIntervals, hd, upperInterval]
      norm_num
    · simp [t, linkIntervals, hd.ne', not_lt.2 hd.le, IntSimplex.unitFamily]
      norm_num
  convert (((h ⟨x, B⟩).1 j).isCompact_pointsOver (0 : Fin 1) (T := {(t, s)})
    (Set.singleton_subset_iff.2 ht) isCompact_singleton).image continuous_fst using 1
  ext e
  constructor
  · rintro ⟨⟨⟨q, b, ⟨x', w⟩⟩, y⟩, hz, hx, rfl⟩
    obtain rfl : x' = x := hx
    refine ⟨(q.1, (t, s)), ⟨rfl, (((q.1, (t, s)), (q.2, linkDirection n i b (B.repr w))), y),
      ⟨ht, hh, b, B.repr w, rfl, ?_⟩, rfl⟩, rfl⟩
    exact (congrArg (fun v => ((q, (b, (⟨x', v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
      (LinearIsometryEquiv.symm_apply_apply B.repr w)).mpr hz
  · rintro ⟨_, ⟨-, z, ⟨-, -, b, v, -, hl⟩, rfl⟩, rfl⟩
    exact ⟨_, hl, rfl, rfl⟩

end StructuredShape

/-- A singularity datum of length `k ≤ n` in dimension `n`: for every `j ≤ k` a space with a
vector bundle of rank `n - j` with inner product, and over every space of codimension `i + 1` a
bundle of compact manifolds of dimension `i` without boundary with singularities of the datum of
length `i`, the fibre at `x` of codimension `ζ_x ⊕ ℝ`: read through any orthonormal frame at `x`
it is a closed cell of the bordisms of the shorter datum (`StructuredShape.IsLinkFibre`).  Near
every label each stratum of the fibres is a trivial family, on which the structures and the
identifications of the walls vary continuously, with product neighbourhoods of one width.  Every
fibre is compact (`isCompact_fibre`): the box is open, but only in the directions of the cylinder,
and the strata of a closed cell are proper over it.  So the bundle `p : E → X_{i+1}` is given
by an embedding over the labels into `ℝ^∞`, stratum by stratum.  In
length one the datum is a finite covering of the labels with a map to the regular labels covered
by isomorphisms of `ℝ ⊕ ζ₁` with `ζ₀`.

See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: small spaces; E_k in ℝ^∞ over X_k, for paracompact X_k no restriction, unique up to homotopy; a fibre's walls and collars are datum (c)(v) of an X′-manifold; bundle: strata locally trivial, structures, walls continuous, one collar width; radial first, as distance 1−t, in direction i; loop times 1/2 -/
structure StructuredSingularityDatum (n k : ℕ) where
  /-- The length is at most the dimension. -/
  length_le : k ≤ n
  /-- The space of labels of each codimension, with its bundle. -/
  bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ))
  /-- The stratum `j` of the links of codimension `i + 1`: for a point and vector, a radial
  component and a vector at the label, their images. -/
  link (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Set ((PointVector × (ℝ × (bundle i.succ).Total)) ×
    (bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total)
  /-- The identifications of the walls inside the links. -/
  linkWall (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) :
    Set ((((bundle i.succ).Base × PointVector) × PointVector) × PointVector)
  /-- Every fibre, read through a frame, is a closed manifold of the shorter datum. -/
  isLink : ∀ (i : Fin k) (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (bundle i.succ).Fiber),
    StructuredShape.IsLinkFibre ⟨bundle, link, linkWall⟩ i α
  /-- The fibres form bundles. -/
  isLinkBundle : ∀ i, StructuredShape.IsLinkBundle ⟨bundle, link, linkWall⟩ i
  /-- Every fibre is compact: the points of all its strata form a compact set; by default derived
  from `isLink`, as the strata of closed cells are proper over their boxes. -/
  isCompact_fibre : ∀ (i : Fin k) (x : (bundle i.succ).Base),
      IsCompact (⋃ j, {e : ℕ → ℝ | ∃ z ∈ link i j, z.1.2.2.proj = x ∧ z.1.1.1 = e}) :=
    fun i => StructuredShape.isCompact_fibre ⟨bundle, link, linkWall⟩ i (isLink i)

namespace StructuredSingularityDatum

variable {n k : ℕ}

/-- The bundles and links of a datum. -/
abbrev toStructuredShape (X : StructuredSingularityDatum n k) : StructuredShape n k :=
  ⟨X.bundle, X.link, X.linkWall⟩

/-- The shape of a datum has the laws of a datum. -/
theorem isDatumShape (X : StructuredSingularityDatum n k) : X.toStructuredShape.IsDatumShape :=
  ⟨X.length_le, X.isLink, X.isLinkBundle⟩

/-- The uncompleted bordisms of compact `X`-manifolds, for a singularity datum `X`: the
`Γ`-object of `n`-uple simplicial spaces of levels from which the bordism category of `X` is
completed, whose maps of pointed sets act by disjoint unions.  It is not the category itself,
which is any completion of it (`CobordismLurie.IsCompletionOfGamma`).  A simplex is a
smooth family of `X`-manifolds embedded in `ℝ^∞ × ℝ^n` with the open cone neighbourhoods removed,
cut along the intervals transversally to all strata, with, for every stratum, a structure in its
bundle and, along every stratum, the wall as a smooth bundle over it identified fibrewise
smoothly, and continuously in the point, with the pulled back links; near the wall it is exactly
the product with the radial half-line.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.99
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: the model of Calaque–Scheimbauer (Def. 9.10), not completed, which maps to complete (∞,n)-categories do not see; any length k ≤ n; coordinates and removed cones as in `SingularityDatum.bord`; walls are identified with the links by graphs on vectors, so with a splitting of tangent spaces, as data. -/
def bord (X : StructuredSingularityDatum n k) :
    SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  X.toStructuredShape.bord

/-- The datum of length `k` that a datum of length `k + 1` extends.

See more: lurie-classification-tft-cobordism-hypothesis p.98 -/
def below (X : StructuredSingularityDatum n (k + 1)) : StructuredSingularityDatum n k where
  bundle j := X.bundle (j.castLE (Nat.le_succ (k + 1)))
  link i j := X.link (i.castLE (Nat.le_succ k)) j
  linkWall i i' j := X.linkWall (i.castLE (Nat.le_succ k)) i' j
  length_le := (Nat.le_succ k).trans X.length_le
  isLink i α := X.isLink (i.castLE (Nat.le_succ k)) α
  isLinkBundle i := X.isLinkBundle (i.castLE (Nat.le_succ k))

/-- A bordism of the shorter datum as one of `X`: every stratum and every wall is moved off the
new hyperplane, to radial coordinate `1`, and the new stratum is empty; that this is a bordism of
`X` follows from the laws of the datum. -/
def toLonger (X : StructuredSingularityDatum n (k + 1)) {m l : ℕ} {K : Fin n → ℕ}
    (p : X.below.toStructuredShape.Tuple m K l)
    (h : X.toStructuredShape.IsTuple p.intervals (X.toStructuredShape.shiftGraphs p.strata)
        (StructuredShape.shiftWalls p.walls) := by
      exact StructuredShape.isTuple_shiftGraphs _ (StructuredSingularityDatum.isDatumShape _) _) :
    X.toStructuredShape.Tuple m K l :=
  ⟨(p.intervals, X.toStructuredShape.shiftGraphs p.strata, StructuredShape.shiftWalls p.walls), h⟩

/-- The inclusion of shorter data commutes with the spatial structure maps. -/
theorem toLonger_spatial (X : StructuredSingularityDatum n (k + 1)) {m l l' : ℕ} {K : Fin n → ℕ}
    (f : Fin (l' + 1) → Fin (l + 1)) (p : X.below.toStructuredShape.Tuple m K l) :
    X.toLonger (StructuredShape.Tuple.spatial f p) =
      StructuredShape.Tuple.spatial f (X.toLonger p) := by
  refine StructuredShape.Tuple.ext rfl (fun j β => ?_) fun i j β => ?_
  · show X.toStructuredShape.shiftGraphs (fun j β => GraphInf.map f ⁻¹' p.strata j β) j β =
      GraphInf.map f ⁻¹' X.toStructuredShape.shiftGraphs p.strata j β
    induction j using Fin.lastCases with
    | last => simp [StructuredShape.shiftGraphs]
    | cast j =>
      simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
      exact (GraphInf.preimage_map_shift 1 f _).symm
  · show StructuredShape.shiftWalls (fun i j β => WallGraph.map f ⁻¹' p.walls i j β) i j β =
      WallGraph.map f ⁻¹' StructuredShape.shiftWalls p.walls i j β
    induction i using Fin.lastCases with
    | last => simp [StructuredShape.shiftWalls]
    | cast i =>
      simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
      exact (WallGraph.preimage_map_shift f _).symm

/-- The inclusion of shorter data commutes with the simplicial structure maps. -/
theorem toLonger_reindex (X : StructuredSingularityDatum n (k + 1)) {m l : ℕ} {K K' : Fin n → ℕ}
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.below.toStructuredShape.Tuple m K l) :
    X.toLonger (StructuredShape.Tuple.reindex g p) =
      StructuredShape.Tuple.reindex g (X.toLonger p) := by
  refine StructuredShape.Tuple.ext rfl (fun j β => ?_) fun i j β => ?_
  · show X.toStructuredShape.shiftGraphs (fun j β =>
        p.strata j β ∩ {z | z.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}) j β =
      X.toStructuredShape.shiftGraphs p.strata j β ∩
        {z | z.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}
    induction j using Fin.lastCases with
    | last => simp [StructuredShape.shiftGraphs]
    | cast j =>
      simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
      exact Set.image_inter_preimage (GraphInf.shift 1) _
        {z | z.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}
  · show StructuredShape.shiftWalls (fun i j β =>
        p.walls i j β ∩ {w | w.1.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}) i j β =
      StructuredShape.shiftWalls p.walls i j β ∩
        {w | w.1.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}
    induction i using Fin.lastCases with
    | last => simp [StructuredShape.shiftWalls]
    | cast i =>
      simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
      exact Set.image_inter_preimage WallGraph.shift _
        {w | w.1.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}

/-- The inclusion of shorter data commutes with the action of pointed maps. -/
theorem toLonger_gamma (X : StructuredSingularityDatum n (k + 1)) {m m' l : ℕ} {K : Fin n → ℕ}
    (f : Fin (m + 1) → Fin (m' + 1)) (p : X.below.toStructuredShape.Tuple m K l) :
    X.toLonger (StructuredShape.Tuple.gamma f p) =
      StructuredShape.Tuple.gamma f (X.toLonger p) := by
  refine StructuredShape.Tuple.ext rfl (fun j b => ?_) fun i j b => ?_
  · show X.toStructuredShape.shiftGraphs
        (fun j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.strata j β) j b =
      ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), X.toStructuredShape.shiftGraphs p.strata j β
    induction j using Fin.lastCases with
    | last => simp [StructuredShape.shiftGraphs]
    | cast j =>
      simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
      exact Set.image_iUnion₂ _ _
  · show StructuredShape.shiftWalls
        (fun i j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.walls i j β) i j b =
      ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), StructuredShape.shiftWalls p.walls i j β
    induction i using Fin.lastCases with
    | last => simp [StructuredShape.shiftWalls]
    | cast i =>
      simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
      exact Set.image_iUnion₂ _ _

/-- The inclusion of the bordisms of the shorter datum as those in which the stratum of the
greatest codimension is empty, moved off the new hyperplane to radial coordinate `1`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the manifolds with empty M_(k+1), their walls moved along, as `SingularityDatum.inclusion`; another positive radial coordinate gives a naturally homotopic map. -/
def inclusion (X : StructuredSingularityDatum n (k + 1)) : X.below.bord ⟶ X.bord where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p => X.toLonger p
          naturality := fun L L' f => by
            ext p : 3
            exact X.toLonger_spatial f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact X.toLonger_reindex (fun d => (g.unop d).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact X.toLonger_gamma f.hom.toFun p

end StructuredSingularityDatum

end CobordismSingularities

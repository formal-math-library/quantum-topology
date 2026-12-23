import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.Structured.Bord.Sanity
import Canon.CobordismSingularities.Structured.Datum
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.MarkedCircles
import Canon.Lemmas.CobordismSingularities.SliceBox
import Canon.Lemmas.CobordismSingularities.Structured.Completion
import Canon.Lemmas.CobordismSingularities.Structured.CoveringLink
import Canon.Lemmas.CobordismSingularities.Structured.FiniteCovering
import Canon.Lemmas.CobordismSingularities.Structured.InclusionHeight
import Canon.Lemmas.CobordismSingularities.Structured.InclusionHomotopy
import Canon.Lemmas.CobordismSingularities.Structured.InclusionImage
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.PointLink
import Canon.Lemmas.CobordismSingularities.Structured.TautologicalPoint
import Canon.Lemmas.CobordismSingularities.Structured.TautologicalWall
import Canon.Models.CobordismSingularities.TwistedPoint
import Canon.Topology.Models.MobiusBundle
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for singularity data and their bordisms

The bordisms.

* Points lie where the radial coordinates of deeper codimensions are not negative; with one
  interval in a direction `d` the strata of codimension greater than `d` are empty.
* A point where a radial coordinate vanishes lies on the wall over a point of that stratum at the
  same time: its value is that of the link at a point over the label, for the radial component of
  its vector and the value of the vector of the stratum.  Every point of the link over the label
  of a point of a stratum gives points with every small radial coordinate, zero included.
* The identification of a wall has one value at every source, its point lies over the point of
  the stratum and depends on no vector; at corners the identifications agree.
* A map of parameters pulls back along the map of extended simplices of the same vertices.
* Different places have no common point; over `⟨0⟩` there is only the empty tuple; the fold is
  the union, stratum by stratum and wall by wall, and a map that keeps one place keeps its
  bordism.
* In length zero the bordisms are the tuples of disjoint bordisms with a structure in the bundle.

The data and the shorter datum.

* The image of a link is single valued, and at a point of a link different vectors have different
  values: the fibre has codimension `ζ ⊕ ℝ`.
* A label or a point of a link may not jump with the label, nor may a point leave every finite
  set of coordinates near one; the shape of a datum keeps the identifications inside its links,
  which are continuous over the labels, and near a label the walls have one width.
* Without labels in between the links are closed manifolds; a link of infinitely many points
  going to infinity is none, and the fibre of the double cover over `1` is its two roots; a
  fibre may be a circle, compact, whose tangent vectors have nonzero values.
* A stratum that reaches a deeper one without a link there, or an identification where the links
  of links have no points, gives no datum.
* No datum is longer than its dimension.
* Any map of bundles from a line plus the singular bundle to the regular one gives a point as
  link; so does a frame of a plane for the tautological bundle over the classifying space.
* Domain walls have their datum over classifying spaces, two copies of `BO(n + 1)` and `BO(n)`;
  at a frame of a plane its link is that of the framed variant.
* The shorter datum has the same bundles and links; the inclusion keeps the intervals, puts every
  stratum and wall at the radial coordinate `1`, keeps the embedding otherwise, leaves the last
  ones empty, and is injective: its image is exactly the bordisms with empty last stratum and
  radial coordinate `1`.  That coordinate is harmless: at any other positive one a bordism lands
  in the same component and the whole map is naturally homotopic, and for framed data it is the
  inclusion of framed bordisms.
* A datum of length one is a finite covering of the labels with a map to the regular labels
  covered by isomorphisms of `ℝ ⊕ ζ₁` with `ζ₀`, and every such covering embedded in some `ℝ^r`
  is one.
* In length one the inclusion is the map to the bordisms out of manifolds with a structure in the
  bundle of the regular labels, and the point is in its image; next to the singular points of a
  bordism of the shorter datum are the points of the links of the datum.
-/

namespace CobordismSingularities.StructuredDatumSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff OnePoint

/-! ### The bordisms -/

section Bordisms

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {m : SegalGamma}
  {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The points of a bordism lie where the radial coordinates of the codimensions greater than
that of their stratum are not negative. -/
theorem radial_nonneg (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    {z : X.toStructuredShape.Graph j L.unop.len} (hz : z ∈ p.1.2.1 j β) (i : Fin k)
    (hij : (j : ℕ) < (i : ℕ) + 1) : 0 ≤ z.1.1.1 (radialCoord k i) := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  show 0 ≤ extendZero r q.1.1.1 (radialCoord k i)
  unfold extendZero
  split
  · exact q.2.2 ⟨_, ‹_›⟩ (by show k - ((i : ℕ) + 1) < k - (j : ℕ); omega)
  · exact le_rfl

/-- With one interval in the direction `d`, the strata of codimension greater than `d` are
empty. -/
theorem stratum_eq_empty (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (d : Fin n)
    (hd : (d : ℕ) < j) (hK : (K.unop d).len = 0) (β : Fin m) : p.1.2.1 j β = ∅ := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, hx, -⟩ := (hσ β).2.2.exists_mem hz
  have hn : n - (j : ℕ) + d < n := by
    have := X.length_le
    have := j.is_lt
    omega
  exact Set.notMem_empty x (((σ β).eq_empty_of_lt_of_eq_zero d hn hK) ▸ hx)

/-- At the stratum `i + 1` itself the radial coordinate of codimension `i + 1` is zero, for
points and vectors. -/
theorem radial_self_eq_zero (p : ((X.bord.obj m).obj K).obj L) (i : Fin k) (β : Fin m)
    {z : X.toStructuredShape.Graph i.succ L.unop.len} (hz : z ∈ p.1.2.1 i.succ β) :
    z.1.1.1 (radialCoord k i) = 0 ∧ z.1.2.1 (radialCoord k i) = 0 := by
  refine p.2.2.1 i.succ β z hz _ ?_
  have := i.is_lt
  unfold radialCoord stratumCoords
  simp only [Fin.val_succ, Set.mem_ofPred_eq]
  omega

/-- The point and the vector of a wall lie over those of the stratum, at radial coordinate
`0`. -/
theorem wall_over_stratum (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) {w : WallGraph n L.unop.len}
    (hw : w ∈ p.1.2.2 i j β) :
    (stratumCoords k (i + 1)).indicator w.2.1 = w.1.1.1.1 ∧
      (stratumCoords k (i + 1)).indicator w.2.2 = w.1.1.2.1 ∧
      w.2.1 (radialCoord k i) = 0 ∧ w.2.2 (radialCoord k i) = 0 := by
  obtain ⟨ι, hW, -, -, hproj, -⟩ := p.2.2.2.1 i j β
  rw [hW] at hw
  obtain ⟨q, hq, rfl⟩ := hw
  exact hproj q hq

/-- The identification of a wall is a map: one value at every source; its point depends only on
the point of the stratum and that of the link. -/
theorem wall_single_valued (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) {w w' : WallGraph n L.unop.len}
    (hw : w ∈ p.1.2.2 i j β) (hw' : w' ∈ p.1.2.2 i j β) :
    (w.1 = w'.1 → w = w') ∧ (w.1.1.1 = w'.1.1.1 → w.1.2.1 = w'.1.2.1 → w.2.1 = w'.2.1) := by
  obtain ⟨ι, hW, -, -, -, hpt, -⟩ := p.2.2.2.1 i j β
  rw [hW] at hw hw'
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨q', hq', rfl⟩ := hw'
  exact ⟨fun h => Prod.ext h (congrArg ι h), fun h1 h2 => hpt q hq q' hq' h1 h2⟩

/-- Different vectors of the stratum and the link give different vectors of the wall. -/
theorem wall_injective (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) {w w' : WallGraph n L.unop.len}
    (hw : w ∈ p.1.2.2 i j β) (hw' : w' ∈ p.1.2.2 i j β) (h : w.2 = w'.2)
    (ht : w.1.1.1.2 = w'.1.1.1.2) (hv : w.1.1.2.2 = w'.1.1.2.2) : w = w' := by
  obtain ⟨ι, hW, -, hinj, -⟩ := p.2.2.2.1 i j β
  rw [hW] at hw hw'
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨q', hq', rfl⟩ := hw'
  have e : q = q' := hinj hq hq' (Prod.ext h (Prod.ext ht hv))
  rw [e]

/-- The wall has a point and vector at every vector of the stratum and every vector of the link
over its label, and there only. -/
theorem wall_domain (p : ((X.bord.obj m).obj K).obj L) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (β : Fin m) (q : FamilyVector n L.unop.len × PointVector) :
    (∃ y, (q, y) ∈ p.1.2.2 i j β) ↔
      ∃ zS ∈ p.1.2.1 i.succ β, ∃ zE ∈ X.link i j,
        zE.1.2.2.proj = zS.2.proj ∧ q = (zS.1, zE.1.1) := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i j β
  rw [hW]
  constructor
  · rintro ⟨y, q', hq', h⟩
    obtain rfl : q' = q := congrArg Prod.fst h
    exact hq'
  · exact fun hq => ⟨ι q, q, hq, rfl⟩

/-- A point where the radial coordinate of codimension `i + 1` vanishes lies on the wall over a
point of the stratum `i + 1` at the same time, and its value is that of a vector of the link at
the label of that point: with the radial component of its vector and the value of the vector of
the stratum. -/
theorem exists_stratum_of_radial_eq_zero (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {z : X.toStructuredShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) L.unop.len}
    (hz : z ∈ p.1.2.1 (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h0 : z.1.1.1 (radialCoord k i) = 0) :
    ∃ zS ∈ p.1.2.1 i.succ β, zS.1.1.2 = z.1.1.2 ∧ zS.1.2.2 = z.1.2.2 ∧
      (stratumCoords k (i + 1)).indicator z.1.1.1 = zS.1.1.1 ∧
      ∃ zE ∈ X.link i j,
        zE.1.2 = (z.1.2.1 (radialCoord k i), zS.2) ∧ z.2 = zE.2 := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i j β
  have hlt : z.1.1.1 (radialCoord k i) < ε z.1.1.2 :=
    h0 ▸ hpos _ (StructuredShape.Tuple.subset_box p _ β hz)
  obtain ⟨zS, hS, zE, hE, q, hq, a, b, -, hv, h1, h2, h3⟩ := (hε z hlt).1 hz
  obtain ⟨hp1, -, hp0, hp0'⟩ := wall_over_stratum p i j β hq
  dsimp only at hp1 hp0 hp0'
  have ea : a = 0 := by
    have h := congrFun (congrArg (fun y : TotalInf n L.unop.len => y.1) h1) (radialCoord k i)
    rw [h0] at h
    simp only [Pi.add_apply, Pi.single_eq_same, hp0, add_zero] at h
    exact h.symm
  have eb : z.1.2.1 (radialCoord k i) = b := by
    rw [h2]
    simp only [Pi.add_apply, Pi.single_eq_same, hp0', add_zero]
  refine ⟨zS, hS, by rw [h1], by rw [h2], ?_, zE, hE, ?_, h3⟩
  · rw [h1, ea, Pi.single_zero, zero_add]
    exact hp1
  · rw [eb]
    exact hv

/-- Over a point of a stratum every point of the link at its label gives, along the wall, points
with every small radial coordinate, zero included. -/
theorem exists_near_of_link (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {zS : X.toStructuredShape.Graph i.succ L.unop.len} (hS : zS ∈ p.1.2.1 i.succ β)
    {zE : (PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (hE : zE ∈ X.link i j) (hv : zE.1.2.2 = zS.2) :
    ∃ y : PointVector, ((zS.1, zE.1.1), y) ∈ p.1.2.2 i j β ∧ ∃ δ > 0, ∀ a : ℝ, 0 ≤ a → a < δ →
      ((((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
          (Pi.single (radialCoord k i) zE.1.2.1 + y.2, zS.1.2.2)), zE.2) :
        X.toStructuredShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) L.unop.len) ∈
          p.1.2.1 (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  obtain ⟨y, hy⟩ := (wall_domain p i j β (zS.1, zE.1.1)).2
    ⟨zS, hS, zE, hE, congrArg TotalSpace.proj hv, rfl⟩
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i j β
  refine ⟨y, hy, ε zS.1.1.2, hpos _ (StructuredShape.Tuple.subset_box p _ β hS),
    fun a ha haε => ?_⟩
  refine (hε _ ?_).2
    ⟨zS, hS, zE, hE, y, hy, a, zE.1.2.1, ha, Prod.ext rfl hv, rfl, rfl, rfl⟩
  show ((Pi.single (radialCoord k i) a : ℕ → ℝ) + y.1) (radialCoord k i) < ε zS.1.1.2
  have hy0 : y.1 (radialCoord k i) = 0 := (wall_over_stratum p i j β hy).2.2.1
  simp only [Pi.add_apply, Pi.single_eq_same, hy0, add_zero]
  exact haε

/-- At a corner of codimensions `i' + 1 < i + 1` the point of the deeper wall that a point of the
wall inside a link gives is the point that the shallower wall gives over it. -/
theorem corner_agree (p : ((X.bord.obj m).obj K).obj L) (i : Fin k) (i' : Fin (i : ℕ))
    (j : Fin ((i' : ℕ) + 1)) (β : Fin m) {zS : X.toStructuredShape.Graph i.succ L.unop.len}
    (hS : zS ∈ p.1.2.1 i.succ β)
    {eS : (PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (heS : eS ∈ X.link i i'.succ) (hv : eS.1.2 = (0, zS.2)) {y e' q q' : PointVector}
    (hy : ((zS.1, eS.1.1), y) ∈ p.1.2.2 i i'.succ β)
    (hq : ((((y.1, zS.1.1.2), (y.2, zS.1.2.2)), e'), q) ∈ p.1.2.2 (i'.castLE i.isLt.le) j β)
    (hq' : (((zS.2.proj, eS.1.1), e'), q') ∈ X.linkWall i i' j) :
    ((zS.1, q'), q) ∈ p.1.2.2 i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.2.1 i i' j β
  have hεpos := hpos _ (StructuredShape.Tuple.subset_box p _ β hS)
  have h := hε zS hS eS heS y e' q q' 0 0 0 0 le_rfl hεpos le_rfl hεpos hv hy
    (by simpa only [Pi.single_zero, zero_add] using hq) hq'
  simpa only [Pi.single_zero, zero_add, sub_zero] using h

/-- The bordisms in two places of a tuple have no point in common, in any stratum. -/
theorem places_disjoint (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) {β β' : Fin m}
    (hne : β ≠ β') {z w : X.toStructuredShape.Graph j L.unop.len} (hz : z ∈ p.1.2.1 j β)
    (hw : w ∈ p.1.2.1 j β') : z.1.1 ≠ w.1.1 := by
  intro h
  obtain ⟨U, -, hzU, hU⟩ := (p.2.1 j).exists_isOpen β hz
  exact hne (hU β' w hw (h ▸ hzU)).symm

/-- A restriction to fewer intervals has exactly the old points and walls over the box of the new
ones. -/
theorem restriction_mem {K' : (Fin n → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (p : ((X.bord.obj m).obj K).obj L) :
    (∀ (j : Fin (k + 1)) (β : Fin m) (z : X.toStructuredShape.Graph j L.unop.len),
      z ∈ ((((X.bord.obj m).map g).app L) p).1.2.1 j β ↔
        z ∈ p.1.2.1 j β ∧
          z.1.1.2 ∈ boxFamily ((((X.bord.obj m).map g).app L) p).1.1) ∧
    ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m) (w : WallGraph n L.unop.len),
      w ∈ ((((X.bord.obj m).map g).app L) p).1.2.2 i j β ↔
        w ∈ p.1.2.2 i j β ∧
          w.1.1.1.2 ∈ boxFamily ((((X.bord.obj m).map g).app L) p).1.1 :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- Along a map of parameters the intervals are pulled back and the points and walls are the
preimages under the map of extended simplices of the same vertices. -/
theorem bord_map_spatial {L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (p : ((X.bord.obj m).obj K).obj L) :
    (∀ d, (((X.bord.obj m).obj K).map θ p).1.1 d = (p.1.1 d).spatial θ.unop.toOrderHom) ∧
      (∀ (j : Fin (k + 1)) (β : Fin m), (((X.bord.obj m).obj K).map θ p).1.2.1 j β =
        GraphInf.map θ.unop.toOrderHom ⁻¹' p.1.2.1 j β) ∧
      ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
        (((X.bord.obj m).obj K).map θ p).1.2.2 i j β =
          WallGraph.map θ.unop.toOrderHom ⁻¹' p.1.2.2 i j β :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Over `⟨0⟩` two tuples with the same intervals agree: both are empty. -/
theorem eq_of_intervals_eq (p q : ((X.bord.obj (0 : ℕ)).obj K).obj L) (h : p.1.1 = q.1.1) :
    p = q :=
  Subtype.ext (Prod.ext h (Prod.ext (funext fun _ => funext fun β => Fin.elim0 β)
    (funext fun _ => funext fun _ => funext fun β => Fin.elim0 β)))

/-- The fold map `⟨2⟩ → ⟨1⟩` takes two disjoint bordisms to their union, stratum by stratum and
wall by wall. -/
theorem fold_union (p : ((X.bord.obj (2 : ℕ)).obj K).obj L) :
    (∀ j : Fin (k + 1),
      ((((X.bord.map (SegalGamma.ofFun (m := 2) (m' := 1) fun _ => 1)).app K).app L) p).1.2.1
        j 0 = p.1.2.1 j 0 ∪ p.1.2.1 j 1) ∧
    ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
      ((((X.bord.map (SegalGamma.ofFun (m := 2) (m' := 1) fun _ => 1)).app K).app L) p).1.2.2
        i j 0 = p.1.2.2 i j 0 ∪ p.1.2.2 i j 1 := by
  constructor
  · intro j
    ext z
    show z ∈ ⋃ β : Fin 2, ⋃ (_ : _), p.1.2.1 j β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Set.mem_union, Fin.exists_fin_two]
    exact or_congr (and_iff_right (by rfl)) (and_iff_right (by rfl))
  · intro i j
    ext z
    show z ∈ ⋃ β : Fin 2, ⋃ (_ : _), p.1.2.2 i j β ↔ _
    simp only [Set.mem_iUnion, exists_prop, Set.mem_union, Fin.exists_fin_two]
    exact or_congr (and_iff_right (by rfl)) (and_iff_right (by rfl))

/-- The map of pointed sets that keeps one of two places gives the bordism of that place. -/
theorem projection_keeps
    (p : ((X.bord.obj (2 : ℕ)).obj K).obj L) (β : Fin 2) (j : Fin (k + 1)) :
    ((((X.bord.map (SegalGamma.segalMorphism 2 β)).app K).app L) p).1.2.1 j 0 = p.1.2.1 j β := by
  ext z
  show z ∈ ⋃ α : Fin 2, ⋃ (_ : _), p.1.2.1 j α ↔ _
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun hz => ⟨β, ?_, hz⟩⟩
  · rintro ⟨α, hα, hz⟩
    fin_cases α <;> fin_cases β <;> first | exact hz | exact absurd hα (by decide)
  · exact if_pos rfl

/-- A point over a vertex of the parameter in the pullback along a map of simplices is the point
over the image of that vertex. -/
theorem spatial_vertex {L' : SimplexCategoryᵒᵖ} (e : L ⟶ L')
    (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    (v : Fin (L'.unop.len + 1)) (x : ℕ → ℝ) (t : Fin n → ℝ) (w : (ℕ → ℝ) × (Fin n → ℝ))
    (c : (X.bundle j).Total) :
    (((x, (t, ExtSimplex.vertex v)), w), c) ∈ (((X.bord.obj m).obj K).map e p).1.2.1 j β ↔
      (((x, (t, ExtSimplex.vertex (e.unop.toOrderHom v))), w), c) ∈ p.1.2.1 j β := by
  show (((x, (t, ExtSimplex.map (fun i => e.unop.toOrderHom i) (ExtSimplex.vertex v))), w), c) ∈
    p.1.2.1 j β ↔ _
  rw [ExtSimplex.map_vertex]

/-- A restriction to fewer intervals has, as its `r`-th interval of a direction, the interval with
the image of `r` as number. -/
theorem restriction_intervals {K' : (Fin n → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (p : ((X.bord.obj m).obj K).obj L) (d : Fin n) (r : Fin ((K'.unop d).len + 1))
    (s : ExtSimplex L.unop.len) :
    (((((X.bord.obj m).map g).app L) p).1.1 d).a r s =
        (p.1.1 d).a ((g.unop d).toOrderHom r) s ∧
      (((((X.bord.obj m).map g).app L) p).1.1 d).b r s =
        (p.1.1 d).b ((g.unop d).toOrderHom r) s :=
  ⟨rfl, rfl⟩

/-- The shape of a datum has the bundles, the links and the identifications inside the links of
the datum. -/
theorem toStructuredShape_data (X : StructuredSingularityDatum n k) :
    (∀ j, X.toStructuredShape.bundle j = X.bundle j) ∧
      (∀ i j, X.toStructuredShape.link i j = X.link i j) ∧
      ∀ i i' j, X.toStructuredShape.linkWall i i' j = X.linkWall i i' j :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The link read through a rotated frame is the rotated link: the vector with frame coordinates
`v` in the new frame is the one with coordinates `h v` in the old one. -/
theorem frameCylinder_rotate (X : StructuredSingularityDatum n k) (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber)
    (h : Matrix.orthogonalGroup (Fin (n - ((i : ℕ) + 1))) ℝ) (j : Fin ((i : ℕ) + 1))
    (z : (X.toStructuredShape.truncate i i.isLt.le).Graph j 0) :
    z ∈ X.toStructuredShape.frameCylinder i (OrthonormalFrameB.rotate h α) j ↔
      ∃ b v, z.1.2.2 = linkDirection n i b v ∧
        ((z.1.1, (z.1.2.1, linkDirection n i b
          (Matrix.toEuclideanLin (h : Matrix _ _ ℝ) v))), z.2) ∈
            X.toStructuredShape.frameCylinder i α j := by
  have hr : ∀ c, (OrthonormalFrameB.rotate h α).basis.repr.symm c =
      α.basis.repr.symm (Matrix.toEuclideanLin (h : Matrix _ _ ℝ) c) := fun c => by
    rw [← OrthonormalBasis.sum_repr_symm, ← OrthonormalBasis.sum_repr_symm]
    show ∑ a, c a • precompBasis h α.basis a = _
    simp only [precompBasis_apply, Finset.smul_sum, smul_smul, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by rw [mul_comm]
  constructor
  · rintro ⟨hb, ht, b, v, hv, hz⟩
    exact ⟨b, v, hv, hb, ht, b, _, rfl, hr v ▸ hz⟩
  · rintro ⟨b, v, hv, hb, ht, b', v', hv', hz⟩
    have hi : (i : ℕ) < n := i.isLt.trans_le X.length_le
    obtain rfl : b = b' := by simpa [linkDirection] using congrFun hv' ⟨i, hi⟩
    obtain rfl : Matrix.toEuclideanLin (h : Matrix _ _ ℝ) v = v' := PiLp.ext fun a => by
      have he := congrFun hv' ⟨(i : ℕ) + 1 + a, by omega⟩
      simp only [linkDirection, dif_pos (show (i : ℕ) < (i : ℕ) + 1 + (a : ℕ) by omega)] at he
      simpa [Nat.add_sub_cancel_left] using he
    exact ⟨hb, ht, b, v, hv, (hr v).symm ▸ hz⟩

end Bordisms

/-- In length zero the bordisms are the tuples of disjoint bordisms with a structure in the
bundle. -/
theorem range_bord_zero {n : ℕ} (X : StructuredSingularityDatum n 0) {m : SegalGamma}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} :
    Set.range (fun p : ((X.bord.obj m).obj K).obj L => (p.1.1, p.1.2.1 0)) =
        Set.range (fun q : StableStrTuple (EuclideanSpace ℝ (Fin n)) (X.bundle 0).Fiber n n m
          (fun d => (K.unop d).len) L.unop.len => q.1) ∧
      Function.Injective fun p : ((X.bord.obj m).obj K).obj L => (p.1.1, p.1.2.1 0) := by
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, fun p q h => ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨(p.1.1, p.1.2.1 0), (isBundleStratum_zero_iff (j := 0) _ _).1
      ((StructuredShape.isTuple_zero_iff _ _ _ _).1 p.2)⟩, rfl⟩
  · rintro ⟨⟨⟨I, G⟩, hq⟩, rfl⟩
    let G' : ∀ j : Fin 1, Fin m → Set (X.toStructuredShape.Graph j L.unop.len) :=
      Fin.cases G fun a => a.elim0
    exact ⟨⟨(I, G', fun i => i.elim0), (StructuredShape.isTuple_zero_iff _ _ _ _).2
      ((isBundleStratum_zero_iff (j := 0) _ _).2 hq)⟩, rfl⟩
  · refine Subtype.ext (Prod.ext (congrArg (fun t => t.1) h :) (Prod.ext (funext fun j => ?_)
      (funext fun i => i.elim0)))
    obtain rfl : j = 0 := Fin.eq_zero j
    exact (congrArg (fun t => t.2) h :)

/-- In length zero forgetting the codimensions is an isomorphism of `Γ`-objects with the bordisms
with a structure in the bundle: it is bijective and commutes with every structure map. -/
theorem exists_bord_zero_comparison {n : ℕ} (X : StructuredSingularityDatum n 0) :
    ∃ φ : X.bord ⟶ PBordStrGamma (EuclideanSpace ℝ (Fin n)) (X.bundle 0).Fiber n n,
      (∀ m K L (p : ((X.bord.obj m).obj K).obj L),
        (((φ.app m).app K).app L p).1 = (p.1.1, p.1.2.1 0)) ∧
      ∀ m K L, Function.Bijective (((φ.app m).app K).app L) := by
  refine ⟨{ app := fun m =>
      { app := fun K => { app := fun L => ↾fun p => ⟨(p.1.1, p.1.2.1 0),
          (isBundleStratum_zero_iff (j := 0) _ _).1
            ((StructuredShape.isTuple_zero_iff _ _ _ _).1 p.2)⟩, naturality := fun L L' e => ?_ },
        naturality := fun K K' g => ?_ }, naturality := fun m m' f => ?_ },
    fun m K L p => rfl, fun m K L =>
      ⟨fun p p' e => (range_bord_zero X).2 (congrArg Subtype.val e), fun y => ?_⟩⟩
  · ext p
    exact Subtype.ext rfl
  · ext L p
    exact Subtype.ext rfl
  · ext K L p
    exact Subtype.ext rfl
  · have hy : y.1 ∈ Set.range fun q : StableStrTuple (EuclideanSpace ℝ (Fin n)) (X.bundle 0).Fiber
        n n m (fun d => (K.unop d).len) L.unop.len => q.1 := ⟨y, rfl⟩
    rw [← (range_bord_zero X).1] at hy
    obtain ⟨p, hp⟩ := hy
    exact ⟨p, Subtype.ext hp⟩

/-! ### The shorter datum and the inclusion -/

section Maps

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The shorter datum keeps the bundles. -/
theorem below_bundle (j : Fin (k + 1)) : X.below.bundle j = X.bundle j.castSucc := rfl

/-- The shorter datum keeps the links. -/
theorem below_link (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    X.below.link i j = X.link i.castSucc j := rfl

/-- The shorter datum keeps the identifications inside the links. -/
theorem below_linkWall (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) :
    X.below.linkWall i i' j = X.linkWall i.castSucc i' j := rfl

variable {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The inclusion keeps the intervals. -/
theorem inclusion_intervals (p : ((X.below.bord.obj m).obj K).obj L) :
    (((X.inclusion.app m).app K).app L p).1.1 = p.1.1 := rfl

/-- The inclusion moves every stratum of the shorter datum to the radial coordinate `1`. -/
theorem inclusion_castSucc (p : ((X.below.bord.obj m).obj K).obj L) (j : Fin (k + 1))
    (β : Fin m) :
    (((X.inclusion.app m).app K).app L p).1.2.1 j.castSucc β =
      GraphInf.shift 1 '' p.1.2.1 j β := by
  show X.toStructuredShape.shiftGraphs p.1.2.1 j.castSucc β = _
  simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
  rfl

/-- The inclusion moves every wall along: `1` in front of the points, `0` in front of the
vectors. -/
theorem inclusion_wall (p : ((X.below.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    (((X.inclusion.app m).app K).app L p).1.2.2 i.castSucc j β =
      WallGraph.shift '' p.1.2.2 i j β := by
  show StructuredShape.shiftWalls p.1.2.2 i.castSucc j β = _
  simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]

/-- An included bordism has empty last stratum and empty last wall. -/
theorem inclusion_last (p : ((X.below.bord.obj m).obj K).obj L) (β : Fin m) :
    (((X.inclusion.app m).app K).app L p).1.2.1 (Fin.last (k + 1)) β = ∅ ∧
      ∀ j, (((X.inclusion.app m).app K).app L p).1.2.2 (Fin.last k) j β = ∅ := by
  constructor
  · show X.toStructuredShape.shiftGraphs p.1.2.1 (Fin.last (k + 1)) β = _
    simp only [StructuredShape.shiftGraphs, Fin.lastCases_last]
  · intro j
    show StructuredShape.shiftWalls p.1.2.2 (Fin.last k) j β = _
    simp only [StructuredShape.shiftWalls, Fin.lastCases_last]

/-- An included bordism lies at the radial coordinate `1` of the greatest codimension. -/
theorem inclusion_radial (p : ((X.below.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    {z : X.toStructuredShape.Graph j.castSucc L.unop.len}
    (hz : z ∈ (((X.inclusion.app m).app K).app L p).1.2.1 j.castSucc β) :
    z.1.1.1 (radialCoord (k + 1) k) = 1 ∧ z.1.2.1 (radialCoord (k + 1) k) = 0 := by
  rw [inclusion_castSucc] at hz
  obtain ⟨w, -, rfl⟩ := hz
  rw [show radialCoord (k + 1) k = 0 from Nat.sub_self (k + 1)]
  exact ⟨rfl, rfl⟩

/-- The inclusion keeps the embedding: at every point of an included bordism the coordinates after
the new radial one, of the point and of the vector, the time and the value are those of a point of
the bordism. -/
theorem inclusion_keeps_embedding (p : ((X.below.bord.obj m).obj K).obj L) (j : Fin (k + 1))
    (β : Fin m) {z : X.toStructuredShape.Graph j.castSucc L.unop.len}
    (hz : z ∈ (((X.inclusion.app m).app K).app L p).1.2.1 j.castSucc β) :
    ∃ w ∈ p.1.2.1 j β, z.1.1.2 = w.1.1.2 ∧ z.2 = w.2 ∧
      ∀ q, z.1.1.1 (q + 1) = w.1.1.1 q ∧ z.1.2.1 (q + 1) = w.1.2.1 q := by
  rw [inclusion_castSucc] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The inclusion is injective on every level. -/
theorem inclusion_injective :
    Function.Injective fun p : ((X.below.bord.obj m).obj K).obj L =>
      ((X.inclusion.app m).app K).app L p := by
  intro p q h
  refine Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h :) (Prod.ext ?_ ?_))
  · funext j β
    have h1 : GraphInf.shift 1 '' p.1.2.1 j β = GraphInf.shift 1 '' q.1.2.1 j β := by
      rw [← inclusion_castSucc, ← inclusion_castSucc]
      exact congrArg (fun t => t.1.2.1 j.castSucc β) h
    exact Set.image_injective.2 (GraphInf.shift_injective 1) h1
  · funext i j β
    have h1 : WallGraph.shift '' p.1.2.2 i j β = WallGraph.shift '' q.1.2.2 i j β := by
      rw [← inclusion_wall, ← inclusion_wall]
      exact congrArg (fun t => t.1.2.2 i.castSucc j β) h
    refine Set.image_injective.2 (fun w w' hw => ?_) h1
    exact Prod.ext (Prod.ext (Prod.ext
      (Prod.ext (shiftInf_injective 1 (congrArg (fun y => y.1.1.1.1) hw))
        (congrArg (fun y => y.1.1.1.2) hw :))
      (Prod.ext (shiftInf_injective 0 (congrArg (fun y => y.1.1.2.1) hw))
        (congrArg (fun y => y.1.1.2.2) hw :))) (congrArg (fun y => y.1.2) hw :))
      (Prod.ext (shiftInf_injective 1 (congrArg (fun y => y.2.1) hw))
        (shiftInf_injective 0 (congrArg (fun y => y.2.2) hw)))

/-- The bordisms of the shorter datum are exactly those with empty last stratum and radial
coordinate `1`. -/
theorem inclusion_range (p : ((X.bord.obj m).obj K).obj L) :
    (∃ q, ((X.inclusion.app m).app K).app L q = p) ↔
      (∀ β, p.1.2.1 (Fin.last (k + 1)) β = ∅) ∧
        ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.1.2.1 j.castSucc β, z.1.1.1 0 = 1 :=
  X.exists_inclusion_eq_iff p

/-- The radial coordinate `1` of the inclusion is harmless: at every `a > 0` a bordism of the
shorter datum placed with every stratum and wall at that coordinate, otherwise unchanged and with
the last stratum empty, is a bordism of the datum and lies in the component of its inclusion. -/
theorem inclusion_radial_harmless {a : ℝ} (ha : 0 < a)
    (p : ((X.below.bord.obj m).obj K) _⦋0⦌) :
    ∃ q : ((X.bord.obj m).obj K) _⦋0⦌,
      q.1.1 = p.1.1 ∧ (∀ β, q.1.2.1 (Fin.last (k + 1)) β = ∅) ∧
        (∀ (j : Fin (k + 1)) β, q.1.2.1 j.castSucc β = GraphInf.shift a '' p.1.2.1 j β) ∧
        (∀ (i : Fin k) j β, q.1.2.2 i.castSucc j β = WallGraph.shiftBy a '' p.1.2.2 i j β) ∧
        SSet.π₀.mk (((X.inclusion.app m).app K).app (op ⦋0⦌) p) = SSet.π₀.mk q := by
  obtain ⟨q, ⟨hI, htop, hS, -, hW⟩, he⟩ := X.exists_edge_placement ha p
  exact ⟨q, hI, htop, hS, hW, he.elim SSet.π₀.sound⟩

/-- The radial coordinate `1` is harmless for the whole map: at every `a > 0` the placements at
that coordinate form a map of `Γ`-objects, naturally homotopic to the inclusion. -/
theorem inclusion_homotopic {a : ℝ} (ha : 0 < a) :
    ∃ φ : X.below.bord ⟶ X.bord,
      (∀ M K L (p : ((X.below.bord.obj M).obj K).obj L) (j : Fin (k + 1)) β,
        (((φ.app M).app K).app L p).1.2.1 j.castSucc β = GraphInf.shift a '' p.1.2.1 j β) ∧
      AreNaturallyHomotopic (Functor.uncurry.map X.inclusion) (Functor.uncurry.map φ) := by
  obtain ⟨φ, hφ, h⟩ := X.exists_placement_homotopic ha
  exact ⟨φ, fun M K L p => (hφ M K L p).2.2.1, h⟩

end Maps

/-- **Framed data.** The inclusion restricts to the inclusion of framed bordisms: on the bordisms
of a framed datum, with their product walls, the two agree. -/
theorem inclusion_framed {n k : ℕ} (X : SingularityDatum n (k + 1)) :
    X.inclusion ≫ X.toStructuredBord = X.below.toStructuredBord ≫ X.toStructured.inclusion :=
  X.inclusion_toStructuredBord

/-- **One stratum.** If the spaces of labels of the codimensions `1, …, i` are empty, the links
of codimension `i + 1` have empty strata of positive codimension and no boundary: every point of
their regular stratum has positive radial coordinates.  So they are closed manifolds. -/
theorem link_closed {n k : ℕ} (X : StructuredSingularityDatum n k) (i : Fin k)
    (hE : ∀ j : Fin (k + 1), j ≠ 0 → (j : ℕ) ≤ i → IsEmpty (X.bundle j).Base) :
    (∀ j : Fin ((i : ℕ) + 1), j ≠ 0 → X.link i j = ∅) ∧
      ∀ (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber),
        ∀ z ∈ X.toStructuredShape.frameCylinder i α 0, ∀ i' : Fin (i : ℕ),
          0 < z.1.1.1 (radialCoord i i') := by
  refine ⟨fun j hj => Set.eq_empty_of_forall_notMem fun z _ =>
    (hE (j.castLE (Nat.succ_le_succ i.isLt.le)) (fun h => hj (Fin.ext (congrArg Fin.val h :)))
      (Nat.le_of_lt_succ j.isLt)).false z.2.proj, fun α z hz i' => ?_⟩
  have hp := X.isLink i α
  have h0 : 0 ≤ z.1.1.1 (radialCoord i i') := by
    obtain ⟨r, σ, -, hσ⟩ := hp.1 0
    obtain ⟨F, -, -, hG⟩ := (hσ 0).2.2
    obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hG z).1 hz
    show 0 ≤ extendZero r q.1.1.1 (radialCoord i i')
    unfold extendZero
    split
    · exact q.2.2 ⟨_, ‹_›⟩ (by
        show (i : ℕ) - ((i' : ℕ) + 1) < (i : ℕ) - ((0 : Fin ((i : ℕ) + 1)) : ℕ)
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod]
        omega)
    · exact le_rfl
  refine lt_of_le_of_ne h0 fun h => ?_
  obtain ⟨ε, -, hpos, hε⟩ := hp.2.2.2.1 i' 0 0
  have hbox : z.1.1.2 ∈ boxFamily (linkIntervals n i) := hz.1
  obtain ⟨zS, hS, -⟩ := (hε z (h ▸ hpos _ hbox)).1 hz
  exact (hE (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))
    (fun h => Fin.succ_ne_zero i' (Fin.ext (congrArg Fin.val h :))) i'.isLt).false zS.2.proj

/-- An isolated singular point is no bordism of the shorter datum: a bordism with a point in the
deepest stratum is not in the image of the inclusion. -/
theorem not_inclusion_of_mem {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
    {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : ((X.bord.obj m).obj K).obj L) (β : Fin m)
    (hp : (p.1.2.1 (Fin.last (k + 1)) β).Nonempty) :
    ¬ ∃ q, ((X.inclusion.app m).app K).app L q = p := by
  rintro ⟨q, rfl⟩
  obtain ⟨z, hz⟩ := hp
  rw [(inclusion_last X q β).1] at hz
  exact hz

/-! ### Values -/

/-- In a stratum with a structure, vectors at one point have one label, and different vectors at
one point have different values. -/
theorem value_injective {n j c l m : ℕ} {B : Type} {E : B → Type}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)] {K : Fin n → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (β : Fin m)
    {z w : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l} (hz : z ∈ G β) (hw : w ∈ G β)
    (hp : z.1.1 = w.1.1) : z.2.proj = w.2.proj ∧ (z.2 = w.2 → z.1.2 = w.1.2) := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨F, -, hlin, hG⟩ := (hσ β).2.2
  rw [hG] at hz hw
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hw
  have hx : q'.1.1 = q.1.1 := Total.toInf_injective hp.symm
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 q.2.2
  show (F q).proj = (F q').proj ∧ (F q = F q' → _)
  rw [he q rfl, he q' hx]
  refine ⟨rfl, fun h => ?_⟩
  have h' := congrArg (fun u => u.1) (e.injective (TotalSpace.mk_injective a h))
  show (extendZero r q.1.2.1, q.1.2.2) = (extendZero r q'.1.2.1, q'.1.2.2)
  exact congrArg (fun u : (Fin r → ℝ) × (Fin n → ℝ) => (extendZero r u.1, u.2)) h'

/-! ### Data with empty links -/

section Empty

variable {n k : ℕ}

/-- The shape with the given bundles and all links empty. -/
def emptyShape (bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ))) : StructuredShape n k :=
  ⟨bundle, fun _ _ => ∅, fun _ _ _ => ∅⟩

/-- Empty graphs and walls satisfy the conditions on bordisms that ask nothing of the links. -/
theorem isStratified_of_empty {l m : ℕ} (X : StructuredShape n k) {K : Fin n → ℕ}
    (I : ∀ d : Fin n, IntSimplex (K d) l) :
    X.IsStratified (m := m) I (fun _ _ => ∅) fun _ _ _ => ∅ := by
  refine ⟨fun j => isBundleStratum_empty I, fun j β z hz => absurd hz (Set.notMem_empty z),
    fun i j β => ?_, fun i j β => ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
      fun z _ => iff_of_false (Set.notMem_empty z) ?_⟩,
    fun i i' j β => ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
      fun zS hS => absurd hS (Set.notMem_empty zS)⟩⟩
  · have hD : X.wallDomain i j (∅ : Set (X.Graph i.succ l)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun q ⟨zS, hS, _⟩ => Set.notMem_empty zS hS
    rw [hD]
    exact ⟨fun _ => 0, (Set.image_empty _).symm, continuousOn_empty _, Set.injOn_empty _,
      fun q hq => absurd hq (Set.notMem_empty q), fun q hq => absurd hq (Set.notMem_empty q),
      fun s e => ⟨0, fun q hq => absurd hq (Set.notMem_empty q)⟩,
      fun q hq => absurd hq (Set.notMem_empty q)⟩
  · rintro ⟨zS, hS, -⟩
    exact Set.notMem_empty zS hS

/-- The empty manifold is a fibre. -/
theorem isLinkFibre_emptyShape (bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ)))
    (i : Fin k) (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (bundle i.succ).Fiber) :
    (emptyShape bundle).IsLinkFibre i α := by
  have h := isStratified_of_empty (m := 1) ((emptyShape bundle).truncate i i.isLt.le)
    (linkIntervals n i)
  have e1 : (fun (j : Fin ((i : ℕ) + 1)) (_ : Fin 1) =>
      (emptyShape bundle).frameCylinder i α j) = fun _ _ => ∅ :=
    funext fun j => funext fun _ => Set.eq_empty_of_forall_notMem
      fun z ⟨_, _, b, v, _, hz⟩ => Set.notMem_empty _ hz
  have e2 : (fun (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (_ : Fin 1) =>
      (emptyShape bundle).frameWalls i α i' j) = fun _ _ _ => ∅ :=
    funext fun i' => funext fun j => funext fun _ => Set.eq_empty_of_forall_notMem
      fun w ⟨_, _, hw⟩ => Set.notMem_empty _ hw
  show StructuredShape.IsStratified _ _ _ _
  rw [e1, e2]
  exact h

/-- Empty links form bundles, also where the spaces of labels beneath are empty. -/
theorem isLinkBundle_emptyShape (bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ)))
    (i : Fin k) : (emptyShape bundle).IsLinkBundle i := by
  refine ⟨fun j => ?_, fun i' j => ?_, fun i' j w hw => absurd hw (Set.notMem_empty w),
    fun x₀ => ⟨Set.univ, 0, 1, isOpen_univ, trivial, one_pos, fun j => ?_,
      fun α _ => ⟨fun i' j z _ => ?_, fun i' i'' j zS hS => ?_⟩⟩⟩
  · have hf : ∀ q : ↥(Prod.fst '' (emptyShape bundle).link i j), False := by
      rintro ⟨q, z, hz, -⟩
      exact Set.notMem_empty z hz
    exact ⟨fun q => (hf q).elim, continuous_of_const fun q => (hf q).elim,
      Set.ext fun z => ⟨fun hz => absurd hz (Set.notMem_empty z),
        fun ⟨q, _⟩ => (hf q).elim⟩⟩
  · exact ⟨fun _ => 0, by simp [emptyShape, StructuredShape.linkWall], continuousOn_const⟩
  · have hv : ∀ x q, (x, q) ∉ (emptyShape bundle).linkVectors i j := fun x q ⟨z, hz, _⟩ =>
      Set.notMem_empty z hz
    exact ⟨fun _ => 0, fun _ => 0, continuousOn_const, continuousOn_const,
      fun x _ => ⟨fun q hq => absurd hq (hv _ _), fun q hq => absurd hq (hv _ _)⟩,
      fun _ _ => 0, ⟨fun _ _ => contDiff_const, fun q =>
        ((continuous_const (y := iteratedFDeriv ℝ q (0 : (Fin 0 → ℝ) → (Fin 0 → ℝ)) 0)).congr
          fun p => congrArg (iteratedFDeriv ℝ q (0 : (Fin 0 → ℝ) → (Fin 0 → ℝ)))
            (Subsingleton.elim _ _)).continuousOn⟩,
      fun x _ q hq => absurd hq (hv _ _)⟩
  · refine iff_of_false ?_ ?_
    · rintro ⟨-, -, b, v, -, hz⟩
      exact Set.notMem_empty _ hz
    · rintro ⟨zS, ⟨-, -, b, v, -, hz⟩, -⟩
      exact Set.notMem_empty _ hz
  · obtain ⟨-, -, b, v, -, hz⟩ := hS
    exact absurd hz (Set.notMem_empty _)

/-- Any bundles with empty links form a datum. -/
def emptyData (hk : k ≤ n) (bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ))) :
    StructuredSingularityDatum n k where
  length_le := hk
  bundle := bundle
  link := (emptyShape bundle).link
  linkWall := (emptyShape bundle).linkWall
  isLink := isLinkFibre_emptyShape bundle
  isLinkBundle := isLinkBundle_emptyShape bundle

/-- The trivial bundle of rank `r` over a space. -/
noncomputable def spaceBundle (X : Type) [TopologicalSpace X] (r : ℕ) : StratumBundle r where
  Base := X
  Fiber := Trivial X (EuclideanSpace ℝ (Fin r))

/-- **Non-example.** No datum is longer than its dimension: the codimensions end at that of a
point. -/
theorem isEmpty_too_long {m j : ℕ} (h : m < j) : IsEmpty (StructuredSingularityDatum m j) :=
  ⟨fun X => Nat.not_le.2 h X.length_le⟩

/-- Every bundle, twisted or not, is a datum of length zero. -/
theorem exists_length_zero {n : ℕ} (B : StratumBundle n) :
    ∃ X : StructuredSingularityDatum n 0, X.bundle 0 = B :=
  ⟨emptyData (Nat.zero_le n) fun j => match j with | ⟨0, _⟩ => B, rfl⟩

/-- The Möbius bundle as a space of singular labels: a datum of length one in dimension two whose
codimension-one bundle has no unit section. -/
theorem exists_twisted_datum :
    ∃ X : StructuredSingularityDatum 2 1, ¬ ∃ σ : (X.bundle 1).Base → (X.bundle 1).Total,
      Continuous σ ∧ ∀ z, (σ z).proj = z ∧ ‖(σ z).2‖ = 1 :=
  ⟨emptyData (Nat.le_succ 1) fun j => match j with
    | ⟨0, _⟩ => spaceBundle PUnit 2
    | ⟨1, _⟩ => ({ Base := Circle, Fiber := MobiusLine } : StratumBundle 1),
    Mobius.not_exists_continuous_unit_section⟩

/-- A single stratum: data of every length with no labels in between and the circle as the space
of labels of the deepest stratum. -/
theorem exists_one_stratum (n k : ℕ) :
    ∃ X : StructuredSingularityDatum (n + k) k,
      (∀ j : Fin (k + 1), j ≠ 0 → j ≠ Fin.last k → IsEmpty (X.bundle j).Base) ∧
        Nonempty (X.bundle (Fin.last k)).Base := by
  classical
  refine ⟨emptyData (Nat.le_add_left k n) fun j =>
    if j = 0 ∨ j = Fin.last k then spaceBundle Circle _ else spaceBundle Empty _,
    fun j h0 hl => ?_, ?_⟩
  · show IsEmpty (if j = 0 ∨ j = Fin.last k then spaceBundle Circle (n + k - (j : ℕ))
      else spaceBundle Empty (n + k - (j : ℕ))).Base
    rw [if_neg (not_or.2 ⟨h0, hl⟩)]
    exact inferInstanceAs (IsEmpty Empty)
  · show Nonempty (if Fin.last k = 0 ∨ Fin.last k = Fin.last k
      then spaceBundle Circle (n + k - (Fin.last k : ℕ))
      else spaceBundle Empty (n + k - (Fin.last k : ℕ))).Base
    rw [if_pos (Or.inr rfl)]
    exact inferInstanceAs (Nonempty Circle)

/-- The graphs of an isolated singular point with a frame `e` at a label: the slice at the time
`1/2` of the first `k` directions, its coordinates read by the frame. -/
noncomputable def isolatedGraphs (hk : k ≤ n) (X : StructuredShape n k) {K : Fin n → ℕ}
    (I : ∀ d : Fin n, IntSimplex (K d) 0) (x : (X.bundle (Fin.last k)).Base)
    (e : EuclideanSpace ℝ (Fin (n - k)) ≃ₗ[ℝ] (X.bundle (Fin.last k)).Fiber x) :
    ∀ j : Fin (k + 1), Fin 1 → Set (X.Graph j 0) :=
  Fin.lastCases
    (fun _ => {z | ∃ (y : HigherBord.Total 0 n 0) (hy : y ∈ sliceSet k I)
      (u : verticalSpace (sliceSet k I) y),
        z = ((y.toInf, (extendZero 0 u.1.1, u.1.2)),
          (⟨x, e (sliceCoords I hk hy u)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin (n - k))) (X.bundle (Fin.last k)).Fiber))})
    fun _ _ => ∅

/-- The slice at the time `1/2` with a frame is a stratum, and with empty links it is a
bordism. -/
theorem isTuple_isolated (hk : k ≤ n) (X : StructuredShape n k) (hlink : ∀ i j, X.link i j = ∅)
    (hX : X.IsDatumShape)
    {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) 0) (hI : SliceFree k I)
    (x : (X.bundle (Fin.last k)).Base)
    (e : EuclideanSpace ℝ (Fin (n - k)) ≃ₗ[ℝ] (X.bundle (Fin.last k)).Fiber x) :
    X.IsTuple I (isolatedGraphs hk X I x e) fun _ _ _ => ∅ := by
  refine ⟨fun j => ?_, fun j β z hz p _ => ?_, fun i j β => ?_,
    fun i j β => ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
      fun z _ => iff_of_false ?_ ?_⟩,
    fun i i' j β => ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
      fun zS _ eS heS => absurd (hlink _ _ ▸ heS) (Set.notMem_empty eS)⟩, hX⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [isolatedGraphs, Fin.lastCases_last]
      refine ⟨0, fun _ => sliceBox I hk hI, Subsingleton.pairwise,
        fun _ => ⟨rfl, fun _ _ p => p.elim0, ?_⟩⟩
      refine ⟨fun q => ⟨x, e (sliceCoords I hk q.2.1.1 ⟨q.1.2, q.2.1.2⟩)⟩, ?_,
        fun y hy _ => ⟨x, (sliceCoords I hk hy).trans e, fun q hq => ?_⟩, ?_⟩
      · refine (FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin (n - k)))
          (X.bundle (Fin.last k)).Fiber x).continuous.comp
          (e.toLinearMap.continuous_of_finiteDimensional.comp ?_)
        show Continuous fun q : cornerBundle (sliceSet k I) (k - k) =>
          (WithLp.toLp 2 fun p : Fin (n - k) => q.1.2.2 ⟨k + p, by omega⟩ :
            EuclideanSpace ℝ (Fin (n - k)))
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => (continuous_apply _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      · subst hq
        rfl
      · ext z
        constructor
        · rintro ⟨y, hy, u, rfl⟩
          exact ⟨⟨(y, u.1), ⟨hy, u.2⟩, fun p => p.elim0⟩, rfl⟩
        · rintro ⟨q, rfl⟩
          exact ⟨q.1.1, q.2.1.1, ⟨q.1.2, q.2.1.2⟩, rfl⟩
    · simp only [isolatedGraphs, Fin.lastCases_castSucc]
      exact isBundleStratum_empty I
  · induction j using Fin.lastCases with
    | last =>
      simp only [isolatedGraphs, Fin.lastCases_last] at hz
      obtain ⟨y, hy, u, rfl⟩ := hz
      refine ⟨?_, ?_⟩
      · show extendZero 0 y.1 p = 0
        exact dif_neg (Nat.not_lt_zero p)
      · show extendZero 0 u.1.1 p = 0
        exact dif_neg (Nat.not_lt_zero p)
    | cast j =>
      simp only [isolatedGraphs, Fin.lastCases_castSucc] at hz
      exact absurd hz (Set.notMem_empty z)
  · have hD : X.wallDomain i j (isolatedGraphs hk X I x e i.succ β) = ∅ :=
      Set.eq_empty_of_forall_notMem fun q ⟨_, _, zE, hE, _⟩ =>
        Set.notMem_empty zE (hlink i j ▸ hE)
    rw [hD]
    exact ⟨fun _ => 0, (Set.image_empty _).symm, continuousOn_empty _, Set.injOn_empty _,
      fun q hq => absurd hq (Set.notMem_empty q), fun q hq => absurd hq (Set.notMem_empty q),
      fun s e => ⟨0, fun q hq => absurd hq (Set.notMem_empty q)⟩,
      fun q hq => absurd hq (Set.notMem_empty q)⟩
  · have hj : j.castLE (Nat.succ_le_succ i.isLt.le) =
        (⟨(j : ℕ), lt_of_lt_of_le j.is_lt i.is_lt⟩ : Fin k).castSucc := Fin.ext rfl
    have key : ∀ (a : Fin (k + 1)) (_ : ∃ b : Fin k, a = b.castSucc) (w : X.Graph a 0),
        w ∉ isolatedGraphs hk X I x e a β := by
      rintro a ⟨b, rfl⟩ w hw
      simp only [isolatedGraphs, Fin.lastCases_castSucc] at hw
      exact Set.notMem_empty w hw
    exact key _ ⟨_, hj⟩ z
  · rintro ⟨zS, -, zE, hE, -⟩
    exact Set.notMem_empty zE (hlink i j ▸ hE)

/-- **An isolated singular point** with any frame at any label is a bordism of a datum whose links
are empty: a stratum may have nothing around it. -/
theorem exists_isolated (hk : k ≤ n) (bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ)))
    (x : ((emptyShape bundle).bundle (Fin.last k)).Base)
    (e : EuclideanSpace ℝ (Fin (n - k)) ≃ₗ[ℝ] ((emptyShape bundle).bundle (Fin.last k)).Fiber x) :
    ∃ p : (((emptyData hk bundle).bord.obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      ∃ z ∈ p.1.2.1 (Fin.last k) 0, z.2.proj = x := by
  let I : ∀ d : Fin n, IntSimplex 1 0 := fun _ => endIntervals 1
  have hI : SliceFree k I := by
    intro d _ j s
    show 1 / 2 < (if (j : ℕ) = 0 then (0 : ℝ) else 3 / 4) ∨
      (if (j : ℕ) = 0 then (1 / 4 : ℝ) else 1) < 1 / 2
    split_ifs
    · right; norm_num
    · left; norm_num
  let y : HigherBord.Total 0 n 0 := (0, fun _ => 1 / 2, ExtSimplex.vertex 0)
  have hy : y ∈ sliceSet k I :=
    ⟨fun d => ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩,
      fun _ _ => rfl⟩
  refine ⟨⟨(I, isolatedGraphs hk (emptyShape bundle) I x e, fun _ _ _ => ∅),
    isTuple_isolated hk (emptyShape bundle) (fun _ _ => rfl) (emptyData hk bundle).isDatumShape
      I hI x e⟩,
    ((y.toInf, (extendZero 0 0, 0)),
      (⟨x, e (sliceCoords I hk hy 0)⟩ : ((emptyShape bundle).bundle (Fin.last k)).Total)), ?_, rfl⟩
  show _ ∈ isolatedGraphs hk (emptyShape bundle) I x e (Fin.last k) 0
  simp only [isolatedGraphs, Fin.lastCases_last]
  exact ⟨y, hy, 0, rfl⟩

end Empty

/-! ### The inclusion in length one and the links of the shorter datum -/

section LowerBordisms

/-- **Length one.** For a datum of length one the inclusion is the map `Bord_n → Bord` of the
source: a manifold with a structure in the bundle of the regular labels becomes the bordism with
these regular points at the radial coordinate `1` and no singular point. -/
theorem exists_inclusion_length_one {n : ℕ} (X : StructuredSingularityDatum n 1) :
    ∃ ψ : PBordStrGamma (EuclideanSpace ℝ (Fin n)) (X.bundle 0).Fiber n n ⟶ X.bord,
      ∀ m K L, Function.Injective (((ψ.app m).app K).app L) ∧
        ∀ q, (((ψ.app m).app K).app L q).1.1 = q.1.1 ∧
          (∀ β, (((ψ.app m).app K).app L q).1.2.1 (0 : Fin 1).castSucc β =
              GraphInf.shift 1 '' q.1.2 β ∧
            (((ψ.app m).app K).app L q).1.2.1 (Fin.last 1) β = ∅) ∧
          ∀ p : ((X.below.bord.obj m).obj K).obj L, q.1 = (p.1.1, p.1.2.1 0) →
            ((ψ.app m).app K).app L q = ((X.inclusion.app m).app K).app L p := by
  obtain ⟨φ, hφ, hb⟩ := exists_bord_zero_comparison X.below
  have hiso : IsIso φ := by
    have : ∀ m, IsIso (φ.app m) := fun m => by
      have : ∀ K, IsIso ((φ.app m).app K) := fun K => by
        have : ∀ L, IsIso (((φ.app m).app K).app L) := fun L =>
          (isIso_iff_bijective _).2 (hb m K L)
        exact NatIso.isIso_of_isIso_app _
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  let ψ₀ : PBordStrGamma (EuclideanSpace ℝ (Fin n)) (X.bundle 0).Fiber n n ⟶ X.below.bord :=
    @inv _ _ _ _ φ hiso
  refine ⟨ψ₀ ≫ X.inclusion, fun m K L => ?_⟩
  have hr : ∀ q, ((φ.app m).app K).app L (((ψ₀.app m).app K).app L q) = q := fun q => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app
      (@IsIso.inv_hom_id _ _ _ _ φ hiso) m) K) L) q
    exact h
  have hg : ∀ q, (((ψ₀.app m).app K).app L q).1.1 = q.1.1 ∧
      (((ψ₀.app m).app K).app L q).1.2.1 0 = q.1.2 := fun q => by
    have h := (hφ m K L _).symm.trans (congrArg Subtype.val (hr q))
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨fun q q' h => ?_, fun q => ⟨(hg q).1, fun β => ⟨?_, (inclusion_last X _ β).1⟩,
    fun p hp => ?_⟩⟩
  · exact ((hr q).symm.trans (congrArg (((φ.app m).app K).app L)
      (inclusion_injective X h))).trans (hr q')
  · rw [← congrFun (hg q).2 β]
    exact inclusion_castSucc X _ 0 β
  · exact congrArg (((X.inclusion.app m).app K).app L) ((hb m K L).1 ((hr q).trans
      (Subtype.ext (hp.trans (hφ m K L p).symm))))

/-- **Example.** The framed point is a bordism with a regular point at the radial coordinate `1`
of a datum of length one. -/
theorem exists_inclusion_point (n : ℕ) :
    ∃ (X : StructuredSingularityDatum (n + 1) 1)
      (p : ((X.below.bord.obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).obj (op ⦋0⦌)),
      ∃ z ∈ (((X.inclusion.app (1 : ℕ)).app _).app _ p).1.2.1 (0 : Fin 1).castSucc (0 : Fin 1),
        z.1.1.1 (radialCoord 1 0) = 1 := by
  let X := emptyData (n := n + 1) (k := 1) (Nat.le_add_left 1 n) fun _ => spaceBundle PUnit _
  obtain ⟨φ, hφ, hb⟩ := exists_bord_zero_comparison X.below
  obtain ⟨p, hp⟩ := (hb (1 : ℕ) (op (zeroIndex (n + 1))) (op ⦋0⦌)).2 (PBordFrGamma.point (n + 1))
  obtain ⟨z, hz⟩ : ((PBordFrGamma.point (n + 1)).1.2 (0 : Fin 1)).Nonempty :=
    ⟨_, (StrSimplex.mem_graphInf_box _ _ _
      ((((0 : ℕ → ℝ), ((fun _ => 1 / 2), ExtSimplex.vertex 0)),
        ((0 : ℕ → ℝ), (0 : Fin (n + 1) → ℝ))),
        ⟨PUnit.unit, (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm 0⟩)).2
      ⟨rfl, fun q => by norm_num [IntSimplex.unitFamily], rfl, rfl⟩⟩
  have hz' : z ∈ p.1.2.1 0 (0 : Fin 1) := by
    rw [← hp] at hz
    exact ((Set.ext_iff.1 (congrArg (fun t => t.2 (0 : Fin 1)) (hφ _ _ _ p)) z).1 hz :)
  refine ⟨X, p, GraphInf.shift 1 z, ?_, ?_⟩
  · rw [inclusion_castSucc]
    exact ⟨z, hz', rfl⟩
  · rw [show radialCoord 1 0 = 0 from Nat.sub_self 1]
    rfl

/-- **The shorter datum has the links of the datum.**  Next to every singular point of a bordism
of the shorter datum there are points with the values of the link that the datum has there. -/
theorem below_exists_near {n k : ℕ} (X : StructuredSingularityDatum n (k + 1)) {m : SegalGamma}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : ((X.below.bord.obj m).obj K).obj L) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {zS : X.below.toStructuredShape.Graph i.succ L.unop.len} (hS : zS ∈ p.1.2.1 i.succ β)
    {zE : (PointVector × (ℝ × (X.bundle i.castSucc.succ).Total)) ×
      (X.bundle ((j.castLE (Nat.succ_le_succ i.isLt.le)).castSucc)).Total}
    (hE : zE ∈ X.link i.castSucc j) (hv : zE.1.2.2 = zS.2) :
    (p.1.2.1 (j.castLE (Nat.succ_le_succ i.isLt.le)) β).Nonempty := by
  obtain ⟨y, -, δ, hδ, hmem⟩ := exists_near_of_link p i j β hS hE hv
  exact ⟨_, hmem 0 le_rfl hδ⟩

end LowerBordisms

/-! ### Data of length one -/

section LengthOne

/-- The shape of length one with given bundles and link. -/
def lengthOne {N : ℕ} (B0 : StratumBundle N) (B1 : StratumBundle (N - 1))
    (S : Set ((PointVector × (ℝ × B1.Total)) × B0.Total)) : StructuredShape N 1 :=
  ⟨fun j => match j with | ⟨0, _⟩ => B0 | ⟨1, _⟩ => B1,
    fun i j => match i, j with | ⟨0, _⟩, ⟨0, _⟩ => S,
    fun i i' => match i, i' with | ⟨0, _⟩, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- In length one a link is a fibre exactly when, read through the frame, it is a stratum. -/
theorem isLinkFibre_one {N : ℕ} (X : StructuredShape N 1)
    (α : OrthonormalFrameB (N - (((0 : Fin 1) : ℕ) + 1)) (X.bundle (Fin.succ 0)).Fiber) :
    X.IsLinkFibre 0 α ↔ IsBundleStratum 0 (linkIntervals N 0)
      fun _ : Fin 1 => X.frameCylinder 0 α 0 :=
  StructuredShape.isStratified_zero_iff _ _ _ _

/-- A radial component followed by the components along the stratum. -/
noncomputable def radialFirst {n : ℕ} (b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons b (fun a => v a) : Fin (n + 1) → ℝ)

/-- The direction of a link of codimension one: the radial component, then the frame. -/
theorem linkDirection_zero {n : ℕ} (b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    linkDirection (n + 1) 0 b v = (Fin.cons b (fun a => v a) : Fin (n + 1) → ℝ) := by
  funext d
  refine Fin.cases ?_ (fun a => ?_) d <;> simp [linkDirection]

/-- Coordinates of the box read through an orthonormal basis of the later directions. -/
noncomputable def frameMap {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun u := radialFirst (u 0) (b.repr.symm (WithLp.toLp 2 (Fin.tail u)))
  map_add' u v := by
    rw [show WithLp.toLp 2 (Fin.tail (u + v)) =
      WithLp.toLp 2 (Fin.tail u) + WithLp.toLp 2 (Fin.tail v) from rfl, map_add]
    ext d
    refine Fin.cases ?_ (fun a => ?_) d <;> simp [radialFirst]
  map_smul' c u := by
    rw [show WithLp.toLp 2 (Fin.tail (c • u)) = c • WithLp.toLp 2 (Fin.tail u) from rfl, map_smul]
    ext d
    refine Fin.cases ?_ (fun a => ?_) d <;> simp [radialFirst]
  invFun w := Fin.cons (w 0)
    (fun a => b.repr (WithLp.toLp 2 (Fin.tail fun d => w d)) a)
  left_inv u := by
    funext d
    refine Fin.cases ?_ (fun a => ?_) d
    · simp [radialFirst]
    · have h : WithLp.toLp 2 (Fin.tail fun d =>
          radialFirst (u 0) (b.repr.symm (WithLp.toLp 2 (Fin.tail u))) d) =
          b.repr.symm (WithLp.toLp 2 (Fin.tail u)) := by
        ext a
        simp [radialFirst, Fin.tail]
      simp [h, Fin.tail]
  right_inv w := by
    ext d
    refine Fin.cases ?_ (fun a => ?_) d
    · simp [radialFirst]
    · simp [radialFirst, Fin.tail]

/-- The value of the coordinates `linkDirection` of a radial component and a frame vector. -/
theorem frameMap_linkDirection {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    frameMap c (linkDirection (n + 1) 0 b v) = radialFirst b (c.repr.symm v) := by
  show radialFirst _ _ = _
  rw [linkDirection_zero, Fin.cons_zero, Fin.tail_cons]

/-- Coordinates are a radial component and a frame vector. -/
theorem linkDirection_head_tail {n : ℕ} (u : Fin (n + 1) → ℝ) :
    u = linkDirection (n + 1) 0 (u 0) (WithLp.toLp 2 (Fin.tail u)) := by
  rw [linkDirection_zero]
  exact (Fin.cons_self_tail u).symm

/-- The point of the double cover over the square of `w`: its two coordinates. -/
noncomputable def coverPoint (w : Circle) : ℕ → ℝ :=
  shiftInf (w : ℂ).re (shiftInf (w : ℂ).im 0)

/-- The links of the double cover: over `x` the two square roots of `x`, each labelled by
itself. -/
noncomputable def coverLink (n : ℕ) : Set ((PointVector × (ℝ × (spaceBundle Circle n).Total)) ×
    (spaceBundle Circle (n + 1)).Total) :=
  {q | ∃ w : Circle, q.1.1 = (coverPoint w, 0) ∧ q.1.2.2.proj = w * w ∧
    q.2 = ⟨w, radialFirst q.1.2.1 q.1.2.2.2⟩}

/-- The shape of the double cover of the circle as links. -/
noncomputable def coverShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  lengthOne (spaceBundle Circle (n + 1)) (spaceBundle Circle n) (coverLink n)

/-- A square root of a point of the circle. -/
theorem exists_root (x : Circle) : ∃ w : Circle, w * w = x :=
  ⟨Circle.exp (Complex.arg (x : ℂ) / 2), by
    rw [← Circle.exp_add, add_halves, Circle.exp_arg]⟩

/-- Two square roots differ by a sign. -/
theorem root_eq {v w : Circle} (h : v * v = w * w) : v = w ∨ v = -w := by
  have h' : (v : ℂ) * v = w * w := congrArg (fun z : Circle => (z : ℂ)) h
  rcases mul_self_eq_mul_self_iff.1 h' with e | e
  · exact Or.inl (Circle.ext e)
  · exact Or.inr (Circle.ext (by simpa using e))

/-- Every fibre of the double cover is a fibre: two points. -/
theorem isLinkFibre_coverShape (n : ℕ) (i : Fin 1)
    (α : OrthonormalFrameB (n + 1 - ((i : ℕ) + 1)) ((coverShape n).bundle i.succ).Fiber) :
    (coverShape n).IsLinkFibre i α := by
  obtain rfl : i = 0 := Fin.eq_zero i
  let c : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := α.basis
  let x : Circle := α.proj
  obtain ⟨w₀, hw₀⟩ := exists_root x
  let w : Fin 2 → Circle := ![w₀, -w₀]
  let I := linkIntervals (n + 1) 0
  let τ : Fin 2 → StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial Circle (EuclideanSpace ℝ (Fin (n + 1)))) (0 + 1 + 1) (n + 1) (n + 1)
      (fun d => (morphismIndex (n + 1) 0 d).len) 0 := fun β =>
    ((StrSimplex.box I (w β) (frameMap c)).shift (w β : ℂ).im).shift (w β : ℂ).re
  have hw : ∀ β, w β * w β = x := by
    intro β
    fin_cases β
    · exact hw₀
    · show -w₀ * -w₀ = x
      rw [← hw₀]
      exact Circle.ext (by simp)
  have hcase : ∀ v : Circle, v * v = x → ∃ β, v = w β := fun v hv => by
    rcases root_eq (hv.trans hw₀.symm) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hmem : ∀ β z, z ∈ (τ β).graphInf ↔
      z.1.1.1 = coverPoint (w β) ∧ z.1.1.2 ∈ boxFamily I ∧ z.1.2.1 = shiftInf 0 (shiftInf 0 0) ∧
        z.2 = ⟨w β, frameMap c z.1.2.2⟩ := by
    intro β z
    simp only [τ, StrSimplex.graphInf_shift, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ u).1 hu
      exact ⟨congrArg (fun t => shiftInf (w β : ℂ).re (shiftInf (w β : ℂ).im t)) h1, h2,
        congrArg (fun t => shiftInf (0 : ℝ) (shiftInf 0 t)) h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨_, ⟨(((0, z.1.1.2), (0, z.1.2.2)), z.2),
        (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, h2, rfl, h4⟩, rfl⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h3.symm rfl)) rfl
  have h2 : IsBundleStratum (j := 0) 0 I fun β => (τ β).graphInf := by
    refine (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨0 + 1 + 1, fun β => ⟨τ β, rfl, rfl⟩⟩,
      fun β β' hne => Set.disjoint_left.2 ?_⟩
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    have h : coverPoint (w β') = coverPoint (w β) := by
      rw [← ((hmem β' z').1 hz').1, ← ((hmem β z).1 hz).1]
      exact congrArg (fun t => t.1) e
    have hv : w β' = w β := Circle.ext (Complex.ext (congrFun h 0) (congrFun h 1))
    have hne' : w₀ ≠ -w₀ := (Circle.neg_ne_self w₀).symm
    fin_cases β <;> fin_cases β' <;> simp_all [w]
  refine (isLinkFibre_one _ α).2 ?_
  have hz0 : shiftInf (0 : ℝ) (shiftInf 0 0) = 0 := by
    funext p
    rcases p with _ | _ | p <;> rfl
  have e : (fun b : Fin 1 => ⋃ β : Fin 2, ⋃ (_ : (![0, 1, 1] : Fin 3 → Fin 2) β.succ = b.succ),
      (τ β).graphInf) = fun _ => (coverShape n).frameCylinder 0 α 0 := by
    funext b
    obtain rfl : b = 0 := Fin.eq_zero b
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨β, -, hz⟩
      obtain ⟨h1, hb, h3, h4⟩ := (hmem β z).1 hz
      refine ⟨hb, fun d hd => absurd hd (Nat.not_lt_zero _), z.1.2.2 0,
        WithLp.toLp 2 (Fin.tail z.1.2.2), linkDirection_head_tail _, w β, ?_, (hw β).symm, ?_⟩
      · exact Prod.ext h1 (h3.trans hz0)
      · rw [h4]
        rfl
    · rintro ⟨hb, -, b, v, hv, u, hu, hux, hval⟩
      obtain ⟨β, rfl⟩ := hcase u hux.symm
      refine ⟨β, by fin_cases β <;> rfl, (hmem β z).2 ⟨congrArg Prod.fst hu, hb,
        (congrArg Prod.snd hu).trans hz0.symm, ?_⟩⟩
      exact hval.trans (congrArg (TotalSpace.mk _)
        ((congrArg (frameMap c) hv).trans (frameMap_linkDirection c b v)).symm)
  exact e ▸ h2.gamma ![0, 1, 1]

/-- Multiplication by a point of the circle on the first two coordinates. -/
noncomputable def turn (s : Circle) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => ![(s : ℂ).re * e 0 - (s : ℂ).im * e 1,
        (s : ℂ).im * e 0 + (s : ℂ).re * e 1]
      map_add' := fun e e' => by funext p; fin_cases p <;> simp <;> ring
      map_smul' := fun a e => by funext p; fin_cases p <;> simp <;> ring }

/-- The turn of the coordinates of a point of the circle is the product. -/
theorem turn_circle (s w : Circle) :
    turn s ![(w : ℂ).re, (w : ℂ).im] = ![((s * w : Circle) : ℂ).re, ((s * w : Circle) : ℂ).im] := by
  funext p
  fin_cases p
  · simp [turn, Complex.mul_re]
  · simp [turn, Complex.mul_im, add_comm]

/-- The first two coordinates of a point of the cover, and back. -/
theorem coverPoint_eq (w : Circle) :
    coverPoint w = extendZero 2 ![(w : ℂ).re, (w : ℂ).im] := by
  funext p
  rcases p with _ | _ | p <;> simp [coverPoint, shiftInf, extendZero]

/-- A continuously varying linear map is a continuous family of smooth maps. -/
theorem isSmoothFamily_linear {A : Type} [TopologicalSpace A] {r r' : ℕ} {U : Set A}
    (T : A → (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ)) (hT : ContinuousOn T U) :
    IsSmoothFamily U fun a e => T a e := by
  refine ⟨fun a _ => (T a).contDiff, fun q => ?_⟩
  have hT' : ContinuousOn (fun p : A × (Fin r → ℝ) => T p.1) (U ×ˢ Set.univ) :=
    hT.comp continuous_fst.continuousOn fun p hp => hp.1
  rcases q with _ | _ | q
  · have h := (continuousMultilinearCurryFin0 ℝ (Fin r → ℝ) (Fin r' → ℝ)).symm.continuous
      |>.comp_continuousOn (hT'.clm_apply continuous_snd.continuousOn)
    exact h.congr fun p _ => congrFun iteratedFDeriv_zero_eq_comp p.2
  · have h := ((continuousMultilinearCurryFin1 ℝ (Fin r → ℝ) (Fin r' → ℝ)).symm.continuous
      |>.comp_continuousOn hT')
    refine h.congr fun p _ => ?_
    ext v : 1
    rw [iteratedFDeriv_one_apply]
    simp
  · refine (continuousOn_const (c := 0)).congr fun p _ => ?_
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    have hc : (fun y => fderiv ℝ (fun e => T p.1 e) y) = fun _ => T p.1 :=
      funext fun y => (T p.1).fderiv
    rw [hc, iteratedFDeriv_succ_const]
    rfl

/-- The value of the double cover at a point is continuous in the point and the vector. -/
theorem exists_coverValue (n : ℕ) :
    ∃ F : ↥(Prod.fst '' coverLink n) → (spaceBundle Circle (n + 1)).Total,
      Continuous F ∧ coverLink n = Set.range fun q => (q.1, F q) := by
  have hcirc : ∀ q : ↥(Prod.fst '' coverLink n),
      (⟨q.1.1.1 0, q.1.1.1 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    rintro ⟨_, z, ⟨w, hw, -⟩, rfl⟩
    have hp : z.1.1.1 = coverPoint w := congrArg Prod.fst hw
    show (⟨z.1.1.1 0, z.1.1.1 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ
    rw [hp]
    exact w.2
  let root : ↥(Prod.fst '' coverLink n) → Circle := fun q => ⟨⟨q.1.1.1 0, q.1.1.1 1⟩, hcirc q⟩
  have hroot : ∀ (q : ↥(Prod.fst '' coverLink n)) (w : Circle),
      q.1.1.1 = coverPoint w → root q = w := fun q w h =>
    Circle.ext (Complex.ext (congrFun h 0) (congrFun h 1))
  refine ⟨fun q => (⟨root q, radialFirst q.1.2.1 q.1.2.2.2⟩ :
    (spaceBundle Circle (n + 1)).Total), ?_, ?_⟩
  · refine (Bundle.Trivial.isInducing_toProd Circle _).continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · refine Continuous.subtype_mk ?_ _
      exact Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
        ((continuous_apply 0).comp (continuous_fst.comp
          (continuous_fst.comp continuous_subtype_val)))
        ((continuous_apply 1).comp (continuous_fst.comp
          (continuous_fst.comp continuous_subtype_val))))
    · have hsnd : Continuous fun u : (spaceBundle Circle n).Total =>
          (show EuclideanSpace ℝ (Fin n) from u.2) :=
        continuous_snd.comp (Bundle.Trivial.homeomorphProd Circle _).continuous
      have hv : Continuous fun q : ↥(Prod.fst '' coverLink n) =>
          (show EuclideanSpace ℝ (Fin n) from q.1.2.2.2) :=
        hsnd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      show Continuous fun q : ↥(Prod.fst '' coverLink n) => radialFirst q.1.2.1 q.1.2.2.2
      refine (PiLp.continuous_toLp 2 _).comp (Continuous.finCons ?_ ?_)
      · exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      · exact (PiLp.continuous_ofLp 2 _).comp hv
  · ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hp, hv⟩ := id hz
      refine ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl ?_⟩
      exact (congrArg (fun u : Circle => (⟨u, radialFirst z.1.2.1 z.1.2.2.2⟩ :
        (spaceBundle Circle (n + 1)).Total)) (hroot _ w (congrArg Prod.fst hw))).trans hv.symm
    · rintro ⟨q, rfl⟩
      obtain ⟨z, hz, he⟩ := q.2
      obtain ⟨w, hw, hp, -⟩ := hz
      rw [he] at hw hp
      exact ⟨w, hw, hp, congrArg (fun u : Circle => (⟨u, radialFirst q.1.2.1 q.1.2.2.2⟩ :
        (spaceBundle Circle (n + 1)).Total)) (hroot q w (congrArg Prod.fst hw))⟩

/-- The points and vectors of the double cover over `x`: the square roots of `x`, at rest. -/
def IsCoverVector (x : Circle) (q : PointVector) : Prop :=
  ∃ w : Circle, w * w = x ∧ q = (coverPoint w, 0)

/-- The vectors of the links of the double cover. -/
theorem linkVectors_coverShape (n : ℕ) (x : Circle) (q : PointVector) :
    (x, q) ∈ (coverShape n).linkVectors 0 0 ↔ IsCoverVector x q := by
  constructor
  · rintro ⟨z, ⟨w, hw, hp, -⟩, he⟩
    exact ⟨w, hp.symm.trans (congrArg Prod.fst he), (congrArg Prod.snd he).symm.trans hw⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨(((coverPoint w, 0), (0, (⟨w * w, (0 : EuclideanSpace ℝ (Fin n))⟩ :
        (spaceBundle Circle n).Total))),
      (⟨w, radialFirst 0 0⟩ : (spaceBundle Circle (n + 1)).Total)), ⟨w, rfl, rfl, rfl⟩, rfl⟩

/-- A continuous choice of a point of the circle moves the vectors of the double cover by the
product, and is a continuous family of linear maps. -/
noncomputable def coverMove (t : Circle → Circle) (p : Circle × PointVector) : PointVector :=
  (extendZero 2 (turn (t p.1) fun a => p.2.1 a), extendZero 2 (turn (t p.1) fun a => p.2.2 a))

/-- The move of a vector of the double cover. -/
theorem coverMove_apply (t : Circle → Circle) (x w : Circle) :
    coverMove t (x, (coverPoint w, 0)) = (coverPoint (t x * w), 0) := by
  have h1 : (fun a : Fin 2 => coverPoint w a) = ![(w : ℂ).re, (w : ℂ).im] := by
    funext a
    fin_cases a <;> rfl
  refine Prod.ext ?_ ?_
  · show extendZero 2 (turn (t x) fun a => coverPoint w a) = _
    rw [h1, turn_circle, ← coverPoint_eq]
  · show extendZero 2 (turn (t x) fun a => (0 : ℕ → ℝ) a) = _
    rw [show (fun a : Fin 2 => (0 : ℕ → ℝ) a) = 0 from rfl, map_zero]
    funext p
    simp [extendZero]

/-- Near every label the double cover is a trivial family of two points. -/
theorem exists_trivial_coverShape (n : ℕ) (x₁ : Circle) :
    ∃ U : Set Circle, IsOpen U ∧ x₁ ∈ U ∧ (coverShape n).IsTrivialOver 0 0 x₁ U 2 := by
  let U : Set Circle := {x | ((x / x₁ : Circle) : ℂ) ∈ Complex.slitPlane}
  let s : Circle → Circle := fun x => Circle.exp (Complex.arg ((x / x₁ : Circle) : ℂ) / 2)
  have hs2 : ∀ x, s x * s x = x / x₁ := fun x => by
    rw [← Circle.exp_add, add_halves, Circle.exp_arg]
  have hdiv : Continuous fun x : Circle => ((x / x₁ : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_id.div' continuous_const)
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage hdiv
  have harg : ContinuousOn (fun x => Complex.arg ((x / x₁ : Circle) : ℂ)) U :=
    fun x hx => ((Complex.continuousAt_arg hx).comp
      (f := fun x : Circle => ((x / x₁ : Circle) : ℂ)) hdiv.continuousAt).continuousWithinAt
  have hs : ContinuousOn s U := Circle.exp.continuous.comp_continuousOn (harg.div_const 2)
  have hx₀ : x₁ ∈ U := by simp [U]
  have hT : ∀ t : Circle → Circle, ContinuousOn t U →
      ContinuousOn (fun x => turn (t x)) U := fun t ht => by
    refine Continuous.comp_continuousOn (g := turn) ?_ ht
    refine continuous_clm_apply.2 fun e => continuous_pi fun p => ?_
    fin_cases p <;> simp [turn] <;> fun_prop
  have hext : Continuous (extendZero 2) := continuous_pi fun p => by
    unfold extendZero
    split
    · exact continuous_apply _
    · exact continuous_const
  have hcont : ∀ t : Circle → Circle, ContinuousOn t U →
      ContinuousOn (coverMove t) (U ×ˢ Set.univ) := fun t ht => by
    have h := (hT t ht).comp continuous_fst.continuousOn fun (p : Circle × PointVector) hp =>
      (hp : p ∈ U ×ˢ Set.univ).1
    exact (hext.comp_continuousOn (h.clm_apply (continuous_pi fun a => (continuous_apply _).comp
      (continuous_fst.comp continuous_snd)).continuousOn)).prodMk
      (hext.comp_continuousOn (h.clm_apply (continuous_pi fun a => (continuous_apply _).comp
        (continuous_snd.comp continuous_snd)).continuousOn))
  have hto : ∀ x q, IsCoverVector x₁ q → IsCoverVector x (coverMove s (x, q)) ∧
      coverMove (fun x => (s x)⁻¹) (x, coverMove s (x, q)) = q := by
    rintro x q ⟨w, hw, rfl⟩
    rw [coverMove_apply]
    refine ⟨⟨s x * w, ?_, rfl⟩, ?_⟩
    · rw [mul_mul_mul_comm, hs2, hw, div_mul_cancel]
    · rw [coverMove_apply, inv_mul_cancel_left]
  have hback : ∀ x q, IsCoverVector x q →
      IsCoverVector x₁ (coverMove (fun x => (s x)⁻¹) (x, q)) ∧
      coverMove s (x, coverMove (fun x => (s x)⁻¹) (x, q)) = q := by
    rintro x q ⟨w, hw, rfl⟩
    rw [coverMove_apply]
    refine ⟨⟨(s x)⁻¹ * w, ?_, rfl⟩, ?_⟩
    · rw [mul_mul_mul_comm, ← mul_inv, hs2, hw, inv_div, div_mul_cancel]
    · rw [coverMove_apply, mul_inv_cancel_left]
  refine ⟨U, hU, hx₀, coverMove s, coverMove fun x => (s x)⁻¹,
    (hcont s hs).mono (Set.prod_mono le_rfl (Set.subset_univ _)),
    (hcont _ hs.inv).mono (fun p hp => ⟨hp.2, trivial⟩),
    fun x _ => ⟨fun q hq => ?_, fun q hq => ?_⟩,
    fun x e => turn (s x) e, isSmoothFamily_linear _ (hT s hs), fun x _ q hq => ?_⟩
  · obtain ⟨h, h'⟩ := hto x q ((linkVectors_coverShape n _ _).1 hq)
    exact ⟨(linkVectors_coverShape n _ _).2 h, h'⟩
  · obtain ⟨h, h'⟩ := hback x q ((linkVectors_coverShape n _ _).1 hq)
    exact ⟨(linkVectors_coverShape n _ _).2 h, h'⟩
  · obtain ⟨w, -, rfl⟩ := (linkVectors_coverShape n _ _).1 hq
    have hfd : fderiv ℝ (fun e => turn (s x) e) ![(w : ℂ).re, (w : ℂ).im] = turn (s x) :=
      (turn (s x)).fderiv
    have hmove : coverMove s (x, (coverPoint w, 0)) =
        (extendZero 2 (turn (s x) ![(w : ℂ).re, (w : ℂ).im]),
          extendZero 2 (fderiv ℝ (fun e => turn (s x) e) ![(w : ℂ).re, (w : ℂ).im] 0)) := by
      refine (coverMove_apply s x w).trans ?_
      rw [hfd, map_zero, turn_circle, ← coverPoint_eq]
      refine Prod.ext rfl ?_
      funext p
      simp [extendZero]
    refine ⟨![(w : ℂ).re, (w : ℂ).im], 0, Prod.ext (coverPoint_eq w) ?_, hmove⟩
    funext p
    simp [extendZero]

/-- The double cover is a bundle of links. -/
theorem isLinkBundle_coverShape (n : ℕ) (i : Fin 1) : (coverShape n).IsLinkBundle i := by
  obtain rfl : i = 0 := Fin.eq_zero i
  refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0, fun x₀ => ?_⟩
  · obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
    exact exists_coverValue n
  · obtain ⟨U, hU, hx, ht⟩ := exists_trivial_coverShape n x₀
    refine ⟨U, 2, 1, hU, hx, one_pos, fun j => ?_,
      fun α _ => ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩
    obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
    exact ht

/-- **The double cover of the circle as links.** A datum of length one whose links, two points
over every label, vary non-trivially with the label. -/
noncomputable def coverDatum (n : ℕ) : StructuredSingularityDatum (n + 1) 1 where
  length_le := Nat.succ_le_succ (Nat.zero_le n)
  bundle := (coverShape n).bundle
  link := (coverShape n).link
  linkWall := (coverShape n).linkWall
  isLink := isLinkFibre_coverShape n
  isLinkBundle := isLinkBundle_coverShape n

/-- There is no continuous choice of a point in the links of the double cover, so they are no
product with the space of labels. -/
theorem coverDatum_no_section (n : ℕ) :
    ¬ ∃ σ : Circle → PointVector, Continuous σ ∧
      ∀ x : Circle, (x, σ x) ∈ (coverDatum n).toStructuredShape.linkVectors 0 0 := by
  rintro ⟨σ, hσ, hmem⟩
  have hw : ∀ x : Circle, ∃ w : Circle, w * w = x ∧ σ x = (coverPoint w, 0) := fun x => by
    obtain ⟨z, ⟨w, hw, hp, -⟩, he⟩ := hmem x
    exact ⟨w, hp.symm.trans (congrArg Prod.fst he), (congrArg Prod.snd he).symm.trans hw⟩
  choose w hw hσw using hw
  have hre : Continuous fun x : Circle => (w x : ℂ).re := by
    refine ((continuous_apply 0).comp (continuous_fst.comp hσ)).congr fun x => ?_
    show (σ x).1 0 = _
    rw [hσw]
    rfl
  have him : Continuous fun x : Circle => (w x : ℂ).im := by
    refine ((continuous_apply 1).comp (continuous_fst.comp hσ)).congr fun x => ?_
    show (σ x).1 1 = _
    rw [hσw]
    rfl
  let g : ℝ → ℝ := fun t => (w (Circle.exp t) : ℂ).re * Real.cos (t / 2) +
    (w (Circle.exp t) : ℂ).im * Real.sin (t / 2)
  have hsign : ∀ t, w (Circle.exp t) = Circle.exp (t / 2) ∨
      w (Circle.exp t) = -Circle.exp (t / 2) := fun t =>
    root_eq ((hw _).trans (by rw [← Circle.exp_add, add_halves]))
  have hg1 : ∀ t, g t * g t = 1 := by
    intro t
    rcases hsign t with h | h <;>
      simp only [g, h, Circle.coe_neg, Complex.neg_re, Complex.neg_im, Mobius.re_exp,
        Mobius.im_exp] <;>
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hg : Continuous g :=
    ((hre.comp Circle.exp.continuous).mul
      (Real.continuous_cos.comp (continuous_id.div_const 2))).add
      ((him.comp Circle.exp.continuous).mul (Real.continuous_sin.comp (continuous_id.div_const 2)))
  have h := Mobius.eq_of_continuousOn_of_mul_self_eq_one (a := 0) (b := 2 * Real.pi)
    hg.continuousOn fun t _ => hg1 t
  have e0 : Circle.exp (2 * Real.pi) = Circle.exp 0 := by simp
  simp only [g, e0, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
    show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi] at h
  have h2 := hg1 0
  simp only [g, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h2
  nlinarith

/-- A label of the real line as a real number. -/
def baseReal {n : ℕ} (x : (spaceBundle ℝ n).Base) : ℝ := x

/-- The label of the one point of the link jumps at `0`. -/
noncomputable def stepShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  lengthOne (spaceBundle Bool (n + 1)) (spaceBundle ℝ n)
    {q | q.1.1 = 0 ∧ q.2 = ⟨decide (0 ≤ baseReal q.1.2.2.proj),
      radialFirst q.1.2.1 q.1.2.2.2⟩}

/-- The one point of the link is there only over the labels `x ≥ 0`. -/
noncomputable def jumpShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  lengthOne (spaceBundle PUnit (n + 1)) (spaceBundle ℝ n)
    {q | q.1.1 = 0 ∧ 0 ≤ baseReal q.1.2.2.proj ∧
      q.2 = ⟨PUnit.unit, radialFirst q.1.2.1 q.1.2.2.2⟩}

/-- The value of the one point of the link forgets the radial component. -/
noncomputable def flatShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  lengthOne (spaceBundle PUnit (n + 1)) (spaceBundle PUnit n)
    {q | q.1.1 = 0 ∧ q.2 = ⟨PUnit.unit, radialFirst 0 q.1.2.2.2⟩}

/-- **Non-example.** A label that jumps gives no singularity datum. -/
theorem stepShape_not_datum (n : ℕ) (X : StructuredSingularityDatum (n + 1) 1) :
    X.toStructuredShape ≠ stepShape n := fun h =>
  StructuredBordSanity.stepShape_not_isLinkBundle n (h ▸ X.isLinkBundle 0 :
    (stepShape n).IsLinkBundle 0)

/-- **Non-example.** A point that appears at a label gives no singularity datum. -/
theorem jumpShape_not_datum (n : ℕ) (X : StructuredSingularityDatum (n + 1) 1) :
    X.toStructuredShape ≠ jumpShape n := fun h =>
  StructuredBordSanity.jumpShape_not_isLinkBundle n (h ▸ X.isLinkBundle 0 :
    (jumpShape n).IsLinkBundle 0)

/-- **Non-example.** A value that forgets the radial direction gives no singularity datum. -/
theorem flatShape_not_datum (n : ℕ) (X : StructuredSingularityDatum (n + 1) 1) :
    X.toStructuredShape ≠ flatShape n := by
  intro h
  let α : OrthonormalFrameB (n + 1 - (((0 : Fin 1) : ℕ) + 1))
      ((flatShape n).bundle (Fin.succ 0)).Fiber :=
    ⟨PUnit.unit, EuclideanSpace.basisFun (Fin n) ℝ⟩
  have hf : ∀ β, X.toStructuredShape.IsLinkFibre 0 β := X.isLink 0
  rw [h] at hf
  have hs := (isLinkFibre_one (flatShape n) α).1 (hf α)
  let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  have hbox : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 1) 0) := by
    intro d
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hd : (d : ℕ) = 0
    · simp only [hd, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hd, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let z : ℝ → GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 := fun b =>
    ((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), linkDirection (n + 1) 0 b 0)),
      ⟨PUnit.unit, radialFirst 0 0⟩)
  have hz : ∀ b, z b ∈ (flatShape n).frameCylinder 0 α 0 := fun b =>
    ⟨hbox, fun d hd => absurd hd (Nat.not_lt_zero _), b, 0, rfl, rfl,
      congrArg (TotalSpace.mk _) (congrArg (radialFirst 0) (map_zero α.basis.repr.symm).symm)⟩
  have e := (value_injective (j := 0) hs 0 (hz 0) (hz 1) rfl).2 rfl
  have e0 := congrArg (fun u : (ℕ → ℝ) × (Fin (n + 1) → ℝ) => u.2 0) e
  simp [z, linkDirection] at e0

/-- A unit vector in the coordinate `m` over the label `m`, the origin over `∞`. -/
noncomputable def escapePlace : OnePoint ℕ → ℕ → ℝ :=
  fun x p => ({(p : OnePoint ℕ)} : Set (OnePoint ℕ)).indicator 1 x

/-- The one point of the link leaves every finite set of coordinates near the label `∞`. -/
noncomputable def escapeShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  lengthOne (spaceBundle PUnit (n + 1)) (spaceBundle (OnePoint ℕ) n)
    {q | q.1.1 = (escapePlace q.1.2.2.proj, 0) ∧
      q.2 = ⟨PUnit.unit, radialFirst q.1.2.1 q.1.2.2.2⟩}

/-- **Non-example.** A point that leaves every finite set of coordinates near a label gives no
singularity datum. -/
theorem escapeShape_not_datum (n : ℕ) (X : StructuredSingularityDatum (n + 1) 1) :
    X.toStructuredShape ≠ escapeShape n := fun h =>
  StructuredBordSanity.escapeShape_not_isLinkBundle n (h ▸ X.isLinkBundle 0 :
    (escapeShape n).IsLinkBundle 0)

/-- One point of the link at every natural number on the first axis. -/
noncomputable def naturalsShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  lengthOne (spaceBundle PUnit (n + 1)) (spaceBundle PUnit n)
    {q | (∃ a : ℕ, q.1.1 = (shiftInf (a : ℝ) 0, 0)) ∧
      q.2 = ⟨PUnit.unit, radialFirst q.1.2.1 q.1.2.2.2⟩}

/-- **Non-example.** A link of infinitely many points that go to infinity is no fibre: fibres are
compact. -/
theorem naturalsShape_not_datum (n : ℕ) (X : StructuredSingularityDatum (n + 1) 1) :
    X.toStructuredShape ≠ naturalsShape n := by
  intro h
  have hc : ∀ x, IsCompact (⋃ j, {e : ℕ → ℝ | ∃ z ∈ X.toStructuredShape.link 0 j,
      z.1.2.2.proj = x ∧ z.1.1.1 = e}) := X.isCompact_fibre 0
  rw [h] at hc
  obtain ⟨M, hM⟩ := ((hc PUnit.unit).image
    (continuous_apply 0 : Continuous fun e : ℕ → ℝ => e 0)).bddAbove
  obtain ⟨a, ha⟩ := exists_nat_gt M
  refine (not_le.2 ha) (hM ⟨shiftInf (a : ℝ) 0, Set.mem_iUnion.2 ⟨0,
    (((shiftInf (a : ℝ) 0, 0), (0, ⟨PUnit.unit, (0 : EuclideanSpace ℝ (Fin n))⟩)),
      ⟨PUnit.unit, radialFirst 0 0⟩), ⟨⟨a, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩)

/-- The circles with a marked point, the two points that link the singular stratum removed. -/
noncomputable def noLinksShape : StructuredShape 2 2 :=
  ⟨(markedCirclesDatum 0 1).toShape.toStructured.bundle,
    fun i j => {q | q ∈ (markedCirclesDatum 0 1).toShape.toStructured.link i j ∧ (i : ℕ) = 1},
    fun _ _ _ => ∅⟩

/-- **Non-example.** A circle that reaches a marked point at which no point links the marks is no
fibre: next to a deeper stratum a stratum is the product with the cones on the links there. -/
theorem noLinksShape_not_datum (X : StructuredSingularityDatum 2 2) :
    X.toStructuredShape ≠ noLinksShape := by
  intro h
  let α : OrthonormalFrameB (2 - (((1 : Fin 2) : ℕ) + 1))
      (noLinksShape.bundle (Fin.succ 1)).Fiber :=
    ⟨WithTopology.toTopology ⊥ PUnit.unit, EuclideanSpace.basisFun _ ℝ⟩
  have hf : ∀ β, X.toStructuredShape.IsLinkFibre 1 β := X.isLink 1
  rw [h] at hf
  obtain ⟨ε, -, hpos, hcol⟩ := (hf α).2.2.2.1 ⟨0, Nat.zero_lt_one⟩ 0 (0 : Fin 1)
  obtain ⟨t, ht, hbox⟩ := exists_time_interval 0
  have hv : circlesEquation 1 0 = 0 := circlesEquation_eq_zero_iff.2
    ⟨circlePlaces_eq_zero_iff.2 ⟨0, Nat.one_pos, by simp⟩, by simp [coneRise_eq_zero]⟩
  have hd : fderiv ℝ (circlesEquation 1) 0 0 = 0 := map_zero _
  have hl : (((((0 : ℕ → ℝ), (0 : ℕ → ℝ)), ((0 : ℝ), (⟨α.proj, α.basis.repr.symm 0⟩ :
      (noLinksShape.bundle (Fin.succ 1)).Total))),
      (⟨WithTopology.toTopology ⊥ PUnit.unit, circlesFrame 0 0 0⟩ :
        (noLinksShape.bundle 0).Total))) ∈ noLinksShape.link 1 0 := by
    refine ⟨⟨((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), 0)),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, circlesFrame 0 0 0⟩),
      ⟨((0 : Fin 3 → ℝ), (t, ExtSimplex.vertex 0)), ⟨hbox, hv, ht⟩, fun p _ => le_rfl,
        (0, 0), hd, rfl, ?_⟩, rfl, ?_, rfl⟩, rfl⟩
    · have e : extendZero 3 (0 : Fin 3 → ℝ) = 0 := funext fun p => by simp [extendZero]
      simp only [Total.toInf, e]
      rfl
    · funext d
      simp [linkDirection]
      exact fun _ => rfl
  let z : ((noLinksShape.truncate ((1 : Fin 2) : ℕ) (1 : Fin 2).isLt.le).Graph
      (((0 : Fin 1)).castLE (by simp)) 0) :=
    ((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), linkDirection 2 1 0 0)),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, circlesFrame 0 0 0⟩)
  obtain ⟨zS, -, zE, hE, -⟩ := (hcol z (hpos _ hbox)).1
    ⟨hbox, fun d hd => (by obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd); exact ht),
      0, 0, rfl, hl⟩
  exact absurd hE.2 Nat.zero_ne_one

/-- Empty links with one identification along a link of links over every label. -/
noncomputable def strayWallShape : StructuredShape 2 2 :=
  ⟨fun j => spaceBundle PUnit (2 - (j : ℕ)), fun _ _ => ∅, fun _ _ _ => {w | w.1.1.2 = 0 ∧ w.1.2 = 0 ∧ w.2 = 0}⟩

/-- **Non-example.** An identification along links that have no points is none: it is a map from
the vectors of the links of links. -/
theorem strayWallShape_not_datum (X : StructuredSingularityDatum 2 2) :
    X.toStructuredShape ≠ strayWallShape := by
  intro h
  let α : OrthonormalFrameB (2 - (((1 : Fin 2) : ℕ) + 1))
      (strayWallShape.bundle (Fin.succ 1)).Fiber :=
    ⟨PUnit.unit, EuclideanSpace.basisFun _ ℝ⟩
  have hf : ∀ β, X.toStructuredShape.IsLinkFibre 1 β := X.isLink 1
  rw [h] at hf
  obtain ⟨ι, hW, -⟩ := (hf α).2.2.1 ⟨0, Nat.zero_lt_one⟩ 0 (0 : Fin 1)
  obtain ⟨t, ht, hbox⟩ := exists_time_interval 0
  have hmem : (((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), 0)), (0 : PointVector)),
      (0 : PointVector)) ∈ strayWallShape.frameWalls 1 α ⟨0, Nat.zero_lt_one⟩ 0 :=
    ⟨hbox, fun d hd => (by obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd); exact ⟨ht, rfl⟩),
      rfl, rfl, rfl⟩
  obtain ⟨p, ⟨zS, ⟨-, -, b, v, -, hz⟩, -⟩, -⟩ := hW.subset hmem
  exact Set.notMem_empty _ hz

/-- **A fibre.** The fibre of the double cover over `1` is two points, the roots `1` and `-1`. -/
theorem coverDatum_fibre (n : ℕ) :
    (⋃ j, {e : ℕ → ℝ | ∃ z ∈ (coverDatum n).link 0 j,
        z.1.2.2.proj = (1 : Circle) ∧ z.1.1.1 = e}) =
      {coverPoint 1, coverPoint (-1)} := by
  ext e
  constructor
  · rintro he
    obtain ⟨j, z, hz, hx, rfl⟩ := Set.mem_iUnion.1 he
    obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
    obtain ⟨w, hw, hp, -⟩ := hz
    have h1 : w * w = (1 : Circle) * 1 := by rw [← hp, one_mul]; exact hx
    rcases root_eq h1 with rfl | rfl
    · exact Or.inl (congrArg Prod.fst hw)
    · exact Or.inr (congrArg Prod.fst hw)
  · intro he
    refine Set.mem_iUnion.2 ⟨0, ?_⟩
    rcases he with rfl | rfl
    · exact ⟨(((coverPoint 1, 0), (0, ⟨(1 : Circle), (0 : EuclideanSpace ℝ (Fin n))⟩)),
        ⟨(1 : Circle), radialFirst 0 0⟩), ⟨1, rfl, (one_mul (1 : Circle)).symm, rfl⟩, rfl, rfl⟩
    · exact ⟨(((coverPoint (-1), 0), (0, ⟨(1 : Circle), (0 : EuclideanSpace ℝ (Fin n))⟩)),
        ⟨(-1 : Circle), radialFirst 0 0⟩), ⟨-1, rfl,
          ((neg_mul_neg (1 : Circle) 1).trans (one_mul 1)).symm, rfl⟩, rfl, rfl⟩

/-- **The source's datum of length one.** The points of the links, with their labels, form a
covering `p : E → X₁` with finite fibres, and the links are the graph of a continuous map
`f : E → X₀` covered by isomorphisms of `ℝ ⊕ ζ₁` with `ζ₀`: over `x` a finite set of points, each
of codimension `ζ_x ⊕ ℝ`. -/
theorem datum_length_one_covering {n : ℕ} (X : StructuredSingularityDatum n 1) :
    IsCoveringMap (fun p : X.linkPoints => p.1.1) ∧ (∀ x, (X.linkPointsAt x).Finite) ∧
      ∃ (f : X.linkPoints → (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ
          (0 : Fin 1).isLt.le))).Base)
        (e : ∀ p : X.linkPoints, (ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Fiber p.1.1) ≃ₗ[ℝ]
          (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Fiber (f p)),
        Continuous f ∧
        X.link 0 0 = Set.range fun q : Σ p : X.linkPoints,
            ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Fiber p.1.1 =>
          (((q.1.1.2, 0), (q.2.1, (⟨q.1.1.1, q.2.2⟩ : (X.bundle (Fin.succ 0)).Total))),
            (⟨f q.1, e q.1 q.2⟩ :
              (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Total)) :=
  ⟨X.isCoveringMap_linkPoints, X.finite_linkPointsAt, X.exists_label_equiv⟩

/-- **Every finite covering is a datum.** A covering `p : E → X₁` with finite fibres, a map of
`E` into `ℝ^r` that separates each fibre and a map of bundles `V` from `ℝ ⊕ p^* ζ₁` to `ζ₀` that is
an isomorphism on fibres are the bundles and links of a datum of length one: the conditions on a
datum ask nothing more. -/
theorem covering_datum {n r : ℕ} {B : StratumBundle (n + 1)} {B₁ : StratumBundle n} {E : Type}
    [TopologicalSpace E] {p : E → B₁.Base} {ι : E → Fin r → ℝ}
    {V : E × (ℝ × B₁.Total) → B.Total} (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hι : Continuous ι)
    (hinj : ∀ a a', p a = p a' → ι a = ι a' → a = a')
    (hV : ContinuousOn V {q | p q.1 = q.2.2.proj})
    (hlin : ∀ a, ∃ (y : B.Base) (e : (ℝ × B₁.Fiber (p a)) ≃ₗ[ℝ] B.Fiber y),
      ∀ b w, V (a, (b, ⟨p a, w⟩)) = ⟨y, e (b, w)⟩) :
    ∃ X : StructuredSingularityDatum (n + 1) 1,
      X.toStructuredShape = CoveringLink.shape p ι V ∧
      (CoveringLink.shape p ι V).bundle 0 = B ∧ (CoveringLink.shape p ι V).bundle 1 = B₁ ∧
      ∀ z : (PointVector × (ℝ × B₁.Total)) × B.Total,
        z ∈ (CoveringLink.shape p ι V).link 0 0 ↔
          ∃ a, p a = z.1.2.2.proj ∧ z.1.1 = (extendZero r (ι a), 0) ∧ z.2 = V (a, z.1.2) :=
  (CoveringLink.exists_datum hp hfin hι hinj hV hlin).imp fun _ h =>
    ⟨h, rfl, rfl, fun _ => Iff.rfl⟩

end LengthOne

/-! ### A bordism with a wall -/

/-- **A bordism with a wall.** The cone on two points of different labels, with its product
walls: over the singular point the wall has a point for each point of the link, and there are
regular points of both labels at radial coordinate `0`. -/
theorem exists_wall_point (n : ℕ) :
    ∃ p : ((((wallDatum n).toStructured).bord.obj (1 : ℕ)).obj
        (op (morphismIndex (n + 1) 1))) _⦋0⦌,
      ∀ s : Bool, ∃ z ∈ p.1.2.1 ((0 : Fin 1).castLE (Nat.le_succ 1)) 0,
        z.1.1.1 (radialCoord 1 0) = 0 ∧ z.2.proj.ofTopology = s ∧
          ∃ w ∈ p.1.2.2 0 0 0, w.2.1 = z.1.1.1 := by
  let Y := wallDatum n
  let p : (((Y.toStructured).bord.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌ :=
    Y.toStructuredTuple (Y.cone PUnit.unit)
  refine ⟨p, fun s => ?_⟩
  let zS : Y.toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), ((fun _ => 1 / 2 : Fin (n + 1) → ℝ), ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (n + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame Y.length_le 0⟩)
  have hS : zS ∈ (Y.cone PUnit.unit).1.2 (Fin.last 1) (0 : Fin 1) := by
    refine (Set.ext_iff.1 (SingularityDatum.coneGraphs_last Y PUnit.unit 0) zS).2 ?_
    refine ⟨rfl, fun d => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  have hbox : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 1) 0) := by
    intro d
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hd : (d : ℕ) = 0
    · simp only [hd, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hd, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  obtain ⟨zL, hL, hs, -, hv, -⟩ := wallDatum_exists_point s hbox 0
  let zE : (PointVector × (ℝ × (Y.toStructured.bundle (Fin.succ 0)).Total)) ×
      (Y.toStructured.bundle ((0 : Fin 1).castLE (Nat.le_succ 1))).Total :=
    (((zL.1.1.1, zL.1.2.1), (0, zS.2)), zL.2)
  have hE : zE ∈ Y.toStructured.link 0 0 := by
    refine ⟨zL, hL, rfl, ?_, rfl⟩
    show zL.1.2.2 = linkDirection (n + 1) 0 0 (vertexFrame Y.length_le 0)
    rw [hv]
    funext d
    simp [linkDirection, vertexFrame]
  obtain ⟨y, hy, δ, hδ, hmem⟩ := exists_near_of_link p 0 0 0 (zS := zS) hS hE rfl
  refine ⟨_, hmem 0 le_rfl hδ, ?_, hs, _, hy, ?_⟩
  · show ((Pi.single (radialCoord 1 0) (0 : ℝ) : ℕ → ℝ) + y.1) (radialCoord 1 0) = 0
    have h0 : y.1 (radialCoord 1 0) = 0 := (wall_over_stratum p 0 0 0 hy).2.2.1
    rw [Pi.single_zero, zero_add, h0]
  · show y.1 = (Pi.single (radialCoord 1 0) (0 : ℝ) : ℕ → ℝ) + y.1
    rw [Pi.single_zero, zero_add]

/-! ### The shape of a datum -/

/-- The shape of a datum carries the identifications of the walls inside its links. -/
theorem exists_linkWall_nonempty :
    ∃ (n k : ℕ) (X : StructuredSingularityDatum n k) (i : Fin k) (i' : Fin (i : ℕ))
      (j : Fin ((i' : ℕ) + 1)), (X.toStructuredShape.linkWall i i' j).Nonempty := by
  let X := (markedCirclesDatum 0 1).toStructured
  have himg : ((fun z => z.1.1.1) '' (markedCirclesDatum 0 1).link 1 PUnit.unit 1).Nonempty := by
    rw [markedCirclesDatum_singular 0 1 PUnit.unit]
    exact Set.Nonempty.image _ ⟨0, Set.mem_Iio.2 one_pos⟩
  obtain ⟨zS, hS⟩ := himg.of_image
  let α : OrthonormalFrameB (2 - (((1 : Fin 2) : ℕ) + 1)) (X.bundle (Fin.succ 1)).Fiber :=
    ⟨WithTopology.toTopology ⊥ PUnit.unit, EuclideanSpace.basisFun _ ℝ⟩
  have hL := (markedCirclesDatum 0 1).isLink 1 PUnit.unit
  obtain ⟨b, v, hzv⟩ := exists_eq_linkDirection fun d hd => ((hL.2 1 zS hS).1 d hd).2
  obtain ⟨zF, hF⟩ := markedCirclesDatum_point_link 0 1 zS.2.proj.ofTopology
  obtain ⟨b', v', hzv'⟩ := exists_eq_linkDirection fun d hd =>
    (((markedCirclesDatum 0 1).isLink 0 zS.2.proj.ofTopology).2 0 zF hF |>.1 d hd).2
  obtain ⟨ι, hW, -⟩ := (X.isLink 1 α).2.2.1 ⟨0, Nat.zero_lt_one⟩ 0 (0 : Fin 1)
  have hp : ((zS.1, (zF.1.1.1, zF.1.2.1)), ι (zS.1, (zF.1.1.1, zF.1.2.1))) ∈
      X.toStructuredShape.frameWalls 1 α ⟨0, Nat.zero_lt_one⟩ 0 := by
    refine hW.symm.subset ⟨_, ⟨zS, ?_, ⟨((zF.1.1.1, zF.1.2.1), (b', ⟨zS.2.proj, v'⟩)), zF.2⟩,
      ⟨zF, hF, rfl, hzv', rfl⟩, rfl, rfl⟩, rfl⟩
    exact ⟨((hL.1.1 1).subset_box 0 hS :), fun d hd => ((hL.2 1 zS hS).1 d hd).1, b, v, hzv, zS,
      hS, rfl, hzv, rfl⟩
  exact ⟨2, 2, X, 1, ⟨0, Nat.zero_lt_one⟩, 0, _, hp.2.2⟩

/-- **A circle as fibre.** The fibre of codimension two of the datum of a circle with a marked
point is compact; its regular stratum has a vector along the circle, with zero radial component
and zero vector at the label, whose value is not zero. -/
theorem markedCircles_fibre
    (x : ((markedCirclesDatum 0 1).toStructured.bundle (Fin.succ 1)).Base) :
    IsCompact (⋃ j, {e : ℕ → ℝ | ∃ z ∈ (markedCirclesDatum 0 1).toStructured.link 1 j,
      z.1.2.2.proj = x ∧ z.1.1.1 = e}) ∧
    ∃ z ∈ (markedCirclesDatum 0 1).toStructured.link 1 0,
      z.1.2 = (0, ⟨x, 0⟩) ∧ z.1.1.2 ≠ 0 ∧ z.2.2 ≠ 0 := by
  refine ⟨(markedCirclesDatum 0 1).toStructured.isCompact_fibre 1 x, ?_⟩
  obtain ⟨t, ht, hbox⟩ := exists_time_interval 0
  let v : Fin 3 → ℝ := ![0, 1, 0]
  have hv : circlesEquation 1 v = 0 := circlesEquation_eq_zero_iff.2
    ⟨circlePlaces_eq_zero_iff.2 ⟨0, Nat.one_pos, by simp [v]⟩,
      by simp [v, coneRise_eq_zero]; norm_num⟩
  let u : (Fin 3 → ℝ) × (Fin 2 → ℝ) := (![1, 0, 0], 0)
  have hu : fderiv ℝ (circlesEquation 1) v u.1 = 0 := by
    rw [fderiv_circlesEquation]
    funext i
    fin_cases i <;> simp [v, u, coneRise_eq_zero]
  refine ⟨(((extendZero 3 v, extendZero 3 u.1), (0, ⟨x, 0⟩)),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, circlesFrame 0 v u⟩),
    ⟨_, ⟨(v, (t, ExtSimplex.vertex 0)), ⟨hbox, hv, ht⟩, fun p hp => ?_, u, hu, rfl, rfl⟩, rfl, ?_,
      rfl⟩, rfl, fun h => ?_, fun h => ?_⟩
  · obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
    simp [v]
  · funext d
    simp [linkDirection, u]
    exact fun _ => rfl
  · simpa [extendZero, u] using congrFun h 0
  · simpa [u] using congrFun (congrArg Prod.fst (circlesFrame_injective hv hu rfl h)) 0

/-- **A datum truncated.** Below the datum of the circles with a marked point is that of the
shorter framed datum, and its singular points keep their nonempty links. -/
theorem below_markedCircles :
    (markedCirclesDatum 0 1).toStructured.below =
        (markedCirclesDatum 0 1).below.toStructured ∧
      ((markedCirclesDatum 0 1).toStructured.below.link 0 0).Nonempty := by
  refine ⟨((markedCirclesDatum 0 1).toStructured_below).symm, ?_⟩
  obtain ⟨z, hz⟩ := markedCirclesDatum_point_link 0 1 PUnit.unit
  obtain ⟨b, v, hv⟩ := exists_eq_linkDirection fun d hd =>
    (((markedCirclesDatum 0 1).isLink 0 PUnit.unit).2 0 z hz |>.1 d hd).2
  exact ⟨(((z.1.1.1, z.1.2.1), (b, ⟨WithTopology.toTopology ⊥ PUnit.unit, v⟩)), z.2),
    z, hz, rfl, hv, rfl⟩

/-- The identifications inside the links are continuous over the labels: along a continuous family
of their sources the values vary continuously. -/
theorem linkWall_continuous {n k : ℕ} (X : StructuredSingularityDatum n k) (i : Fin k)
    (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) {A : Type} [TopologicalSpace A]
    {src : A → ((X.bundle i.succ).Base × PointVector) × PointVector} {val : A → PointVector}
    (hsrc : Continuous src) (h : ∀ a, (src a, val a) ∈ X.toStructuredShape.linkWall i i' j) :
    Continuous val := by
  obtain ⟨F, hF, hc⟩ := (X.isLinkBundle i).2.1 i' j
  refine (hc.comp_continuous hsrc fun a => ⟨_, h a, rfl⟩).congr fun a => ?_
  obtain ⟨q, -, hq⟩ := hF.subset (h a)
  obtain rfl : q = src a := (congrArg Prod.fst hq :)
  exact (congrArg Prod.snd hq :)

/-- Near a label there is one width: in every fibre a point of a stratum whose radial coordinate
is less lies over a point of the deeper stratum at the same time. -/
theorem exists_common_width {n k : ℕ} (X : StructuredSingularityDatum n k) (i : Fin k)
    (x₀ : (X.bundle i.succ).Base) :
    ∃ (U : Set (X.bundle i.succ).Base) (ε : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 < ε ∧
      ∀ α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber, α.proj ∈ U →
        ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
          ∀ z ∈ X.toStructuredShape.frameCylinder i α (j.castLE (Nat.succ_le_succ i'.isLt.le)),
            z.1.1.1 (radialCoord i i') < ε →
              ∃ zS ∈ X.toStructuredShape.frameCylinder i α i'.succ, zS.1.1.2 = z.1.1.2 := by
  obtain ⟨U, -, ε, hU, hx, hε, -, hcol⟩ := (X.isLinkBundle i).2.2.2 x₀
  refine ⟨U, ε, hU, hx, hε, fun α hα i' j z hz hlt => ?_⟩
  obtain ⟨zS, hS, _, _, _, _, _, _, _, _, h1, -⟩ := ((hcol α hα).1 i' j z hlt).1 hz
  exact ⟨zS, hS, by rw [h1]⟩

/-- Near a label and a point of a stratum of a link the identification along the links of links
takes its values in finitely many coordinates. -/
theorem linkWall_finite_coords {n k : ℕ} (X : StructuredSingularityDatum n k) (i : Fin k)
    (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1))
    {w₀ : (((X.bundle i.succ).Base × PointVector) × PointVector) × PointVector}
    (hw₀ : w₀ ∈ X.toStructuredShape.linkWall i i' j) :
    ∃ (U : Set ((X.bundle i.succ).Base × (ℕ → ℝ))) (r : ℕ), IsOpen U ∧
      (w₀.1.1.1, w₀.1.1.2.1) ∈ U ∧ ∀ w ∈ X.toStructuredShape.linkWall i i' j,
        (w.1.1.1, w.1.1.2.1) ∈ U → w.1.1.2.2 = 0 → ∀ p ≥ r, w.2.1 p = 0 ∧ w.2.2 p = 0 := by
  obtain ⟨U, hU, hw, _, r', _, -, hr⟩ := (X.isLinkBundle i).2.2.1 i' j w₀ hw₀
  refine ⟨U, r', hU, hw, fun w hwW hwU h0 p hp => ?_⟩
  obtain ⟨_, _, -, hv⟩ := hr w hwW hwU h0
  rw [hv]
  exact ⟨dif_neg (not_lt.2 hp), dif_neg (not_lt.2 hp)⟩

/-- **A twisted bundle with a link.** A datum whose singular labels carry a bundle without a unit
section and over every label have a point as link, with values in the sum of that bundle and a
line. -/
theorem exists_twisted_link :
    ∃ X : StructuredSingularityDatum 2 1,
      (¬ ∃ σ : (X.bundle 1).Base → (X.bundle 1).Total,
        Continuous σ ∧ ∀ z, (σ z).proj = z ∧ ‖(σ z).2‖ = 1) ∧
      ∀ x, (x, (0 : PointVector)) ∈ X.toStructuredShape.linkVectors 0 0 :=
  ⟨TwistedPoint.datum, Mobius.not_exists_continuous_unit_section, fun x =>
    (TwistedPoint.linkVectors_shape x 0).2 rfl⟩

/-- **A point as link, general labels.** For any bundle of rank `n + 1` and any orthonormal frame
at a point there is a datum with it as regular labels, one singular label and one point as the
link there, the radial component along the first vector of the frame: manifolds with boundary. -/
theorem point_link_frame {n : ℕ} (B : StratumBundle (n + 1)) {x₀ : B.Base}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (B.Fiber x₀)) :
    (PointLink.frameDatum B b).bundle 0 = B ∧
      (PointLink.frameDatum B b).bundle 1 = PointLink.pointBundle n ∧
      ∀ z : (PointVector × (ℝ × (PointLink.pointBundle n).Total)) × B.Total,
        z ∈ (PointLink.frameDatum B b).link 0 0 ↔ z.1.1 = 0 ∧ z.2 = ⟨x₀, z.1.2.1 • b 0 +
          ∑ a, (show EuclideanSpace ℝ (Fin n) from z.1.2.2.2) a • b a.succ⟩ :=
  PointLink.frameDatum_spec B b

/-- **Example 4.3.22.** For any map of bundles from the sum of a line and `B₁` to `B` that is an
isomorphism on fibres, a point at rest is a link over every label of `B₁`, with the values of
that map. -/
theorem point_link_map {n : ℕ} (B : StratumBundle (n + 1)) (B₁ : StratumBundle n)
    (f : B₁.Base → B.Base) (e : ∀ x, (ℝ × B₁.Fiber x) ≃ₗ[ℝ] B.Fiber (f x))
    (h : Continuous fun p : ℝ × B₁.Total => (⟨f p.2.proj, e p.2.proj (p.1, p.2.2)⟩ : B.Total)) :
    (∀ z : (PointVector × (ℝ × B₁.Total)) × B.Total,
      z ∈ (PointLink.datum B B₁ f e h).link 0 0 ↔
        z.1.1 = 0 ∧ z.2 = ⟨f z.1.2.2.proj, e z.1.2.2.proj (z.1.2.1, z.1.2.2.2)⟩) ∧
      ∀ x q, (x, q) ∈ (PointLink.datum B B₁ f e h).toStructuredShape.linkVectors 0 0 ↔ q = 0 :=
  ⟨fun _ => Iff.rfl, PointLink.linkVectors_shape B B₁ f e⟩

/-- **Example 4.3.10 for a point as `Y`.** With the classifying space `BO(n + 1)` and its
tautological bundle as regular labels and one singular label, a point at rest is the link, the
radial component read along one vector of a frame of its plane; every plane is the label of a
regular point of a bordism of this datum. -/
theorem exists_classifying_space_datum (n : ℕ) :
    ∃ X : StructuredSingularityDatum (n + 1) 1,
      X.bundle 0 = TautologicalPoint.bundle (n + 1) ∧ Nonempty (X.bundle 0).Base ∧
      X.bundle 1 = PointLink.pointBundle n ∧
      (∀ x y : (X.bundle 1).Base, x = y) ∧
      (∀ x q, (x, q) ∈ X.toStructuredShape.linkVectors 0 0 ↔ q = 0) ∧
      (∃ v : (X.bundle (0 : Fin 1).castSucc).Total, ‖v.2‖ = 1 ∧
        ∀ x,
          ((((0, 0) : PointVector), ((1 : ℝ), (⟨x, 0⟩ : (X.bundle (0 : Fin 1).succ).Total))), v) ∈
          X.link 0 0) ∧
      ∀ W : (X.bundle (0 : Fin 1).castSucc).Base,
        ∃ p : ((X.bord.obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋0⦌,
          p.1.2.1 (Fin.last 1) (0 : Fin 1) = ∅ ∧
            ∃ z ∈ p.1.2.1 (0 : Fin 1).castSucc (0 : Fin 1),
              z.2.proj = W ∧ z.1.1.1 (radialCoord 1 0) = 1 := by
  obtain ⟨⟨W⟩, hb⟩ := TautologicalPoint.exists_plane_frame (n + 1)
  obtain ⟨b⟩ := hb W
  obtain ⟨h0, h1, h2, h3, h4⟩ := TautologicalPoint.datum_spec b
  refine ⟨TautologicalPoint.datum b, h0, h0 ▸ ⟨W⟩, h1, fun x y => Subsingleton.elim x y, h3,
    ⟨⟨W, b 0⟩, b.orthonormal.1 0, fun x => (h4 _).2 ⟨rfl, ?_⟩⟩,
    (TautologicalPoint.datum b).exists_regular_point⟩
  refine congrArg (TotalSpace.mk W) ?_
  show b 0 = (1 : ℝ) • b 0 + ∑ a : Fin n, (0 : EuclideanSpace ℝ (Fin n)) a • b a.succ
  simp

/-- **Example 4.3.23 over classifying spaces.** Two copies of `BO(n + 1)` and one of `BO(n)`,
with their tautological bundles, and over every plane `W` of the wall two points as link, labelled
by the plane that `W` moved up spans with a new first direction.  The value at a radial component
`b` and a vector `v` is `v` moved up plus `b` in the new direction on the positive side and `-b`
on the negative one.  At every frame of `W` it is the link of `wallDatum`, the framed variant. -/
theorem domain_wall_classifying_space (n : ℕ) :
    let X := TautologicalWall.datum n
    let G := TopCat.infiniteGrassmannian (n + 1)
    let e₀ : ℕ →₀ ℝ := Finsupp.single 0 1
    X.bundle 0 = TautologicalWall.sides n ∧ X.bundle 1 = TautologicalPoint.bundle n ∧
      Nonempty ((TautologicalWall.sides n).Base ≃ₜ G ⊕ G) ∧
      (∀ W q, (W, q) ∈ X.toStructuredShape.linkVectors 0 0 ↔
        (WithTopology.toTopology ⊥ PUnit.unit, q) ∈
          (wallDatum n).toStructured.toStructuredShape.linkVectors 0 0) ∧
      (∀ z : (PointVector × (ℝ × (TautologicalPoint.bundle n).Total)) ×
          (TautologicalWall.sides n).Total, z ∈ X.link 0 0 →
        z.2.proj.2.1 = ℝ ∙ e₀ ⊔ z.1.2.2.proj.1.map (Finsupp.lmapDomain ℝ ℝ Nat.succ) ∧
          CobordismProgram.TangentialFibre.vec z.2.2 0 =
            (bif z.2.proj.1 then z.1.2.1 else -z.1.2.1) ∧
          ∀ m, CobordismProgram.TangentialFibre.vec z.2.2 (m + 1) =
            CobordismProgram.TangentialFibre.vec z.1.2.2.2 m) ∧
      ∀ W (c : OrthonormalBasis (Fin n) ℝ ((TautologicalPoint.bundle n).Fiber W)),
        ∀ q ∈ (wallDatum n).toStructured.link 0 0,
          ∃ z : (PointVector × (ℝ × (TautologicalPoint.bundle n).Total)) ×
              (TautologicalWall.sides n).Total,
            z ∈ X.link 0 0 ∧
            z.1 = (q.1.1, (q.1.2.1,
              ⟨W, c.repr.symm (show EuclideanSpace ℝ (Fin n) from q.1.2.2.snd)⟩)) ∧
            z.2.proj.1 = q.2.proj.ofTopology ∧
            CobordismProgram.TangentialFibre.vec z.2.2 0 =
              (show EuclideanSpace ℝ (Fin (n + 1)) from q.2.snd) (Fin.last n) ∧
            ∀ i : Fin n, (show EuclideanSpace ℝ (Fin (n + 1)) from q.2.snd) i.castSucc =
              (show EuclideanSpace ℝ (Fin n) from q.1.2.2.snd) i := by
  refine ⟨rfl, rfl, ⟨TautologicalWall.copiesHomeomorph n⟩,
    TautologicalWall.linkVectors_eq_wallDatum, ?_, TautologicalWall.exists_mem_link_of_wallDatum⟩
  rintro ⟨q, y⟩ ⟨β, -, hy⟩
  obtain rfl : y = TautologicalWall.value n (wallPointSide β) q.2.1 q.2.2 := hy
  exact ⟨TautologicalWall.stabilise_val _, TautologicalWall.vec_value _ _ _⟩

/-- **Completion in every length.** Every datum is the shorter datum of one with no labels in the
new codimension. -/
theorem exists_completion {n k : ℕ} (hk : k + 1 ≤ n) (Y : StructuredSingularityDatum n k) :
    ∃ X : StructuredSingularityDatum n (k + 1), X.below = Y ∧
      IsEmpty (X.bundle (Fin.last (k + 1))).Base :=
  StructuredSingularityDatum.exists_below_eq hk Y

end CobordismSingularities.StructuredDatumSanity

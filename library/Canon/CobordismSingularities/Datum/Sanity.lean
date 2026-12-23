import Canon.Bordism.Higher.ColouredPoint
import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.Datum
import Canon.CobordismSingularities.Link
import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.CobordismSingularities.Structured.Product
import Canon.HigherCat.HomotopyClass
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.CircleCylinder
import Canon.Lemmas.CobordismSingularities.CubePair
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.InclusionImage
import Canon.Lemmas.CobordismSingularities.IntervalDatum
import Canon.Lemmas.CobordismSingularities.LengthZero
import Canon.Lemmas.CobordismSingularities.LinkFibres
import Canon.Lemmas.CobordismSingularities.SliceBox
import Canon.Lemmas.CobordismSingularities.SphereCylinder
import Canon.Lemmas.CobordismSingularities.Stabilisation
import Canon.Lemmas.CobordismSingularities.StrataFacts
import Canon.Lemmas.CobordismSingularities.Stratum
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.Lemmas.CobordismSingularities.Structured.DiscreteLabels
import Canon.Lemmas.CobordismSingularities.Structured.InclusionHomotopy
import Canon.Lemmas.CobordismSingularities.Test.Lift
import Canon.Lemmas.CobordismSingularities.Test.PointLink
import Canon.Topology.Models.MobiusBundle

/-!
# Tests for framed singularity data and their bordisms

The coordinates.

* In length three the radial coordinates of the codimensions `1`, `2`, `3` are `2`, `1`, `0`.
* The moves of body coordinates have the expected values, they are injective, and a link never
  uses the radial coordinate of its cone or the coordinates of the stratum at which it sits.
* The vector of a link at which its framing is read has the radial component in the direction of
  the link's codimension and the frame of the stratum after it.

The bordisms.

* Points lie where the radial coordinates of deeper codimensions are not negative.
* With one interval in a direction `d`, the strata of codimension greater than `d` are empty: an
  `m`-dimensional bordism has strata of codimension at most `m`, and an object only regular
  points.
* A point where a radial coordinate vanishes lies over a point of that stratum, at the same time,
  and comes from a point of the link at its label; over a point of a stratum every point of the
  link gives points with small radial coordinate.
* Over compact sets of times the strata are compact, and different places have no common point.
* Over `⟨0⟩` there is only the empty tuple over given intervals, and a projection of two places
  to one keeps the bordism of that place.
* In length zero the bordisms are the tuples of disjoint bordisms with a framing and a label,
  naturally in all three variables.

The shorter datum, the inclusions, the link as a morphism.

* The shorter datum has the same labels and links; the inclusion puts every stratum at the radial
  coordinate `1` and leaves the last one empty; it is injective; another positive coordinate
  gives, among the bordisms of the structured datum, a naturally homotopic map.
* The inclusion of the framed bordisms gives every point the chosen label and has no singular
  stratum; a bordism with points of two labels and no singular point is in the image of none; in
  length zero with one label it is an isomorphism.
* The link object extends to all frames of its label by rotation.
* The link as a morphism has the intervals of a link, and its strata are those of the link with
  the body coordinates moved; its looped times are `1/2`.  For manifolds with boundary it is
  the framed point, for two sheets two points with opposite radial frames.

Examples.

* Data: every link empty, for all lengths and dimensions; a framed point as link (the manifolds
  with boundary); two points with opposite radial frames; a framed circle, a link of codimension
  two; an interval between two cone points, a link with corners.
* A datum with two labels of cone points: the link at the label is the one that is used.
* Domain walls: two labels of regular points and a point of each as link, with opposite radial
  frames; at every point of a wall there are regular points of both labels.
* The deepest stratum is by itself a framed bordism of dimension `n - k`, empty without labels;
  the framed bordisms at two labels share only empty bordisms.
* Bordisms: an isolated singular point when its link is empty, a bordism that is not in the image
  of the shorter datum.
* A bordism of the point datum with a singular point and regular points up to it, the half
  interval.  The bordisms with such a link are the framed bordisms with free boundary that have a
  collar.
* At a cone point of the point datum the first frame vector points away from the vertex: a point
  of the boundary has as first frame coordinate of a vector its radial component.
* Spheres of every dimension below that of the bordisms, with the radial direction outwards, are
  links: manifolds with an embedded submanifold.  A datum stabilises to one in the next dimension,
  with its bordisms, as manifolds with boundary to manifolds with boundary.
* A datum shorter than the dimension completes to a longer one by an empty set of labels.
* The named case of the general data: a structured datum with discrete spaces of labels and trivial
  bundles whose walls inside the links are products is that of exactly one framed datum; in
  length at most one every such datum is.
* Non-examples: a bare end with a point as link is no link, and no datum is longer than the
  dimension.
* Non-examples: the isolated point is no bordism of the point datum, the cone on the link being
  missing; a bordism that changes along the radial direction is no link of a datum; nor is an
  interval that reaches across a looped direction, nor a point without a frame.
-/

namespace CobordismSingularities.DatumSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

/-! ### The coordinates -/

/-- The radial coordinates in length three. -/
theorem radialCoord_three :
    radialCoord 3 0 = 2 ∧ radialCoord 3 1 = 1 ∧ radialCoord 3 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Body coordinates of a link of codimension one go to the even ones. -/
theorem linkBody_zero (q : ℕ) : linkBody 0 q = 2 * q := by
  simp only [linkBody, pow_zero, one_dvd, if_true, Nat.div_one, one_mul]
  omega

/-- The first body coordinates of a link of codimension two: `0, 2, 4` stay, `1, 3` go to
`1, 5`. -/
theorem linkBody_one :
    linkBody 1 0 = 0 ∧ linkBody 1 1 = 1 ∧ linkBody 1 2 = 2 ∧ linkBody 1 3 = 5 ∧
      linkBody 1 5 = 9 := by
  decide

/-- The body coordinates of a link avoid those of the stratum at which it sits. -/
theorem not_dvd_linkBody (i q : ℕ) : ¬ 2 ^ (i + 1) ∣ linkBody i q + 1 :=
  CobordismSingularities.not_dvd_linkBody i q

/-- The move of body coordinates is injective. -/
theorem linkBody_injective (i : ℕ) : Function.Injective (linkBody i) :=
  CobordismSingularities.linkBody_injective i

/-- The move of the coordinates of a link is injective. -/
theorem linkCoord_injective {k i : ℕ} (hi : i < k) : Function.Injective (linkCoord k i) :=
  CobordismSingularities.linkCoord_injective hi.le

/-- The coordinates of a link avoid those of the stratum at which it sits and the radial
coordinate of its cone. -/
theorem linkCoord_notMem {k i : ℕ} (hi : i < k) (p : ℕ) :
    linkCoord k i p ∉ stratumCoords k (i + 1) ∧ linkCoord k i p ≠ radialCoord k i := by
  unfold linkCoord radialCoord stratumCoords
  split_ifs with h
  · refine ⟨?_, by omega⟩
    rintro (h' | ⟨h', -⟩) <;> omega
  · refine ⟨?_, by omega⟩
    rintro (h' | ⟨-, h'⟩)
    · omega
    · rw [Nat.add_sub_cancel_left] at h'
      exact not_dvd_linkBody i _ h'

/-- A sequence moved by the inclusion of a link has its values at the moved coordinates. -/
theorem linkEmb_linkCoord {k i : ℕ} (hi : i < k) (v : ℕ → ℝ) (p : ℕ) :
    linkEmb k i v (linkCoord k i p) = v p :=
  linkEmb_apply_linkCoord hi.le v p

/-- Stratum `0` may use every coordinate, and in length two the stratum `1` the radial
coordinate `0` and the odd body coordinates. -/
theorem stratumCoords_values :
    (∀ k p, p ∈ stratumCoords k 0) ∧ 0 ∈ stratumCoords 2 1 ∧ 1 ∉ stratumCoords 2 1 ∧
      2 ∉ stratumCoords 2 1 ∧ 3 ∈ stratumCoords 2 1 := by
  refine ⟨fun k p => ?_, Or.inl (by omega), ?_, ?_, Or.inr ⟨by omega, by decide⟩⟩
  · rcases lt_or_ge p k with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h, by simp⟩
  · rintro (h | ⟨h, -⟩) <;> omega
  · rintro (h | ⟨-, h⟩)
    · omega
    · omega

/-- In dimension three the direction of a link of codimension two read with radial component `5`
over a stratum vector of frame `7` is `(0, 5, 7)`. -/
theorem linkDirection_value :
    linkDirection 3 1 5 (WithLp.toLp 2 fun _ => 7) = ![0, 5, 7] := by
  funext d
  fin_cases d <;> simp [linkDirection]

/-! ### The bordisms -/

section Bordisms

variable {n k : ℕ} {X : SingularityDatum n k} {m : SegalGamma}
  {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The points of a bordism lie where the radial coordinates of the codimensions greater than
that of their stratum are not negative. -/
theorem radial_nonneg (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    {z : X.toShape.Graph j L.unop.len} (hz : z ∈ p.1.2 j β) (i : Fin k)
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
    (hd : (d : ℕ) < j) (hK : (K.unop d).len = 0) (β : Fin m) : p.1.2 j β = ∅ := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, hx, -⟩ := (hσ β).2.2.exists_mem hz
  have hn : n - (j : ℕ) + d < n := by
    have := X.length_le
    have := j.is_lt
    omega
  exact Set.notMem_empty x (((σ β).eq_empty_of_lt_of_eq_zero d hn hK) ▸ hx)

/-- An object has no singular points. -/
theorem object_no_singular_point (p : ((X.bord.obj m).obj (op (morphismIndex n 0))).obj L)
    (j : Fin (k + 1)) (hj : j ≠ 0) (β : Fin m) : p.1.2 j β = ∅ := by
  have hn : 0 < n := by
    have := X.length_le
    have := j.is_lt
    have := Fin.val_ne_zero_iff.2 hj
    omega
  refine stratum_eq_empty p j ⟨0, hn⟩ (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hj)) ?_ β
  show (morphismIndex n 0 ⟨0, hn⟩).len = 0
  rw [morphismIndex_of_le (Nat.zero_le _)]

/-- A point where the radial coordinate of codimension `i + 1` vanishes lies over a point of the
stratum `i + 1` at the same time, and comes from a point of the link at its label. -/
theorem exists_stratum_of_radial_eq_zero (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) L.unop.len}
    (hz : z ∈ p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h0 : z.1.1.1 (radialCoord k i) = 0) :
    ∃ zS ∈ p.1.2 i.succ β, zS.1.1.2 = z.1.1.2 ∧ zS.1.2.2 = z.1.2.2 ∧
      ∃ zE ∈ X.link i zS.2.proj.ofTopology j, z.2 = zE.2 := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2 i j β
  have hlt : z.1.1.1 (radialCoord k i) < ε z.1.1.2 :=
    h0 ▸ hpos _ (SingularityShape.Tuple.subset_box p _ β hz)
  obtain ⟨zS, hS, zE, hE, a, b, -, h1, h2, -, h4⟩ := (hε z hlt).1 hz
  exact ⟨zS, hS, by rw [h1], by rw [h2], zE, hE, h4⟩

/-- At the stratum `i + 1` itself the radial coordinate of codimension `i + 1` is zero, for
points and vectors. -/
theorem radial_self_eq_zero (p : ((X.bord.obj m).obj K).obj L) (i : Fin k) (β : Fin m)
    {z : X.toShape.Graph i.succ L.unop.len} (hz : z ∈ p.1.2 i.succ β) :
    z.1.1.1 (radialCoord k i) = 0 ∧ z.1.2.1 (radialCoord k i) = 0 := by
  refine p.2.2.1 i.succ β z hz _ ?_
  have := i.is_lt
  unfold radialCoord stratumCoords
  simp only [Fin.val_succ, Set.mem_ofPred_eq]
  omega

/-- Over a point of a stratum every vector of the link read along the radial direction gives
points with every small radial coordinate, zero included. -/
theorem exists_near_of_link (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {zS : X.toShape.Graph i.succ L.unop.len} (hS : zS ∈ p.1.2 i.succ β)
    {zE : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0}
    (hE : zE ∈ X.link i zS.2.proj.ofTopology j) (b : ℝ)
    (hb : zE.1.2.2 = linkDirection n i b zS.2.snd) :
    ∃ δ > 0, ∀ a : ℝ, 0 ≤ a → a < δ →
      ((((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2),
          (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + zS.1.2.1, zS.1.2.2)), zE.2) :
        X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) L.unop.len) ∈
          p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2 i j β
  refine ⟨ε zS.1.1.2, hpos _ (SingularityShape.Tuple.subset_box p _ β hS),
    fun a ha haε => ?_⟩
  refine (hε _ ?_).2 ⟨zS, hS, zE, hE, a, b, ha, rfl, rfl, hb, rfl⟩
  show ((Pi.single (radialCoord k i) a : ℕ → ℝ) + linkEmb k i zE.1.1.1 + zS.1.1.1)
    (radialCoord k i) < ε zS.1.1.2
  have h1 : linkEmb k i zE.1.1.1 (radialCoord k i) = 0 :=
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => (linkCoord_notMem i.is_lt q).2 hq
  simp only [Pi.add_apply, Pi.single_eq_same, h1, (radial_self_eq_zero p i β hS).1, add_zero]
  exact haε

/-- The bordisms in two places of a tuple have no point in common, in any stratum. -/
theorem places_disjoint (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) {β β' : Fin m}
    (hne : β ≠ β') {z w : X.toShape.Graph j L.unop.len} (hz : z ∈ p.1.2 j β)
    (hw : w ∈ p.1.2 j β') : z.1.1 ≠ w.1.1 := by
  obtain ⟨r, σ, hd, hσ⟩ := p.2.1 j
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  obtain ⟨F', -, -, hG'⟩ := (hσ β').2.2
  rw [hG] at hz
  rw [hG'] at hw
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hw
  intro e
  have e1 : extendZero r q.1.1.1 = extendZero r q'.1.1.1 := congrArg (fun w => w.1) e
  have e2 : q.1.1.2 = q'.1.1.2 := congrArg (fun w => w.2) e
  have e3 : q.1.1 = q'.1.1 := Prod.ext (funext fun a => by
    have h := congrFun e1 a
    unfold extendZero at h
    rwa [dif_pos a.isLt, dif_pos a.isLt] at h) e2
  exact Set.disjoint_left.1 (hd hne) q.2.1.1 (e3 ▸ q'.2.1.1)

/-- A restriction to fewer intervals has exactly the old points over the box of the new ones. -/
theorem restriction_mem {K' : (Fin n → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    (z : X.toShape.Graph j L.unop.len) :
    z ∈ ((((X.bord.obj m).map g).app L) p).1.2 j β ↔
      z ∈ p.1.2 j β ∧
        z.1.1.2 ∈ boxFamily ((((X.bord.obj m).map g).app L) p).1.1 :=
  Iff.rfl

/-- A map of parameter simplices takes intervals and points to their pullbacks along the map of
extended simplices with the same action on the vertices. -/
theorem bord_map_spatial {L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (p : ((X.bord.obj m).obj K).obj L) :
    (∀ d, (((X.bord.obj m).obj K).map θ p).1.1 d = (p.1.1 d).spatial θ.unop.toOrderHom) ∧
      ∀ (j : Fin (k + 1)) (β : Fin m), (((X.bord.obj m).obj K).map θ p).1.2 j β =
        GraphInf.map θ.unop.toOrderHom ⁻¹' p.1.2 j β :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Over `⟨0⟩` two tuples with the same intervals agree: both are empty. -/
theorem eq_of_intervals_eq (p q : ((X.bord.obj (0 : ℕ)).obj K).obj L) (h : p.1.1 = q.1.1) :
    p = q :=
  Subtype.ext (Prod.ext h (funext fun _ => funext fun β => Fin.elim0 β))

/-- The fold map `⟨2⟩ → ⟨1⟩` takes two disjoint bordisms to their union, stratum by stratum. -/
theorem fold_union (p : ((X.bord.obj (2 : ℕ)).obj K).obj L) (j : Fin (k + 1)) :
    ((((X.bord.map (SegalGamma.ofFun (m := 2) (m' := 1) fun _ => 1)).app K).app L) p).1.2 j 0 =
      p.1.2 j 0 ∪ p.1.2 j 1 := by
  ext z
  show z ∈ ⋃ β : Fin 2, ⋃ (_ : _), p.1.2 j β ↔ _
  simp only [Set.mem_iUnion, exists_prop, Set.mem_union, Fin.exists_fin_two]
  exact or_congr (and_iff_right (by rfl)) (and_iff_right (by rfl))

/-- The projection of two places to one of them keeps the bordism of that place and forgets the
other. -/
theorem projection_keeps (p : ((X.bord.obj (2 : ℕ)).obj K).obj L) (β : Fin 2) (j : Fin (k + 1)) :
    ((((X.bord.map (SegalGamma.segalMorphism 2 β)).app K).app L) p).1.2 j 0 = p.1.2 j β := by
  ext z
  show z ∈ ⋃ α : Fin 2, ⋃ (_ : _), p.1.2 j α ↔ _
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun hz => ⟨β, if_pos rfl, hz⟩⟩
  rintro ⟨α, hα, hz⟩
  fin_cases α <;> fin_cases β <;> first | exact hz | exact absurd hα (by decide)

/-- In length zero the bordisms are the tuples of disjoint bordisms with a framing and a locally
constant label. -/
theorem isTuple_zero_iff_structured {l m : ℕ} {K : Fin n → ℕ} (Y : SingularityDatum n 0)
    (I : ∀ d : Fin n, IntSimplex (K d) l) (G : ∀ j : Fin 1, Fin m → Set (Y.toShape.Graph j l)) :
    Y.toShape.IsTuple I G ↔
      ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin n))
          (Trivial (WithDiscreteTopology (Y.Label 0)) (EuclideanSpace ℝ (Fin n))) n n m K l,
        q.1 = (I, G 0) :=
  ((SingularityShape.isTuple_zero_iff _ I G).trans (isStratum_zero_iff I (G 0))).trans
    ⟨fun h => ⟨⟨(I, G 0), h⟩, rfl⟩, fun ⟨⟨p, hp⟩, h⟩ => by
      subst h
      exact hp⟩

/-- A link sits at the time `1/2` of the looped directions and has no component there. -/
theorem link_looped (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1))
    {z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0} (hz : z ∈ X.link i x j)
    (d : Fin n) (hd : (d : ℕ) < i) :
    z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0 :=
  ((X.isLink i x).2 j z hz).1 d hd

/-- A link lies in the box with radial time in `(3/4, 1)`. -/
theorem link_radial_time (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1))
    {z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0} (hz : z ∈ X.link i x j) :
    3 / 4 < z.1.1.2.1 ⟨i, lt_of_lt_of_le i.is_lt X.length_le⟩ ∧
      z.1.1.2.1 ⟨i, lt_of_lt_of_le i.is_lt X.length_le⟩ < 1 := by
  obtain ⟨r, σ, -, hσ⟩ := (X.isLink i x).1.1 j
  obtain ⟨y, hy, hzy⟩ := (hσ 0).2.2.exists_mem hz
  have hb := (σ 0).subset_box y hy ⟨i, lt_of_lt_of_le i.is_lt X.length_le⟩
  rw [show (σ 0).I = linkIntervals n i from (hσ 0).1] at hb
  simp only [linkIntervals, lt_irrefl, if_false, if_true] at hb
  rw [hzy]
  exact hb

/-- Over a compact set of times a bordism is compact in every stratum. -/
theorem isCompact_points (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    {T : Set ((Fin n → ℝ) × ExtSimplex L.unop.len)} (hT : T ⊆ boxFamily p.1.1)
    (hTc : IsCompact T) :
    IsCompact ((fun z => z.1.1) '' p.1.2 j β ∩ Prod.snd ⁻¹' T) :=
  SingularityShape.Tuple.isCompact_points p j β hT hTc

/-- The link at a label is compact at every time. -/
theorem link_compact (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1))
    {q : (Fin n → ℝ) × ExtSimplex 0} (hq : q ∈ boxFamily (linkIntervals n i)) :
    IsCompact ((fun z => z.1.1) '' X.link i x j ∩ Prod.snd ⁻¹' {q}) :=
  X.isCompact_linkPoints i x j hq

/-- At a corner of any codimension `i + 1` the frame is the link's, read at `0` in the first `i`
directions, the radial component in the direction `i` and then the frame of the stratum beneath,
in its order. -/
theorem frame_at_corner (p : ((X.bord.obj m).obj K).obj L) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (β : Fin m) {z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) L.unop.len}
    (hz : z ∈ p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h0 : z.1.1.1 (radialCoord k i) = 0) :
    ∃ zS ∈ p.1.2 i.succ β, zS.1.1.2 = z.1.1.2 ∧
      ∃ zE ∈ X.link i zS.2.proj.ofTopology j, z.2 = zE.2 ∧
        ∀ d : Fin n, ((d : ℕ) < i → zE.1.2.2 d = 0) ∧
          ((d : ℕ) = i → zE.1.2.2 d = z.1.2.1 (radialCoord k i)) ∧
          ∀ e : Fin (n - ((i : ℕ) + 1)), (d : ℕ) = i + 1 + e → zE.1.2.2 d =
            (show EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1))) from zS.2.snd) e :=
  SingularityShape.Tuple.exists_link_frame p i j β hz h0

end Bordisms

/-! ### The shorter datum, the inclusions, the link as a morphism -/

section Maps

variable {n k : ℕ} (X : SingularityDatum n (k + 1))

/-- The shorter datum keeps the labels. -/
theorem below_Label (j : Fin (k + 1)) : X.below.Label j = X.Label j.castSucc := rfl

/-- The shorter datum keeps the links. -/
theorem below_link (i : Fin k) (x : X.below.Label i.succ) (j : Fin ((i : ℕ) + 1)) :
    X.below.link i x j = X.link i.castSucc x j := rfl

variable {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The inclusion keeps the intervals. -/
theorem inclusion_intervals (p : ((X.below.bord.obj m).obj K).obj L) :
    (((X.inclusion.app m).app K).app L p).1.1 = p.1.1 := rfl

/-- The inclusion moves every stratum of the shorter datum to the radial coordinate `1`: the
points get `1` and the vectors `0` in front, the rest is kept. -/
theorem inclusion_castSucc (p : ((X.below.bord.obj m).obj K).obj L) (j : Fin (k + 1))
    (β : Fin m) :
    (((X.inclusion.app m).app K).app L p).1.2 j.castSucc β = GraphInf.shift 1 '' p.1.2 j β := by
  show X.toShape.shiftGraphs p.1.2 j.castSucc β = _
  simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
  rfl

/-- An included bordism has empty last stratum. -/
theorem inclusion_last (p : ((X.below.bord.obj m).obj K).obj L) (β : Fin m) :
    (((X.inclusion.app m).app K).app L p).1.2 (Fin.last (k + 1)) β = ∅ := by
  show X.toShape.shiftGraphs p.1.2 (Fin.last (k + 1)) β = _
  simp only [SingularityShape.shiftGraphs, Fin.lastCases_last]

/-- An included bordism lies at the radial coordinate `1` of the greatest codimension: away from
the removed cone points. -/
theorem inclusion_radial (p : ((X.below.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    {z : X.toShape.Graph j.castSucc L.unop.len}
    (hz : z ∈ (((X.inclusion.app m).app K).app L p).1.2 j.castSucc β) :
    z.1.1.1 (radialCoord (k + 1) k) = 1 ∧ z.1.2.1 (radialCoord (k + 1) k) = 0 := by
  rw [inclusion_castSucc] at hz
  obtain ⟨w, -, rfl⟩ := hz
  rw [show radialCoord (k + 1) k = 0 from Nat.sub_self (k + 1)]
  exact ⟨rfl, rfl⟩

/-- The inclusion is injective on every level. -/
theorem inclusion_injective :
    Function.Injective fun p : ((X.below.bord.obj m).obj K).obj L =>
      ((X.inclusion.app m).app K).app L p := by
  intro p q h
  refine Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h) ?_)
  funext j β
  have h1 : GraphInf.shift 1 '' p.1.2 j β = GraphInf.shift 1 '' q.1.2 j β := by
    rw [← inclusion_castSucc, ← inclusion_castSucc]
    exact congrArg (fun t => t.1.2 j.castSucc β) h
  refine Set.image_injective.2 ?_ h1
  intro z w hzw
  have e1 := shiftInf_injective 1 (congrArg (fun y => y.1.1.1) hzw)
  have e2 := shiftInf_injective 0 (congrArg (fun y => y.1.2.1) hzw)
  have e3 := congrArg (fun y => y.1.1.2) hzw
  have e4 := congrArg (fun y => y.1.2.2) hzw
  have e5 := congrArg Prod.snd hzw
  exact Prod.ext (Prod.ext (Prod.ext e1 e3) (Prod.ext e2 e4)) e5

variable (x : X.Label (Fin.last (k + 1)))

/-- The link as a morphism has the looped intervals `[0, 1/4] ≤ [3/4, 1]`, the radial interval
`[3/4, 1]` and, after it, `[0, 1]`. -/
theorem linkObject_intervals (d : Fin n) (s : ExtSimplex 0) :
    (((X.linkObject x).1.1 d).a 0 s, ((X.linkObject x).1.1 d).b 0 s) =
      if (d : ℕ) < k then (0, 1 / 4) else if (d : ℕ) = k then (3 / 4, 1) else (0, 1) := by
  show ((linkIntervals n k d).a 0 s, (linkIntervals n k d).b 0 s) = _
  unfold linkIntervals
  split_ifs <;> rfl

/-- In a looped direction the time `1/2`, where the link sits, lies after the first interval and
before the last: both ends of the link as a morphism are empty. -/
theorem linkObject_middle (d : Fin n) (hd : (d : ℕ) < k) (s : ExtSimplex 0) :
    ((X.linkObject x).1.1 d).b 0 s < 1 / 2 ∧
      1 / 2 < ((X.linkObject x).1.1 d).a (Fin.last _) s := by
  show (linkIntervals n k d).b 0 s < 1 / 2 ∧ 1 / 2 < (linkIntervals n k d).a (Fin.last _) s
  have hl : (morphismIndex n k d).len = 1 := by rw [morphismIndex_of_lt hd]
  simp only [linkIntervals, hd, if_true, endIntervals, Fin.val_zero, Fin.val_last, hl]
  norm_num

/-- The strata of the link as a morphism are those of the link with coordinates moved by
`linkEmb`, at the same times and with the same values. -/
theorem linkObject_mem (j : Fin (k + 1)) (β : Fin 1) (z : X.below.toShape.Graph j 0) :
    z ∈ (X.linkObject x).1.2 j β ↔ ∃ w ∈ X.link (Fin.last k) x j,
      z.1.1.1 = linkEmb k k w.1.1.1 ∧ z.1.1.2 = w.1.1.2 ∧
      z.1.2.1 = linkEmb k k w.1.2.1 ∧ z.1.2.2 = w.1.2.2 ∧ z.2 = w.2 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨w, hw, h1, h2, h3, h4, h5⟩
    refine ⟨w, hw, ?_⟩
    obtain ⟨⟨⟨z1, z2⟩, z3, z4⟩, z5⟩ := z
    dsimp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rfl

/-- The link as a morphism sits at the time `1/2` of the looped directions. -/
theorem linkObject_looped (j : Fin (k + 1)) (β : Fin 1) {z : X.below.toShape.Graph j 0}
    (hz : z ∈ (X.linkObject x).1.2 j β) (d : Fin n) (hd : (d : ℕ) < k) :
    z.1.1.2.1 d = 1 / 2 := by
  obtain ⟨w, hw, -, h2, -⟩ := (linkObject_mem X x j β z).1 hz
  rw [h2]
  exact (((X.isLink (Fin.last k) x).2 j w hw).1 d hd).1

/-- The link as a morphism leaves free the body coordinates of the stratum at which it sits. -/
theorem linkObject_avoids (j : Fin (k + 1)) (β : Fin 1) {z : X.below.toShape.Graph j 0}
    (hz : z ∈ (X.linkObject x).1.2 j β) (q : ℕ) (hq : 2 ^ (k + 1) ∣ q + 1) :
    z.1.1.1 (k + q) = 0 ∧ z.1.2.1 (k + q) = 0 := by
  obtain ⟨w, -, h1, -, h3, -, -⟩ := (linkObject_mem X x j β z).1 hz
  have hne : ∀ p, linkCoord k k p ≠ k + q := by
    intro p h
    unfold linkCoord at h
    split at h
    · omega
    · exact not_dvd_linkBody k (p - k) (by rwa [show linkBody k (p - k) = q by omega])
  rw [h1, h3]
  exact ⟨linkEmb_eq_zero hne _, linkEmb_eq_zero hne _⟩

/-- The link as a morphism is closed: restricted to one vertex of a looped direction it is
empty. -/
theorem linkObject_ends {K' : Fin n → SimplexCategory} (φ : K' ⟶ morphismIndex n k) (d : Fin n)
    (hd : (d : ℕ) < k) (a : Fin ((morphismIndex n k d).len + 1))
    (ha : ∀ v, (φ d).toOrderHom v = a) (j : Fin (k + 1)) (β : Fin 1) :
    ((((X.below.bord.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)) (X.linkObject x)).1.2 j β = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz, hbox⟩ := hz
  have h := (hbox : z.1.1.2 ∈ boxFamily fun d => (linkIntervals n k d).reindex (φ d).toOrderHom) d
  dsimp only at h
  rw [linkObject_looped X x j β hz d hd] at h
  obtain ⟨h1, h2⟩ := h
  change (linkIntervals n k d).a ((φ d).toOrderHom 0) z.1.1.2.2 < 1 / 2 at h1
  change 1 / 2 < (linkIntervals n k d).b ((φ d).toOrderHom (Fin.last _)) z.1.1.2.2 at h2
  rw [ha] at h1 h2
  simp only [linkIntervals, hd, if_true] at h1 h2
  change (if (a : ℕ) = 0 then (0 : ℝ) else 3 / 4) < 1 / 2 at h1
  change 1 / 2 < (if (a : ℕ) = 0 then (1 / 4 : ℝ) else 1) at h2
  split_ifs at h1 h2
  · norm_num at h2
  · norm_num at h1

/-- The bordisms of the shorter datum are exactly those with empty last stratum and radial
coordinate `1`. -/
theorem inclusion_range (p : ((X.bord.obj m).obj K).obj L) :
    (∃ q, ((X.inclusion.app m).app K).app L q = p) ↔
      (∀ β, p.1.2 (Fin.last (k + 1)) β = ∅) ∧
        ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.1.2 j.castSucc β, z.1.1.1 0 = 1 :=
  X.exists_inclusion_eq_iff p


/-- **The boundary at the deepest stratum is a manifold of the shorter datum.**  The points of a
bordism with radial coordinate `0` are, stratum by stratum, the product of the deepest stratum
with the closed manifold of the shorter datum that is the link at its label, vectors along it
split into those of the stratum, those of the link and a radial component. -/
theorem boundary_eq_linkObject (p : ((X.bord.obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    (z : X.toShape.Graph j.castSucc L.unop.len) :
    (z ∈ p.1.2 j.castSucc β ∧ z.1.1.1 0 = 0) ↔
      ∃ zS ∈ p.1.2 (Fin.last (k + 1)) β,
        ∃ w ∈ (X.linkObject zS.2.proj.ofTopology).1.2 j 0, ∃ b : ℝ,
          w.1.2.2 = linkDirection n k b zS.2.snd ∧
          z.1.1 = (shiftInf 0 w.1.1.1 + zS.1.1.1, zS.1.1.2) ∧
          z.1.2 = (shiftInf b w.1.2.1 + zS.1.2.1, zS.1.2.2) ∧ z.2 = w.2 := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2 (Fin.last k) j β
  have hrad : radialCoord (k + 1) k = 0 := Nat.sub_self (k + 1)
  have he : ∀ v, linkEmb (k + 1) k v = shiftInf 0 (linkEmb k k v) := linkEmb_succ le_rfl
  have hS0 : ∀ zS ∈ p.1.2 (Fin.last (k + 1)) β, zS.1.1.1 0 = 0 := fun zS hS =>
    hrad ▸ (radial_self_eq_zero p (Fin.last k) β hS).1
  constructor
  · rintro ⟨hz, h0⟩
    have hlt : z.1.1.1 (radialCoord (k + 1) k) < ε z.1.1.2 := by
      rw [hrad, h0]
      exact hpos _ (SingularityShape.Tuple.subset_box p _ β hz)
    obtain ⟨zS, hS, zE, hE, a, b, -, h1, h2, h3, h4⟩ := (hε z hlt).1 hz
    simp only [Fin.val_last, hrad, he, single_add_shiftInf] at h1 h2
    obtain rfl : a = 0 := by
      have e := congrFun (congrArg Prod.fst h1) 0
      simp only [Pi.add_apply, hS0 zS hS, shiftInf, add_zero, h0] at e
      exact e.symm
    exact ⟨zS, hS, linkGraph k k zE,
      (linkObject_mem X _ j 0 _).2 ⟨zE, hE, rfl, rfl, rfl, rfl, rfl⟩, b, h3,
      h1, h2, h4⟩
  · rintro ⟨zS, hS, w, hw, b, hb, h1, h2, h3⟩
    obtain ⟨zE, hE, e1, -, e3, e4, e5⟩ := (linkObject_mem X _ j 0 w).1 hw
    have h0 : z.1.1.1 0 = 0 := by
      rw [h1]
      simp [shiftInf, hS0 zS hS]
    refine ⟨(hε z ?_).2 ⟨zS, hS, zE, hE, 0, b, le_rfl, ?_, ?_, e4.symm.trans hb,
      h3.trans e5⟩, h0⟩
    · show z.1.1.1 (radialCoord (k + 1) k) < ε z.1.1.2
      rw [hrad, h0]
      exact hpos _ (h1 ▸ SingularityShape.Tuple.subset_box p _ β hS)
    · simp only [Fin.val_last, hrad, he, single_add_shiftInf]
      rw [h1, e1]
    · simp only [Fin.val_last, hrad, he, single_add_shiftInf]
      rw [h2, e3]

/-- **The standard frame.** The link object of the structured datum at the standard frame of a
label is the link object, as a bordism of the structured shorter datum. -/
theorem linkObject_structured (x : X.Label (Fin.last (k + 1))) :
    X.toStructured.linkObject.app (op ⦋0⦌) (X.linkFrame x) =
      X.below.toStructuredTuple (X.linkObject x) :=
  StructuredShape.Tuple.ext (linkIntervalsOver_zero n k)
    (fun j _ => X.smoothedCylinder_linkSmoothing x j)
    fun i j b => by
      rw [Fin.fin_one_eq_zero b]
      exact X.smoothedWalls_linkSmoothing x i j

/-- **All frames.** At every frame of a label there is an object of the structured bordisms of
the shorter datum, with the vectors of the link object turned by the rotation from the standard
frame: the link object is the member at the standard frame of an equivariant family. -/
theorem linkObject_frames (x : X.Label (Fin.last (k + 1)))
    (g : (orthogonalSing (n - (k + 1))).obj (op ⦋0⦌)) :
    ∃ p : (((X.below.toStructured.bord).obj (1 : ℕ)).obj (op (morphismIndex n k))) _⦋0⦌,
      ∀ (j : Fin (k + 1)) (z : X.below.toStructured.toStructuredShape.Graph j 0),
        z ∈ p.1.2.1 j (0 : Fin 1) ↔
          (((z.1.1, z.1.2.1, timeRotation k
            ((show C(ExtSimplex 0, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) from g)
              z.1.1.2.2)⁻¹ z.1.2.2), z.2) : X.below.toStructured.toStructuredShape.Graph j 0) ∈
            (X.below.toStructuredTuple (X.linkObject x)).1.2.1 j (0 : Fin 1) := by
  refine ⟨X.toStructured.linkObject.app (op ⦋0⦌) (smulApp _ _ g (X.linkFrame x)), fun j z => ?_⟩
  rw [← linkObject_structured X x]
  exact X.toStructured.mem_smoothedCylinder_smul _ _

end Maps

/-- **The radial coordinate `1` of the inclusion is harmless.**  For every `a > 0` the placements
of the bordisms of the shorter datum at the radial coordinate `a` form, among the bordisms of the
structured datum, a map homotopic to the inclusion, naturally in the pointed sets and the levels. -/
theorem inclusion_height {n k : ℕ} (X : SingularityDatum n (k + 1)) {a : ℝ} (ha : 0 < a) :
    ∃ φ : X.below.bord ⟶ X.toStructured.bord,
      (∀ M K L (p : ((X.below.bord.obj M).obj K).obj L),
        (((φ.app M).app K).app L p).1.1 = p.1.1 ∧
        (∀ β, (((φ.app M).app K).app L p).1.2.1 (Fin.last (k + 1)) β = ∅) ∧
        ∀ (j : Fin (k + 1)) β, (((φ.app M).app K).app L p).1.2.1 j.castSucc β =
          GraphInf.shift a '' p.1.2 j β) ∧
      AreNaturallyHomotopic (Functor.uncurry.map (X.inclusion ≫ X.toStructuredBord))
        (Functor.uncurry.map φ) := by
  obtain ⟨φ, hφ, hh⟩ := X.toStructured.exists_placement_homotopic ha
  refine ⟨X.below.toStructuredBord ≫ φ, fun M K L p => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hφ M K L (((X.below.toStructuredBord.app M).app K).app L p)
    exact ⟨h1, h2, h3⟩
  · have key : ∀ {A B C : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (c : C ⟶ A)
        {f g : A ⟶ B}, AreNaturallyHomotopic (Functor.uncurry.map f) (Functor.uncurry.map g) →
          AreNaturallyHomotopic (Functor.uncurry.map (c ≫ f)) (Functor.uncurry.map (c ≫ g)) := by
      intro A B C c f g h
      rw [Functor.map_comp, Functor.map_comp]
      generalize Functor.uncurry.map c = c'
      generalize Functor.uncurry.map f = f', Functor.uncurry.map g = g' at h ⊢
      induction h with
      | rel f g hfg =>
        obtain ⟨H, hH⟩ := hfg
        refine .rel _ _ ⟨fun d => HigherCat.homotopyPrecomp (c'.app d) (H d), fun d d' e => ?_⟩
        show _ ▷ Δ[1] ≫ c'.app d' ▷ Δ[1] ≫ (H d').h = (c'.app d ▷ Δ[1] ≫ (H d).h) ≫ _
        rw [← comp_whiskerRight_assoc, c'.naturality, comp_whiskerRight_assoc, hH,
          Category.assoc]
      | refl f => exact .refl _
      | symm f g _ ih => exact .symm _ _ ih
      | trans f g l _ _ ih ih' => exact .trans _ _ _ ih ih'
    rw [SingularityDatum.inclusion_toStructuredBord]
    exact key X.below.toStructuredBord hh

section Base

variable {n : ℕ} {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- In length zero a framed bordism keeps its points, vectors and framing, every point getting
the label `x`. -/
theorem baseInclusion_zero (X : SingularityDatum n 0) (x : X.Label 0)
    (p : (((PBordFrGamma n n).obj m).obj K).obj L) (β : Fin m) (z : X.toShape.Graph 0 L.unop.len) :
    z ∈ (((X.baseInclusion x).app m).app K |>.app L p).1.2 0 β ↔
      ∃ w ∈ p.1.2 β, z.1 = w.1 ∧ z.2.proj.ofTopology = x ∧ z.2.snd = w.2.snd := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl, rfl, rfl⟩
  · rintro ⟨w, hw, h1, h2, h3⟩
    obtain ⟨z1, a, v⟩ := z
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    exact ⟨w, hw, rfl⟩

/-- A framed bordism, included, has the label `x` everywhere and no singular point. -/
theorem baseInclusion_strata : ∀ {k : ℕ} (X : SingularityDatum n k) (x : X.Label 0)
    (p : (((PBordFrGamma n n).obj m).obj K).obj L) (j : Fin (k + 1)) (β : Fin m)
    (z : X.toShape.Graph j L.unop.len),
    z ∈ (((X.baseInclusion x).app m).app K |>.app L p).1.2 j β →
      (j : ℕ) = 0 ∧ HEq z.2.proj.ofTopology x := by
  intro k
  induction k with
  | zero =>
    intro X x p j β z hz
    obtain rfl : j = 0 := Fin.eq_zero j
    obtain ⟨w, -, -, h, -⟩ := (baseInclusion_zero X x p β z).1 hz
    exact ⟨rfl, heq_of_eq h⟩
  | succ k ih =>
    intro X x p j β z hz
    induction j using Fin.lastCases with
    | last =>
      have h : z ∈ X.toShape.shiftGraphs
          ((((X.below.baseInclusion x).app m).app K).app L p).1.2 (Fin.last (k + 1)) β := hz
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_last] at h
      exact h.elim
    | cast j =>
      have h : z ∈ X.toShape.shiftGraphs
          ((((X.below.baseInclusion x).app m).app K).app L p).1.2 j.castSucc β := hz
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact ih X.below x p j β w hw

/-- A framed bordism, included, keeps its points and its framing: every radial coordinate is `1`,
the coordinates of its embedding follow, and times, vectors and values are unchanged. -/
theorem baseInclusion_points : ∀ {k : ℕ} (X : SingularityDatum n k) (x : X.Label 0)
    (p : (((PBordFrGamma n n).obj m).obj K).obj L) (β : Fin m),
    (∀ z ∈ (((X.baseInclusion x).app m).app K |>.app L p).1.2 0 β,
      ∃ w ∈ p.1.2 β, (∀ q < k, z.1.1.1 q = 1 ∧ z.1.2.1 q = 0) ∧
        (∀ q, z.1.1.1 (k + q) = w.1.1.1 q ∧ z.1.2.1 (k + q) = w.1.2.1 q) ∧
        z.1.1.2 = w.1.1.2 ∧ z.1.2.2 = w.1.2.2 ∧
        (show EuclideanSpace ℝ (Fin n) from z.2.snd) = w.2.snd) ∧
    ∀ w ∈ p.1.2 β, ∃ z ∈ (((X.baseInclusion x).app m).app K |>.app L p).1.2 0 β,
      z.1.1.2 = w.1.1.2 ∧ ∀ q, z.1.1.1 (k + q) = w.1.1.1 q := by
  intro k
  induction k with
  | zero =>
    intro X x p β
    constructor
    · intro z hz
      obtain ⟨w, hw, h1, -, h3⟩ := (baseInclusion_zero X x p β z).1 hz
      refine ⟨w, hw, fun q hq => absurd hq (Nat.not_lt_zero q), fun q => ?_,
        by rw [h1], by rw [h1], h3⟩
      simp only [Nat.zero_add, h1, and_self]
    · intro w hw
      refine ⟨(w.1, ⟨WithTopology.toTopology ⊥ x, w.2.snd⟩),
        (baseInclusion_zero X x p β _).2 ⟨w, hw, rfl, rfl, rfl⟩, rfl, fun q => ?_⟩
      simp only [Nat.zero_add]
  | succ k ih =>
    intro X x p β
    have e : (((X.baseInclusion x).app m).app K |>.app L p).1.2 (Fin.castSucc 0) β =
        GraphInf.shift 1 '' ((((X.below.baseInclusion x).app m).app K).app L p).1.2 0 β := by
      show X.toShape.shiftGraphs
        ((((X.below.baseInclusion x).app m).app K).app L p).1.2 (Fin.castSucc 0) β = _
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
      rfl
    obtain ⟨hto, hfrom⟩ := ih X.below x p β
    constructor
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := (Set.ext_iff.1 e z).1 hz
      obtain ⟨w, hw, h1, h2, h3, h4, h5⟩ := hto u hu
      refine ⟨w, hw, fun q hq => ?_, fun q => ?_, h3, h4, h5⟩
      · cases q with
        | zero => exact ⟨rfl, rfl⟩
        | succ q => exact h1 q (Nat.lt_of_succ_lt_succ hq)
      · simp only [show k + 1 + q = (k + q) + 1 by omega]
        exact h2 q
    · intro w hw
      obtain ⟨u, hu, h1, h2⟩ := hfrom w hw
      refine ⟨GraphInf.shift 1 u, (Set.ext_iff.1 e _).2 ⟨u, hu, rfl⟩, h1, fun q => ?_⟩
      simp only [show k + 1 + q = (k + q) + 1 by omega]
      exact h2 q

/-- The framed bordisms are exactly the bordisms without singular points whose points all have the
label `x` and radial coordinates `1`. -/
theorem baseInclusion_range {k : ℕ} (X : SingularityDatum n k) (x : X.Label 0)
    (p : ((X.bord.obj m).obj K).obj L) :
    (∃ q, ((X.baseInclusion x).app m |>.app K).app L q = p) ↔
      ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.1.2 j β,
        (j : ℕ) = 0 ∧ HEq z.2.proj.ofTopology x ∧ ∀ i < k, z.1.1.1 i = 1 :=
  X.exists_baseInclusion_eq_iff x p

/-- **Length zero.** The bordisms of a datum of length zero, as a `Γ`-object in all three
variables, are those of manifolds with a framing and a map to the set of labels. -/
theorem lengthZero_iso (X : SingularityDatum n 0) :
    ∃ e : X.bord ≅ PBordStrGamma (EuclideanSpace ℝ (Fin n))
        (Trivial (WithDiscreteTopology (X.Label 0)) (EuclideanSpace ℝ (Fin n))) n n,
      ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : ((X.bord.obj m).obj K).obj L),
        (((e.hom.app m).app K).app L p).1 = (p.1.1, p.1.2 0) := by
  have h : ∀ {l m : ℕ} {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
      (G : ∀ j : Fin 1, Fin m → Set (X.toShape.Graph j l)),
      X.toShape.IsTuple I G ↔ IsStratum 0 I (G 0) :=
    fun I G => SingularityShape.isTuple_zero_iff _ I G
  refine ⟨NatIso.ofComponents (fun m => NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => Equiv.toIso
      { toFun := fun p => ⟨(p.1.1, p.1.2 0), (isStratum_zero_iff _ _).1 ((h _ _).1 p.2)⟩
        invFun := fun q => ⟨(q.1.1, Fin.cases (motive := fun j : Fin 1 =>
              Fin m → Set (X.toShape.Graph j L.unop.len)) q.1.2 fun j => j.elim0),
          (h _ _).2 ((isStratum_zero_iff (j := 0) (L := X.Label 0) q.1.1 q.1.2).2 q.2)⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun j => by
          obtain rfl : j = 0 := Fin.fin_one_eq_zero j
          rfl))
        right_inv := fun _ => rfl }) fun f => rfl) fun g => rfl) fun f => rfl, fun _ _ _ _ => rfl⟩

/-- **The framed bordisms are the bordisms of the datum with one label and no singularities.**  For
a datum of length `0` with one label the inclusion at it is an isomorphism of `Γ`-objects, and it
keeps the intervals at every multi-index and every parameter simplex. -/
theorem isIso_baseInclusion_zero {n : ℕ} (X : SingularityDatum n 0)
    [Subsingleton (X.Label 0)] (x : X.Label 0) :
    IsIso (X.baseInclusion x) ∧
      ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordFrGamma n n).obj m).obj K).obj L),
        (((X.baseInclusion x).app m).app K |>.app L p).1.1 = p.1.1 := by
  refine ⟨?_, fun _ _ _ _ => rfl⟩
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m =>
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K =>
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun L => ?_
  rw [isIso_iff_bijective]
  constructor
  · intro p q h
    have key : ∀ (p q : (((PBordFrGamma n n).obj m).obj K).obj L) (β : Fin m),
        (((X.baseInclusion x).app m).app K |>.app L p).1.2 0 β =
          (((X.baseInclusion x).app m).app K |>.app L q).1.2 0 β → p.1.2 β ⊆ q.1.2 β := by
      intro p q β e w hw
      have hz : (w.1, (⟨WithTopology.toTopology ⊥ x, w.2.snd⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n))
              (Trivial (WithDiscreteTopology (X.Label 0)) (EuclideanSpace ℝ (Fin n))))) ∈
          (((X.baseInclusion x).app m).app K |>.app L p).1.2 0 β :=
        (baseInclusion_zero X x p β _).2 ⟨w, hw, rfl, rfl, rfl⟩
      obtain ⟨v, hv, h1, -, h3⟩ := (baseInclusion_zero X x q β _).1 (e.subset hz)
      have e' : w = v := Prod.ext h1 (TotalSpace.ext rfl (heq_of_eq h3))
      rwa [e']
    refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · exact congrArg (fun t : ((X.bord.obj m).obj K).obj L => t.1.1) h
    · have e := congrArg (fun t : ((X.bord.obj m).obj K).obj L => t.1.2 0 β) h
      exact Set.Subset.antisymm (key p q β e) (key q p β e.symm)
  · intro p
    refine (baseInclusion_range X x p).2 fun j β z _ => ⟨by omega, ?_, fun i hi =>
      absurd hi (Nat.not_lt_zero i)⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    exact heq_of_eq (Subsingleton.elim _ _)

end Base

/-! ### Examples of data -/

section Data

/-- The empty manifold is a link, whatever the other labels and links are. -/
theorem isLink_of_empty {n k : ℕ} (S : SingularityShape n k) (i : Fin k) (x : S.Label i.succ)
    (h : ∀ j, S.link i x j = ∅) : S.IsLink i x := by
  refine ⟨⟨fun j => ?_, fun j β z hz => ?_, fun i' j β => ⟨fun _ => 1, continuousOn_const,
    fun _ _ => one_pos, fun z _ => ?_⟩⟩, fun j z hz => ?_⟩
  · simp only [h]
    exact isStratum_empty _
  · exact absurd (h j ▸ hz) (Set.notMem_empty z)
  · refine iff_of_false (fun hz => Set.notMem_empty z (h _ ▸ hz)) ?_
    rintro ⟨zS, hS, -⟩
    exact Set.notMem_empty zS (h _ ▸ hS)
  · exact absurd (h j ▸ hz) (Set.notMem_empty z)

/-- The datum of length `k` in dimension `n + k` with one label in each codimension and every link
empty: a manifold with isolated components of every dimension down to `n`. -/
def emptyLinks (n k : ℕ) : SingularityDatum (n + k) k where
  length_le := Nat.le_add_left k n
  Label _ := PUnit
  link _ _ _ := ∅
  isLink i x := isLink_of_empty _ i x fun _ => rfl

/-- The graph of framed bordisms with the one label. -/
def oneLabel {n l : ℕ} (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
    (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l)) :
    Set (StratumGraph n ((0 : Fin 1) : ℕ) PUnit l) :=
  (fun z => ((z.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, z.2.snd⟩) :
    StratumGraph n 0 PUnit l)) '' G

/-- The shape of length one with one label in each codimension and the link `G`. -/
def oneShape (n : ℕ) (G : Set (StratumGraph n ((0 : Fin 1) : ℕ) PUnit 0)) :
    SingularityShape n 1 :=
  ⟨fun _ => PUnit, fun i _ j => (Fin.cases G (fun a => a.elim0) :
    ∀ a : Fin 1, Set (StratumGraph n (a : ℕ) PUnit 0))
      ⟨(j : ℕ), lt_of_lt_of_le j.is_lt i.is_lt⟩⟩

/-- A cylinder of framed bordisms over the intervals of a link of codimension one is a link. -/
theorem isLink_of_framed {n : ℕ} (q : StableStrTuple (EuclideanSpace ℝ (Fin n))
    (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun d => (morphismIndex n 0 d).len) 0)
    (hI : q.1.1 = linkIntervals n 0)
    (htr : ∀ z ∈ q.1.2 0, ∀ t : Fin n → ℝ,
      ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n 0) →
        ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : GraphInf (EuclideanSpace ℝ (Fin n))
          (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) ∈ q.1.2 0)
    (i : Fin 1) (x : (oneShape n (oneLabel (q.1.2 0))).Label i.succ) :
    (oneShape n (oneLabel (q.1.2 0))).IsLink i x := by
  obtain rfl : i = 0 := Fin.eq_zero i
  refine ⟨⟨fun j => ?_, SingularityShape.hasCones_zero _ _ _⟩, fun j z hz => ?_⟩
  · obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
    have h := isStratum_label (n := n) (j := 0) (L := PUnit) PUnit.unit q
    rw [hI] at h
    have e : (fun β : Fin 1 => oneLabel (q.1.2 β)) = fun _ => oneLabel (q.1.2 0) :=
      funext fun β => by rw [Fin.eq_zero β]
    exact e ▸ h
  · obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨fun d hd => absurd hd (Nat.not_lt_zero _),
      fun t _ ht => ⟨_, htr w hw t ht, rfl⟩⟩

/-- The frame of `ℝ^n` by the coordinates. -/
noncomputable def standardFrame (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

/-- The frame of `ℝ^(n+1)` with the opposite first vector. -/
noncomputable def flippedFrame (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (LinearEquiv.piCongrRight fun d : Fin (n + 1) =>
    if d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).trans (standardFrame (n + 1))

/-- The framed point as a link of codimension one: the box, framed by the coordinates, so that
the radial direction is the first vector of the frame. -/
noncomputable def pointLink (n : ℕ) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
    (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) 1
    (fun d => (morphismIndex (n + 1) 0 d).len) 0 :=
  ⟨(linkIntervals (n + 1) 0, fun _ => (StrSimplex.box (linkIntervals (n + 1) 0) PUnit.unit
    (standardFrame (n + 1))).graphInf), ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The point link does not change along the box. -/
theorem pointLink_translate (n : ℕ) :
    ∀ z ∈ (pointLink n).1.2 0, ∀ t : Fin (n + 1) → ℝ,
      ((t, z.1.1.2.2) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals (n + 1) 0) →
        ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
          (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) ∈ (pointLink n).1.2 0 := by
  intro z hz t ht
  obtain ⟨h1, -, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
  exact (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, ht, h3, h4⟩

/-- The datum of manifolds with boundary in dimension `n + 1`: one kind of cone point, with a
framed point as link. -/
noncomputable def pointDatum (n : ℕ) : SingularityDatum (n + 1) 1 where
  length_le := Nat.succ_le_succ (Nat.zero_le n)
  Label := (oneShape (n + 1) (oneLabel ((pointLink n).1.2 0))).Label
  link := (oneShape (n + 1) (oneLabel ((pointLink n).1.2 0))).link
  isLink := isLink_of_framed (pointLink n) rfl (pointLink_translate n)

/-- Two points, the second with the opposite radial vector, as a link of codimension one. -/
noncomputable def twoPointLink (n : ℕ) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
    (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) 1
    (fun d => (morphismIndex (n + 1) 0 d).len) 0 :=
  StableStrTuple.gamma ![0, 1, 1] (⟨(linkIntervals (n + 1) 0,
      boxPairGraphs (linkIntervals (n + 1) 0) (standardFrame (n + 1)) (flippedFrame n)),
    boxPair_property _ _ _⟩ : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) 2
      (fun d => (morphismIndex (n + 1) 0 d).len) 0)

/-- The pair of points does not change along the box. -/
theorem twoPointLink_translate (n : ℕ) :
    ∀ z ∈ (twoPointLink n).1.2 0, ∀ t : Fin (n + 1) → ℝ,
      ((t, z.1.1.2.2) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals (n + 1) 0) →
        ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
          (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) ∈
            (twoPointLink n).1.2 0 := by
  intro z hz t ht
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨hf, w, hw, rfl⟩ := Set.mem_iUnion.1 hβ
  obtain ⟨h1, -, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
  refine Set.mem_iUnion.2 ⟨β, Set.mem_iUnion.2 ⟨hf, ((((w.1.1.1, (t, w.1.1.2.2)), w.1.2), w.2)),
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, ht, h3, h4⟩, rfl⟩⟩

/-- The datum with two points of opposite radial frames as link: manifolds with a singular
hypersurface along which two sheets meet. -/
noncomputable def twoPointDatum (n : ℕ) : SingularityDatum (n + 1) 1 where
  length_le := Nat.succ_le_succ (Nat.zero_le n)
  Label := (oneShape (n + 1) (oneLabel ((twoPointLink n).1.2 0))).Label
  link := (oneShape (n + 1) (oneLabel ((twoPointLink n).1.2 0))).link
  isLink := isLink_of_framed (twoPointLink n) rfl (twoPointLink_translate n)

/-- The link of the two point datum has points at both places, with opposite radial values. -/
theorem twoPointDatum_link (n : ℕ) :
    ∃ z ∈ (twoPointDatum n).link 0 (show (twoPointDatum n).Label (Fin.succ 0) from PUnit.unit) 0,
    ∃ w ∈ (twoPointDatum n).link 0 (show (twoPointDatum n).Label (Fin.succ 0) from PUnit.unit) 0,
      z.1.1.1 0 = 0 ∧ w.1.1.1 0 = 1 ∧ z.1.2 = w.1.2 ∧
        (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = 1 ∧
        (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) 0 = -1 := by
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
  have mem : ∀ (β : Fin 2), (GraphInf.shift ((β : ℕ) : ℝ)
      (((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), Pi.single 0 1)),
        (⟨PUnit.unit, ![standardFrame (n + 1), flippedFrame n] β (Pi.single 0 1)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
            (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))))) :
      GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
        (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) ∈
          (twoPointLink n).1.2 0 := fun β =>
    Set.mem_iUnion.2 ⟨β, Set.mem_iUnion.2 ⟨by fin_cases β <;> rfl, _,
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, hbox, rfl, rfl⟩, rfl⟩⟩
  refine ⟨_, ⟨_, mem 0, rfl⟩, _, ⟨_, mem 1, rfl⟩, ?_, ?_, rfl, ?_, ?_⟩
  · exact Nat.cast_zero
  · exact Nat.cast_one
  · show standardFrame (n + 1) (Pi.single 0 1) 0 = 1
    simp [standardFrame]
  · show flippedFrame n (Pi.single 0 1) 0 = -1
    simp [standardFrame, flippedFrame]

/-- The intervals of a link of codimension two leave the time `1/2` of the direction `0` free. -/
theorem halfFree_linkIntervals (m : ℕ) : HalfFree (linkIntervals (m + 1) 1) := by
  intro j s
  simp only [linkIntervals, Fin.val_zero, zero_lt_one, if_true]
  show 1 / 2 < (if (j : ℕ) = 0 then (0 : ℝ) else 3 / 4) ∨
    (if (j : ℕ) = 0 then (1 / 4 : ℝ) else 1) < 1 / 2
  split_ifs
  · right; norm_num
  · left; norm_num

/-- The circle with the framing of its tangent line by the arc length, times the box, as a
framed bordism over the intervals of a link of codimension two. -/
noncomputable def circleTuple (n : ℕ) :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (op (morphismIndex (n + 2) 1))) _⦋0⦌ :=
  ⟨(linkIntervals (n + 2) 1, fun _ => (circleCylinder (linkIntervals (n + 2) 1)
    (halfFree_linkIntervals (n + 1)) (fun _ => standardFrame (n + 2))
    ((standardFrame (n + 2)).toLinearMap.continuous_of_finiteDimensional.comp
      continuous_snd)).graphInf), ⟨2, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The datum of length one in dimension `n + 2` with all links empty. -/
def emptyBelow (n : ℕ) : SingularityDatum (n + 2) 1 where
  length_le := by omega
  Label _ := PUnit
  link _ _ _ := ∅
  isLink i x := isLink_of_empty _ i x fun _ => rfl

/-- The framed circle as a bordism of length one: off the wall, with no singular point. -/
noncomputable def circleCell (n : ℕ) :
    (emptyBelow n).toShape.Tuple 1 (fun d => (morphismIndex (n + 2) 1 d).len) 0 :=
  ((((emptyBelow n).baseInclusion (show (emptyBelow n).Label 0 from PUnit.unit)).app
    (1 : ℕ)).app (op (morphismIndex (n + 2) 1))).app (op ⦋0⦌) (circleTuple n)

/-- The shape of length two with one label in each codimension, empty links in codimension one
and the link `G` in codimension two. -/
noncomputable def twoShape (N : ℕ) (G : ∀ a : Fin 2, Set (StratumGraph N (a : ℕ) PUnit 0)) :
    SingularityShape N 2 :=
  ⟨fun _ => PUnit, fun i _ j =>
    if (i : ℕ) = 1 then G ⟨(j : ℕ), lt_of_lt_of_le j.is_lt i.is_lt⟩ else ∅⟩

/-- The shape of length two has empty links in codimension one. -/
theorem twoShape_link_zero (N : ℕ) (G : ∀ a : Fin 2, Set (StratumGraph N (a : ℕ) PUnit 0))
    (x : (twoShape N G).Label (Fin.succ 0)) (j : Fin (((0 : Fin 2) : ℕ) + 1)) :
    (twoShape N G).link 0 x j = ∅ := by
  simp [SingularityShape.link, twoShape]
  rfl

/-- The shape of length two has the link `G` in codimension two. -/
theorem twoShape_link_one (N : ℕ) (G : ∀ a : Fin 2, Set (StratumGraph N (a : ℕ) PUnit 0))
    (x : (twoShape N G).Label (Fin.succ 1)) (a : Fin 2) :
    (twoShape N G).link 1 x a = G a := by
  simp [SingularityShape.link, twoShape]

/-- A bordism of the length-one datum with empty links, with empty singular stratum, invariant
under the translations and at the time `1/2` of the direction `0`, is a link of codimension
two. -/
theorem isLink_twoShape (n : ℕ)
    (p : (emptyBelow n).toShape.Tuple 1 (fun d => (morphismIndex (n + 2) 1 d).len) 0)
    (hI : p.1.1 = linkIntervals (n + 2) 1) (htop : p.1.2 1 0 = ∅)
    (hcyl : ∀ z ∈ p.1.2 0 0, (z.1.1.2.1 0 = 1 / 2 ∧ z.1.2.2 0 = 0) ∧
      ∀ t : Fin (n + 2) → ℝ, t 0 = z.1.1.2.1 0 →
        ((t, z.1.1.2.2) : (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈
          boxFamily (linkIntervals (n + 2) 1) →
        ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) :
          StratumGraph (n + 2) ((0 : Fin 2) : ℕ) PUnit 0) ∈ p.1.2 0 0)
    (i : Fin 2) (x : (twoShape (n + 2) fun a => p.1.2 a 0).Label i.succ) :
    (twoShape (n + 2) fun a => p.1.2 a 0).IsLink i x := by
  induction i using Fin.cases with
  | zero =>
    exact isLink_of_empty _ _ x fun j => twoShape_link_zero (n + 2) _ x j
  | succ i =>
    obtain rfl : i = 0 := Fin.eq_zero i
    have hl : ∀ a : Fin 2,
        (twoShape (n + 2) fun a => p.1.2 a 0).link (Fin.succ 0) x a = p.1.2 a 0 :=
      twoShape_link_one (n + 2) _ x
    refine ⟨⟨fun a => ?_, fun a β z hz => ?_, fun i' j β => ?_⟩, fun j z hz => ?_⟩
    · have h := p.2.1 a
      rw [hI] at h
      have e : p.1.2 a = fun _ : Fin 1 =>
          (twoShape (n + 2) fun a => p.1.2 a 0).link (Fin.succ 0) x a :=
        funext fun β => by rw [hl a, Fin.eq_zero β]
      rw [e] at h
      exact h
    · exact p.2.2.1 a 0 z ((hl a) ▸ hz)
    · obtain rfl : i' = (0 : Fin 1) := Fin.eq_zero (i' : Fin 1)
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 0 0 0
      refine ⟨ε, hI ▸ hc, hI ▸ hpos, fun z hz => ?_⟩
      refine (Set.ext_iff.1 (hl 0) z).trans ((hε z hz).trans (iff_of_false ?_ ?_))
      · rintro ⟨zS, hS, -⟩
        exact Set.notMem_empty zS ((htop ▸ hS : zS ∈ (∅ : Set _)))
      · rintro ⟨zS, hS, -⟩
        exact Set.notMem_empty zS ((htop ▸ (hl 1 ▸ hS) : zS ∈ (∅ : Set _)))
    · have key : ∀ (a : Fin 2) (z : StratumGraph (n + 2) (a : ℕ) PUnit 0), z ∈ p.1.2 a 0 →
          (∀ d : Fin (n + 2), (d : ℕ) < 1 → z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0) ∧
          ∀ t : Fin (n + 2) → ℝ, (∀ d : Fin (n + 2), (d : ℕ) < 1 → t d = z.1.1.2.1 d) →
            ((t, z.1.1.2.2) : (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈
              boxFamily (linkIntervals (n + 2) 1) →
            ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) :
              StratumGraph (n + 2) (a : ℕ) PUnit 0) ∈ p.1.2 a 0 := by
        intro a
        fin_cases a
        · intro z hz
          obtain ⟨h0, h1⟩ := hcyl z hz
          refine ⟨fun d hd => ?_, fun t ht => h1 t (ht 0 Nat.zero_lt_one)⟩
          obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
          exact h0
        · intro z hz
          exact absurd (htop ▸ hz : z ∈ (∅ : Set _)) (Set.notMem_empty z)
      obtain ⟨h0, h1⟩ := key j z ((hl j) ▸ hz)
      exact ⟨h0, fun t ht hb => (hl j).symm ▸ h1 t ht hb⟩

/-- The intervals of the circle cell are those of a link. -/
theorem circleCell_intervals (n : ℕ) : (circleCell n).1.1 = linkIntervals (n + 2) 1 := rfl

/-- The circle cell has no singular point. -/
theorem circleCell_top (n : ℕ) : (circleCell n).1.2 1 0 = ∅ :=
  inclusion_last (emptyBelow n) _ 0

/-- The regular part of the circle cell: the circle, at radial coordinate `1`. -/
theorem circleCell_cylinder (n : ℕ) :
    ∀ z ∈ (circleCell n).1.2 0 0, (z.1.1.2.1 0 = 1 / 2 ∧ z.1.2.2 0 = 0) ∧
      ∀ t : Fin (n + 2) → ℝ, t 0 = z.1.1.2.1 0 →
        ((t, z.1.1.2.2) : (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈
          boxFamily (linkIntervals (n + 2) 1) →
        ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) :
          StratumGraph (n + 2) ((0 : Fin 2) : ℕ) PUnit 0) ∈ (circleCell n).1.2 0 0 := by
  intro z hz
  have e := inclusion_castSucc (emptyBelow n)
    (((((emptyBelow n).below.baseInclusion (show (emptyBelow n).Label 0 from PUnit.unit)).app
      (1 : ℕ)).app (op (morphismIndex (n + 2) 1))).app (op ⦋0⦌) (circleTuple n)) 0 0
  have hz' : z ∈ GraphInf.shift 1 '' _ := e ▸ hz
  obtain ⟨w, ⟨u, hu, rfl⟩, rfl⟩ := hz'
  obtain ⟨y, v, hy, h1, h2, rfl⟩ := (mem_circleCylinder_iff _ _ _ _ u).1 hu
  refine ⟨⟨hy.2.2, h2⟩, fun t ht hbox => ?_⟩
  refine e.symm ▸ ⟨_, ⟨_, (mem_circleCylinder_iff _ _ _ _ _).2
    ⟨(y.1, t, y.2.2), v, ⟨hbox, hy.2.1, ht.trans hy.2.2⟩, h1, h2, rfl⟩, rfl⟩, rfl⟩

/-- The datum with a framed circle as link of codimension two. -/
noncomputable def circleDatum (n : ℕ) : SingularityDatum (n + 2) 2 where
  length_le := Nat.le_add_left 2 n
  Label := (twoShape (n + 2) fun a => (circleCell n).1.2 a 0).Label
  link := (twoShape (n + 2) fun a => (circleCell n).1.2 a 0).link
  isLink := isLink_twoShape n (circleCell n) (circleCell_intervals n) (circleCell_top n)
    (circleCell_cylinder n)

/-- In every dimension at least two there is a link of codimension two that is not empty; it
sits at the time `1/2` of the looped direction. -/
theorem exists_link_codim_two (n : ℕ) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.succ 1)),
      ∃ z ∈ X.link 1 x 0, z.1.1.2.1 0 = 1 / 2 := by
  let t : Fin (n + 2) → ℝ := fun d => if (d : ℕ) = 1 then 7 / 8 else 1 / 2
  have hbox : ((t, ExtSimplex.vertex 0) : (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 2) 1) := by
    intro d
    simp only [linkIntervals, Nat.lt_one_iff]
    by_cases h0 : (d : ℕ) = 0
    · simp only [h0, if_true, t, zero_ne_one, if_false]
      refine ⟨show (0 : ℝ) < 1 / 2 by norm_num, ?_⟩
      show (1 / 2 : ℝ) < if ((Fin.last _ : Fin ((morphismIndex (n + 2) 1 d).len + 1)) : ℕ) = 0
        then 1 / 4 else 1
      have hlen : (morphismIndex (n + 2) 1 d).len = 1 := by simp [morphismIndex, h0]
      rw [Fin.val_last, hlen]
      norm_num
    · simp only [h0, if_false, t]
      by_cases h1 : (d : ℕ) = 1
      · simp only [h1, if_true]
        exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
      · simp only [h1, if_false]
        exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let y : Total 2 (n + 2) 0 := (![1, 0], t, ExtSimplex.vertex 0)
  have hy : y ∈ circleCylinderSet (linkIntervals (n + 2) 1) :=
    ⟨hbox, by simp [y], by simp [y, t]⟩
  have e := inclusion_castSucc (emptyBelow n)
    (((((emptyBelow n).below.baseInclusion (show (emptyBelow n).Label 0 from PUnit.unit)).app
      (1 : ℕ)).app (op (morphismIndex (n + 2) 1))).app (op ⦋0⦌) (circleTuple n)) 0 0
  have hl := twoShape_link_one (n + 2) (fun a => (circleCell n).1.2 a 0) PUnit.unit 0
  let u : GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) 0 :=
    ((y.toInf, (extendZero 2 0, 0)), ⟨PUnit.unit, standardFrame (n + 2) (circleCoords y.1 0)⟩)
  have hu : u ∈ (circleTuple n).1.2 0 :=
    (mem_circleCylinder_iff _ (halfFree_linkIntervals (n + 1)) (fun _ => standardFrame (n + 2))
      ((standardFrame (n + 2)).toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)
      u).2 ⟨y, 0, hy, by simp, rfl, rfl⟩
  have hz : GraphInf.shift 1 (((u.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, u.2.snd⟩)) :
      StratumGraph (n + 2) 0 PUnit 0) ∈
        (twoShape (n + 2) fun a => (circleCell n).1.2 a 0).link 1 PUnit.unit 0 :=
    hl.symm ▸ e.symm ▸ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨circleDatum n, PUnit.unit, _, hz, ?_⟩
  show t 0 = 1 / 2
  simp [t]

/-- A link with corners: an interval whose two ends `±1` are cone points on a point.  Its
singular stratum is not empty and its regular part comes down to the radial coordinate `0`. -/
theorem exists_link_with_singular_stratum (n : ℕ) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.succ 1)),
      (∀ a : ℝ, a = 1 ∨ a = -1 → ∃ z ∈ X.link 1 x 1, z.1.1.1 2 = a) ∧
        (∃ z ∈ X.link 1 x 0, z.1.1.1 0 = 0) ∧ ∃ z ∈ X.link 1 x 0, 0 < z.1.1.1 0 := by
  let x : (intervalDatum n).Label (Fin.succ 1) := PUnit.unit
  obtain ⟨h0, z, hz, hpos, -⟩ := intervalDatum_link_interval n x
  obtain ⟨w, hw, hw0, -⟩ := h0 1 (Or.inl rfl)
  exact ⟨intervalDatum n, x, (intervalDatum_link_ends n x).2, ⟨w, hw, hw0⟩, ⟨z, hz, hpos⟩⟩

/-- The shorter datum keeps the links: below an interval between two cone points the cone points
still have a point as link. -/
theorem exists_below_link (n : ℕ) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.below.Label (Fin.succ 0)),
      (X.below.link 0 x 0).Nonempty := by
  refine ⟨intervalDatum n, PUnit.unit,
    (((0, ((fun d : Fin (n + 2) => if (d : ℕ) = 0 then (7 / 8 : ℝ) else 1 / 2),
      ExtSimplex.vertex 0)), (0, 0)), ⟨WithTopology.toTopology ⊥ PUnit.unit, 0⟩),
    rfl, fun d => ?_, rfl, ?_⟩
  · simp only [linkIntervals, Nat.not_lt_zero, if_false]
    split
    · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  · simp
    rfl

/-- **Shorter data and the inclusion keep singular strata.**  There is a datum of length two whose
shorter datum still has a link, such that the link of codimension two, as a morphism of the shorter
datum included among the bordisms of the datum, keeps its singular points, of codimension one,
while the deepest stratum is empty. -/
theorem exists_inclusion_linkObject_singular (n : ℕ) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.last 2))
      (y : X.below.Label (Fin.succ 0)), (X.below.link 0 y 0).Nonempty ∧
      (((((X.inclusion.app (1 : ℕ)).app (op (morphismIndex (n + 2) 1))).app (op ⦋0⦌)
          (X.linkObject x)).1.2 (Fin.castSucc 1) (0 : Fin 1)).Nonempty ∧
        ((((X.inclusion.app (1 : ℕ)).app (op (morphismIndex (n + 2) 1))).app (op ⦋0⦌)
          (X.linkObject x)).1.2 (Fin.last 2) (0 : Fin 1)) = ∅) := by
  refine ⟨intervalDatum n, PUnit.unit, PUnit.unit, ?_, ?_, inclusion_last (intervalDatum n) _ 0⟩
  · exact ⟨(((0, ((fun d : Fin (n + 2) => if (d : ℕ) = 0 then (7 / 8 : ℝ) else 1 / 2),
      ExtSimplex.vertex 0)), (0, 0)), ⟨WithTopology.toTopology ⊥ PUnit.unit, 0⟩),
      rfl, fun d => by
        simp only [linkIntervals, Nat.not_lt_zero, if_false]
        split
        · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
        · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩,
      rfl, by simp; rfl⟩
  · rw [inclusion_castSucc]
    obtain ⟨z, hz, -⟩ := (intervalDatum_link_ends n PUnit.unit).2 1 (Or.inl rfl)
    exact ⟨_, _, ⟨z, hz, rfl⟩, rfl⟩

end Data

/-! ### Examples of bordisms and non-examples -/

section Cells

variable {n k : ℕ} {K : Fin n → ℕ}

/-- The graphs of an isolated singular point at the label `x`: the slice at the time `1/2` of
the first `k` directions, framed by the others, as the stratum `k`; nothing else. -/
def isolatedGraphs (hk : k ≤ n) (X : SingularityShape n k) (I : ∀ d : Fin n, IntSimplex (K d) 0)
    (x : X.Label (Fin.last k)) : ∀ j : Fin (k + 1), Fin 1 → Set (X.Graph j 0) :=
  Fin.lastCases
    (fun _ => {z | ∃ (y : Total 0 n 0) (hy : y ∈ sliceSet k I)
      (u : verticalSpace (sliceSet k I) y),
        z = ((y.toInf, (extendZero 0 u.1.1, u.1.2)),
          (⟨WithTopology.toTopology ⊥ x, sliceCoords I hk hy u⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin (n - k)))
              (Bundle.Trivial (WithDiscreteTopology (X.Label (Fin.last k)))
                (EuclideanSpace ℝ (Fin (n - k))))))})
    fun _ _ => ∅

/-- The slice framed by the later directions is a stratum. -/
theorem isStratum_slice {L : Type} (x : L) (hk : k ≤ n) (I : ∀ d : Fin n, IntSimplex (K d) 0)
    (hI : SliceFree k I) :
    IsStratum (k - k) I fun _ : Fin 1 =>
      {z : StratumGraph n k L 0 | ∃ (y : Total 0 n 0) (hy : y ∈ sliceSet k I)
        (u : verticalSpace (sliceSet k I) y),
          z = ((y.toInf, (extendZero 0 u.1.1, u.1.2)),
            (⟨WithTopology.toTopology ⊥ x, sliceCoords I hk hy u⟩ : TotalSpace
                (EuclideanSpace ℝ (Fin (n - k)))
              (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - k))))))} := by
  refine ⟨0, fun _ => sliceBox I hk hI, Subsingleton.pairwise,
    fun _ => ⟨rfl, fun _ _ p => p.elim0, ?_⟩⟩
  refine ⟨fun q => ⟨WithTopology.toTopology ⊥ x, sliceCoords I hk q.2.1.1 ⟨q.1.2, q.2.1.2⟩⟩, ?_,
    fun y hy _ => ⟨WithTopology.toTopology ⊥ x, sliceCoords I hk hy, fun q hq => ?_⟩, ?_⟩
  · refine (Bundle.Trivial.isInducing_toProd (WithDiscreteTopology L)
      (EuclideanSpace ℝ (Fin (n - k)))).continuous_iff.2 (continuous_const.prodMk ?_)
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

/-- The isolated singular point is a bordism exactly as its link is empty over it: here, if all
links are empty. -/
theorem isTuple_isolated (hk : k ≤ n) (X : SingularityShape n k)
    (hlink : ∀ i x j, X.link i x j = ∅) (I : ∀ d : Fin n, IntSimplex (K d) 0)
    (hI : SliceFree k I) (x : X.Label (Fin.last k)) :
    X.IsTuple I (isolatedGraphs hk X I x) := by
  refine ⟨fun j => ?_, ⟨fun j => ?_, fun i j β => ⟨fun _ => 1, continuousOn_const,
    fun _ _ => one_pos, fun z _ => ?_⟩⟩, fun i x => isLink_of_empty X i x (hlink i x), hk⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [isolatedGraphs, Fin.lastCases_last]
      exact isStratum_slice x hk I hI
    · simp only [isolatedGraphs, Fin.lastCases_castSucc]
      exact isStratum_empty I
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro β z hz p _
      rw [isolatedGraphs, Fin.lastCases_last] at hz
      obtain ⟨y, hy, u, rfl⟩ := hz
      refine ⟨?_, ?_⟩
      · show extendZero 0 y.1 p = 0
        exact dif_neg (Nat.not_lt_zero p)
      · show extendZero 0 u.1.1 p = 0
        exact dif_neg (Nat.not_lt_zero p)
    · intro β z hz
      rw [isolatedGraphs, Fin.lastCases_castSucc] at hz
      exact absurd hz (Set.notMem_empty z)
  · have hj : j.castLE (Nat.succ_le_succ i.isLt.le) =
        (⟨(j : ℕ), lt_of_lt_of_le j.is_lt i.is_lt⟩ : Fin k).castSucc := Fin.ext rfl
    refine iff_of_false ?_ ?_
    · have key : ∀ (a : Fin (k + 1)) (_ : ∃ b : Fin k, a = b.castSucc) (w : X.Graph a 0),
          w ∉ isolatedGraphs hk X I x a β := by
        rintro a ⟨b, rfl⟩ w hw
        rw [isolatedGraphs, Fin.lastCases_castSucc] at hw
        exact Set.notMem_empty w hw
      exact key _ ⟨_, hj⟩ z
    · rintro ⟨zS, -, zE, hE, -⟩
      rw [hlink] at hE
      exact Set.notMem_empty zE hE

/-- The isolated singular point has a non-empty stratum `k`: a bordism may have a stratum with
nothing around it. -/
theorem isolated_nonempty (hk : k ≤ n) (X : SingularityShape n k)
    (I : ∀ d : Fin n, IntSimplex (K d) 0)
    (x : X.Label (Fin.last k)) (t : Fin n → ℝ)
    (ht : ((t, ExtSimplex.vertex 0) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily I)
    (ht' : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2) :
    (isolatedGraphs hk X I x (Fin.last k) 0).Nonempty := by
  rw [isolatedGraphs, Fin.lastCases_last]
  exact ⟨_, (0, t, ExtSimplex.vertex 0), ⟨ht, ht'⟩, 0, rfl⟩

end Cells

/-- The intervals `[0, 1/4] ≤ [3/4, 1]` in every direction leave all the times `1/2` free. -/
theorem sliceFree_endIntervals (n c : ℕ) :
    SliceFree c (fun _ : Fin n => endIntervals 1) := by
  intro d _ j s
  show 1 / 2 < (if (j : ℕ) = 0 then (0 : ℝ) else 3 / 4) ∨
    (if (j : ℕ) = 0 then (1 / 4 : ℝ) else 1) < 1 / 2
  split_ifs
  · right; norm_num
  · left; norm_num

/-- An isolated singular point of a datum with empty links, a cell of the level `(1, …, 1)`. -/
noncomputable def isolatedCell (n k : ℕ) :
    (((emptyLinks n k).bord.obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
  ⟨(fun _ => endIntervals 1, isolatedGraphs (Nat.le_add_left k n) (emptyLinks n k).toShape
      (fun _ : Fin (n + k) => endIntervals 1) PUnit.unit),
    isTuple_isolated (Nat.le_add_left k n) (emptyLinks n k).toShape (fun _ _ _ => rfl)
      (fun _ : Fin (n + k) => endIntervals 1) (sliceFree_endIntervals (n + k) k) PUnit.unit⟩

/-- The middle of the box is on the isolated singular point. -/
theorem isolatedCell_nonempty (n k : ℕ) :
    ((isolatedCell n k).1.2 (Fin.last k) 0).Nonempty := by
  refine isolated_nonempty _ _ (fun _ : Fin (n + k) => endIntervals 1) _ (fun _ => 1 / 2) ?_
    fun _ _ => rfl
  intro d
  exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The isolated singular point is not a bordism of the shorter datum: an empty link still gives
new bordisms. -/
theorem isolatedCell_notMem_inclusion (n k : ℕ) :
    ¬ ∃ p, (((emptyLinks n (k + 1)).inclusion.app (1 : ℕ)).app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) p =
      isolatedCell n (k + 1) := by
  rintro ⟨p, hp⟩
  obtain ⟨z, hz⟩ := isolatedCell_nonempty n (k + 1)
  rw [← hp, inclusion_last] at hz
  exact Set.notMem_empty z hz

/-- **Empty links count.**  There is a datum with empty link that has a bordism outside the image
of the inclusion of its shorter datum: an isolated singular point. -/
theorem exists_isolated_notMem_inclusion :
    ∃ (X : SingularityDatum 1 1) (x : X.Label (Fin.succ 0)), (∀ j, X.link 0 x j = ∅) ∧
      ∃ p : ((X.bord.obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
        ¬ ∃ q, ((X.inclusion.app (1 : ℕ)).app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) q = p :=
  ⟨emptyLinks 0 1, PUnit.unit, fun _ => rfl, isolatedCell 0 1, isolatedCell_notMem_inclusion 0 0⟩

/-- At a point of the boundary of a bordism of the point datum the first frame coordinate of a
tangent vector is its radial component: the first frame vector points away from the vertex. -/
theorem pointDatum_frame (n : ℕ) {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((pointDatum n).bord.obj m).obj K).obj L) (β : Fin m)
    {z : (pointDatum n).toShape.Graph ((0 : Fin 1).castLE (Nat.le_succ 1)) L.unop.len}
    (hz : z ∈ p.1.2 ((0 : Fin 1).castLE (Nat.le_succ 1)) β) (h0 : z.1.1.1 0 = 0) :
    (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = z.1.2.1 0 := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2 0 0 β
  have hlt : z.1.1.1 0 < ε z.1.1.2 := h0 ▸ hpos _ (SingularityShape.Tuple.subset_box p _ β hz)
  obtain ⟨zS, hS, zE, hE, a, b, -, -, h2, h3, h4⟩ := (hε z hlt).1 hz
  obtain ⟨w, hw, rfl⟩ := hE
  obtain ⟨-, -, hw3, hw4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
  have hrad : z.1.2.1 0 = b := by
    have e : z.1.2.1 = (Pi.single (radialCoord 1 0) b : ℕ → ℝ) + linkEmb 1 0 w.1.2.1 +
        zS.1.2.1 := congrArg Prod.fst h2
    have h1 : linkEmb 1 0 w.1.2.1 (radialCoord 1 0) = 0 :=
      Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => (linkCoord_notMem Nat.zero_lt_one q).2 hq
    show z.1.2.1 (radialCoord 1 0) = b
    rw [e]
    simp only [Pi.add_apply, Pi.single_eq_same, h1, add_zero]
    exact add_eq_left.2 (radial_self_eq_zero p 0 β hS).2
  rw [hrad, h4]
  show (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) 0 = b
  rw [hw4]
  show standardFrame (n + 1) w.1.2.2 0 = b
  rw [show w.1.2.2 = linkDirection (n + 1) 0 b zS.2.snd from h3]
  simp [standardFrame, linkDirection]

/-- At such a point the other frame coordinates are, in their order, those of the point of the
boundary beneath it. -/
theorem pointDatum_frame_tail (n : ℕ) {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((pointDatum n).bord.obj m).obj K).obj L) (β : Fin m)
    {z : (pointDatum n).toShape.Graph ((0 : Fin 1).castLE (Nat.le_succ 1)) L.unop.len}
    (hz : z ∈ p.1.2 ((0 : Fin 1).castLE (Nat.le_succ 1)) β) (h0 : z.1.1.1 0 = 0) :
    ∃ zS ∈ p.1.2 (Fin.succ 0) β, zS.1.1.2 = z.1.1.2 ∧
      ∀ d : Fin n, (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) d.succ =
        (show EuclideanSpace ℝ (Fin n) from zS.2.snd) d := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2 0 0 β
  have hlt : z.1.1.1 0 < ε z.1.1.2 := h0 ▸ hpos _ (SingularityShape.Tuple.subset_box p _ β hz)
  obtain ⟨zS, hS, zE, hE, a, b, -, h1, -, h3, h4⟩ := (hε z hlt).1 hz
  refine ⟨zS, hS, by rw [h1], fun d => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hE
  obtain ⟨-, -, -, hw4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
  rw [h4]
  show (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) d.succ = _
  rw [hw4]
  show standardFrame (n + 1) w.1.2.2 d.succ = _
  rw [show w.1.2.2 = linkDirection (n + 1) 0 b zS.2.snd from h3]
  simp [standardFrame, linkDirection]

/-- In the product of a singular stratum with the cone on the point the first frame coordinate
of a vector is its radial component, and the others are those of the singular stratum. -/
theorem pointDatum_cone_frame (n : ℕ) (l : ℕ)
    (G : Set ((pointDatum n).toShape.Graph (Fin.succ 0) l))
    (hG : ∀ zS ∈ G, zS.1.2.1 0 = 0)
    (z : (pointDatum n).toShape.Graph ((0 : Fin 1).castLE (Nat.le_succ 1)) l)
    (hz : z ∈ (pointDatum n).toShape.coneGraph 0 0 G) :
    (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = z.1.2.1 0 ∧
      ∃ zS ∈ G, ∀ d : Fin n, (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) d.succ =
        (show EuclideanSpace ℝ (Fin n) from zS.2.snd) d := by
  obtain ⟨zS, hS, zE, hE, a, b, -, -, h2, h3, h4⟩ := hz
  obtain ⟨w, hw, rfl⟩ := hE
  obtain ⟨-, -, -, hw4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
  have hrad : z.1.2.1 0 = b := by
    have e : z.1.2.1 = (Pi.single (radialCoord 1 0) b : ℕ → ℝ) + linkEmb 1 0 w.1.2.1 +
        zS.1.2.1 := congrArg Prod.fst h2
    have h1 : linkEmb 1 0 w.1.2.1 (radialCoord 1 0) = 0 :=
      Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => (linkCoord_notMem Nat.zero_lt_one q).2 hq
    show z.1.2.1 (radialCoord 1 0) = b
    rw [e]
    simp only [Pi.add_apply, Pi.single_eq_same, h1, add_zero]
    exact add_eq_left.2 (hG zS hS)
  refine ⟨?_, zS, hS, fun d => ?_⟩
  · rw [hrad, h4]
    show (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) 0 = b
    rw [hw4]
    show standardFrame (n + 1) w.1.2.2 0 = b
    rw [show w.1.2.2 = linkDirection (n + 1) 0 b zS.2.snd from h3]
    simp [standardFrame, linkDirection]
  · rw [h4]
    show (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) d.succ = _
    rw [hw4]
    show standardFrame (n + 1) w.1.2.2 d.succ = _
    rw [show w.1.2.2 = linkDirection (n + 1) 0 b zS.2.snd from h3]
    simp [standardFrame, linkDirection]

/-- The point datum has bordisms with a singular point: the cone on the point, a half interval,
has a non-empty stratum of codimension one, and regular points at radial coordinate `0`. -/
theorem pointDatum_exists_singular (n : ℕ) :
    ∃ p : (((pointDatum n).bord.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 1))) _⦋0⦌,
      (p.1.2 (Fin.last 1) 0).Nonempty ∧
        ∃ z ∈ p.1.2 ((0 : Fin 1).castLE (Nat.le_succ 1)) 0, z.1.1.1 0 = 0 := by
  let p := (pointDatum n).cone PUnit.unit
  let zS : (pointDatum n).toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), ((fun _ => 1 / 2 : Fin (n + 1) → ℝ), ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (n + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame (pointDatum n).length_le 0⟩)
  have hS : zS ∈ p.1.2 (Fin.last 1) (0 : Fin 1) := by
    refine (Set.ext_iff.1 (SingularityDatum.coneGraphs_last (pointDatum n) PUnit.unit 0) zS).2 ?_
    refine ⟨rfl, fun d => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  let w : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
    (((0, (t, ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, standardFrame (n + 1) 0⟩)
  have hbox : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 1) 0) := by
    intro d
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hd : (d : ℕ) = 0
    · simp only [hd, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hd, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have hw : w ∈ (pointLink n).1.2 0 :=
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, hbox, rfl, rfl⟩
  obtain ⟨δ, hδ, hmem⟩ := exists_near_of_link p 0 0 0 hS (zE := ((w.1,
    ⟨WithTopology.toTopology ⊥ PUnit.unit, w.2.snd⟩) : StratumGraph (n + 1) 0 PUnit 0))
    ⟨w, hw, rfl⟩ 0 (by
      show (0 : Fin (n + 1) → ℝ) = linkDirection (n + 1) 0 0 (vertexFrame _ 0)
      funext d
      simp [linkDirection, vertexFrame])
  refine ⟨p, ⟨zS, hS⟩, _, hmem 0 le_rfl hδ, ?_⟩
  show ((Pi.single (radialCoord 1 0) (0 : ℝ) : ℕ → ℝ) + linkEmb 1 0 0 + 0) 0 = 0
  have h1 : linkEmb 1 0 (0 : ℕ → ℝ) 0 = 0 :=
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => (linkCoord_notMem Nat.zero_lt_one q).2 hq
  simp [h1]

/-- **Non-example.** The isolated point is no bordism of the point datum: at a singular point
there must be the cone on the link. -/
theorem pointDatum_not_isolated (n : ℕ) :
    ¬ ∃ p : (((pointDatum n).bord.obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (p.1.2 (Fin.last 1) 0).Nonempty ∧
        p.1.2 ((0 : Fin 1).castLE (Nat.le_succ 1)) 0 = ∅ := by
  rintro ⟨p, ⟨z, hz⟩, h0⟩
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 (Fin.last 1)
  obtain ⟨F, -, hlin, hG⟩ := (hσ 0).2.2
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 q.2.2
  let q0 : cornerBundle (σ 0).M (1 - ((Fin.last 1 : Fin 2) : ℕ)) :=
    ⟨(q.1.1, 0), ⟨q.2.1.1, Submodule.zero_mem _⟩, q.2.2⟩
  have hS : ((q0.1.1.toInf, (extendZero r q0.1.2.1, q0.1.2.2)), F q0) ∈ p.1.2 (Fin.last 1) 0 :=
    hG ▸ ⟨q0, rfl⟩
  have hval : (F q0).snd = 0 := by
    rw [he q0 rfl]
    exact map_zero e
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
  let w : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
    (((0, (t, ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, standardFrame (n + 1) 0⟩)
  have hw : w ∈ (pointLink n).1.2 0 :=
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, hbox, rfl, rfl⟩
  obtain ⟨δ, hδ, hmem⟩ := exists_near_of_link p 0 0 0 hS (zE := ((w.1,
    ⟨WithTopology.toTopology ⊥ PUnit.unit, w.2.snd⟩) : StratumGraph (n + 1) 0 PUnit 0))
    ⟨w, hw, rfl⟩ 0 (by
      show (0 : Fin (n + 1) → ℝ) = linkDirection (n + 1) 0 0 (F q0).snd
      rw [hval]
      funext d
      simp [linkDirection])
  exact Set.notMem_empty _ (h0 ▸ hmem 0 le_rfl hδ)

/-- **Manifolds with boundary.**  The bordisms of the datum whose link is the end of the
half-interval are framed bordisms with free boundary: forgetting the wall and the label maps them,
naturally and one to one, onto those that are near their boundary the product with a half-line and
whose boundary uses every second position of `ℝ^∞`. -/
theorem boundary_bijective (n : ℕ) :
    ∃ φ : (halfIntervalEnd n).datum.bord ⟶ PBordFrBdryGamma n (n + 1),
      ∀ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ),
        (∀ p, (((φ.app m).app K).app L p).1.1 = (p.1.1, fun β => Test.unlabel '' p.1.2 0 β)) ∧
          Function.Injective (((φ.app m).app K).app L) ∧
            Set.range (((φ.app m).app K).app L) = {q | ∀ β,
              Test.IsCollared q.1.1.1 (q.1.1.2 β) ∧ Test.IsWallSupported (q.1.1.2 β)} := by
  let X : SingularityDatum (n + 1) 1 := (halfIntervalEnd n).datum
  have hX : Test.IsPointLink X.toShape := Test.isPointLink_of_box X.isLink
    (linkIntervals (n + 1) (0 : Fin (n + 1)).val) _ Test.repr_symm_trans_apply fun _ =>
      ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), rfl⟩
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  exact ⟨Test.forgetStratum (X := X.toShape) hX, fun m K L =>
    ⟨fun _ => rfl, Test.forgetTuple_injective hX, Test.range_forgetTuple hX⟩⟩

/-- The slanted line over the intervals of a link of codimension one: the height is the radial
time. -/
noncomputable def slantedLink (n : ℕ) : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
    (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) 1
    (fun d => (morphismIndex (n + 1) 0 d).len) 0 :=
  ⟨(linkIntervals (n + 1) 0, fun _ => (StrSimplex.graphBox (linkIntervals (n + 1) 0)
    (ContinuousLinearMap.proj 0) 0 PUnit.unit (standardFrame (n + 1))).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- **Non-example.** A bordism of the shorter datum that changes along the radial direction is no
link. -/
theorem not_isLink_slanted (n : ℕ) :
    ¬ (oneShape (n + 1) (oneLabel ((slantedLink n).1.2 0))).IsLink 0 PUnit.unit := by
  intro h
  let t : ℝ → Fin (n + 1) → ℝ := fun a d => if (d : ℕ) = 0 then a else 1 / 2
  have hbox : ∀ a : ℝ, 3 / 4 < a → a < 1 →
      ((t a, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals (n + 1) 0) := by
    intro a h1 h2 d
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hd : (d : ℕ) = 0
    · simp only [hd, if_true, t]
      exact ⟨h1, h2⟩
    · simp only [hd, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let y : Total 1 (n + 1) 0 := (fun _ => 7 / 8, t (7 / 8), ExtSimplex.vertex 0)
  have hy : y ∈ (PBordSimplex.graphBox (linkIntervals (n + 1) 0)
      (ContinuousLinearMap.proj 0) 0).M :=
    ⟨hbox _ (by norm_num) (by norm_num), by simp [y, t]⟩
  have hq := (h.2 0 _ ⟨_, ⟨⟨(y, 0), hy, Submodule.zero_mem _⟩, rfl⟩, rfl⟩).2 (t (4 / 5))
    (fun d hd => absurd hd (Nat.not_lt_zero _)) (hbox _ (by norm_num) (by norm_num))
  obtain ⟨_, ⟨q, rfl⟩, hq'⟩ := hq
  have e1 : extendZero 1 q.1.1.1 0 = extendZero 1 y.1 0 :=
    congrArg (fun z => z.1.1.1 0) hq'
  have e2 : q.1.1.2.1 = t (4 / 5) := congrArg (fun z => z.1.1.2.1) hq'
  rw [extendZero_one_zero, extendZero_one_zero] at e1
  have e3 : q.1.1.1 0 = q.1.1.2.1 0 - 0 := q.2.1.2
  rw [e1, e2] at e3
  norm_num [y, t] at e3

/-- **Non-example.** No singularity datum has the slanted line as link. -/
theorem no_datum_slanted (n : ℕ) (X : SingularityDatum (n + 1) 1) :
    (⟨X.Label, X.link⟩ : SingularityShape (n + 1) 1) ≠
      oneShape (n + 1) (oneLabel ((slantedLink n).1.2 0)) := fun h =>
  not_isLink_slanted n ((h ▸ fun (i : Fin 1) (x : X.toShape.Label i.succ) => X.isLink i x :
    ∀ (i : Fin 1) x, SingularityShape.IsLink
      (oneShape (n + 1) (oneLabel ((slantedLink n).1.2 0))) i x) 0 PUnit.unit)

/-- The box over the intervals of a link of codimension two as a framed bordism: an interval in
the looped direction `0`, thickened. -/
noncomputable def boxTuple (n : ℕ) :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (op (morphismIndex (n + 2) 1))) _⦋0⦌ :=
  ⟨(linkIntervals (n + 2) 1, fun _ => (StrSimplex.box (linkIntervals (n + 2) 1) PUnit.unit
    (standardFrame (n + 2))).graphInf), ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The interval across the looped direction, off the wall, as a link of codimension two. -/
noncomputable def acrossShape (n : ℕ) : SingularityShape (n + 2) 2 :=
  twoShape (n + 2) fun a => (Fin.cases (GraphInf.shift 1 '' oneLabel ((boxTuple n).1.2 (0 : Fin 1)))
    (fun _ => ∅) : ∀ b : Fin 2, Set (StratumGraph (n + 2) (b : ℕ) PUnit 0)) a

/-- **Non-example.** No singularity datum has an interval across the looped direction as link,
though it is a bordism of the shorter datum: a link has no boundary. -/
theorem no_datum_across (n : ℕ) (X : SingularityDatum (n + 2) 2) :
    (⟨X.Label, X.link⟩ : SingularityShape (n + 2) 2) ≠ acrossShape n := fun h => by
  have hL := (h ▸ fun (i : Fin 2) (x : X.toShape.Label i.succ) => X.isLink i x :
    ∀ (i : Fin 2) x, SingularityShape.IsLink (acrossShape n) i x) 1 PUnit.unit
  let t : Fin (n + 2) → ℝ := fun d => if (d : ℕ) = 0 then 1 / 8 else
    if (d : ℕ) = 1 then 7 / 8 else 1 / 2
  have hbox : ((t, ExtSimplex.vertex 0) : (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 2) 1) := by
    intro d
    simp only [linkIntervals, Nat.lt_one_iff]
    by_cases h0 : (d : ℕ) = 0
    · simp only [h0, if_true, t]
      refine ⟨show (0 : ℝ) < 1 / 8 by norm_num, ?_⟩
      show (1 / 8 : ℝ) < if ((Fin.last _ : Fin ((morphismIndex (n + 2) 1 d).len + 1)) : ℕ) = 0
        then 1 / 4 else 1
      split_ifs <;> norm_num
    · simp only [h0, if_false, t]
      by_cases h1 : (d : ℕ) = 1
      · simp only [h1, if_true]
        exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
      · simp only [h1, if_false]
        exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let w : GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) 0 :=
    (((0, (t, ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, standardFrame (n + 2) 0⟩)
  have hw : w ∈ (boxTuple n).1.2 0 :=
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, hbox, rfl, rfl⟩
  have hz : GraphInf.shift 1 (((w.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, w.2.snd⟩)) :
      StratumGraph (n + 2) 0 PUnit 0) ∈ (acrossShape n).link 1 PUnit.unit 0 :=
    (twoShape_link_one (n + 2) _ PUnit.unit 0).symm ▸ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have := ((hL.2 0 _ hz).1 0 Nat.zero_lt_one).1
  change t 0 = 1 / 2 at this
  norm_num [t] at this

/-! ### Two labels with different links -/

/-- The labels of the datum with two kinds of cone points. -/
abbrev twoLabels : Fin 2 → Type := Fin.cases PUnit fun _ => Bool

/-- No link at `false`, the framed point at `true`. -/
noncomputable def twoLabelLink (n : ℕ) : ∀ (i : Fin 1) (_ : twoLabels i.succ)
    (j : Fin ((i : ℕ) + 1)), Set (StratumGraph (n + 1) j
      (twoLabels (j.castLE (Nat.succ_le_succ i.isLt.le))) 0)
  | ⟨0, _⟩, false, ⟨0, _⟩ => ∅
  | ⟨0, _⟩, true, ⟨0, _⟩ => oneLabel ((pointLink n).1.2 0)

/-- The datum with one kind of regular point and two kinds of cone points, one with empty link
and one with a framed point as link. -/
noncomputable def twoLabelDatum (n : ℕ) : SingularityDatum (n + 1) 1 where
  length_le := Nat.succ_le_succ (Nat.zero_le n)
  Label := twoLabels
  link := twoLabelLink n
  isLink i x := by
    obtain rfl : i = 0 := Fin.eq_zero i
    cases x with
    | false =>
      refine isLink_of_empty _ 0 _ fun j => ?_
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      rfl
    | true =>
      have h := isLink_of_framed (pointLink n) rfl (pointLink_translate n) 0 PUnit.unit
      refine ⟨⟨fun j => ?_, SingularityShape.hasCones_zero _ _ _⟩, fun j => ?_⟩
      · obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
        exact h.1.1 0
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      exact h.2 0

/-- The middle of the point link. -/
theorem pointLink_nonempty (n : ℕ) : ((pointLink n).1.2 0).Nonempty := by
  refine ⟨(((0, ((fun d : Fin (n + 1) => if (d : ℕ) = 0 then (7 / 8 : ℝ) else 1 / 2),
    ExtSimplex.vertex 0)), (0, 0)), ⟨PUnit.unit, standardFrame (n + 1) 0⟩),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, fun d => ?_, rfl, rfl⟩⟩
  simp only [linkIntervals, Nat.not_lt_zero, if_false]
  split
  · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The links are selected by the label: the two labels give different morphisms. -/
theorem exists_linkObject_ne (n : ℕ) :
    ∃ (X : SingularityDatum (n + 1) 1) (x y : X.Label (Fin.last 1)),
      X.linkObject x ≠ X.linkObject y := by
  refine ⟨twoLabelDatum n, (false : Bool), (true : Bool), fun h => ?_⟩
  obtain ⟨z, hz⟩ := pointLink_nonempty n
  have h0 : linkGraph 0 0 '' (twoLabelLink n 0 false 0) =
      linkGraph 0 0 '' (twoLabelLink n 0 true 0) :=
    congrArg (fun c => c.1.2 (0 : Fin 1) 0) h
  have hmem : linkGraph 0 0 ((z.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, z.2.snd⟩) :
      StratumGraph (n + 1) 0 PUnit 0) ∈ linkGraph 0 0 '' (twoLabelLink n 0 true 0) :=
    ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [← h0] at hmem
  obtain ⟨_, hw, -⟩ := hmem
  exact hw

/-- The box of a link of codimension one, in numbers. -/
theorem mem_linkBox (n : ℕ) (q : (Fin (n + 1) → ℝ) × ExtSimplex 0) :
    q ∈ boxFamily (linkIntervals (n + 1) 0) ↔
      ∀ d : Fin (n + 1), (if (d : ℕ) = 0 then 3 / 4 else 0) < q.1 d ∧ q.1 d < 1 := by
  refine forall_congr' fun d => ?_
  simp only [linkIntervals, Nat.not_lt_zero, if_false]
  by_cases hd : (d : ℕ) = 0
  · simp only [hd, if_true]
    exact Iff.rfl
  · simp only [hd, if_false]
    exact Iff.rfl

/-- **Example.**  The link of the datum of manifolds with boundary, as a morphism, is the framed
point: at the origin of `ℝ^∞`, over the times `(3/4, 1)` of the radial direction and `(0, 1)` of
the others, with every vector of times as its own value. -/
theorem linkObject_pointDatum (n : ℕ) (z : (pointDatum n).below.toShape.Graph 0 0) :
    z ∈ ((pointDatum n).linkObject PUnit.unit).1.2 (0 : Fin 1) 0 ↔
      z.1.1.1 = 0 ∧
        (∀ d : Fin (n + 1), (if (d : ℕ) = 0 then 3 / 4 else 0) < z.1.1.2.1 d ∧
          z.1.1.2.1 d < 1) ∧
        z.1.2.1 = 0 ∧
        (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) = WithLp.toLp 2 z.1.2.2 := by
  have h0 : linkEmb 0 0 0 = 0 := funext fun q => by
    simp [linkEmb, Function.extend]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
    refine ⟨?_, (mem_linkBox n _).1 h2, ?_, ?_⟩
    · show linkEmb 0 0 w.1.1.1 = 0
      rw [h1, h0]
    · show linkEmb 0 0 w.1.2.1 = 0
      rw [h3, h0]
    · show w.2.snd = _
      rw [h4]
      rfl
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨⟨⟨z1, z2⟩, z3, z4⟩, a, v⟩ := z
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    refine ⟨(((0, z2), (0, z4)), ⟨WithTopology.toTopology ⊥ PUnit.unit, WithLp.toLp 2 z4⟩),
      ⟨(((0, z2), (0, z4)), ⟨PUnit.unit, standardFrame (n + 1) z4⟩),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, (mem_linkBox n _).2 h2, rfl, rfl⟩, rfl⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext h0 rfl) (Prod.ext h0 rfl)) rfl

/-- **Example.**  The link of the datum with two sheets, as a morphism, is two points, at the
places `0` and `1`, whose frames read the radial component with opposite signs. -/
theorem linkObject_twoPointDatum (n : ℕ) :
    (∀ z ∈ ((twoPointDatum n).linkObject PUnit.unit).1.2 (0 : Fin 1) 0,
      (z.1.1.1 0 = 0 ∧ (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = z.1.2.2 0) ∨
        (z.1.1.1 0 = 1 ∧ (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = -z.1.2.2 0)) ∧
      ∀ a : ℝ, a = 0 ∨ a = 1 →
        ∃ z ∈ ((twoPointDatum n).linkObject PUnit.unit).1.2 (0 : Fin 1) 0, z.1.1.1 0 = a := by
  have h00 : ∀ v, linkEmb 0 0 v 0 = v 0 := fun v => linkEmb_apply_linkCoord le_rfl v 0
  constructor
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hw
    obtain ⟨-, u, hu, rfl⟩ := Set.mem_iUnion.1 hβ
    obtain ⟨-, -, -, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ u).1 hu
    fin_cases β
    · refine Or.inl ⟨(h00 _).trans Nat.cast_zero, ?_⟩
      show u.2.snd 0 = u.1.2.2 0
      rw [h4]
      rfl
    · refine Or.inr ⟨(h00 _).trans Nat.cast_one, ?_⟩
      show u.2.snd 0 = -u.1.2.2 0
      rw [h4]
      show flippedFrame n u.1.2.2 0 = _
      simp [flippedFrame, standardFrame]
  · obtain ⟨z, hz, w, hw, hz0, hw1, -⟩ := twoPointDatum_link n
    rintro a (rfl | rfl)
    · exact ⟨_, ⟨z, hz, rfl⟩, (h00 _).trans hz0⟩
    · exact ⟨_, ⟨w, hw, rfl⟩, (h00 _).trans hw1⟩

/-- **Example.**  A link of codimension two as a morphism: it is not empty and sits at the time
`1/2` of its looped direction, and both its ends are empty. -/
theorem exists_linkObject_codim_two (n : ℕ) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.last 2)),
      (∃ z ∈ (X.linkObject x).1.2 (0 : Fin 2) (0 : Fin 1), z.1.1.2.1 0 = 1 / 2) ∧
        ∀ {K' : Fin (n + 2) → SimplexCategory} (φ : K' ⟶ morphismIndex (n + 2) 1)
          (a : Fin ((morphismIndex (n + 2) 1 0).len + 1)), (∀ v, (φ 0).toOrderHom v = a) →
          ∀ j β, ((((X.below.bord.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)) (X.linkObject x)).1.2 j β =
            ∅ := by
  obtain ⟨X, x, z, hz, ht⟩ := exists_link_codim_two n
  exact ⟨X, x, ⟨_, ⟨z, hz, rfl⟩, ht⟩,
    fun φ a ha j β => linkObject_ends X x φ 0 (by simp) a ha j β⟩

/-- The cone at the label with empty link is the vertex alone; at the other it has regular
points. -/
theorem twoLabelDatum_cone (n : ℕ) :
    ((twoLabelDatum n).cone (false : Bool)).1.2 ((0 : Fin 1).castSucc) (0 : Fin 1) = ∅ ∧
      (((twoLabelDatum n).cone (true : Bool)).1.2 ((0 : Fin 1).castSucc) (0 : Fin 1)).Nonempty := by
  obtain ⟨z, hz⟩ := pointLink_nonempty n
  refine ⟨(SingularityDatum.coneGraphs_castSucc (twoLabelDatum n) (false : Bool) 0 0).trans
    (Set.eq_empty_of_forall_notMem ?_), ⟨bendPoint (twoLabelDatum n).coneDirection 0
      (linkGraph 0 0 ((z.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, z.2.snd⟩) :
        StratumGraph (n + 1) 0 PUnit 0)), (Set.ext_iff.1
      (SingularityDatum.coneGraphs_castSucc (twoLabelDatum n) (true : Bool) 0 0) _).2
        ⟨0, ⟨le_rfl, by norm_num⟩, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩⟩⟩
  rintro z' ⟨s, -, w, ⟨v, hv, -⟩, -⟩
  exact hv

/-! ### Domain walls, the deepest stratum, two labels -/

/-- The link of a wall has a point of either side, with opposite radial frames. -/
theorem domainWall_link (n : ℕ) (s : Bool) {t : Fin (n + 1) → ℝ}
    (ht : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 1) 0)) (v : Fin (n + 1) → ℝ) :
    ∃ z ∈ (wallDatum n).link 0 PUnit.unit 0,
      z.2.proj.ofTopology = s ∧ z.1.2.2 = v ∧
        (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n) =
          if s then v 0 else -v 0 :=
  let ⟨z, hz, hs, _, hv, _, hf⟩ := wallDatum_exists_point s ht v
  ⟨z, hz, hs, hv, hf⟩

/-- Over every point of a wall there are regular points of both sides, at radial coordinate `0`
and the same time. -/
theorem domainWall_both_sides {n : ℕ} {m : SegalGamma}
    {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((wallDatum n).bord.obj m).obj K).obj L) (β : Fin m)
    {zS : (wallDatum n).toShape.Graph 1 L.unop.len} (hS : zS ∈ p.1.2 1 β)
    (s : Bool) :
    ∃ z ∈ p.1.2 0 β, z.2.proj.ofTopology = s ∧ z.1.1.2 = zS.1.1.2 ∧ z.1.1.1 0 = 0 :=
  wallDatum_exists_both_sides p β hS s

/-- The deepest stratum of a bordism is by itself a tuple of framed bordisms of dimension `n - k`
with the same intervals. -/
theorem lastStratum_framed {n k : ℕ} (X : SingularityDatum n k) {m : SegalGamma}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : ((X.bord.obj m).obj K).obj L) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n - k)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - k)))) (n - k) n m
        (fun d => (K.unop d).len) L.unop.len,
      q.1.1 = p.1.1 ∧ ∀ β, (q.1.2 β).Nonempty ↔ (p.1.2 (Fin.last k) β).Nonempty :=
  let ⟨q, hq, h⟩ := X.exists_framed_lastStratum p
  ⟨q, hq, fun β => by rw [h β, Set.image_nonempty]⟩

/-- Without labels in the greatest codimension there are no points of that stratum. -/
theorem lastStratum_empty {n k : ℕ} (X : SingularityDatum n k) [IsEmpty (X.Label (Fin.last k))]
    {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : ((X.bord.obj m).obj K).obj L) (β : Fin m) : p.1.2 (Fin.last k) β = ∅ :=
  X.lastStratum_eq_empty p β

/-- **Mixed labels.**  The link of a wall, as a bordism without singular part, has points of both
sides, so it comes from the framed bordisms at neither label. -/
theorem baseInclusion_mixed (n : ℕ) :
    ∃ p : (((wallDatum n).bord.obj (1 : ℕ)).obj (op (morphismIndex (n + 1) 0))) _⦋0⦌,
      p.1.2 1 (0 : Fin 1) = ∅ ∧
        (∀ s : Bool, ∃ z ∈ p.1.2 0 (0 : Fin 1), z.2.proj.ofTopology = s) ∧
          ∀ s : Bool, ¬ ∃ q, (((wallDatum n).baseInclusion s).app (1 : ℕ) |>.app
            (op (morphismIndex (n + 1) 0))).app (op ⦋0⦌) q = p := by
  let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  have ht : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 1) 0) := (mem_linkBox n _).2 fun d => by
    simp only [t]
    split <;> norm_num
  let p := (((wallDatum n).inclusion.app (1 : ℕ)).app (op (morphismIndex (n + 1) 0))).app (op ⦋0⦌)
    ((wallDatum n).linkObject PUnit.unit)
  have hpts : ∀ s : Bool, ∃ z ∈ p.1.2 0 (0 : Fin 1), z.2.proj.ofTopology = s := fun s => by
    obtain ⟨z, hz, hs, -⟩ := wallDatum_exists_point s ht 0
    refine ⟨GraphInf.shift 1 (linkGraph 0 0 z), ?_, hs⟩
    show _ ∈ (wallDatum n).toShape.shiftGraphs _ (Fin.castSucc 0) (0 : Fin 1)
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨p, inclusion_last _ _ _, hpts, fun s hq => ?_⟩
  obtain ⟨z, hz, hs⟩ := hpts (!s)
  obtain ⟨-, h, -⟩ := (baseInclusion_range (wallDatum n) s p).1 hq 0 0 z hz
  exact Bool.not_ne_self s (hs.symm.trans (eq_of_heq h))

/-- The framed bordisms at two different labels share only empty bordisms. -/
theorem baseInclusion_disjoint {n k : ℕ} (X : SingularityDatum n k) {x y : X.Label 0}
    (hxy : x ≠ y) {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {p q : (((PBordFrGamma n n).obj m).obj K).obj L}
    (h : (((X.baseInclusion x).app m).app K).app L p =
      (((X.baseInclusion y).app m).app K).app L q) (j : Fin (k + 1)) (β : Fin m) :
    ((((X.baseInclusion x).app m).app K).app L p).1.2 j β = ∅ :=
  X.eq_empty_of_baseInclusion_eq hxy h j β

/-- No datum has codimensions above the dimension. -/
theorem isEmpty_too_long (n : ℕ) : IsEmpty (SingularityDatum n (n + 1)) :=
  ⟨fun X => Nat.not_succ_le_self n X.length_le⟩

/-- The point over the intervals of a link of codimension one with the value `0` at every vector in
place of a frame. -/
def unframedShape (n : ℕ) : SingularityShape (n + 1) 1 :=
  oneShape (n + 1) {z | z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily (linkIntervals (n + 1) 0) ∧
    z.1.2.1 = 0 ∧ z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit, 0⟩}

/-- **Non-example.** No singularity datum has the point without a frame as link. -/
theorem no_datum_unframed (n : ℕ) (X : SingularityDatum (n + 1) 1) :
    (⟨X.Label, X.link⟩ : SingularityShape (n + 1) 1) ≠ unframedShape n := fun h => by
  have hL := (h ▸ fun (i : Fin 1) (x : X.toShape.Label i.succ) => X.isLink i x :
    ∀ (i : Fin 1) x, SingularityShape.IsLink (unframedShape n) i x) 0 PUnit.unit
  obtain ⟨r, σ, -, hσ⟩ := hL.1.1 0
  obtain ⟨F, -, hlin, hG⟩ := (hσ 0).2.2
  let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  have hz : ((((0, (t, ExtSimplex.vertex 0)), (0, 0)), ⟨WithTopology.toTopology ⊥ PUnit.unit, 0⟩) :
      StratumGraph (n + 1) 0 PUnit 0) ∈ (unframedShape n).link 0 PUnit.unit 0 :=
    ⟨rfl, (mem_linkBox n _).2 fun d => by simp only [t]; split <;> norm_num, rfl, rfl⟩
  obtain ⟨q, -⟩ := hG.subset hz
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 q.2.2
  let u := e.symm (EuclideanSpace.single 0 1)
  let q' : cornerBundle (σ 0).M _ := ⟨(q.1.1, u), ⟨q.2.1.1, u.2⟩, q.2.2⟩
  have hq : ((q'.1.1.toInf, (extendZero r q'.1.2.1, q'.1.2.2)), F q') ∈
      (unframedShape n).link 0 PUnit.unit 0 := hG.symm.subset ⟨q', rfl⟩
  have h0 : (F q').snd = 0 := congrArg TotalSpace.snd hq.2.2.2
  rw [he q' rfl] at h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0)
    ((e.apply_symm_apply (EuclideanSpace.single 0 1)).symm.trans h0)
  simp at h1

/-- The strata of two links: of codimension one the framed point, of codimension two one end,
a slice at the time `1/2` of the looped direction, and nothing of the stratum around it. -/
noncomputable def bareEndStrata (n : ℕ) :
    ∀ (_ j : ℕ), Set (StratumGraph (n + 2) j PUnit 0)
  | 0, 0 => {z | z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily (linkIntervals (n + 2) 0) ∧ z.1.2.1 = 0 ∧
      z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit,
        (WithLp.toLp 2 z.1.2.2 : EuclideanSpace ℝ (Fin (n + 2)))⟩}
  | 1, 1 => {z | z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily (linkIntervals (n + 2) 1) ∧
      z.1.1.2.1 0 = 1 / 2 ∧ z.1.2.1 = 0 ∧ z.1.2.2 0 = 0 ∧
      z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit,
        (WithLp.toLp 2 fun q : Fin (n + 1) => z.1.2.2 q.succ : EuclideanSpace ℝ (Fin (n + 1)))⟩}
  | _, _ => ∅

/-- The shape with these links. -/
noncomputable def bareEndShape (n : ℕ) : SingularityShape (n + 2) 2 :=
  ⟨fun _ => PUnit, fun i _ j => bareEndStrata n i j⟩

/-- **Non-example.** A single end, at which the link is a point, without the interval that should
reach it, is no link of codimension two: a link is a manifold with singularities of the shorter
datum, product neighbourhoods of its cone points included. -/
theorem not_isLink_bare_end (n : ℕ) : ¬ (bareEndShape n).IsLink 1 PUnit.unit := by
  intro h
  obtain ⟨ε, -, hpos, hε⟩ := h.1.2.2 (⟨0, Nat.zero_lt_one⟩ : Fin 1) 0 0
  obtain ⟨t, ht, hbox⟩ := exists_time_interval n
  let zS : StratumGraph (n + 2) 1 PUnit 0 := (((0, (t, ExtSimplex.vertex 0)), (0, 0)),
    ⟨WithTopology.toTopology ⊥ PUnit.unit, WithLp.toLp 2 fun q : Fin (n + 1) =>
      (0 : Fin (n + 2) → ℝ) q.succ⟩)
  have hS : zS ∈ bareEndStrata n 1 1 := ⟨rfl, hbox, ht, rfl, rfl, rfl⟩
  let te : Fin (n + 2) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  let zE : StratumGraph (n + 2) 0 PUnit 0 := (((0, (te, ExtSimplex.vertex 0)),
    (0, linkDirection (n + 2) 0 0 zS.2.snd)), ⟨WithTopology.toTopology ⊥ PUnit.unit,
      WithLp.toLp 2 (linkDirection (n + 2) 0 0 zS.2.snd)⟩)
  have hte : ((te, ExtSimplex.vertex 0) : (Fin (n + 2) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 2) 0) := (mem_linkBox (n + 1) _).2 fun d => by
    simp only [te]
    split <;> norm_num
  have hzE : zE ∈ bareEndStrata n 0 0 := ⟨rfl, hte, rfl, rfl⟩
  have h0 : linkEmb 1 0 (0 : ℕ → ℝ) = 0 := funext fun p => congrFun (Function.extend_zero _) p
  let z : StratumGraph (n + 2) 0 PUnit 0 :=
    ((((Pi.single (radialCoord 1 0) (0 : ℝ) : ℕ → ℝ) + linkEmb 1 0 0 + zS.1.1.1, zS.1.1.2),
      ((Pi.single (radialCoord 1 0) (0 : ℝ) : ℕ → ℝ) + linkEmb 1 0 0 + zS.1.2.1, zS.1.2.2)), zE.2)
  have hlt : z.1.1.1 (radialCoord 1 0) < ε z.1.1.2 := by
    refine lt_of_eq_of_lt ?_ (hpos _ hbox)
    simp [z, zS, h0]
  exact Set.notMem_empty z ((hε z hlt).2 ⟨zS, hS, zE, hzE, 0, 0, le_rfl, rfl, rfl, rfl, rfl⟩)

/-- **Non-example.** No singularity datum has a bare end as link. -/
theorem no_datum_bare_end (n : ℕ) (X : SingularityDatum (n + 2) 2) :
    (⟨X.Label, X.link⟩ : SingularityShape (n + 2) 2) ≠ bareEndShape n := fun h =>
  not_isLink_bare_end n ((h ▸ fun (i : Fin 2) (x : X.toShape.Label i.succ) => X.isLink i x :
    ∀ (i : Fin 2) x, SingularityShape.IsLink (bareEndShape n) i x) 1 PUnit.unit)

/-! ### Spheres -/

/-- **Spheres.**  In every codimension `i + 1 ≤ n` there is a datum whose link is the sphere of
dimension `i` without singular points, the radial direction framed by the outward unit normal, as
for a submanifold of codimension `i + 1` of a smooth manifold. -/
theorem exists_sphere_link (n : ℕ) (i : Fin n) :
    ∃ (X : SingularityDatum n (i.val + 1)) (x : X.Label (Fin.last i.val).succ),
      (∀ j : Fin i.val, X.link (Fin.last i.val) x j.succ = ∅) ∧
      (fun z => z.1.1.1) '' X.link (Fin.last i.val) x 0 = prefixInf i.val 1 ''
        {v : ℕ → ℝ | ∑ q : Fin (i.val + 1), v q ^ 2 = 1 ∧ ∀ p, i.val < p → v p = 0} ∧
      ∀ v : ℕ → ℝ, ∑ q : Fin (i.val + 1), v q ^ 2 = 1 → (∀ p, i.val < p → v p = 0) →
        ∃ z ∈ X.link (Fin.last i.val) x 0, z.1.1.1 = prefixInf i.val 1 v ∧ z.1.2.1 = 0 ∧
          z.1.2.2 = Pi.single i (1 : ℝ) ∧ ∀ q : Fin (i.val + 1),
            (show EuclideanSpace ℝ (Fin n) from z.2.snd) (q.castLE i.isLt) = v q := by
  let Y : Link n i := ⟨sphereTuple i (standardFrame n), rfl,
    sphereTuple_closed i _, sphereTuple_cylinder i _⟩
  obtain ⟨-, h2, h3⟩ :=
    (Link.baseDatum i).baseInclusion_graphs (Link.regularLabel i.val) _ Y.cell
  refine ⟨Y.datum, Y.singularLabel, fun j => h3 j 0, ?_, fun v hv hv0 => ?_⟩
  · rw [← sphereTuple_points i (standardFrame n)]
    refine Eq.trans (congrArg (Set.image fun z : (Link.baseDatum i).toShape.Graph 0 0 => z.1.1.1)
      (show Y.regularCell.1.2 0 0 = _ from congrFun h2 0)) ?_
    exact (Set.image_image _ _ _).trans
      (Set.image_image (prefixInf i.val 1) (fun z : GraphInf (EuclideanSpace ℝ (Fin n))
        (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0 => z.1.1.1) _).symm
  · obtain ⟨w, hw, hwv⟩ :=
      (Set.ext_iff.1 (sphereTuple_points i (standardFrame n)) v).2 ⟨hv, hv0⟩
    obtain ⟨y, _, hy, -, -, e⟩ := (mem_sphereCylinder_iff i _ _ _ w).1 hw
    have hyv : extendZero (i.val + 1) y.1 = v := by
      rw [← hwv, e]
      rfl
    have hw' := (mem_sphereCylinder_iff i _ (halfFreeBelow_linkIntervals i) (standardFrame n)
      _).2 ⟨y, (0, Pi.single i 1), hy, by simp, fun d hd => Pi.single_eq_of_ne
        (by rintro rfl; exact lt_irrefl _ hd) _, rfl⟩
    refine ⟨(Link.baseDatum i).baseGraph (Link.regularLabel i.val) _,
      (Set.ext_iff.1 (congrFun h2 0) _).2 ⟨_, hw', rfl⟩, congrArg (prefixInf i.val 1) hyv,
      funext fun p => by simp [SingularityDatum.baseGraph, prefixInf, extendZero],
      rfl, fun q => ?_⟩
    show standardFrame n (sphereCoords i y.1 (0, Pi.single i 1)) (q.castLE i.isLt) = _
    rw [← hyv]
    simp [standardFrame, sphereCoords, extendZero, Nat.le_of_lt_succ q.isLt, q.isLt]

/-! ### Stabilisation -/

section Stabilisation

variable {n k : ℕ}

/-- **Stabilisation.** A datum in dimension `n` gives one of the same length and labels in
dimension `n + 1`, as in Remark 4.3.15: without the last component the point, the vector and the
value are those of a triple of the given link; the last time lies in `(0, 1)`, and the last
component of the value is that of the vector. -/
noncomputable def stabilisation (X : SingularityDatum n k) : SingularityDatum (n + 1) k where
  length_le := X.length_le.trans n.le_succ
  Label := X.Label
  link i x j := {z |
    ((((z.1.1.1, fun d => z.1.1.2.1 d.castSucc, z.1.1.2.2),
        (z.1.2.1, fun d => z.1.2.2 d.castSucc)),
      ⟨z.2.proj, WithLp.toLp 2 fun e : Fin (n - j) => z.2.snd ⟨e, by omega⟩⟩) :
        X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈ X.link i x j ∧
    z.1.1.2.1 (Fin.last n) ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ e : Fin (n + 1 - j), (e : ℕ) = n - j → z.2.snd e = z.1.2.2 (Fin.last n)}
  isLink i x := SingularityShape.IsLink.stabilise X.length_le (X.isLink i x)

/-- The stabilised datum has the same labels. -/
theorem stabilisation_label (X : SingularityDatum n k) (j : Fin (k + 1)) :
    (stabilisation X).Label j = X.Label j := rfl

/-- Over every triple of a link lies one of the stabilised link with the same place, any time in
`(0, 1)` and any component in the new direction, which is also the last one of its value. -/
theorem stabilisation_fibre (X : SingularityDatum n k) (i : Fin k) (x : X.Label i.succ)
    (j : Fin ((i : ℕ) + 1)) {z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0}
    (hz : z ∈ X.link i x j) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (τ : ℝ) :
    ∃ w ∈ (stabilisation X).link i x j, w.1.1.1 = z.1.1.1 ∧ w.1.2.1 = z.1.2.1 ∧
      w.2.proj = z.2.proj ∧ w.1.1.2.1 = Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 t ∧
      w.1.2.2 = Fin.snoc (α := fun _ => ℝ) z.1.2.2 τ :=
  ⟨liftLastGraph z t τ, liftLastGraph_mem hz ht τ, rfl, rfl, rfl, rfl, rfl⟩

/-- Manifolds with boundary stabilise to manifolds with boundary one dimension higher. -/
theorem stabilisation_pointDatum (n : ℕ) : stabilisation (pointDatum n) = pointDatum (n + 1) := by
  have key : ∀ z : StratumGraph (n + 2) 0 PUnit 0,
      (dropLastGraph z ∈ oneLabel ((pointLink n).1.2 0) ∧
        z.1.1.2.1 (Fin.last (n + 1)) ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ e : Fin (n + 2 - 0), (e : ℕ) = n + 1 - 0 → z.2.snd e = z.1.2.2 (Fin.last (n + 1))) ↔
        z ∈ oneLabel ((pointLink (n + 1)).1.2 0) := by
    rintro ⟨⟨⟨v, t, s⟩, w, u⟩, ⟨⟨⟩⟩, f⟩
    constructor
    · rintro ⟨⟨p, hp, hpz⟩, ht, hlast⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ p).1 hp
      have e1 : p.1 = ((v, (fun d => t d.castSucc), s), (w, fun d => u d.castSucc)) :=
        congrArg Prod.fst hpz
      rw [e1] at h1 h2 h3
      refine ⟨(((v, t, s), (w, u)), ⟨PUnit.unit, f⟩),
        (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, ?_, h3, ?_⟩, rfl⟩
      · rw [mem_linkBox] at h2 ⊢
        intro d
        induction d using Fin.lastCases with
        | last => simpa using ht
        | cast d => simpa using h2 d
      · refine congrArg (TotalSpace.mk PUnit.unit) ?_
        ext d
        induction d using Fin.lastCases with
        | last => exact hlast (Fin.last (n + 1)) rfl
        | cast d =>
          have e2 := congrArg (fun q : StratumGraph (n + 1) 0 PUnit 0 => q.2.snd d) hpz
          have e3 : p.2.snd d = p.1.2.2 d := by rw [h4]; rfl
          rw [e1] at e3
          exact e2.symm.trans e3
    · rintro ⟨p, hp, hpz⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ p).1 hp
      have e1 : p.1 = ((v, t, s), (w, u)) := congrArg Prod.fst hpz
      have e2 : ∀ d, f d = p.2.snd d := fun d =>
        (congrArg (fun q : StratumGraph (n + 2) 0 PUnit 0 => q.2.snd d) hpz).symm
      have e3 : ∀ d, p.2.snd d = u d := fun d => by rw [h4, e1]; rfl
      rw [e1] at h1 h2 h3
      rw [mem_linkBox] at h2
      refine ⟨⟨(((v, (fun d => t d.castSucc), s), (w, fun d => u d.castSucc)),
          ⟨PUnit.unit, WithLp.toLp 2 fun d : Fin (n + 1) => f d.castSucc⟩),
        (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, (mem_linkBox n _).2 fun d => ?_, h3, ?_⟩,
        rfl⟩, by simpa using h2 (Fin.last (n + 1)), fun e he => ?_⟩
      · simpa using h2 d.castSucc
      · refine congrArg (TotalSpace.mk PUnit.unit) ?_
        ext d
        exact (e2 _).trans (e3 _)
      · obtain rfl : e = Fin.last (n + 1) := Fin.ext he
        exact (e2 _).trans (e3 _)
  have hlink : ∀ (i : Fin 1) (x : PUnit) (j : Fin ((i : ℕ) + 1)),
      (stabilisation (pointDatum n)).link i x j = (pointDatum (n + 1)).link i x j := by
    intro i x j
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
    exact Set.ext key
  have ext : ∀ (A : Fin 2 → Type) (f g : ∀ (i : Fin 1) (_ : A i.succ) (j : Fin ((i : ℕ) + 1)),
      Set (StratumGraph (n + 2) j (A (j.castLE (Nat.succ_le_succ i.isLt.le))) 0)) (a b ha hb),
      f = g → (⟨a, A, f, ha⟩ : SingularityDatum (n + 2) 1) = ⟨b, A, g, hb⟩ := by
    rintro A f g a b ha hb rfl
    rfl
  exact ext _ _ _ _ _ _ _ (funext fun i => funext fun x => funext fun j => hlink i x j)

/-- Every bordism of a datum is one of the stabilised datum with one more direction, with the
interval `(0, 1)` there: over every triple lies one with any time in `(0, 1)` and any component
in the new direction, and nothing lies over anything else. -/
theorem stabilisation_tuple (X : SingularityDatum n k) {l m : ℕ} {K : Fin (n + 1) → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d.castSucc) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.toShape.Graph j l)} (h : X.toShape.IsTuple I G) :
    (stabilisation X).toShape.IsTuple (prodIntervals (k := K) I) fun j β => {z |
      ((((z.1.1.1, fun d => z.1.1.2.1 d.castSucc, z.1.1.2.2),
          (z.1.2.1, fun d => z.1.2.2 d.castSucc)),
        ⟨z.2.proj, WithLp.toLp 2 fun e : Fin (n - j) => z.2.snd ⟨e, by omega⟩⟩) :
          X.toShape.Graph j l) ∈ G j β ∧
      z.1.1.2.1 (Fin.last n) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ e : Fin (n + 1 - j), (e : ℕ) = n - j → z.2.snd e = z.1.2.2 (Fin.last n)} :=
  SingularityShape.IsTuple.stabilise X.length_le h

end Stabilisation

/-! ### Completion -/

/-- **Completion.**  A datum of length `k < n` is the shorter datum of one of length `k + 1` with
no labels in the new codimension: the two are not distinguished. -/
theorem exists_completion {n k : ℕ} (hk : k + 1 ≤ n) (X : SingularityDatum n k) :
    ∃ Y : SingularityDatum n (k + 1), Y.below = X ∧ IsEmpty (Y.Label (Fin.last (k + 1))) := by
  obtain ⟨hk', L', F, hF⟩ := X
  suffices h : ∀ L : Fin (k + 2) → Type,
      (fun j : Fin (k + 1) => L (j.castLE (Nat.le_succ (k + 1)))) = L' →
      IsEmpty (L (Fin.last (k + 1))) →
      ∃ Y : SingularityDatum n (k + 1),
        Y.below = ⟨hk', L', F, hF⟩ ∧ IsEmpty (Y.Label (Fin.last (k + 1))) by
    refine h (Fin.lastCases Empty L') (funext fun j => Fin.lastCases_castSucc (i := j)) ?_
    rw [Fin.lastCases_last]
    exact inferInstanceAs (IsEmpty Empty)
  intro L hL hE
  subst hL
  suffices h : ∀ F' : ∀ (i : Fin (k + 1)) (_ : L i.succ) (j : Fin ((i : ℕ) + 1)),
        Set (StratumGraph n j (L (j.castLE (Nat.succ_le_succ i.isLt.le))) 0),
      (fun (i : Fin k) (x : L i.castSucc.succ) (j : Fin ((i : ℕ) + 1)) => F' i.castSucc x j) = F →
      ∃ Y : SingularityDatum n (k + 1),
        Y.below = ⟨hk', fun j => L (j.castLE (Nat.le_succ (k + 1))), F, hF⟩ ∧
          IsEmpty (Y.Label (Fin.last (k + 1))) by
    refine h (Fin.lastCases (fun x => (hE.false x).elim) fun i => F i) ?_
    funext i x j
    exact congrFun (congrFun (Fin.lastCases_castSucc (i := i)) x) j
  intro F' hF'
  subst hF'
  exact ⟨{ length_le := hk
           Label := L
           link := F'
           isLink := Fin.lastCases (fun x => (hE.false x).elim) fun i x => hF i x }, rfl, hE⟩

/-- **Extension.**  A datum of length `k`, a further set of labels and a closed manifold of the
datum at each of them of the codimension of their links make a datum of length `k + 1`; conversely
every datum of length `k + 1` is made of these, so the shorter one is what is left of it. -/
theorem exists_extension_iff {n k : ℕ} (hk : k + 1 ≤ n) (L : Fin (k + 2) → Type)
    (F : ∀ (i : Fin (k + 1)) (_ : L i.succ) (j : Fin ((i : ℕ) + 1)),
      Set (StratumGraph n j (L (j.castLE (Nat.succ_le_succ i.isLt.le))) 0)) :
    (∃ Y : SingularityDatum n (k + 1), Y.toShape = ⟨L, F⟩) ↔
      (∃ X : SingularityDatum n k, X.toShape =
          ⟨fun j => L (j.castLE (Nat.le_succ (k + 1))), fun i x j => F i.castSucc x j⟩) ∧
        ∀ x, SingularityShape.IsLink (⟨L, F⟩ : SingularityShape n (k + 1)) (Fin.last k) x := by
  constructor
  · rintro ⟨⟨hk', L', F', hF⟩, h⟩
    cases h
    exact ⟨⟨SingularityDatum.below ⟨hk', L', F', hF⟩, rfl⟩, hF _⟩
  · rintro ⟨⟨⟨hk', L', F', hF⟩, h⟩, hlast⟩
    cases h
    exact ⟨⟨hk, L, F, Fin.lastCases hlast fun i x => hF i x⟩, rfl⟩

/-! ### The framed case of the general data -/

/-- **The named case.**  A singularity datum with discrete spaces of labels and trivial bundles,
whose walls inside the links are the products in complementary coordinates, is the structured
datum of exactly one family of framed links.  The condition on the walls is a normalisation of the
embedding: a structured wall may be identified with the product by any fibrewise diffeomorphism,
a framed one is the product itself, as `SingularityShape.coneGraph` has it. -/
theorem existsUnique_framed {n k : ℕ} (hk : k ≤ n) (L : Fin (k + 1) → Type)
    (Y : StructuredShape n k)
    (hY : Y.bundle = fun j : Fin (k + 1) => StratumBundle.ofLabels (n - (j : ℕ)) (L j))
    (hl : ∀ i α, Y.IsLinkFibre i α) (hb : ∀ i, Y.IsLinkBundle i)
    (hw : ∀ i i' j, ∀ w ∈ Y.linkWall i i' j, w.2 = productPoint i i' w.1.1.2 w.1.2) :
    ∃! F : ∀ (i : Fin k) (_ : L i.succ) (j : Fin ((i : ℕ) + 1)),
        Set (StratumGraph n j (L (j.castLE (Nat.succ_le_succ i.isLt.le))) 0),
      ∃ h : ∀ i x, SingularityShape.IsLink (⟨L, F⟩ : SingularityShape n k) i x,
        SingularityDatum.toStructured ⟨hk, L, F, h⟩ =
          ({ length_le := hk, bundle := Y.bundle, link := Y.link, linkWall := Y.linkWall,
              isLink := hl,
             isLinkBundle := hb } : StructuredSingularityDatum n k) := by
  obtain ⟨B, link, linkWall⟩ := Y
  obtain rfl : B = fun j : Fin (k + 1) => StratumBundle.ofLabels (n - (j : ℕ)) (L j) := hY
  obtain ⟨F, ⟨hF, he⟩, hu⟩ := SingularityShape.existsUnique_toStructured_eq hk L link linkWall
    (fun i x => hl i (coordinateFrame _ x)) hw
  have h2 := eq_of_heq (Sigma.mk.inj he).2
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · unfold SingularityDatum.toStructured
    congr 1
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h2
  · rintro G ⟨hG, heG⟩
    exact hu G ⟨hG, (congrArg StructuredSingularityDatum.toStructuredShape heG :)⟩

/-- In length at most one there are no walls inside links: every datum with discrete spaces of
labels and trivial bundles is framed. -/
theorem existsUnique_framed_of_length_le_one {n k : ℕ} (hk : k ≤ n) (h1 : k ≤ 1)
    (L : Fin (k + 1) → Type) (Y : StructuredShape n k)
    (hY : Y.bundle = fun j : Fin (k + 1) => StratumBundle.ofLabels (n - (j : ℕ)) (L j))
    (hl : ∀ i α, Y.IsLinkFibre i α) (hb : ∀ i, Y.IsLinkBundle i) :
    ∃! F : ∀ (i : Fin k) (_ : L i.succ) (j : Fin ((i : ℕ) + 1)),
        Set (StratumGraph n j (L (j.castLE (Nat.succ_le_succ i.isLt.le))) 0),
      ∃ h : ∀ i x, SingularityShape.IsLink (⟨L, F⟩ : SingularityShape n k) i x,
        SingularityDatum.toStructured ⟨hk, L, F, h⟩ =
          ({ length_le := hk, bundle := Y.bundle, link := Y.link, linkWall := Y.linkWall,
              isLink := hl,
             isLinkBundle := hb } : StructuredSingularityDatum n k) :=
  existsUnique_framed hk L Y hY hl hb fun i i' => absurd i'.isLt (by have := i.isLt; omega)

/-- **The boundary of the named case.**  The general data, as in the examples with classifying
spaces, allow a connected space of labels with a twisted bundle: the circle with the Möbius line
is a datum of length zero in dimension one that is the datum of no framed one. -/
theorem exists_twisted_not_framed :
    ∃ Y : StructuredSingularityDatum 1 0,
      (¬ ∃ σ : (Y.bundle 0).Base → (Y.bundle 0).Total,
        Continuous σ ∧ ∀ z, (σ z).proj = z ∧ ‖(σ z).2‖ = 1) ∧
      ∀ X : SingularityDatum 1 0, X.toStructured ≠ Y := by
  let Y : StructuredSingularityDatum 1 0 :=
    { length_le := Nat.zero_le 1
      bundle := fun j => match j with
        | ⟨0, _⟩ => ({ Base := Circle, Fiber := MobiusLine } : StratumBundle 1)
      link := fun i => i.elim0
      linkWall := fun i => i.elim0
      isLink := fun i => i.elim0
      isLinkBundle := fun i => i.elim0 }
  refine ⟨Y, Mobius.not_exists_continuous_unit_section, fun X h => ?_⟩
  have hd : DiscreteTopology Circle :=
    (congrArg (fun Y : StructuredSingularityDatum 1 0 => DiscreteTopology (Y.bundle 0).Base) h).mp
      (inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label 0))))
  obtain ⟨z, hz⟩ : ∃ z : Circle, z ≠ 1 := ⟨Circle.exp Real.pi, fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp [Circle.coe_exp] at this
    norm_num at this⟩
  exact hz (PreconnectedSpace.constant (Y := Circle) inferInstance continuous_id)

end CobordismSingularities.DatumSanity

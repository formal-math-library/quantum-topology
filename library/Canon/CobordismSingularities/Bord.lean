import Canon.Bordism.Higher.ColouredBoundary
import Canon.CobordismSingularities.LoopMorphisms
import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.HigherCat.NUple
import Mathlib.Topology.Order.Lattice

/-!
# Bordisms with conical singularities

This file contains the geometry of framed bordisms with conical singularities, following
Definition 4.3.2 of Lurie, for discrete spaces of labels and trivial bundles of links.  A shape
of length `k` has, for every `j ≤ k`, a set of labels for the stratum of codimension `j`, and,
for every label `x` of a positive codimension `i`, a link: one graph for every stratum `j < i`.
A shape is a singularity datum when every link is a closed manifold of the shorter shape
(`IsLink`); this is a condition on the bordisms of the shape (`IsTuple.links`).

## The model

As in the model of Calaque and Scheimbauer, everything is embedded in `ℝ^∞ × ℝ^n`.  An open
neighbourhood of the cone points is removed and remembered by coordinates of `ℝ^∞`.

* In length `k` the coordinates `0, …, k - 1` of `ℝ^∞` are the radial coordinates: the coordinate
  `k - i` is the radial coordinate `r_i` of codimension `i`.  The coordinate `k + q` is the body
  coordinate `q`.
* The stratum of codimension `j` is a framed bordism of dimension `n - j` cut in `n` directions,
  with corners: it is the part where `r_i ≥ 0` for all `i > j` of its double, with the framing on
  this part (`IsStratum`).  Its coordinates other than these `r_i` and the body coordinates `q`
  with `2 ^ j ∣ q + 1` vanish (`stratumCoords`).
* The coordinates of a link of codimension `i` are those of length `i - 1`; `linkEmb` puts them
  among the coordinates of length `k` that are free at a cone point of codimension `i`.
* Where `r_i` is small, the stratum `j` is exactly the product of the stratum `i`, the stratum `j`
  of the link and the radial half-line (`SingularityShape.coneGraph`).  The times do not depend
  on the radial coordinate, so the cuts are compatible with the cone neighbourhood.

The link is recorded as a cylinder in the directions `i - 1, …, n - 1`.  Its direction `i - 1`
is the place of the radial direction: a tangent vector is sent by the framing to the value of the
link's framing at the vector whose component `i - 1` is the radial component and whose later
components are the frame of the stratum `i`.

## Main definitions

* `CobordismSingularities.SingularityShape n k`: labels and links, with no condition on them.
* `CobordismSingularities.SingularityShape.coneGraph`: the product with the cones on the links.
* `CobordismSingularities.SingularityShape.IsLink i x`: the link at `x` is one.
* `CobordismSingularities.SingularityShape.IsTuple`: the simplices of the bordisms.
* `CobordismSingularities.SingularityShape.bord X`: the `Γ`-object of these bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

/-- In length `k`, the position in `ℝ^∞` of the radial coordinate of codimension `i + 1`. -/
def radialCoord (k i : ℕ) : ℕ := k - (i + 1)

/-- Where a link of codimension `i + 1` puts its body coordinate `q`: if `q + 1 = 2 ^ i * a`
then at the coordinate `q'` with `q' + 1 = 2 ^ i * (2 * a - 1)`, and otherwise at `q`.  It
misses exactly the `q'` with `2 ^ (i + 1) ∣ q' + 1`. -/
def linkBody (i q : ℕ) : ℕ :=
  if 2 ^ i ∣ q + 1 then 2 ^ i * (2 * ((q + 1) / 2 ^ i) - 1) - 1 else q

/-- The map from the coordinates of length `i` to those of length `k`, for a link of codimension
`i + 1`: a radial coordinate goes to the one of the same codimension, and the body coordinates
move by `linkBody`. -/
def linkCoord (k i p : ℕ) : ℕ :=
  if p < i then p + (k - i) else k + linkBody i (p - i)

/-- The inclusion of the coordinates of a link of codimension `i + 1` into those of length `k`,
on sequences: the other coordinates are zero. -/
noncomputable def linkEmb (k i : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend (linkCoord k i) v 0

/-- In length `k`, the coordinates that the stratum of codimension `j` may use: the radial
coordinates of codimensions greater than `j`, and the body coordinates `q` with
`2 ^ j ∣ q + 1`. -/
def stratumCoords (k j : ℕ) : Set ℕ := {p | p < k - j ∨ (k ≤ p ∧ 2 ^ j ∣ p - k + 1)}

/-- The map of graph spaces that moves the coordinates of a link of codimension `i + 1` among
those of length `k` (`linkEmb`). -/
noncomputable def linkGraph (k i : ℕ) {n j l : ℕ} {L : Type} (z : StratumGraph n j L l) :
    StratumGraph n j L l :=
  (((linkEmb k i z.1.1.1, z.1.1.2), (linkEmb k i z.1.2.1, z.1.2.2)), z.2)

/-- The component in the box directions of the vectors of a link at which its framing is read:
`0` in the directions before `i`, the radial component `b` in the direction `i`, and the frame
`v` of the stratum in the later directions. -/
def linkDirection (n i : ℕ) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - (i + 1)))) : Fin n → ℝ :=
  fun d => if h : i < (d : ℕ) then v ⟨(d : ℕ) - (i + 1), by omega⟩ else
    if (d : ℕ) = i then b else 0

/-- Two constant intervals `[0, 1/4] ≤ [3/4, 1]`, the second repeated in higher levels. -/
noncomputable def endIntervals (k : ℕ) : IntSimplex k 0 where
  a j _ := if (j : ℕ) = 0 then 0 else 3 / 4
  b j _ := if (j : ℕ) = 0 then 1 / 4 else 1
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by split <;> norm_num
  a_mono i j h _ := by
    have h' : (i : ℕ) ≤ j := h
    split <;> split <;> first | omega | norm_num
  b_mono i j h _ := by
    have h' : (i : ℕ) ≤ j := h
    split <;> split <;> first | omega | norm_num

/-- The constant interval `[3/4, 1]`, repeated. -/
noncomputable def upperInterval (k : ℕ) : IntSimplex k 0 where
  a _ _ := 3 / 4
  b _ _ := 1
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := by norm_num
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The intervals of a link of codimension `i + 1`: `[0, 1/4] ≤ [3/4, 1]` in the `i` looped
directions, `[3/4, 1]` in the radial direction `i`, and `[0, 1]` afterwards. -/
noncomputable def linkIntervals (n i : ℕ) (d : Fin n) :
    IntSimplex (morphismIndex n i d).len 0 :=
  if (d : ℕ) < i then endIntervals _ else if (d : ℕ) = i then upperInterval _
    else IntSimplex.unitFamily _ 0

/-- Labels and links of length `k` in dimension `n`, the raw data of which the framed singularity
data are made: for every codimension `j ≤ k` a set of labels, and for every label of a positive
codimension `i + 1` a link, given by one graph for each of its strata `j ≤ i`.  The conditions on
the links are in `SingularityShape.IsLink`. -/
def SingularityShape (n k : ℕ) : Type 1 :=
  Σ Label : Fin (k + 1) → Type, ∀ (i : Fin k) (_ : Label i.succ) (j : Fin ((i : ℕ) + 1)),
    Set (StratumGraph n j (Label (j.castLE (Nat.succ_le_succ i.isLt.le))) 0)

namespace SingularityShape

variable {n k : ℕ} (X : SingularityShape n k)

/-- The labels of the strata of codimension `j`. -/
abbrev Label : Fin (k + 1) → Type := X.1

/-- The stratum `j` of the link at a label. -/
abbrev link (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1)) :
    Set (StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ i.isLt.le))) 0) :=
  X.2 i x j

/-- The shape of length `i ≤ k` of the strata of codimension at most `i`. -/
def truncate (i : ℕ) (hi : i ≤ k) : SingularityShape n i :=
  ⟨fun j => X.Label (j.castLE (Nat.succ_le_succ hi)), fun j x => X.link (j.castLE hi) x⟩

/-- The space of the graphs of the stratum of codimension `j`. -/
abbrev Graph (j : Fin (k + 1)) (l : ℕ) : Type := StratumGraph n j (X.Label j) l

/-- The stratum `j` of the product of a graph `G` of the stratum `i + 1` with the cones on the
links at its labels, the vertices removed.  A point is the sum of a point of `G`, a point of the
link at its label and a radial coordinate `a ≥ 0`, over the time and the parameter of the point
of `G`; a vector is the sum of vectors in the same way, with radial component `b`; and its image
under the framing is that of the vector of the link whose box component is
`linkDirection n i b v`, `v` being the image of the vector of `G` under the framing of `G`. -/
def coneGraph {l : ℕ} (i : Fin k) (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l)) :
    Set (X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) :=
  {z | ∃ zS ∈ G, ∃ zE ∈ X.link i zS.2.proj.ofTopology j, ∃ a b : ℝ, 0 ≤ a ∧
    z.1.1 = (Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2) ∧
    z.1.2 = (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + zS.1.2.1, zS.1.2.2) ∧
    zE.1.2.2 = linkDirection n i b zS.2.snd ∧ z.2 = zE.2}

variable {l l' m m' : ℕ}

/-- For a shape of length `k + 1`: the graphs of a bordism of length `k` moved off the new
hyperplane to radial coordinate `1`, with empty new stratum. -/
def shiftGraphs (X : SingularityShape n (k + 1))
    (G : ∀ j : Fin (k + 1), Fin m → Set ((X.truncate k (Nat.le_succ k)).Graph j l)) :
    ∀ j : Fin (k + 2), Fin m → Set (X.Graph j l) :=
  Fin.lastCases (fun _ => ∅) fun j β => GraphInf.shift 1 '' G j β

/-- The product with the cones commutes with restriction along maps of extended simplices. -/
theorem coneGraph_preimage (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l)) :
    X.coneGraph i j (GraphInf.map f ⁻¹' G) = GraphInf.map f ⁻¹' X.coneGraph i j G := by
  ext z
  constructor
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    exact ⟨GraphInf.map f zS, hS, zE, hE, a, b, ha, congrArg (TotalInf.map f) h1, h2, h3, h4⟩
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    have hx : z.1.1.1 = Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1.1 :=
      congrArg (fun y : TotalInf n l => y.1) h1
    have ht : (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) = zS.1.1.2 :=
      congrArg (fun y : TotalInf n l => y.2) h1
    refine ⟨(((zS.1.1.1, z.1.1.2), zS.1.2), zS.2), ?_, zE, hE, a, b, ha, Prod.ext hx rfl, h2,
      h3, h4⟩
    have : GraphInf.map f (((zS.1.1.1, z.1.1.2), zS.1.2), zS.2) = zS :=
      Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl
    exact this.symm ▸ hS

/-- The product with the cones commutes with cutting down in the times and the parameter. -/
theorem coneGraph_inter (B : Set ((Fin n → ℝ) × ExtSimplex l)) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l)) :
    X.coneGraph i j (G ∩ {z | z.1.1.2 ∈ B}) = X.coneGraph i j G ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨zS, ⟨hS, hB⟩, zE, hE, a, b, ha, h1, h⟩
    refine ⟨⟨zS, hS, zE, hE, a, b, ha, h1, h⟩, ?_⟩
    have ht : z.1.1.2 = zS.1.1.2 := by rw [h1]
    show z.1.1.2 ∈ B
    rw [ht]
    exact hB
  · rintro ⟨⟨zS, hS, zE, hE, a, b, ha, h1, h⟩, hB⟩
    refine ⟨zS, ⟨hS, ?_⟩, zE, hE, a, b, ha, h1, h⟩
    have ht : z.1.1.2 = zS.1.1.2 := by rw [h1]
    show zS.1.1.2 ∈ B
    rw [← ht]
    exact hB

/-- The product with the cones commutes with unions. -/
theorem coneGraph_iUnion {ι : Sort*} (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : ι → Set (X.Graph i.succ l)) :
    X.coneGraph i j (⋃ β, G β) = ⋃ β, X.coneGraph i j (G β) := by
  ext z
  simp only [coneGraph, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨zS, ⟨β, hS⟩, h⟩ => ⟨β, zS, hS, h⟩, fun ⟨β, zS, hS, h⟩ => ⟨zS, ⟨β, hS⟩, h⟩⟩

/-- The conditions at the cone points on graphs `G j β` over the intervals `I`: their points and
vectors use the coordinates `stratumCoords k j` alone, and near radial coordinate zero of a
codimension `i + 1 > j` they are exactly the product of `G (i + 1) β` with the cones on the
links. -/
def HasCones {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) : Prop :=
  (∀ j β, ∀ z ∈ G j β, ∀ p ∉ stratumCoords k (j : ℕ), z.1.1.1 p = 0 ∧ z.1.2.1 p = 0) ∧
  ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q) ∧
      ∀ z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
        z.1.1.1 (radialCoord k i) < ε z.1.1.2 →
          (z ∈ G (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
            z ∈ X.coneGraph i j (G i.succ β))

/-- The link at a label `x` of codimension `i + 1` is a closed manifold of dimension `i` with
singularities of the shape of length `i`, with a framing of rank `n`: its strata are framed
bordisms with corners over the intervals `linkIntervals n i`, with the cones on the links of the
smaller codimensions at the corners; their points and vectors have time `1/2` and `0` in the
directions before `i`; and they are invariant under translations in the other directions. -/
def IsLink (i : Fin k) (x : X.Label i.succ) : Prop :=
  ((∀ j : Fin ((i : ℕ) + 1), IsStratum (K := fun d => (morphismIndex n i d).len) ((i : ℕ) - (j : ℕ))
      (linkIntervals n i) fun _ : Fin 1 => X.link i x j) ∧
    (X.truncate i i.isLt.le).HasCones (K := fun d => (morphismIndex n i d).len) (m := 1)
      (linkIntervals n i) fun j _ => X.link i x j) ∧
    ∀ (j : Fin ((i : ℕ) + 1)), ∀ z ∈ X.link i x j,
      (∀ d : Fin n, (d : ℕ) < i → z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0) ∧
      ∀ t : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < i → t d = z.1.1.2.1 d) →
        ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n i) →
        ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) :
          X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0) ∈ X.link i x j

/-- Intervals `I` and graphs `G j β`, for every stratum `j` and every `β < m`, form an `m`-tuple of
disjoint manifolds with singularities of the datum `X`, in families over the extended `l`-simplex,
embedded in `ℝ^∞ × ℝ^n` and cut along `I`.  A manifold with singularities is given by the
resolution of its singularities in the sense of Baas: cut open along the singular strata, it is a
manifold with corners whose walls are products of a stratum with a link, and collapsing each wall
to its stratum gives it back.

* the `G j β` are disjoint framed manifolds of dimension `n - j` with labels in the `j`-th set,
  with corners where some `r_i`, `i > j`, vanishes (`IsStratum`);
* they are products with the cones at the corners (`HasCones`);
* the shape is a singularity datum: every link is a closed manifold of the shorter datum, and
  `k ≤ n`.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.99
See more: calaque-scheimbauer-infinity-n-cobordisms p.51
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: framed: X_k discrete, ζ_k trivial. CS 9.10 simplices of Bord^X, V any ℝ^r ⊂ ℝ^∞, m members, codim 0. Cut form of (v) (Baas; blow-up): corners doubled, walls = stratum × link, collapse gives M. Exact germ r<ε, slots: choices of collar, embedding. Links: cylinders at t=½. R=d/dr off vertex, before ζ. -/
structure IsTuple {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) : Prop where
  /-- Each stratum is a family of disjoint framed manifolds with corners. -/
  strata : ∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j)
  /-- At the corners the strata are products with the cones on the links. -/
  cones : X.HasCones I G
  /-- Every link is a closed manifold of the shorter datum. -/
  links : ∀ (i : Fin k) (x : X.Label i.succ), X.IsLink i x
  /-- The length is at most the dimension. -/
  length_le : k ≤ n

/-- A bordism of a datum is in particular made of strata that are products near the corners. -/
theorem IsTuple.strata_cones {X : SingularityShape n k} {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)} (h : X.IsTuple I G) :
    (∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j)) ∧ X.HasCones I G :=
  ⟨h.strata, h.cones⟩

/-- A link of a singularity datum is a bordism of the datum of the smaller length. -/
theorem IsLink.isTuple (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (i : Fin k) (x : X.Label i.succ) :
    (X.truncate i i.isLt.le).IsTuple (K := fun d => (morphismIndex n i d).len) (m := 1)
      (linkIntervals n i) (fun j _ => X.link i x j) :=
  ⟨(hX i x).1.1, (hX i x).1.2, fun i' x' => hX (i'.castLE i.isLt.le) x', i.isLt.le.trans hk⟩

/-- An `l`-simplex of level `K` of the `m`-tuples of disjoint bordisms of shape `X`: intervals
and the graphs of the strata. -/
def Tuple (m : ℕ) (K : Fin n → ℕ) (l : ℕ) : Type :=
  {p : (∀ d : Fin n, IntSimplex (K d) l) ×
      (∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) // X.IsTuple p.1 p.2}

namespace Tuple

variable {X} {K K' : Fin n → ℕ}

/-- The graphs of a tuple lie over the box of its intervals. -/
theorem subset_box (p : X.Tuple m K l) (j : Fin (k + 1)) (β : Fin m) :
    p.1.2 j β ⊆ {z | z.1.1.2 ∈ boxFamily p.1.1} :=
  (p.2.1 j).subset_box β

/-- The preimages of the graphs of a tuple under a map of extended simplices form a tuple. -/
theorem spatial_property (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    X.IsTuple (fun d => (p.1.1 d).spatial f) fun j β => GraphInf.map f ⁻¹' p.1.2 j β := by
  refine ⟨fun j => (p.2.1 j).spatial f, ⟨fun j β z hz => p.2.2.1 j β _ hz, fun i j β => ?_⟩,
    p.2.links, p.2.length_le⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i j β
    refine ⟨fun q => ε (q.1, ExtSimplex.map f q.2),
      hc.comp (continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp
        continuous_snd)).continuousOn fun q hq => hq,
      fun q hq => hpos _ hq, fun z hz => ?_⟩
    rw [X.coneGraph_preimage]
    exact hε (GraphInf.map f z) hz

/-- The spatial structure map. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) : X.Tuple m K l' :=
  ⟨(fun d => (p.1.1 d).spatial f, fun j β => GraphInf.map f ⁻¹' p.1.2 j β),
    spatial_property f p⟩

/-- The parts of the graphs of a tuple over selected intervals form a tuple. -/
theorem reindex_property (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.Tuple m K l) :
    X.IsTuple (fun d => (p.1.1 d).reindex (g d)) fun j β =>
      p.1.2 j β ∩ {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)} := by
  refine ⟨fun j => (p.2.1 j).reindex g, ⟨fun j β z hz => p.2.2.1 j β z hz.1, fun i j β => ?_⟩,
    p.2.links, p.2.length_le⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i j β
    refine ⟨ε, hc.mono (boxFamily_reindex_subset p.1.1 g),
      fun q hq => hpos q (boxFamily_reindex_subset p.1.1 g hq), fun z hz => ?_⟩
    rw [X.coneGraph_inter]
    exact and_congr_left fun _ => hε z hz

/-- The simplicial structure map. -/
def reindex (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.Tuple m K l) :
    X.Tuple m K' l :=
  ⟨(fun d => (p.1.1 d).reindex (g d),
      fun j β => p.1.2 j β ∩ {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)}),
    reindex_property g p⟩

/-- The unions of the graphs of a tuple over the fibres of a pointed map form a tuple. -/
theorem gamma_property (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    X.IsTuple p.1.1 fun j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.1.2 j β := by
  refine ⟨fun j => (p.2.1 j).gamma f, ⟨fun j b z hz => ?_, fun i j b => ?_⟩, p.2.links, p.2.length_le⟩
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
    exact p.2.2.1 j β z hz'
  · choose ε hc hpos hε using p.2.2.2 i j
    refine ⟨fun q => Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin m) =>
        o.elim 1 fun β => ε β q, ?_, fun q hq => ?_, fun z hz => ?_⟩
    · refine ContinuousOn.finset_inf'_apply _ fun o _ => ?_
      cases o with
      | none => exact continuousOn_const
      | some β => exact hc β
    · refine (Finset.lt_inf'_iff _).2 fun o _ => ?_
      cases o with
      | none => exact one_pos
      | some β => exact hpos β q hq
    · have hlt : ∀ β, z.1.1.1 (radialCoord k i) < ε β z.1.1.2 := fun β =>
        hz.trans_le (Finset.inf'_le (fun o : Option (Fin m) => o.elim 1 fun β => ε β z.1.1.2)
          (Finset.mem_univ (some β)))
      simp only [X.coneGraph_iUnion, Set.mem_iUnion]
      exact exists_congr fun β => exists_congr fun _ => hε β z (hlt β)

/-- The action of a pointed map: unions over its fibres, stratum by stratum. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) : X.Tuple m' K l :=
  ⟨(p.1.1, fun j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.1.2 j β), gamma_property f p⟩

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : X.Tuple m K l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun d => IntSimplex.spatial_id (p.1.1 d)) ?_)
  funext j β
  ext z
  change GraphInf.map id z ∈ p.1.2 j β ↔ z ∈ p.1.2 j β
  rw [GraphInf.map_id]

/-- The spatial structure map of a composite is the composite. -/
theorem spatial_comp {l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l'' + 1)) (p : X.Tuple m K l'') :
    p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Subtype.ext (Prod.ext (funext fun d => IntSimplex.spatial_comp f g (p.1.1 d)) ?_)
  funext j β
  ext z
  change GraphInf.map (g ∘ f) z ∈ p.1.2 j β ↔
    GraphInf.map g (GraphInf.map f z) ∈ p.1.2 j β
  rw [GraphInf.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : X.Tuple m K l) : p.reindex (fun _ => OrderHom.id) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j β
  ext z
  exact ⟨fun h => h.1, fun h => ⟨h, p.subset_box j β h⟩⟩

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {K'' : Fin n → ℕ} (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (h : ∀ d : Fin n, Fin (K'' d + 1) →o Fin (K' d + 1)) (p : X.Tuple m K l) :
    (p.reindex g).reindex h = p.reindex fun d => (g d).comp (h d) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j β
  ext z
  exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz =>
    ⟨⟨hz.1, boxFamily_reindex_subset (fun d => (p.1.1 d).reindex (g d)) h hz.2⟩, hz.2⟩⟩

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (l' + 1) → Fin (l + 1))
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.Tuple m K l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Subtype.ext (Prod.ext rfl rfl)

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (p : X.Tuple m K l) : p.gamma id = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j b
  ext z
  simp only [gamma, id, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨β, hβ, hz⟩ => Fin.succ_injective _ hβ ▸ hz, fun hz => ⟨b, rfl, hz⟩⟩

/-- The action of pointed maps is compatible with composition. -/
theorem gamma_comp {m'' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (m' + 1) → Fin (m'' + 1))
    (hg : g 0 = 0) (p : X.Tuple m K l) : p.gamma (g ∘ f) = (p.gamma f).gamma g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j b
  ext z
  simp only [gamma, Function.comp_apply, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hz⟩
    have hne : f β.succ ≠ 0 := by
      intro h0
      rw [h0, hg] at hβ
      exact (Fin.succ_ne_zero b).symm hβ
    obtain ⟨β', hβ'⟩ := Fin.exists_succ_eq.2 hne
    exact ⟨β', by rw [hβ']; exact hβ, β, hβ'.symm, hz⟩
  · rintro ⟨β', hβ', β, hβ, hz⟩
    exact ⟨β, by rw [hβ]; exact hβ', hz⟩

/-- The action of pointed maps commutes with the spatial structure maps. -/
theorem gamma_spatial (f : Fin (m + 1) → Fin (m' + 1)) (e : Fin (l' + 1) → Fin (l + 1))
    (p : X.Tuple m K l) : (p.spatial e).gamma f = (p.gamma f).spatial e := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j b
  ext z
  simp only [gamma, spatial, Set.mem_iUnion, Set.mem_preimage]

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (f : Fin (m + 1) → Fin (m' + 1))
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.Tuple m K l) :
    (p.reindex g).gamma f = (p.gamma f).reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j b
  ext z
  simp only [gamma, reindex, Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]

end Tuple

/-- The `n`-uple simplicial space of `m`-tuples of disjoint bordisms of shape `X`. -/
def tuples (m : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => X.Tuple m (fun d => (K.unop d).len) L.unop.len
      map := fun f => TypeCat.ofHom (Tuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact Tuple.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact Tuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (Tuple.reindex fun d => (g.unop d).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (Tuple.spatial_reindex f.unop.toOrderHom (fun d => (g.unop d).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact Tuple.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (Tuple.reindex_comp (fun d => (g.unop d).toOrderHom)
      (fun d => (h.unop d).toOrderHom) p).symm

/-- The `Γ`-object in `n`-uple simplicial spaces of bordisms with singularities of shape `X`: its
value at `⟨m⟩` consists of the `m`-tuples of disjoint bordisms, and a pointed map acts by unions
over its fibres. -/
def bord : HigherCat.SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := X.tuples m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (Tuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact Tuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact Tuple.gamma_reindex f.hom.toFun (fun d => (g.unop d).toOrderHom) p }
  map_id m := by
    ext K L p : 6
    exact Tuple.gamma_id p
  map_comp f g := by
    ext K L p : 6
    exact Tuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p

end SingularityShape

end CobordismSingularities

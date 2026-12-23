/-
Tests for surgery on graph claspers in closed 3-manifolds and for `Y_n`-equivalence.
-/
import Canon.Clasper.YSurgery
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Clasper.ClaspSurgery
import Canon.Lemmas.Clasper.ModelEmbedding
import Canon.Lemmas.Clasper.FlatYSurgery
import Canon.Lemmas.Clasper.HTree
import Canon.Clasper.Graph.Sanity
import Canon.Manifold.OrientedDiffeomorphic.Sanity
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Reverse
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.Clasper.YTreeCompare
import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.Clasper.TorusY.Surgery
import Canon.Lemmas.Clasper.SurgeryIndependence
import Canon.Lemmas.Clasper.SumSurgery

/-!
# Tests for allowable claspers, surgery on claspers, `Y_n`-surgery and `Y_n`-equivalence
-/

namespace Clasper.YSurgerySanity

open scoped Manifold ContDiff

section TubeSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {ι : Type*} {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}

/-- Example. Surgery along no solid torus at all does nothing: its results are the oriented
manifolds related to the given one by an orientation-preserving diffeomorphism. -/
theorem isTubeSurgery_fin_zero_iff (oM : Manifold.Orientation (𝓡 3) M)
    (κ : Fin 0 → ℝ × ℂ → M) (oN : Manifold.Orientation (𝓡 3) N) :
    IsTubeSurgery oM κ oN ↔ oM.Diffeomorphic oN :=
  isTubeSurgery_of_isEmpty_iff oM κ oN

/-- Property. The result of the surgery along given solid tori is unique: two results are
related by an orientation-preserving diffeomorphism.  In particular the order in which the
solid tori are listed and the gluing maps do not matter. -/
theorem isTubeSurgery_unique (h : IsTubeSurgery oM κ oN) (h' : IsTubeSurgery oM κ oN') :
    oN.Diffeomorphic oN' :=
  h.diffeomorphic h'

/-- Property. The result of the surgery depends only on the solid tori proper, the images of
the points `(t, w)` with `‖w‖ ≤ 1`, and not on the collars around them: two families of solid
tori which agree at these points have results related by an orientation-preserving
diffeomorphism. -/
theorem isTubeSurgery_unique_of_eqOn {κ' : ι → ℝ × ℂ → M} (h : IsTubeSurgery oM κ oN)
    (h' : IsTubeSurgery oM κ' oN') (heq : ∀ i t w, ‖w‖ ≤ 1 → κ i (t, w) = κ' i (t, w)) :
    oN.Diffeomorphic oN' :=
  h.diffeomorphic_of_eqOn h' fun i t w hw => heq i t w hw.le

/-- Property. The relation does not see the result beyond its class: given one result, the
results are exactly the oriented manifolds related to it by an orientation-preserving
diffeomorphism. -/
theorem isTubeSurgery_iff_diffeomorphic (h : IsTubeSurgery oM κ oN) :
    IsTubeSurgery oM κ oN' ↔ oN.Diffeomorphic oN' :=
  h.iff_diffeomorphic

/-- Property. The indexing of the solid tori does not matter. -/
theorem isTubeSurgery_comp_equiv_iff {ι' : Type*} (f : ι' ≃ ι) :
    IsTubeSurgery oM (fun j => κ (f j)) oN ↔ IsTubeSurgery oM κ oN :=
  isTubeSurgery_reindex_iff f

/-- Property. The maps along which a surgery is done are solid tori: they are smooth, they
preserve orientation, and two points have the same image only if they lie in the same solid
torus, have the same disc coordinate, and their circle coordinates differ by a multiple of
`2π`. -/
theorem isTubeSurgery_tube (h : IsTubeSurgery oM κ oN) :
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (κ i)) ∧
    (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oM (κ i)) ∧
    ∀ i j s t w w', κ i (s, w) = κ j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  ⟨h.contMDiff, h.preserves, fun _ _ _ _ _ _ hij => h.eq_of_apply_eq hij⟩

/-- Non-example. There is no surgery along a constant map: it is not a solid torus. -/
theorem not_isTubeSurgery_const (x : M) :
    ¬ IsTubeSurgery oM (fun _ : Fin 1 => fun _ : ℝ × ℂ => x) oN := fun h => by
  have h1 := (h.eq_of_apply_eq (i := 0) (j := 0) (s := 0) (t := 0) (w := 0) (w' := 1) rfl).2.1
  exact zero_ne_one h1

/-- Non-example. Solid tori that can be used for a surgery in an oriented manifold cannot be
used in the same manifold with the opposite orientation, unless there are none: they have to
be positively oriented. -/
theorem not_isTubeSurgery_neg [Nonempty ι] (h : IsTubeSurgery oM κ oN) :
    ¬ IsTubeSurgery (-oM) κ oN' :=
  h.not_neg

/-- Property. The result of a surgery along at least one solid torus is not empty. -/
theorem nonempty_of_isTubeSurgery [Nonempty ι] (h : IsTubeSurgery oM κ oN) : Nonempty N :=
  h.nonempty

/-- Example. Surgery along the untwisted standard solid torus around the great circle of the
3-sphere, framed by its parallel, has a result which is a closed oriented 3-manifold. -/
theorem exists_isTubeSurgery_unknot :
    ∃ P : BordismB.ClosedOrientedManifold 3, IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun i : Fin 1 => Knot.SphereTube.tube 0 i) P.orientation := by
  obtain ⟨P, hP⟩ := Manifold3.exists_closed_isOrientedDehnSurgery (BordismB.unitSphere 3)
    (Knot.SphereTube.tube 0) (fun i => Knot.SphereTube.preserves_sphereOrientation 0 i)
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  exact ⟨P, 1, Equiv.refl _, _, Knot.SphereTube.tube 0, fun _ => rfl, hP⟩

/-- Value. A manifold obtained from the 3-sphere by surgery along the untwisted standard solid
torus around the great circle, framed by its parallel, is homeomorphic to `S¹ × S²`: the surgery
is the zero surgery on the unknot. -/
theorem nonempty_homeomorph_of_isTubeSurgery_unknot
    (h : IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun i : Fin 1 => Knot.SphereTube.tube 0 i) oN) :
    Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ N) := by
  obtain ⟨P, hP⟩ := Manifold3.exists_closed_isOrientedDehnSurgery (BordismB.unitSphere 3)
    (Knot.SphereTube.tube 0) (fun i => Knot.SphereTube.preserves_sphereOrientation 0 i)
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  have hP' : IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun i : Fin 1 => Knot.SphereTube.tube 0 i) P.orientation :=
    ⟨1, Equiv.refl _, _, Knot.SphereTube.tube 0, fun _ => rfl, hP⟩
  obtain ⟨φ, -⟩ := hP'.diffeomorphic h
  obtain ⟨-, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := hP
  obtain ⟨ψ⟩ := Surgery.Unknot.isDehnSurgery_tube_zero.nonempty_homeomorph
    (Manifold3.SurgeryData.isDehnSurgery he.isEmbedding hgs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet
      hglue)
  exact ⟨ψ.trans φ.toHomeomorph⟩

/-- Non-example. Surgery along the untwisted standard solid torus around the great circle of
the 3-sphere does not give the 3-sphere back: a solid torus is framed by its parallel, which
becomes a meridian of the new solid torus, and not by its meridian. -/
theorem not_isTubeSurgery_unknot_sphere :
    ¬ IsTubeSurgery (Manifold.sphereOrientation 3) (fun i : Fin 1 => Knot.SphereTube.tube 0 i)
      (Manifold.sphereOrientation 3) := fun h =>
  (nonempty_homeomorph_of_isTubeSurgery_unknot h).elim fun e =>
    Surgery.Unknot.isEmpty_homeomorph_sphere_circle_prod_sphere.false e.symm

end TubeSurgery

section Allowable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Property. For a connected graph clasper the definition says what the source observes: the
clasper is allowable exactly when it has no disk-leaf and at least one node. -/
theorem isAllowable_iff_of_isConnected {G : GraphClasper o γ} (hc : IsConnected G.carrier) :
    G.IsAllowable ↔ G.numDiskLeaves = 0 ∧ 0 < G.numNodes :=
  GraphClasper.isAllowable_iff_of_isConnected hc

/-- Property (the degrees of the source). A connected allowable graph clasper in a Hausdorff
manifold has at least one node and at most two leaves more than nodes: its `A`-degree, the
number of nodes, is at least `1`, and its `S`-degree, half the result of subtracting the number of
leaves from the number of nodes, is at least `-1`. -/
theorem one_le_numNodes_and_numLeaves_le_of_isAllowable [T2Space M] {G : GraphClasper o γ}
    (h : G.IsAllowable) (hc : IsConnected G.carrier) :
    1 ≤ G.numNodes ∧ G.numLeaves ≤ G.numNodes + 2 :=
  ⟨h.numNodes_pos hc.nonempty, h.numLeaves_le hc⟩

/-- Property (the source's wording). A connected graph clasper without nodes in a Hausdorff
manifold is a basic clasper: it has one edge and two leaves or disk-leaves.  So a connected
graph clasper without disk-leaves is allowable exactly when it is not a basic clasper, two
leaves joined by one edge. -/
theorem isAllowable_iff_not_basic [T2Space M] {G : GraphClasper o γ}
    (hc : IsConnected G.carrier) :
    (G.numNodes = 0 → G.numLeaves + G.numDiskLeaves = 2 ∧ G.numEdges = 1) ∧
      (G.numDiskLeaves = 0 →
        (G.IsAllowable ↔ ¬ (G.numNodes = 0 ∧ G.numLeaves = 2 ∧ G.numEdges = 1))) := by
  refine ⟨G.numEdges_eq_one_of_numNodes_eq_zero hc, fun hd => ?_⟩
  rw [GraphClasper.isAllowable_iff_of_isConnected hc]
  constructor
  · rintro ⟨-, hn⟩ ⟨h0, -⟩
    omega
  · intro h
    refine ⟨hd, Nat.pos_of_ne_zero fun h0 => h ⟨h0, ?_⟩⟩
    have := G.numEdges_eq_one_of_numNodes_eq_zero hc h0
    omega

/-- Non-example. A graph clasper with a disk-leaf is not allowable. -/
theorem not_isAllowable_of_numDiskLeaves_pos {G : GraphClasper o γ} (h : 0 < G.numDiskLeaves) :
    ¬ G.IsAllowable :=
  GraphClasper.not_isAllowable_of_numDiskLeaves_pos h

/-- Non-example. A graph clasper without nodes whose surface is not empty is not allowable:
its components are basic claspers. -/
theorem not_isAllowable_of_numNodes_eq_zero {G : GraphClasper o γ} (h : G.numNodes = 0)
    (hne : G.carrier.Nonempty) : ¬ G.IsAllowable :=
  GraphClasper.not_isAllowable_of_numNodes_eq_zero h hne

/-- Non-example (the condition is on every component). The split Y-clasper in `ℝ × ℂ`, a
Y-clasper together with a basic clasper far from it, has a node and no disk-leaf, but it is not
allowable: its second component, two leaves joined by an edge, is a basic clasper and contains
no node. -/
theorem not_isAllowable_splitY :
    splitY.numDiskLeaves = 0 ∧ 0 < splitY.numNodes ∧ splitY.carrier.Nonempty ∧
      ¬ splitY.IsAllowable :=
  ⟨rfl, Nat.one_pos, ⟨_, splitY_mem_carrier⟩, GraphClasper.not_isAllowable_splitY⟩

/-- Property. Allowable graph claspers, used for 3-manifolds, and admissible graph claspers,
used for links, are different things: an allowable graph clasper with non-empty surface is not
admissible. -/
theorem not_isAdmissible_of_isAllowable {G : GraphClasper o γ} (h : G.IsAllowable)
    (hne : G.carrier.Nonempty) : ¬ G.IsAdmissible :=
  h.not_isAdmissible hne

/-- Example (degenerate). The empty graph clasper is allowable, the condition on the components
being void; it is not connected, so it is not used for a `Y_n`-surgery. -/
theorem isAllowable_empty_and_not_isConnected (o : Manifold.Orientation I M) (γ : Set M) :
    (GraphClasper.empty o γ).IsAllowable ∧ ¬ IsConnected (GraphClasper.empty o γ).carrier := by
  refine ⟨GraphClasper.isAllowable_empty o γ, fun h => ?_⟩
  rw [GraphClasper.carrier_empty] at h
  exact Set.not_nonempty_empty h.nonempty

/-- Example (degenerate). In the 3-sphere the graph clasper without constituents is
allowable. -/
theorem isAllowable_empty_sphere :
    (GraphClasper.empty (Manifold.sphereOrientation 3) ∅).IsAllowable :=
  GraphClasper.isAllowable_empty _ _

/-- Example. The Y-clasper in the 3-sphere, which has one node, three leaves, three edges and
no disk-leaf, is connected and allowable. -/
theorem isAllowable_sphereY :
    sphereY.IsAllowable ∧ IsConnected sphereY.carrier ∧ sphereY.numNodes = 1 ∧
      sphereY.numLeaves = 3 ∧ sphereY.numEdges = 3 ∧ sphereY.numDiskLeaves = 0 :=
  ⟨Clasper.isAllowable_sphereY, isConnected_sphereY_carrier, rfl, rfl, rfl, rfl⟩

end Allowable

section SurgeryResult

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {oM : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}

/-- Example (degenerate). Surgery on the empty graph clasper does nothing: its results are the
oriented manifolds related to the given one by an orientation-preserving diffeomorphism. -/
theorem isSurgeryResult_empty_iff (oM : Manifold.Orientation (𝓡 3) M) (γ : Set M)
    (oN : Manifold.Orientation (𝓡 3) N) :
    (GraphClasper.empty oM γ).IsSurgeryResult oN ↔ oM.Diffeomorphic oN :=
  GraphClasper.isSurgeryResult_empty_iff oM γ oN

/-- Non-example (the coefficient of the surgery). A manifold obtained from the 3-sphere by
surgery along the untwisted standard solid torus around the great circle, the operation that is
applied to the solid tori of a clasper, is not a result of surgery on the graph clasper without
constituents in the 3-sphere, whose results are the copies of the 3-sphere.  The solid torus is
reglued so that its parallel, and not its meridian, bounds a disc, and the 3-sphere becomes
`S¹ × S²`. -/
theorem not_isSurgeryResult_empty_of_isTubeSurgery_unknot
    (h : IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun i : Fin 1 => Knot.SphereTube.tube 0 i) oN) :
    ¬ (GraphClasper.empty (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).IsSurgeryResult oN := fun hres =>
  ((GraphClasper.isSurgeryResult_empty_iff _ _ _).1 hres).elim fun f hf =>
    not_isTubeSurgery_unknot_sphere (h.congr_right ⟨f.symm, hf.diffeomorph_symm⟩)

/-- Non-example (the framing). The 3-sphere is a result of surgery on the graph clasper without
constituents in itself, and not of the surgery along the untwisted solid torus around the great
circle, the coefficient of the components of a clasper being `0`, not `1`. -/
theorem isSurgeryResult_empty_sphere_and_not_isTubeSurgery :
    ¬ IsTubeSurgery (Manifold.sphereOrientation 3) (fun i : Fin 1 => Knot.SphereTube.tube 0 i)
        (Manifold.sphereOrientation 3) ∧
      (GraphClasper.empty (Manifold.sphereOrientation 3)
        (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).IsSurgeryResult
          (Manifold.sphereOrientation 3) :=
  ⟨not_isTubeSurgery_unknot_sphere, (GraphClasper.isSurgeryResult_empty_iff _ _ _).2
    (Manifold.Orientation.Diffeomorphic.refl _)⟩

/-- Property. The results of surgery on a graph clasper are closed under orientation-preserving
diffeomorphism. -/
theorem isSurgeryResult_of_diffeomorphic {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN)
    (hN : oN.Diffeomorphic oN') : G.IsSurgeryResult oN' :=
  h.congr_right hN

/-- Property. The result of surgery on a graph clasper with a node is not empty. -/
theorem nonempty_of_isSurgeryResult {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN)
    (hn : 0 < G.numNodes) : Nonempty N :=
  h.nonempty hn

/-- Example. Every graph clasper in a closed oriented 3-manifold has a surgery result which is
a closed oriented 3-manifold. -/
theorem exists_isSurgeryResult (M : BordismB.ClosedOrientedManifold 3) {γ : Set M.carrier}
    (G : GraphClasper M.orientation γ) :
    ∃ N : BordismB.ClosedOrientedManifold 3, G.IsSurgeryResult N.orientation :=
  G.exists_isSurgeryResult M

/-- Property. A result of surgery on a graph clasper is Hausdorff, and compact if the manifold
is: surgery on a clasper in a closed 3-manifold gives closed 3-manifolds. -/
theorem t2Space_and_compactSpace_of_isSurgeryResult {G : GraphClasper oM γ}
    (h : G.IsSurgeryResult oN) : T2Space N ∧ (CompactSpace M → CompactSpace N) :=
  h.t2Space_and_compactSpace

/-- Property. A result of surgery on a graph clasper is the result of the surgery along some
system of solid tori of the clasper; and the results of the surgery along that system are
exactly the oriented manifolds related to it by an orientation-preserving diffeomorphism. -/
theorem exists_tube_forall_iff_of_isSurgeryResult {G : GraphClasper oM γ}
    (h : G.IsSurgeryResult oN) :
    ∃ (U : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M), G.IsSurgeryTube U κ ∧
      ∀ oN' : Manifold.Orientation (𝓡 3) N', IsTubeSurgery oM κ oN' ↔ oN.Diffeomorphic oN' :=
  h.exists_tube_forall_iff

/-- Property (locality). A result `N` of surgery on a graph clasper `G` contains a copy of the
complement of the components of the framed link of `G`, the image of an open embedding `f`, and
is the union of this copy and of new solid tori `ν x`, one for each component, whose cores are
not in the copy.  Off the cores, the solid torus around each component is carried by `f` onto
the new solid torus with the two angular coordinates exchanged; so the parallel
`t ↦ κ x (t, r)` of the component, its framing curve, becomes the meridian
`t ↦ ν x (0, r e^{it})` of the new solid torus, which bounds a disc in `N`. -/
theorem exists_regluing_of_isSurgeryResult {G : GraphClasper oM γ}
    (h : G.IsSurgeryResult oN) :
    ∃ (U : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M)
      (f : ↥(GraphClasper.tubeCores κ)ᶜ → N) (ν : Fin G.numEdges × Bool → ℝ × ℂ → N),
      G.IsSurgeryTube U κ ∧ Topology.IsOpenEmbedding f ∧
      (∀ x, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ν x)) ∧
      (∀ x s, ν x (s, 0) ∉ Set.range f) ∧ (Set.range f ∪ ⋃ x, Set.range (ν x)) = Set.univ ∧
      (∀ x (t : ℝ) (w : ℂ), w ≠ 0 → κ x (t, w) ∉ GraphClasper.tubeCores κ) ∧
      ∀ (x : Fin G.numEdges × Bool) (t φ r : ℝ) (_ : 0 < r)
        (hm : κ x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
          (GraphClasper.tubeCores κ)ᶜ),
        f ⟨_, hm⟩ = ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
  h.exists_regluing

/-- Property. Surgery on a graph clasper neither joins nor separates pieces of the manifold: the
result is connected exactly when the manifold is. -/
theorem connectedSpace_iff_of_isSurgeryResult {G : GraphClasper oM γ}
    (h : G.IsSurgeryResult oN) : ConnectedSpace M ↔ ConnectedSpace N :=
  h.connectedSpace_iff

/-- Property (the first homology). Surgery on a connected allowable graph clasper in a
path-connected 3-manifold does not change whether the first homology is trivial: the
abelianised fundamental groups of the manifold and of the result are both trivial or both
non-trivial.  In the framed link of the clasper the components at a node are pairwise unlinked
and have the framing `0`, and the two components of an edge are clasped; so the homomorphisms to
a commutative group that kill the meridians and those that kill the parallels are trivial
together. -/
theorem subsingleton_abelianization_iff_of_isSurgeryResult [PathConnectedSpace M]
    {G : GraphClasper oM γ} (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    (h : G.IsSurgeryResult oN) (x : M) (y : N) :
    Subsingleton (Abelianization (FundamentalGroup M x)) ↔
      Subsingleton (Abelianization (FundamentalGroup N y)) :=
  h.subsingleton_abelianization_iff hc ha x y

/-- Property (the link which replaces the clasper: the source's replacement of nodes and edges).
A result of surgery on a graph clasper is obtained by surgery along the parallels of a tube `T`
around a link with two components for each edge, of which three belong to each node.  The
component `node x` at a slot `x` of a node has a winding number `I` on the complement of the
link: it is `1` on its own meridian and `0` on the other meridians; it is `0` on its own parallel
and on the parallels of the other components at the nodes which are not on its edge, so these
are unlinked from it and it is framed by `0`; and it is `±1` on the parallel of the component at
the other end of its edge, to which it is clasped, and `0` on all other parallels. -/
theorem exists_clasped_link_of_isSurgeryResult {G : GraphClasper oM γ}
    (h : G.IsSurgeryResult oN) :
    ∃ (c : ℕ) (e : Fin c ≃ Fin G.numEdges × Bool) (L : Knot.Link (𝓡 3) M c) (T : Knot.Tube L)
      (node : Fin G.numNodes × Fin 3 ↪ Fin G.numEdges × Bool) (sign : Fin G.numEdges → ℤˣ),
      c = 2 * G.numEdges ∧ Manifold3.IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN ∧
      ∀ (x : Fin G.numNodes × Fin 3) (b : L.complementOf Finset.univ),
        ∃ I : FundamentalGroup (L.complementOf Finset.univ) b →* Multiplicative ℤ,
          ∀ (g : FundamentalGroup (L.complementOf Finset.univ) b)
            (l : C(Circle, L.complementOf Finset.univ)),
            FundamentalGroup.RepresentsLoop g l → ∀ j : Fin c,
            ((∀ z : Circle, (l z : M) = T j (0, z)) →
              I g = Multiplicative.ofAdd (if e j = node x then (1 : ℤ) else 0)) ∧
            ((∀ z : Circle, (l z : M) = T j ((z : ℂ).arg, 1)) →
              I g = Multiplicative.ofAdd
                (if e j = ((node x).1, !(node x).2) then ((sign (node x).1 : ℤˣ) : ℤ) else 0)) := by
  obtain ⟨U, κ, ⟨ends, twist, χ, hat, -, hκ⟩, c, e, L, T, hTκ, hs⟩ := h
  refine ⟨c, e, L, T, ⟨fun x => ends (Sum.inr (Sum.inr x)),
    fun x y hxy => Sum.inr_injective (Sum.inr_injective (ends.injective hxy))⟩,
    fun a => if twist a then 1 else -1, by simpa [mul_comm] using Fintype.card_congr e, hs,
    fun x b => ?_⟩
  obtain ⟨I, hI⟩ := hat.exists_winding_hom T e
    (fun j y t w hj hw => by rw [hTκ j, hj]; exact hκ y t w hw) x.1 x.2 b
  refine ⟨I, fun g l hg j => ⟨(hI g l hg j).1, fun hl => ?_⟩⟩
  rw [(hI g l hg j).2 hl]
  refine congrArg Multiplicative.ofAdd (if_congr Iff.rfl ?_ rfl)
  show _ = ((if twist (ends (Sum.inr (Sum.inr x))).1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ)
  split_ifs <;> simp

/-- Property. Surgery on a connected allowable graph clasper in a closed 3-manifold leads from
an integral homology sphere to an integral homology sphere, and back. -/
theorem isIntegralHomologySphere_iff_of_isSurgeryResult [CompactSpace M]
    {G : GraphClasper oM γ} (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    (h : G.IsSurgeryResult oN) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N :=
  h.isIntegralHomologySphere_iff hc ha

/-- Non-example (the first homology). The manifold `S¹ × S²`, obtained from the 3-sphere by
surgery along the untwisted standard solid torus around the great circle, is not a result of
surgery on any connected allowable graph clasper in the 3-sphere: such a surgery keeps the
first homology trivial, and the first homology of `S¹ × S²` is infinite cyclic. -/
theorem not_isSurgeryResult_of_isTubeSurgery_unknot
    {γ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {G : GraphClasper (Manifold.sphereOrientation 3) γ} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable)
    (h : IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun i : Fin 1 => Knot.SphereTube.tube 0 i) oN) : ¬ G.IsSurgeryResult oN := fun hr => by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isTubeSurgery_unknot h
  have hS : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (1, ⟨EuclideanSpace.single 0 1, by simp⟩)
  exact FundamentalGroup.not_subsingleton_abelianization_circle_prod p.1 p.2
    ((FundamentalGroup.subsingleton_abelianization_iff_of_homeomorph e p).2
      ((hr.subsingleton_abelianization_iff hc ha x (e p)).1
        (FundamentalGroup.subsingleton_abelianization_of_simplyConnectedSpace x)))

/-- Non-example. In particular `S¹ × S²` is not a result of surgery on the Y-clasper in the
3-sphere, whose framed link is made of three Hopf links clasped to Borromean rings. -/
theorem not_isSurgeryResult_sphereY_of_isTubeSurgery_unknot
    (h : IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun i : Fin 1 => Knot.SphereTube.tube 0 i) oN) : ¬ sphereY.IsSurgeryResult oN :=
  not_isSurgeryResult_of_isTubeSurgery_unknot isConnected_sphereY_carrier
    Clasper.isAllowable_sphereY h

/-- Property (tame claspers). If a map `f : M → M` realises surgery on the graph clasper `G`
inside `M` (`GraphClasper.IsSurgeryMap`: the identity outside a compact part of a neighbourhood
of `G`, an embedding of the complement of the framed link, with new solid tori in which the
parallels of the components are meridians), then `(M, oM)` itself is a result of surgery on
`G`: the surgery of a tame clasper gives the manifold back. -/
theorem isSurgeryResult_of_isSurgeryMap {G : GraphClasper oM γ} {f : M → M}
    (hf : G.IsSurgeryMap f) : G.IsSurgeryResult oM :=
  hf.isSurgeryResult

/-- Property (tameness is local). Let `f` realise surgery on the graph clasper `G` inside a
manifold `M₀`, and let `j` embed `M₀` in the oriented 3-manifold `(M, oM)`, smoothly and
preserving orientation.  Then `(M, oM)` itself is a result of surgery on the image of `G` under
`j`: a clasper which is tame in a piece of a 3-manifold leaves the 3-manifold unchanged. -/
theorem isSurgeryResult_map_of_isSurgeryMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace E M₀] [IsManifold 𝓘(ℝ, E) 1 M₀] {o₀ : Manifold.Orientation 𝓘(ℝ, E) M₀}
    {γ₀ : Set M₀} {G : GraphClasper o₀ γ₀} {f : M₀ → M₀} (hf : G.IsSurgeryMap f) {j : M₀ → M}
    (hj : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (hor : o₀.Preserves oM j) (hint : ∀ x, j x ∈ (𝓡 3).interior M)
    (hγ : ∀ x, j x ∈ γ ↔ x ∈ γ₀) :
    (G.map oM γ j hj hinj hor hint hγ).IsSurgeryResult oM :=
  hf.isSurgeryResult_map hj hinj hor hint hγ

/-- Property (a leaf which bounds a disc: the source's Proposition 2.2 in its simplest case, in
every 3-manifold).  Every point of an oriented 3-manifold without boundary lies on a connected
graph clasper with one edge, which joins two disk-leaves, such that the manifold itself is a
result of surgery on it.  The clasper is the image, under an orientation-preserving embedding of
`ℝ × ℂ`, of two discs joined by the standard band; the two components of its framed link are
clasped once, each with the framing of its disc, and the surgery map is the exchange of the two
solid tori of the Hopf link. -/
theorem exists_isSurgeryResult_self (oM : Manifold.Orientation (𝓡 3) M) (x₀ : M) :
    ∃ G : GraphClasper oM (∅ : Set M),
      G.numEdges = 1 ∧ G.numDiskLeaves = 2 ∧ G.numLeaves = 0 ∧ G.numNodes = 0 ∧
        IsConnected G.carrier ∧ x₀ ∈ G.carrier ∧ G.IsSurgeryResult oM := by
  have hemp : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ (∅ : Set (ℝ × ℂ)) ↔ p.2 ∈ F :=
    fun _ => ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp⟩
  obtain ⟨f, ν, hsupp, h⟩ := exists_hopfClasp_surgeryMap
  have hSM : (edgeTree ∅ hemp).IsSurgeryMap f :=
    .of_isTubeRegluing (isSurgeryTube_edgeTree ∅ hemp) ⟨hsupp, isTubeRegluing_of_t2 h⟩
  obtain ⟨j, hj, hinj, hor, hj0⟩ := exists_modelEmbedding oM x₀
  have hint : ∀ x, j x ∈ (𝓡 3).interior M := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hor' : stdOr.Preserves oM j := hor
  refine ⟨(edgeTree ∅ hemp).map oM ∅ j hj hinj hor' hint (fun _ => Iff.rfl),
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [GraphClasper.carrier_map]
    exact (isConnected_edgeTree_carrier ∅ hemp).image _ hj.continuous.continuousOn
  · rw [GraphClasper.carrier_map, edgeTree_carrier]
    exact ⟨0, Or.inl (Or.inl zero_mem_stdDisc), hj0⟩
  · exact hSM.isSurgeryResult_map hj hinj hor' hint (fun _ => Iff.rfl)

/-- Example. The 3-sphere contains a connected graph clasper with one edge, which joins two
disk-leaves, such that the 3-sphere itself is a result of surgery on it. -/
theorem exists_isSurgeryResult_unitSphere :
    ∃ G : GraphClasper (BordismB.unitSphere 3).orientation
        (∅ : Set (BordismB.unitSphere 3).carrier),
      G.numEdges = 1 ∧ G.numDiskLeaves = 2 ∧ G.numLeaves = 0 ∧ G.numNodes = 0 ∧
        IsConnected G.carrier ∧ G.IsSurgeryResult (BordismB.unitSphere 3).orientation := by
  obtain ⟨G, h1, h2, h3, h4, h5, -, h7⟩ :=
    exists_isSurgeryResult_self (Manifold.sphereOrientation 3) (modelToSphere 0)
  exact ⟨G, h1, h2, h3, h4, h5, h7⟩

/-- Example (a surgery on a clasper with a node, computed: the source's Proposition 3.3 for a
Y-clasper whose leaves bound disjoint discs).  The 3-sphere itself is a result of surgery on the
Y-clasper `sphereY` of the 3-sphere, which has one node, three edges and three leaves, unknotted
and unlinked.  Of the six components of its framed link, the three at the node form Borromean
rings and each is clasped once with the component around one leaf; the surgery along the three
clasped pairs is realised by a map of the sphere which moves only points near the components at
the node and near the discs of the leaves. -/
theorem isSurgeryResult_sphereY : sphereY.IsSurgeryResult (Manifold.sphereOrientation 3) :=
  Clasper.isSurgeryResult_sphereY

/-- Property. Along some system of solid tori of the Y-clasper of the 3-sphere, the results of
the surgery are exactly the oriented 3-manifolds related to the 3-sphere by an
orientation-preserving diffeomorphism. -/
theorem exists_tube_sphereY_forall_iff :
    ∃ (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (κ : Fin sphereY.numEdges × Bool → ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      sphereY.IsSurgeryTube U κ ∧ ∀ oN' : Manifold.Orientation (𝓡 3) N',
        IsTubeSurgery (Manifold.sphereOrientation 3) κ oN' ↔
          (Manifold.sphereOrientation 3).Diffeomorphic oN' :=
  Clasper.isSurgeryResult_sphereY.exists_tube_forall_iff

/-- Property (a Y-clasper whose leaves bound disjoint discs, in every 3-manifold).  The image of
the flat Y-clasper under an orientation-preserving embedding `j` of the model space `ℝ × ℂ` in
an oriented 3-manifold `(M, oM)` has `(M, oM)` itself as a surgery result, for every set `γ`
which the clasper misses. -/
theorem isSurgeryResult_map_flatY {γ₀ : Set (ℝ × ℂ)}
    {hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ₀}
    {hn : ∀ p ∈ nodeDomain, p ∉ γ₀} {j : ℝ × ℂ → M}
    (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (hor : stdOr.Preserves oM j) (hint : ∀ x, j x ∈ (𝓡 3).interior M)
    (hγ : ∀ x, j x ∈ γ ↔ x ∈ γ₀) :
    ((flatY γ₀ hl hn).map oM γ j hj hinj hor hint hγ).IsSurgeryResult oM :=
  Clasper.isSurgeryResult_map_flatY hj hinj hor hint hγ

/-- Example (a clasper with two nodes).  The H-tree is a connected graph clasper with two nodes,
four leaves, five edges and no disk-leaf; its image under an orientation-preserving embedding
`j` of the model space `ℝ × ℂ` in an oriented 3-manifold `(M, oM)` has `(M, oM)` itself as a
surgery result: its leaves bound disjoint discs. -/
theorem isSurgeryResult_map_hTree {j : ℝ × ℂ → M}
    (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (hor : stdOr.Preserves oM j) (hint : ∀ x, j x ∈ (𝓡 3).interior M)
    (hγ : ∀ x, j x ∈ γ ↔ x ∈ (∅ : Set (ℝ × ℂ))) :
    (hTree.numNodes = 2 ∧ hTree.numLeaves = 4 ∧ hTree.numEdges = 5 ∧
      hTree.numDiskLeaves = 0 ∧ IsConnected hTree.carrier) ∧
      (hTree.map oM γ j hj hinj hor hint hγ).IsSurgeryResult oM :=
  ⟨⟨rfl, rfl, rfl, rfl, isConnected_hTree_carrier⟩,
    Clasper.isSurgeryResult_map_hTree hj hinj hor hint hγ⟩

/-- Example (the source's Proposition 3.3 for a strict tree clasper with a node, in every
3-manifold).  Every point of an oriented 3-manifold without boundary lies on a strict tree
clasper with one node, three edges and three disk-leaves such that the manifold itself is a
result of surgery on it.  The clasper is the image, under an orientation-preserving embedding
of `ℝ × ℂ`, of the standard disc with its three bands and a disc at the far end of each band;
each of the three clasped pairs of components of its framed link has a component which bounds
a disk-leaf, and the surgery map exchanges the two solid tori of each pair. -/
theorem exists_isTree_isStrict_isSurgeryResult_self (oM : Manifold.Orientation (𝓡 3) M)
    (x₀ : M) :
    ∃ G : GraphClasper oM (∅ : Set M),
      G.IsTree ∧ G.IsStrict ∧ G.numNodes = 1 ∧ G.numEdges = 3 ∧ G.numDiskLeaves = 3 ∧
        x₀ ∈ G.carrier ∧ G.IsSurgeryResult oM := by
  have hn : ∀ p ∈ nodeDomain, p ∉ (∅ : Set (ℝ × ℂ)) := fun _ _ h => h
  have hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ (∅ : Set (ℝ × ℂ)) ↔ p.2 ∈ F :=
    fun _ => ⟨∅, by simp, by simp⟩
  obtain ⟨f, hf, -⟩ := exists_isSurgeryMap_yTree ∅ hn hd
  obtain ⟨hT, hS, h1, h2, h3⟩ := isTree_yTree (γ := ∅) (hn := hn) (hd := hd)
  obtain ⟨j, hj, hinj, hor, hj0⟩ := exists_modelEmbedding oM x₀
  have hint : ∀ x, j x ∈ (𝓡 3).interior M := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hγ : ∀ x, j x ∈ (∅ : Set M) ↔ x ∈ (∅ : Set (ℝ × ℂ)) := fun _ => Iff.rfl
  have hemb : Topology.IsEmbedding j :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hj.continuous hinj
      (Manifold.isOpenMap_of_bijective_mfderiv (hj.of_le (by simp)) fun x =>
        Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor x))).isEmbedding
  refine ⟨(yTree ∅ hn hd).map oM ∅ j hj hinj hor hint hγ,
    hT.map hj hinj hor hint hγ hemb, hS.map hj hinj hor hint hγ,
    h1, h2, h3, ?_, hf.isSurgeryResult_map hj hinj hor hint hγ⟩
  rw [GraphClasper.carrier_map]
  refine ⟨0, Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩)), hj0⟩
  rw [yTree_node]
  exact zero_mem_stdDisc

/-- Property (independence of the solid tori over one atlas).  Let `χ` be an atlas of star
charts of the graph clasper `G`, with the incidences `ends`.  Every system of solid tori which
is prescribed by `χ`, as in the definition of a system of solid tori of a clasper, gives results
of surgery on `G`, and two such systems `κ` and `κ'` give the same results: these are related by
an orientation-preserving diffeomorphism.  So a result of surgery on a graph clasper depends at
most on the atlas of star charts, not on the solid tori chosen around the framed link. -/
theorem isSurgeryResult_and_diffeomorphic_of_isAtlas {G : GraphClasper oM γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hχ : IsAtlas oM γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {κ κ' : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hκ' : ∀ x t w, ‖w‖ ≤ 1 →
      κ' (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (h : IsTubeSurgery oM κ oN) (h' : IsTubeSurgery oM κ' oN') :
    G.IsSurgeryResult oN ∧ G.IsSurgeryResult oN' ∧ oN.Diffeomorphic oN' :=
  ⟨⟨_, κ, ⟨ends, twist, χ, hχ, rfl, hκ⟩, h⟩, ⟨_, κ', ⟨ends, twist, χ, hχ, rfl, hκ'⟩, h'⟩,
    h.diffeomorphic_of_eqOn h' fun y t w hw => by
      have h1 := hκ (ends.symm y) t w hw.le
      have h2 := hκ' (ends.symm y) t w hw.le
      rw [Equiv.apply_symm_apply] at h1 h2
      rw [h1, h2]⟩

/-- Property (independence of the solid tori; the source's Proposition 2.2 for two leaves which
bound discs).  Let `G` be a graph clasper without leaves and without nodes which has exactly
one edge: two disk-leaves joined by an edge.  Then the results of surgery on `G` are exactly
the oriented manifolds related to `(M, oM)` by an orientation-preserving diffeomorphism.  This
holds for every system of solid tori of `G`, that is for every atlas of star charts: an atlas
of `G` has the incidences and the twist of an atlas of the standard model in `ℝ × ℂ`, the two
atlases are compared by an orientation-preserving diffeomorphism of the neighbourhoods they
cover, and this carries the exchange of the two clasped solid tori of the model over to `M`. -/
theorem isSurgeryResult_iff_of_numEdges_eq_one {G : GraphClasper oM γ} (hl : G.numLeaves = 0)
    (hn : G.numNodes = 0) (he : G.numEdges = 1) :
    G.IsSurgeryResult oN ↔ oM.Diffeomorphic oN :=
  G.isSurgeryResult_iff_of_numEdges_eq_one hl hn he

/-- Property (the source's Proposition 3.3 for strict tree claspers with at most one node, with
the uniqueness of the result).  A strict tree clasper with at most one node is an edge between
two disk-leaves or a node joined to three disk-leaves.  The results of surgery on it are exactly
the oriented manifolds related to the given one by an orientation-preserving diffeomorphism,
whatever atlas of star charts and so whatever system of solid tori is used: after renumbering,
an atlas of such a clasper has the incidences and the twists of a standard model in `ℝ × ℂ`,
the comparison of the two atlases is an orientation-preserving diffeomorphism of the
neighbourhoods they cover, and it carries the surgery map of the model over to `M`. -/
theorem isSurgeryResult_iff_of_isStrict_of_numNodes_le_one {G : GraphClasper oM γ}
    (hT : G.IsTree) (hS : G.IsStrict) (hn : G.numNodes ≤ 1) :
    G.IsSurgeryResult oN ↔ oM.Diffeomorphic oN :=
  hT.isSurgeryResult_iff_of_numNodes_le_one hS hn

/-- Property (independence of the solid tori for a node with three disk-leaves).  Let `G` be a
connected graph clasper with one node, three disk-leaves and no leaves.  Then the results of
surgery on `G` are exactly the oriented manifolds related to `(M, oM)` by an
orientation-preserving diffeomorphism, for every system of solid tori of `G`. -/
theorem isSurgeryResult_iff_of_numNodes_eq_one {G : GraphClasper oM γ}
    (hc : IsConnected G.carrier) (hl : G.numLeaves = 0) (hd : G.numDiskLeaves = 3)
    (hn : G.numNodes = 1) : G.IsSurgeryResult oN ↔ oM.Diffeomorphic oN :=
  G.isSurgeryResult_iff_of_numNodes_eq_one hc hl hd hn

/-- Property (uniqueness of the result).  Two results of surgery on a strict tree clasper with
at most one node are related by an orientation-preserving diffeomorphism, also when they come
from different systems of solid tori. -/
theorem diffeomorphic_of_isSurgeryResult_of_isStrict {G : GraphClasper oM γ}
    (hT : G.IsTree) (hS : G.IsStrict) (hn : G.numNodes ≤ 1)
    (h : G.IsSurgeryResult oN) (h' : G.IsSurgeryResult oN') : oN.Diffeomorphic oN' :=
  ((hT.isSurgeryResult_iff_of_numNodes_le_one hS hn).1 h).elim fun f hf =>
    ((hT.isSurgeryResult_iff_of_numNodes_le_one hS hn).1 h').elim fun g hg =>
      ⟨f.symm.trans g, hf.diffeomorph_symm.diffeomorph_trans hg⟩

/-- Property (uniqueness of the result, every graph clasper; the source's framed link is unique
up to isotopy).  Two results of surgery on a graph clasper, with any nodes, leaves and disk-leaves
and in any oriented 3-manifold, are related by an orientation-preserving diffeomorphism, also
when they come from different atlases, systems of solid tori and neighbourhoods. -/
theorem diffeomorphic_of_isSurgeryResult {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN)
    (h' : G.IsSurgeryResult oN') : oN.Diffeomorphic oN' :=
  h.diffeomorphic h'

/-- Property (the relation is the class of one manifold).  Given one result of surgery on a graph
clasper, its results are exactly the oriented manifolds related to it by an
orientation-preserving diffeomorphism. -/
theorem isSurgeryResult_iff_diffeomorphic {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN) :
    G.IsSurgeryResult oN' ↔ oN.Diffeomorphic oN' :=
  h.iff_diffeomorphic

/-- Property (independence of the neighbourhood and of the solid tori).  Surgeries along two
systems of solid tori of a graph clasper, in two neighbourhoods of it, give diffeomorphic
oriented manifolds. -/
theorem diffeomorphic_of_isSurgeryTube {G : GraphClasper oM γ} {U U' : Set M}
    {κ κ' : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ)
    (hκ' : G.IsSurgeryTube U' κ') (h : IsTubeSurgery oM κ oN) (h' : IsTubeSurgery oM κ' oN') :
    oN.Diffeomorphic oN' :=
  hκ.diffeomorphic hκ' h h'

/-- Property (every system of solid tori serves).  The manifolds obtained by the surgery along
one system of solid tori of a graph clasper, as soon as there is one, are all results of surgery
on the clasper; and conversely a result of surgery on the clasper is obtained along every system,
after a change of the collars outside the solid tori `‖w‖ ≤ 1`. -/
theorem isTubeSurgery_iff_isSurgeryResult {G : GraphClasper oM γ} {U : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    (∀ oN' : Manifold.Orientation (𝓡 3) N', IsTubeSurgery oM κ oN' →
      (IsTubeSurgery oM κ oN ↔ G.IsSurgeryResult oN)) ∧
    (G.IsSurgeryResult oN → ∃ κ' : Fin G.numEdges × Bool → ℝ × ℂ → M,
      G.IsSurgeryTube U κ' ∧ (∀ z t (w : ℂ), ‖w‖ ≤ 1 → κ' z (t, w) = κ z (t, w)) ∧
        IsTubeSurgery oM κ' oN) :=
  ⟨fun _ h => hκ.isTubeSurgery_iff h, fun h => h.exists_isTubeSurgery hκ⟩

end SurgeryResult

section Clasp

/-- Example (the sense of the clasp: the source's Remark 2.4).  In Euclidean 3-space a graph
clasper with one edge, from a leaf to a disk-leaf, has a system of solid tori whose two cores have
linking integral `-4π`, linking number `-1`.  Euclidean space is a result of surgery on it, and a
map which realises the surgery carries two closed curves of linking integral `0`, one through the
hole of the leaf and one through the disk-leaf, to curves of linking integral `4π`: the surgery
creates a clasp of linking number `+1`, and not of `-1`. -/
theorem exists_isSurgeryResult_clasp :
    ∃ (γ : Set (EuclideanSpace ℝ (Fin 3)))
      (G : GraphClasper (Manifold.Orientation.euclidean 3) γ) (U : Set (EuclideanSpace ℝ (Fin 3)))
      (κ : Fin G.numEdges × Bool → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (α β : ℝ → EuclideanSpace ℝ (Fin 3)) (e : Fin G.numEdges),
      G.numEdges = 1 ∧ G.numLeaves = 1 ∧ G.numDiskLeaves = 1 ∧ G.numNodes = 0 ∧
        G.IsSurgeryTube U κ ∧
        Knot.linkingIntegral (fun s => κ (e, false) (s, 0)) (fun t => κ (e, true) (t, 0)) =
          -(4 * Real.pi) ∧
        G.IsSurgeryResult (Manifold.Orientation.euclidean 3) ∧ G.IsSurgeryMap f ∧
        Set.range α ∪ Set.range β ⊆ γ ∧ Knot.linkingIntegral α β = 0 ∧
        Knot.linkingIntegral (f ∘ α) (f ∘ β) = 4 * Real.pi := by
  let j : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := modelToEuclidean
  have hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j := modelToEuclidean.contDiff.contMDiff
  have hinj : Function.Injective j := modelToEuclidean.injective
  have hint : ∀ x, j x ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin 3)) := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hor : stdOr.Preserves (Manifold.Orientation.euclidean 3) j := preserves_modelToEuclidean
  have hγ : ∀ x, j x ∈ j '' leafLoops.carrier ↔ x ∈ leafLoops.carrier := fun _ =>
    hinj.mem_set_image
  obtain ⟨-, hf, -, h0, h1⟩ := isSurgeryMap_claspSurgery_loops
  have hf' := hf.map (o' := Manifold.Orientation.euclidean 3) hj hinj hor hint hγ
  have hcl : ∀ q, Function.extend j (j ∘ claspSurgery) id (j q) = j (claspSurgery q) :=
    hinj.extend_apply _ _
  refine ⟨_, _, _, _, _, fun t => j (leafLoops 0 t), fun t => j (leafLoops 1 t), (0 : Fin 1), rfl,
    rfl, rfl, rfl, isSurgeryTube_leafEdge.map hj hinj hor hint hγ,
    modelLinking_stdTube_stdFlip, hf'.isSurgeryResult, hf', ?_, h0, ?_⟩
  · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨_, Set.mem_iUnion.2 ⟨0, t, rfl⟩, rfl⟩
    · exact ⟨_, Set.mem_iUnion.2 ⟨1, t, rfl⟩, rfl⟩
  · have e : ∀ i, Function.extend j (j ∘ claspSurgery) id ∘ (fun t => j (leafLoops i t)) =
        fun t => j (claspSurgery (leafLoops i t)) := fun i => funext fun t => hcl _
    rw [e, e]
    exact h1

end Clasp

section YSurgery

variable {n : ℕ} {M N N' P : BordismB.ClosedOrientedManifold 3}

/-- Property. The degree of a `Y_n`-surgery is positive: there is no `Y_0`-surgery. -/
theorem not_isYSurgery_zero (M N : BordismB.ClosedOrientedManifold 3) : ¬ IsYSurgery 0 M N :=
  Clasper.not_isYSurgery_zero M N

/-- Example. A connected allowable graph clasper with `n` nodes in a closed oriented 3-manifold
gives a `Y_n`-surgery on it. -/
theorem exists_isYSurgery (G : GraphClasper M.orientation (∅ : Set M.carrier))
    (hc : IsConnected G.carrier) (hG : G.IsAllowable) :
    ∃ N : BordismB.ClosedOrientedManifold 3, IsYSurgery G.numNodes M N :=
  Clasper.exists_isYSurgery G hc hG

/-- Example. There is a `Y_1`-surgery on the 3-sphere, the surgery on the Y-clasper, and its
result is `Y_1`-equivalent to the 3-sphere. -/
theorem exists_isYSurgery_one_unitSphere :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsYSurgery 1 (BordismB.unitSphere 3) N ∧ YEquivalent 1 (BordismB.unitSphere 3) N := by
  obtain ⟨N, hN⟩ := Clasper.exists_isYSurgery (M := BordismB.unitSphere 3) sphereY
    isConnected_sphereY_carrier Clasper.isAllowable_sphereY
  exact ⟨N, hN, YEquivalent.of_isYSurgery hN⟩

/-- Example (a `Y_1`-surgery computed).  Every non-empty closed oriented 3-manifold is obtained
from itself by a `Y_1`-surgery: the surgery on a Y-clasper in a coordinate ball whose three
leaves are unknotted and unlinked gives the manifold back. -/
theorem isYSurgery_one_self (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    IsYSurgery 1 M M :=
  Clasper.isYSurgery_one_self M

/-- Example. The 3-sphere is obtained from itself by a `Y_1`-surgery, and by no `Y_0`-surgery. -/
theorem isYSurgery_one_unitSphere :
    IsYSurgery 1 (BordismB.unitSphere 3) (BordismB.unitSphere 3) ∧
      ¬ IsYSurgery 0 (BordismB.unitSphere 3) (BordismB.unitSphere 3) :=
  have : Nonempty (BordismB.unitSphere 3).carrier := ⟨modelToSphere 0⟩
  ⟨Clasper.isYSurgery_one_self _, Clasper.not_isYSurgery_zero _ _⟩

/-- Property. A `Y_1`-surgery leads from a non-empty closed oriented 3-manifold to every
manifold related to it by an orientation-preserving diffeomorphism. -/
theorem isYSurgery_one_of_diffeomorphic [Nonempty M.carrier]
    (h : M.orientation.Diffeomorphic N.orientation) : IsYSurgery 1 M N :=
  (Clasper.isYSurgery_one_self M).congr_right h

/-- Example (a `Y_2`-surgery computed).  Every non-empty closed oriented 3-manifold is obtained
from itself by a `Y_2`-surgery: the surgery on a tree clasper with two nodes in a coordinate
ball whose four leaves are unknotted and unlinked gives the manifold back. -/
theorem isYSurgery_two_self (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    IsYSurgery 2 M M :=
  Clasper.isYSurgery_two_self M

/-- Property. A `Y_2`-surgery leads from a non-empty closed oriented 3-manifold to every
manifold related to it by an orientation-preserving diffeomorphism. -/
theorem isYSurgery_two_of_diffeomorphic [Nonempty M.carrier]
    (h : M.orientation.Diffeomorphic N.orientation) : IsYSurgery 2 M N :=
  (Clasper.isYSurgery_two_self M).congr_right h

/-- Property (the degrees of the source). A `Y_n`-surgery is a surgery on a graph clasper with
`n ≥ 1` nodes, without disk-leaves and with at most `n + 2` leaves: a clasper of `A`-degree
`n ≥ 1` and of `S`-degree at least `-1`. -/
theorem exists_clasper_of_isYSurgery (h : IsYSurgery n M N) :
    ∃ G : GraphClasper M.orientation (∅ : Set M.carrier), G.numNodes = n ∧ 1 ≤ n ∧
      G.numDiskLeaves = 0 ∧ G.numLeaves ≤ n + 2 ∧ G.IsSurgeryResult N.orientation := by
  obtain ⟨G, hc, hA, hn, hS⟩ := h
  exact ⟨G, hn, hn ▸ hA.numNodes_pos hc.nonempty, hA.1, hn ▸ hA.numLeaves_le hc, hS⟩

/-- Property (connectedness for `n = 1`). An allowable graph clasper with exactly one node is
connected, every component of its surface containing that node.  So a `Y_1`-surgery is a surgery
on an allowable graph clasper with one node, and the connectedness asked of the clasper of a
`Y_n`-surgery is a condition only for `n ≥ 2`. -/
theorem isYSurgery_one_iff :
    IsYSurgery 1 M N ↔ ∃ G : GraphClasper M.orientation (∅ : Set M.carrier),
      G.IsAllowable ∧ G.numNodes = 1 ∧ G.IsSurgeryResult N.orientation := by
  constructor
  · rintro ⟨G, -, hG, hn, hS⟩
    exact ⟨G, hG, hn, hS⟩
  · rintro ⟨G, hG, hn, hS⟩
    refine ⟨G, ?_, hG, hn, hS⟩
    obtain ⟨p, hp⟩ := G.node_nonempty ⟨0, by omega⟩
    have hpc : p ∈ G.carrier := G.node_subset_carrier _ hp
    have hsub : G.carrier ⊆ connectedComponentIn G.carrier p := by
      intro x hx
      obtain ⟨i, hi⟩ := hG.2 x hx
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; simp only; omega)
      rw [hi0] at hi
      rw [← connectedComponentIn_eq (hi hp)]
      exact mem_connectedComponentIn hx
    have hEq : G.carrier = connectedComponentIn G.carrier p :=
      Set.Subset.antisymm hsub (connectedComponentIn_subset _ _)
    have hpre : IsPreconnected (connectedComponentIn G.carrier p) :=
      isPreconnected_connectedComponentIn
    rw [← hEq] at hpre
    exact ⟨⟨p, hpc⟩, hpre⟩

/-- Property. A `Y_n`-surgery is done in a non-empty manifold and its result is not empty. -/
theorem nonempty_of_isYSurgery (h : IsYSurgery n M N) :
    Nonempty M.carrier ∧ Nonempty N.carrier :=
  ⟨h.nonempty_left, h.nonempty_right⟩

/-- Non-example. No `Y_n`-surgery starts from the empty manifold or ends at it. -/
theorem not_isYSurgery_empty (n : ℕ) (N : BordismB.ClosedOrientedManifold 3) :
    ¬ IsYSurgery n (BordismB.ClosedOrientedManifold.empty 3) N ∧
      ¬ IsYSurgery n N (BordismB.ClosedOrientedManifold.empty 3) :=
  ⟨fun h => h.nonempty_left.elim fun x => isEmptyElim x,
    fun h => h.nonempty_right.elim fun x => isEmptyElim x⟩

/-- Property. The results of a `Y_n`-surgery on a manifold are closed under
orientation-preserving diffeomorphism. -/
theorem isYSurgery_of_diffeomorphic (h : IsYSurgery n M N)
    (hN : N.orientation.Diffeomorphic N'.orientation) : IsYSurgery n M N' :=
  h.congr_right hN

/-- Property. `Y_n`-equivalence is an equivalence relation. -/
theorem yEquivalent_equivalence (n : ℕ) : Equivalence (YEquivalent n) :=
  Clasper.yEquivalent_equivalence n

/-- Property. A `Y_n`-surgery is a `Y_n`-equivalence, and so is its inverse. -/
theorem yEquivalent_of_isYSurgery (h : IsYSurgery n M N) :
    YEquivalent n M N ∧ YEquivalent n N M :=
  ⟨YEquivalent.of_isYSurgery h, (YEquivalent.of_isYSurgery h).symm⟩

/-- Property. Oriented manifolds related by an orientation-preserving diffeomorphism are
`Y_n`-equivalent for every `n`. -/
theorem yEquivalent_of_diffeomorphic (n : ℕ)
    (h : M.orientation.Diffeomorphic N.orientation) : YEquivalent n M N :=
  YEquivalent.of_diffeomorphic n h

/-- Property. `Y_0`-equivalence is orientation-preserving diffeomorphism, there being no
`Y_0`-surgery. -/
theorem yEquivalent_zero_iff :
    YEquivalent 0 M N ↔ M.orientation.Diffeomorphic N.orientation :=
  Clasper.yEquivalent_zero_iff

/-- Example. The 3-sphere and the 3-sphere with the opposite orientation are `Y_n`-equivalent
for every `n`: a reflection is an orientation-preserving diffeomorphism between them. -/
theorem yEquivalent_unitSphere_reverse (n : ℕ) :
    YEquivalent n (BordismB.unitSphere 3) (BordismB.unitSphere 3).reverse :=
  YEquivalent.of_diffeomorphic n (Manifold.Orientation.diffeomorphic_neg_sphereOrientation 3)

/-- Property. Emptiness is an invariant of `Y_n`-equivalence. -/
theorem isEmpty_iff_of_yEquivalent (h : YEquivalent n M N) :
    IsEmpty M.carrier ↔ IsEmpty N.carrier :=
  h.isEmpty_iff

/-- Non-example. The empty manifold is not `Y_n`-equivalent to the 3-sphere, for any `n`. -/
theorem not_yEquivalent_empty_unitSphere (n : ℕ) :
    ¬ YEquivalent n (BordismB.ClosedOrientedManifold.empty 3) (BordismB.unitSphere 3) := fun h => by
  have h1 : IsEmpty (BordismB.unitSphere 3).carrier := h.isEmpty_iff.1 inferInstance
  exact h1.false (⟨EuclideanSpace.single 0 1, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The 3-sphere is connected. -/
theorem connectedSpace_unitSphere : ConnectedSpace (BordismB.unitSphere 3).carrier := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The disjoint union of two non-empty manifolds is not connected. -/
theorem not_connectedSpace_sum (M N : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier]
    [Nonempty N.carrier] : ¬ ConnectedSpace (M.sum N).carrier := by
  intro h
  have h1 : IsClopen (Set.range (Sum.inl : M.carrier → M.carrier ⊕ N.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have h2 : ConnectedSpace (M.carrier ⊕ N.carrier) := h
  rcases isClopen_iff.1 h1 with h3 | h3
  · exact (Set.range_nonempty (Sum.inl : M.carrier → M.carrier ⊕ N.carrier)).ne_empty h3
  · have h4 : (Sum.inr (Classical.arbitrary N.carrier) : M.carrier ⊕ N.carrier) ∈
        Set.range (Sum.inl : M.carrier → M.carrier ⊕ N.carrier) := h3 ▸ Set.mem_univ _
    obtain ⟨x, hx⟩ := h4
    exact Sum.inl_ne_inr hx

/-- Non-example. The disjoint union of two 3-spheres is not a result of surgery on the
Y-clasper in the 3-sphere, which has three edges: surgery on a clasper neither joins nor
separates pieces. -/
theorem not_isSurgeryResult_sphereY_sum :
    ¬ sphereY.IsSurgeryResult ((BordismB.unitSphere 3).sum (BordismB.unitSphere 3)).orientation :=
  fun h => by
    have : Nonempty (BordismB.unitSphere 3).carrier := connectedSpace_unitSphere.toNonempty
    exact not_connectedSpace_sum _ _ (h.connectedSpace_iff.1 connectedSpace_unitSphere)

/-- Property. The result of a `Y_n`-surgery is connected exactly when the manifold is. -/
theorem connectedSpace_iff_of_isYSurgery (h : IsYSurgery n M N) :
    ConnectedSpace M.carrier ↔ ConnectedSpace N.carrier :=
  h.connectedSpace_iff

/-- Non-example. No `Y_n`-surgery on the 3-sphere gives the disjoint union of two 3-spheres,
and none on the disjoint union of two 3-spheres gives the 3-sphere. -/
theorem not_isYSurgery_unitSphere_sum (n : ℕ) :
    ¬ IsYSurgery n (BordismB.unitSphere 3)
        ((BordismB.unitSphere 3).sum (BordismB.unitSphere 3)) ∧
      ¬ IsYSurgery n ((BordismB.unitSphere 3).sum (BordismB.unitSphere 3))
        (BordismB.unitSphere 3) := by
  have : Nonempty (BordismB.unitSphere 3).carrier := connectedSpace_unitSphere.toNonempty
  exact ⟨fun h => not_connectedSpace_sum _ _ (h.connectedSpace_iff.1 connectedSpace_unitSphere),
    fun h => not_connectedSpace_sum _ _ (h.connectedSpace_iff.2 connectedSpace_unitSphere)⟩

/-- Property. Connectedness is an invariant of `Y_n`-equivalence. -/
theorem connectedSpace_iff_of_yEquivalent (h : YEquivalent n M N) :
    ConnectedSpace M.carrier ↔ ConnectedSpace N.carrier :=
  h.connectedSpace_iff

/-- Property. The relation of the source, which is stated for connected manifolds: two
connected closed oriented 3-manifolds are `Y_n`-equivalent exactly when they are related by the
equivalence relation generated, among connected closed oriented 3-manifolds, by the
`Y_n`-surgeries and the orientation-preserving diffeomorphisms.  A chain between connected
manifolds passes through connected manifolds only. -/
theorem yEquivalent_iff_eqvGen_connected
    {M N : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier}} :
    YEquivalent n M.1 N.1 ↔
      Relation.EqvGen
        (fun A B : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier} =>
          IsYSurgery n A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation) M N :=
  Clasper.yEquivalent_iff_eqvGen_connected

/-- Non-example. The disjoint union of two 3-spheres is not `Y_n`-equivalent to the 3-sphere,
for any `n`. -/
theorem not_yEquivalent_sum_unitSphere (n : ℕ) :
    ¬ YEquivalent n ((BordismB.unitSphere 3).sum (BordismB.unitSphere 3))
      (BordismB.unitSphere 3) := fun h => by
  have : Nonempty (BordismB.unitSphere 3).carrier := connectedSpace_unitSphere.toNonempty
  exact not_connectedSpace_sum _ _ (h.connectedSpace_iff.2 connectedSpace_unitSphere)

/-- Property. A `Y_n`-surgery leads from an integral homology sphere to an integral homology
sphere, and back. -/
theorem isIntegralHomologySphere_iff_of_isYSurgery (h : IsYSurgery n M N) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  h.isIntegralHomologySphere_iff

/-- Property. Being an integral homology sphere, that is, being connected with trivial first
homology, is an invariant of `Y_n`-equivalence. -/
theorem isIntegralHomologySphere_iff_of_yEquivalent (h : YEquivalent n M N) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  h.isIntegralHomologySphere_iff

/-- Non-example (connected manifolds). There is a closed oriented 3-manifold homeomorphic to
`S¹ × S²`, the result of the zero surgery on the unknot; it is connected, but for every `n` it
is not `Y_n`-equivalent to the 3-sphere, and no `Y_n`-surgery leads from the 3-sphere to it or
from it to the 3-sphere: the first homology of the sphere is trivial, and that of `S¹ × S²` is
infinite cyclic. -/
theorem exists_connected_not_yEquivalent_unitSphere :
    ∃ P : BordismB.ClosedOrientedManifold 3,
      Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ P.carrier) ∧
        ConnectedSpace P.carrier ∧
        ∀ n, ¬ YEquivalent n (BordismB.unitSphere 3) P ∧
          ¬ IsYSurgery n (BordismB.unitSphere 3) P ∧ ¬ IsYSurgery n P (BordismB.unitSphere 3) := by
  obtain ⟨P, hP⟩ := exists_isTubeSurgery_unknot
  obtain ⟨e⟩ := nonempty_homeomorph_of_isTubeSurgery_unknot hP
  have hS : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hS3 : Manifold3.IsIntegralHomologySphere (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩
  have key := fun n => not_yEquivalent_of_homeomorph_circle_prod
    (P := BordismB.unitSphere 3) n hS3 e
  exact ⟨P, ⟨e⟩, hP.connectedSpace_iff.1 connectedSpace_unitSphere, fun n =>
    ⟨key n, fun h => key n (YEquivalent.of_isYSurgery h),
      fun h => key n (YEquivalent.of_isYSurgery h).symm⟩⟩

/-- Example (the Y-clasper of the 3-torus).  The graph clasper `Clasper.TorusY.torusY` in the
flat 3-torus, whose three leaves run around the three circles of the torus, is connected and
allowable, with one node, three leaves and three edges. -/
theorem torusY_isConnected_isAllowable :
    IsConnected TorusY.torusY.carrier ∧ TorusY.torusY.IsAllowable ∧
      TorusY.torusY.numNodes = 1 ∧ TorusY.torusY.numLeaves = 3 ∧ TorusY.torusY.numEdges = 3 :=
  ⟨TorusY.isConnected_torusY_carrier, TorusY.isAllowable_torusY, rfl, rfl, rfl⟩

/-- Example (a clasper surgery which changes the manifold).  Surgery on the Y-clasper of the flat
3-torus has a result, a closed oriented 3-manifold, whose fundamental group is not commutative
at some point; the fundamental group of the torus is commutative at every point.  So the
surgery, along the six solid tori placed around the leaves and at the node of the clasper and
framed by their parallels, does not give the torus back. -/
theorem exists_isSurgeryResult_torusY_mul_ne_mul :
    (∃ N : BordismB.ClosedOrientedManifold 3, TorusY.torusY.IsSurgeryResult N.orientation ∧
        ∃ (b : N.carrier) (p q : FundamentalGroup N.carrier b), p * q ≠ q * p) ∧
      ∀ (b : Manifold.FlatTorus 3) (p q : FundamentalGroup (Manifold.FlatTorus 3) b),
        p * q = q * p :=
  ⟨TorusY.exists_isSurgeryResult_torusY_mul_ne_mul, TorusY.mul_comm_fundamentalGroup_flatTorus 3⟩

/-- Example (a clasper surgery which changes the manifold).  Some result of surgery on the
Y-clasper of the flat 3-torus is not homeomorphic to the torus. -/
theorem exists_isSurgeryResult_torusY_not_homeomorph :
    ∃ N : BordismB.ClosedOrientedManifold 3, TorusY.torusY.IsSurgeryResult N.orientation ∧
      ¬ Nonempty (N.carrier ≃ₜ Manifold.FlatTorus 3) :=
  TorusY.exists_isSurgeryResult_torusY_not_homeomorph

/-- Property (every result along one system of solid tori).  The Y-clasper of the flat 3-torus
has a system of solid tori, that of its model atlas, such that every closed oriented 3-manifold
obtained from the torus by the surgery along it is a result of surgery on the clasper and has a
non-commutative fundamental group at some point; so none of these results is homeomorphic to
the torus. -/
theorem exists_tube_torusY_forall_mul_ne_mul :
    ∃ (U : Set (Manifold.FlatTorus 3))
      (κ : Fin TorusY.torusY.numEdges × Bool → ℝ × ℂ → Manifold.FlatTorus 3),
      TorusY.torusY.IsSurgeryTube U κ ∧
        ∀ Q : BordismB.ClosedOrientedManifold 3,
          IsTubeSurgery (Manifold.FlatTorus.orientation 3) κ Q.orientation →
            TorusY.torusY.IsSurgeryResult Q.orientation ∧
              ∃ (b : Q.carrier) (p q : FundamentalGroup Q.carrier b), p * q ≠ q * p :=
  ⟨_, _, TorusY.isSurgeryTube_torusY, fun _ h => ⟨⟨_, _, TorusY.isSurgeryTube_torusY, h⟩,
    let ⟨_, _, _, _, hT, hs⟩ := h
    TorusY.exists_mul_ne_mul_of_isOrientedDehnSurgery isDiscCompression_discCompress hT hs⟩⟩

/-- Example (a `Y_1`-surgery which changes the manifold).  A `Y_1`-surgery leads from the flat
3-torus to a closed oriented 3-manifold which is not homeomorphic to the torus, and so is not
related to it by an orientation-preserving diffeomorphism. -/
theorem exists_isYSurgery_one_torus_not_diffeomorphic :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsYSurgery 1 InstantonFloer.TorusAxis.closedManifold N ∧
        ¬ Nonempty (N.carrier ≃ₜ Manifold.FlatTorus 3) ∧
        ¬ InstantonFloer.TorusAxis.closedManifold.orientation.Diffeomorphic N.orientation := by
  obtain ⟨N, hN, h⟩ := TorusY.exists_isYSurgery_one_torus_not_homeomorph
  exact ⟨N, hN, h, fun hd => h (hd.symm.nonempty_homeomorph)⟩

/-- Example (`Y_1`-equivalence is not diffeomorphism).  The flat 3-torus is `Y_1`-equivalent to
a closed oriented 3-manifold to which it is not related by an orientation-preserving
diffeomorphism, that is, to which it is not `Y_0`-equivalent. -/
theorem exists_yEquivalent_one_torus_not_diffeomorphic :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      YEquivalent 1 InstantonFloer.TorusAxis.closedManifold N ∧
        ¬ InstantonFloer.TorusAxis.closedManifold.orientation.Diffeomorphic N.orientation ∧
        ¬ YEquivalent 0 InstantonFloer.TorusAxis.closedManifold N := by
  obtain ⟨N, hN, -, h⟩ := exists_isYSurgery_one_torus_not_diffeomorphic
  exact ⟨N, YEquivalent.of_isYSurgery hN, h, fun h0 => h (Clasper.yEquivalent_zero_iff.1 h0)⟩

/-- Property (the clasper of a `Y_n`-surgery is connected).  A `Y_n`-surgery on the disjoint union
of two closed oriented 3-manifolds changes only one of the two: the other one is an open subset of
the result. -/
theorem exists_isOpenEmbedding_of_isYSurgery_sum (h : IsYSurgery n (M.sum N) P) :
    (∃ f : M.carrier → P.carrier, Topology.IsOpenEmbedding f) ∨
      ∃ f : N.carrier → P.carrier, Topology.IsOpenEmbedding f := by
  obtain ⟨G, hc, -, -, hS⟩ := h
  exact GraphClasper.IsSurgeryResult.exists_isOpenEmbedding (oA := M.orientation)
    (oB := N.orientation) hS hc

/-- Non-example (the clasper of a `Y_n`-surgery is connected).  In the disjoint union of two flat
3-tori there is an allowable graph clasper with two nodes, a Y-clasper in each torus, such that some
result of the surgery on it is not the result of a `Y_n`-surgery for any `n`: both tori are
changed. -/
theorem exists_isSurgeryResult_not_isYSurgery :
    ∃ (G : GraphClasper (InstantonFloer.TorusAxis.closedManifold.sum
        InstantonFloer.TorusAxis.closedManifold).orientation ∅)
      (N : BordismB.ClosedOrientedManifold 3),
      G.carrier.Nonempty ∧ G.IsAllowable ∧ G.numNodes = 2 ∧ G.IsSurgeryResult N.orientation ∧
        ∀ n, ¬ IsYSurgery n (InstantonFloer.TorusAxis.closedManifold.sum
          InstantonFloer.TorusAxis.closedManifold) N := by
  obtain ⟨Q, hQ, hne⟩ := TorusY.exists_isSurgeryResult_torusY_not_homeomorph
  obtain ⟨G, hc, hn, ha, hG⟩ := GraphClasper.exists_isSurgeryResult_sum TorusY.isAllowable_torusY
    TorusY.isAllowable_torusY hQ hQ
  have hT : ConnectedSpace (Manifold.FlatTorus 3) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  have hQc : ConnectedSpace Q.carrier := hQ.connectedSpace_iff.1 hT
  have key : ¬ ∃ f : Manifold.FlatTorus 3 → Q.carrier ⊕ Q.carrier, Topology.IsOpenEmbedding f := by
    rintro ⟨f, hf⟩
    have hg : Topology.IsOpenEmbedding (Sum.elim id id ∘ f) :=
      .of_continuous_injective_isOpenMap
        ((continuous_id.sumElim continuous_id).comp hf.continuous)
        (fun x y hxy => by
          rcases Sum.isConnected_iff.1 (isConnected_range hf.continuous) with
            ⟨t, -, ht⟩ | ⟨t, -, ht⟩ <;>
          · obtain ⟨q, -, hq⟩ := ht ▸ Set.mem_range_self x
            obtain ⟨r, -, hr⟩ := ht ▸ Set.mem_range_self y
            refine hf.injective ?_
            rw [Function.comp_apply, Function.comp_apply, ← hq, ← hr] at hxy
            rw [← hq, ← hr]
            exact congrArg _ hxy)
        ((IsOpenMap.id.sumElim IsOpenMap.id).comp hf.isOpenMap)
    exact hne ⟨(hg.isEmbedding.toHomeomorphOfSurjective (Set.range_eq_univ.1
      (IsClopen.eq_univ ⟨(isCompact_range hg.continuous).isClosed, hg.isOpen_range⟩
        (Set.range_nonempty _)))).symm⟩
  refine ⟨G, Q.sum Q, ?_, ha, hn, hG, fun n h => ?_⟩
  · exact hc ▸ (TorusY.isConnected_torusY_carrier.nonempty.image _).mono Set.subset_union_left
  · exact (exists_isOpenEmbedding_of_isYSurgery_sum h).elim key key

end YSurgery

end Clasper.YSurgerySanity

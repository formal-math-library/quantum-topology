/-
Tests of allowable graph claspers, written component by component, of `A_k`-surgeries and of
`A_k`-surgery equivalence: the link with the allowable claspers, the `Y_k`-surgeries and the
`Y_k`-equivalence of the library; the source's wording for connected claspers (not a basic
clasper) and its bounds on the degrees; the Y-clasper in the 3-sphere and the H-tree, claspers
with disk-leaves, without nodes and with a component without node; the surgeries of degree one
and two which give a manifold back; the `A_1`-surgery on the 3-torus whose result is not
diffeomorphic to the 3-torus; the invariants (emptiness, connectedness, integral homology
spheres) which separate the 3-sphere from the empty manifold, from two spheres and from
`S¹ × S²`; and the generated equivalence relation as the smallest one and by finite chains.
-/
import Canon.Clasper.ASurgery
import Canon.Clasper.YSurgery.Sanity
import Canon.Lemmas.Clasper.ASurgery
import Canon.Lemmas.Clasper.YHomology

namespace Clasper.ASurgerySanity

open scoped Manifold ContDiff

/-! ### Allowable graph claspers -/

section Allowable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Property (one notion). The condition on each component is the condition on the allowable
claspers of the `Y_n`-surgeries: no disk-leaf at all, and a node in every component. -/
theorem isAllowableGraph_iff_isAllowable (G : GraphClasper o γ) :
    G.IsAllowableGraph ↔ G.IsAllowable :=
  G.isAllowableGraph_iff_isAllowable

/-- Property. A connected graph clasper is allowable exactly when it has no disk-leaf and at
least one node. -/
theorem isAllowableGraph_iff_of_isConnected (G : GraphClasper o γ)
    (hc : IsConnected G.carrier) :
    G.IsAllowableGraph ↔ G.numDiskLeaves = 0 ∧ 0 < G.numNodes := by
  rw [G.isAllowableGraph_iff_isAllowable, GraphClasper.isAllowable_iff_of_isConnected hc]

/-- Property (the source's wording). A connected graph clasper without nodes in a Hausdorff
manifold has one edge and two leaves or disk-leaves; so a connected graph clasper without
disk-leaves is allowable exactly when it is not a basic clasper, two leaves joined by one
edge. -/
theorem isAllowableGraph_iff_not_basic [T2Space M] (G : GraphClasper o γ)
    (hc : IsConnected G.carrier) :
    (G.numNodes = 0 → G.numLeaves + G.numDiskLeaves = 2 ∧ G.numEdges = 1) ∧
      (G.numDiskLeaves = 0 →
        (G.IsAllowableGraph ↔ ¬ (G.numNodes = 0 ∧ G.numLeaves = 2 ∧ G.numEdges = 1))) := by
  refine ⟨G.numEdges_eq_one_of_numNodes_eq_zero hc, fun hd => ?_⟩
  rw [isAllowableGraph_iff_of_isConnected G hc]
  constructor
  · rintro ⟨-, hn⟩ ⟨h0, -⟩
    omega
  · intro h
    refine ⟨hd, Nat.pos_of_ne_zero fun h0 => h ⟨h0, ?_⟩⟩
    have := G.numEdges_eq_one_of_numNodes_eq_zero hc h0
    omega

/-- Property (the degrees of the source). A connected allowable graph clasper in a Hausdorff
manifold has at least one node and at most two leaves more than nodes. -/
theorem one_le_numNodes_and_numLeaves_le_of_isAllowableGraph [T2Space M] (G : GraphClasper o γ)
    (h : G.IsAllowableGraph) (hc : IsConnected G.carrier) :
    1 ≤ G.numNodes ∧ G.numLeaves ≤ G.numNodes + 2 :=
  have h' := G.isAllowableGraph_iff_isAllowable.1 h
  ⟨h'.numNodes_pos hc.nonempty, h'.numLeaves_le hc⟩

/-- Non-example. A graph clasper with a disk-leaf is not allowable. -/
theorem not_isAllowableGraph_of_numDiskLeaves_pos (G : GraphClasper o γ)
    (h : 0 < G.numDiskLeaves) : ¬ G.IsAllowableGraph := fun hA =>
  GraphClasper.not_isAllowable_of_numDiskLeaves_pos h (G.isAllowableGraph_iff_isAllowable.1 hA)

/-- Non-example. A graph clasper without nodes whose surface is not empty is not allowable. -/
theorem not_isAllowableGraph_of_numNodes_eq_zero (G : GraphClasper o γ) (h : G.numNodes = 0)
    (hne : G.carrier.Nonempty) : ¬ G.IsAllowableGraph := fun hA =>
  GraphClasper.not_isAllowable_of_numNodes_eq_zero h hne (G.isAllowableGraph_iff_isAllowable.1 hA)

/-- Property. An allowable graph clasper with non-empty surface is not admissible: none of its
components contains a disk-leaf. -/
theorem not_isAdmissible_of_isAllowableGraph (G : GraphClasper o γ) (h : G.IsAllowableGraph)
    (hne : G.carrier.Nonempty) : ¬ G.IsAdmissible :=
  (G.isAllowableGraph_iff_isAllowable.1 h).not_isAdmissible hne

/-- Example (degenerate). The graph clasper without constituents is allowable, the condition on
the components being void. -/
theorem isAllowableGraph_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (GraphClasper.empty o γ).IsAllowableGraph :=
  (GraphClasper.isAllowableGraph_iff_isAllowable _).2 (GraphClasper.isAllowable_empty o γ)

end Allowable

/-- Example. The Y-clasper in the 3-sphere, for the empty link, with one node, three leaves,
three edges and no disk-leaf, is connected and allowable. -/
theorem isAllowableGraph_sphereY :
    sphereY.IsAllowableGraph ∧ IsConnected sphereY.carrier ∧ sphereY.numNodes = 1 ∧
      sphereY.numLeaves = 3 ∧ sphereY.numEdges = 3 ∧ sphereY.numDiskLeaves = 0 :=
  ⟨(GraphClasper.isAllowableGraph_iff_isAllowable _).2 Clasper.isAllowable_sphereY,
    isConnected_sphereY_carrier, rfl, rfl, rfl, rfl⟩

/-- Example. The H-tree, two nodes joined by an edge and carrying four leaves, is connected and
allowable. -/
theorem isAllowableGraph_hTree :
    hTree.IsAllowableGraph ∧ IsConnected hTree.carrier ∧ hTree.numNodes = 2 ∧
      hTree.numLeaves = 4 ∧ hTree.numDiskLeaves = 0 :=
  ⟨(isAllowableGraph_iff_of_isConnected hTree isConnected_hTree_carrier).2 ⟨rfl, Nat.two_pos⟩,
    isConnected_hTree_carrier, rfl, rfl, rfl⟩

/-- Non-example (the condition is on every component). The split Y-clasper in `ℝ × ℂ`, a
Y-clasper together with a basic clasper far from it, has a node and no disk-leaf, but it is not
allowable: its second component, two leaves joined by an edge, is a basic clasper. -/
theorem not_isAllowableGraph_splitY :
    splitY.numDiskLeaves = 0 ∧ 0 < splitY.numNodes ∧ ¬ splitY.IsAllowableGraph :=
  ⟨rfl, Nat.one_pos, fun h =>
    GraphClasper.not_isAllowable_splitY ((GraphClasper.isAllowableGraph_iff_isAllowable _).1 h)⟩

/-- Non-example. The Y-tree for the empty set has a node, and its surface is connected, but it
has three disk-leaves: it is not allowable. -/
theorem not_isAllowableGraph_yTree (hn : ∀ p ∈ nodeDomain, p ∉ (∅ : Set (ℝ × ℂ)))
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ (∅ : Set (ℝ × ℂ)) ↔ p.2 ∈ F) :
    ¬ (yTree ∅ hn hd).IsAllowableGraph :=
  not_isAllowableGraph_of_numDiskLeaves_pos _ (Nat.succ_pos 2)

/-- Example (in every closed 3-manifold). A non-empty closed oriented 3-manifold contains, for
the empty link, a connected allowable graph clasper with one node. -/
theorem exists_isAllowableGraph (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    ∃ G : GraphClasper M.orientation (∅ : Set M.carrier),
      G.IsAllowableGraph ∧ IsConnected G.carrier ∧ G.numNodes = 1 := by
  obtain ⟨G, hc, hA, hn, -⟩ := Clasper.isYSurgery_one_self M
  exact ⟨G, G.isAllowableGraph_iff_isAllowable.2 hA, hc, hn⟩

/-! ### The claspers of the `A_k`-surgeries -/

section SurgeryClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Property (`A`-degree `k`, that is, `k` nodes). The claspers of the `A_k`-surgeries are the
connected allowable graph claspers with exactly `k` nodes. -/
theorem isASurgeryClasper_iff (k : ℕ) (G : GraphClasper o γ) :
    G.IsASurgeryClasper k ↔ IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = k :=
  G.isASurgeryClasper_iff

/-- Property. A clasper of an `A_k`-surgery in a Hausdorff manifold has `k ≥ 1` nodes, no
disk-leaf and at most `k + 2` leaves. -/
theorem counts_of_isASurgeryClasper [T2Space M] (k : ℕ) (G : GraphClasper o γ)
    (h : G.IsASurgeryClasper k) :
    G.numNodes = k ∧ 1 ≤ k ∧ G.numDiskLeaves = 0 ∧ G.numLeaves ≤ k + 2 := by
  obtain ⟨hc, hA, hn⟩ := G.isASurgeryClasper_iff.1 h
  exact ⟨hn, hn ▸ hA.numNodes_pos hc.nonempty, hA.1, hn ▸ hA.numLeaves_le hc⟩

/-- Non-example. No graph clasper is a clasper of an `A_0`-surgery: a connected allowable graph
clasper has a node. -/
theorem not_isASurgeryClasper_zero (G : GraphClasper o γ) : ¬ G.IsASurgeryClasper 0 := fun h => by
  obtain ⟨hc, hA, hn⟩ := G.isASurgeryClasper_iff.1 h
  have := hA.numNodes_pos hc.nonempty
  omega

/-- Non-example. The graph clasper without constituents is allowable, and its `A`-degree is
`0`, but it is not connected: it is not a clasper of an `A_k`-surgery. -/
theorem not_isASurgeryClasper_empty (o : Manifold.Orientation I M) (γ : Set M) (k : ℕ) :
    ¬ (GraphClasper.empty o γ).IsASurgeryClasper k := fun h => by
  have hne := h.1.nonempty
  rw [GraphClasper.carrier_empty] at hne
  exact Set.not_nonempty_empty hne

end SurgeryClasper

/-- Example. The Y-clasper in the 3-sphere is a clasper of an `A_1`-surgery, and of no
`A_2`-surgery. -/
theorem isASurgeryClasper_sphereY :
    sphereY.IsASurgeryClasper 1 ∧ ¬ sphereY.IsASurgeryClasper 2 := by
  refine ⟨sphereY.isASurgeryClasper_iff.2
    ⟨isConnected_sphereY_carrier, Clasper.isAllowable_sphereY, rfl⟩, fun h => ?_⟩
  have h2 : sphereY.numNodes = 2 := (sphereY.isASurgeryClasper_iff.1 h).2.2
  have h1 : sphereY.numNodes = 1 := rfl
  omega

/-- Example. The H-tree, with two nodes, is a clasper of an `A_2`-surgery. -/
theorem isASurgeryClasper_hTree : hTree.IsASurgeryClasper 2 :=
  hTree.isASurgeryClasper_iff.2 ⟨isConnected_hTree_carrier,
    (GraphClasper.isAllowable_iff_of_isConnected isConnected_hTree_carrier).2 ⟨rfl, Nat.two_pos⟩,
    rfl⟩

/-- Non-example. The split Y-clasper is a clasper of no `A_k`-surgery: it is not allowable. -/
theorem not_isASurgeryClasper_splitY (k : ℕ) : ¬ splitY.IsASurgeryClasper k := fun h =>
  GraphClasper.not_isAllowable_splitY h.2.1

/-! ### `A_k`-surgeries -/

section ASurgery

variable {k : ℕ} {M N N' : BordismB.ClosedOrientedManifold 3}

/-- Property (one notion). An `A_k`-surgery is a `Y_k`-surgery of the library, a surgery on a
connected allowable graph clasper with `k` nodes, and conversely. -/
theorem isASurgery_iff_isYSurgery : IsASurgery k M N ↔ IsYSurgery k M N :=
  Clasper.isASurgery_iff_isYSurgery

/-- Property. There is no `A_0`-surgery. -/
theorem not_isASurgery_zero (M N : BordismB.ClosedOrientedManifold 3) : ¬ IsASurgery 0 M N :=
  fun h => Clasper.not_isYSurgery_zero M N (Clasper.isASurgery_iff_isYSurgery.1 h)

/-- Example. Every clasper of an `A_k`-surgery in a closed oriented 3-manifold, for the empty
link, gives an `A_k`-surgery on it. -/
theorem exists_isASurgery (G : GraphClasper M.orientation (∅ : Set M.carrier))
    (hG : G.IsASurgeryClasper k) : ∃ N : BordismB.ClosedOrientedManifold 3, IsASurgery k M N := by
  obtain ⟨N, hN⟩ := G.exists_isSurgeryResult M
  exact ⟨N, G, hG, hN⟩

/-- Property (the clasper of a surgery). A graph clasper in a closed oriented 3-manifold, for
the empty link, is a clasper of an `A_k`-surgery exactly when it is connected, without
disk-leaves and with exactly `k ≥ 1` nodes; the results of surgery on such a clasper are results
of `A_k`-surgeries on the manifold. -/
theorem isASurgery_of_isASurgeryClasper (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3)
    (G : GraphClasper M.orientation (∅ : Set M.carrier)) :
    (G.IsASurgeryClasper k ↔
        IsConnected G.carrier ∧ G.numDiskLeaves = 0 ∧ G.numNodes = k ∧ 1 ≤ k) ∧
      (G.IsASurgeryClasper k → G.IsSurgeryResult N.orientation → IsASurgery k M N) := by
  refine ⟨G.isASurgeryClasper_iff.trans ⟨?_, ?_⟩, fun hG hN => ⟨G, hG, hN⟩⟩
  · rintro ⟨hc, hA, hn⟩
    exact ⟨hc, hA.1, hn, hn ▸ hA.numNodes_pos hc.nonempty⟩
  · rintro ⟨hc, hd, hn, hk⟩
    exact ⟨hc, (GraphClasper.isAllowable_iff_of_isConnected hc).2 ⟨hd, by omega⟩, hn⟩

/-- Example. There is an `A_1`-surgery on the 3-sphere, the surgery on the Y-clasper. -/
theorem exists_isASurgery_one_unitSphere :
    ∃ N : BordismB.ClosedOrientedManifold 3, IsASurgery 1 (BordismB.unitSphere 3) N :=
  exists_isASurgery (M := BordismB.unitSphere 3) sphereY isASurgeryClasper_sphereY.1

/-- Example (an `A_1`-surgery computed). Every non-empty closed oriented 3-manifold is obtained
from itself by an `A_1`-surgery: the surgery on a Y-clasper in a coordinate ball whose three
leaves are unknotted and unlinked gives the manifold back. -/
theorem isASurgery_one_self (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    IsASurgery 1 M M :=
  Clasper.isASurgery_iff_isYSurgery.2 (Clasper.isYSurgery_one_self M)

/-- Example (an `A_2`-surgery computed). Every non-empty closed oriented 3-manifold is obtained
from itself by an `A_2`-surgery, the surgery on a tree clasper with two nodes in a coordinate
ball whose four leaves are unknotted and unlinked. -/
theorem isASurgery_two_self (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    IsASurgery 2 M M :=
  Clasper.isASurgery_iff_isYSurgery.2 (Clasper.isYSurgery_two_self M)

/-- Example (an `A_1`-surgery which changes the manifold).  An `A_1`-surgery leads from the flat
3-torus to a closed oriented 3-manifold which is not homeomorphic to the torus, and so is not
related to it by an orientation-preserving diffeomorphism: the surgery on the Y-clasper whose
three leaves run around the three circles of the torus, whose result has a non-commutative
fundamental group. -/
theorem exists_isASurgery_one_torus_not_diffeomorphic :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsASurgery 1 InstantonFloer.TorusAxis.closedManifold N ∧
        ¬ Nonempty (N.carrier ≃ₜ Manifold.FlatTorus 3) ∧
        ¬ InstantonFloer.TorusAxis.closedManifold.orientation.Diffeomorphic N.orientation := by
  obtain ⟨N, hN, h, h'⟩ := YSurgerySanity.exists_isYSurgery_one_torus_not_diffeomorphic
  exact ⟨N, Clasper.isASurgery_iff_isYSurgery.2 hN, h, h'⟩

/-- Property. The results of an `A_k`-surgery on a manifold are closed under
orientation-preserving diffeomorphism. -/
theorem isASurgery_of_diffeomorphic (h : IsASurgery k M N)
    (hN : N.orientation.Diffeomorphic N'.orientation) : IsASurgery k M N' :=
  Clasper.isASurgery_iff_isYSurgery.2 ((Clasper.isASurgery_iff_isYSurgery.1 h).congr_right hN)

/-- Property. An `A_k`-surgery is done in a non-empty manifold, and its result is not empty. -/
theorem nonempty_of_isASurgery (h : IsASurgery k M N) :
    Nonempty M.carrier ∧ Nonempty N.carrier :=
  have h' := Clasper.isASurgery_iff_isYSurgery.1 h
  ⟨h'.nonempty_left, h'.nonempty_right⟩

/-- Non-example. No `A_k`-surgery starts from the empty manifold or ends at it. -/
theorem not_isASurgery_empty (k : ℕ) (N : BordismB.ClosedOrientedManifold 3) :
    ¬ IsASurgery k (BordismB.ClosedOrientedManifold.empty 3) N ∧
      ¬ IsASurgery k N (BordismB.ClosedOrientedManifold.empty 3) :=
  ⟨fun h => (nonempty_of_isASurgery h).1.elim fun x => isEmptyElim x,
    fun h => (nonempty_of_isASurgery h).2.elim fun x => isEmptyElim x⟩

/-- Property. The result of an `A_k`-surgery is connected exactly when the manifold is. -/
theorem connectedSpace_iff_of_isASurgery (h : IsASurgery k M N) :
    ConnectedSpace M.carrier ↔ ConnectedSpace N.carrier :=
  (Clasper.isASurgery_iff_isYSurgery.1 h).connectedSpace_iff

/-- Non-example. No `A_k`-surgery on the 3-sphere gives the disjoint union of two 3-spheres. -/
theorem not_isASurgery_unitSphere_sum (k : ℕ) :
    ¬ IsASurgery k (BordismB.unitSphere 3)
      ((BordismB.unitSphere 3).sum (BordismB.unitSphere 3)) := fun h =>
  (YSurgerySanity.not_isYSurgery_unitSphere_sum k).1 (Clasper.isASurgery_iff_isYSurgery.1 h)

/-- Property. An `A_k`-surgery leads from an integral homology sphere to an integral homology
sphere, and back. -/
theorem isIntegralHomologySphere_iff_of_isASurgery (h : IsASurgery k M N) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  (Clasper.isASurgery_iff_isYSurgery.1 h).isIntegralHomologySphere_iff

end ASurgery

/-! ### `A_k`-surgery equivalence -/

section Equivalence

variable {k : ℕ} {M N P : BordismB.ClosedOrientedManifold 3}

/-- Property (one notion). `A_k`-surgery equivalence is the `Y_k`-equivalence of the library. -/
theorem aSurgeryEquivalent_iff_yEquivalent : ASurgeryEquivalent k M N ↔ YEquivalent k M N :=
  Clasper.aSurgeryEquivalent_iff_yEquivalent

/-- Property. `A_k`-surgery equivalence is an equivalence relation. -/
theorem aSurgeryEquivalent_equivalence (k : ℕ) : Equivalence (ASurgeryEquivalent k) :=
  Relation.EqvGen.is_equivalence _

/-- Property. A manifold is `A_k`-surgery equivalent to the result of an `A_k`-surgery on it,
and the result to the manifold. -/
theorem aSurgeryEquivalent_of_isASurgery (h : IsASurgery k M N) :
    ASurgeryEquivalent k M N ∧ ASurgeryEquivalent k N M :=
  ⟨Relation.EqvGen.rel _ _ (Or.inl h),
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h))⟩

/-- Property. Manifolds between which there is an orientation-preserving diffeomorphism are
`A_k`-surgery equivalent, for every `k`. -/
theorem aSurgeryEquivalent_of_diffeomorphic (k : ℕ)
    (h : M.orientation.Diffeomorphic N.orientation) : ASurgeryEquivalent k M N :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Property (the smallest such relation). An equivalence relation on closed oriented
3-manifolds which relates every manifold to the results of the `A_k`-surgeries on it, and
every two manifolds between which there is an orientation-preserving diffeomorphism, contains
`A_k`-surgery equivalence. -/
theorem of_aSurgeryEquivalent_of_equivalence (k : ℕ)
    {r : BordismB.ClosedOrientedManifold 3 → BordismB.ClosedOrientedManifold 3 → Prop}
    (hr : Equivalence r) (hsurg : ∀ M N, IsASurgery k M N → r M N)
    (hdiff : ∀ M N : BordismB.ClosedOrientedManifold 3,
      M.orientation.Diffeomorphic N.orientation → r M N)
    (h : ASurgeryEquivalent k M N) : r M N := by
  induction h with
  | rel M N h =>
    rcases h with h | h
    · exact hsurg M N h
    · exact hdiff M N h
  | refl M => exact hr.refl M
  | symm M N _ ih => exact hr.symm ih
  | trans M N P _ _ ih ih' => exact hr.trans ih ih'

/-- Property (finite chains). Two closed oriented 3-manifolds are `A_k`-surgery equivalent
exactly when a finite chain leads from one to the other in which each step is an `A_k`-surgery,
the inverse of one, or an orientation-preserving diffeomorphism. -/
theorem aSurgeryEquivalent_iff_reflTransGen :
    ASurgeryEquivalent k M N ↔
      Relation.ReflTransGen (fun P Q : BordismB.ClosedOrientedManifold 3 =>
        IsASurgery k P Q ∨ IsASurgery k Q P ∨ P.orientation.Diffeomorphic Q.orientation) M N := by
  unfold ASurgeryEquivalent
  rw [← Relation.EqvGen.reflTransGen_symmGen]
  constructor
  · intro h'
    refine Relation.ReflTransGen.mono (fun P Q h => ?_) _ _ h'
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)
  · intro h'
    refine Relation.ReflTransGen.mono (fun P Q h => ?_) _ _ h'
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)

/-- Property. `A_0`-surgery equivalence is orientation-preserving diffeomorphism, there being no
`A_0`-surgery. -/
theorem aSurgeryEquivalent_zero_iff :
    ASurgeryEquivalent 0 M N ↔ M.orientation.Diffeomorphic N.orientation := by
  rw [Clasper.aSurgeryEquivalent_iff_yEquivalent]
  exact Clasper.yEquivalent_zero_iff

/-- Example (`A_1`-surgery equivalence is not diffeomorphism).  The flat 3-torus is `A_1`-surgery
equivalent to a closed oriented 3-manifold to which it is not related by an
orientation-preserving diffeomorphism, that is, to which it is not `A_0`-surgery equivalent. -/
theorem exists_aSurgeryEquivalent_one_torus_not_diffeomorphic :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      ASurgeryEquivalent 1 InstantonFloer.TorusAxis.closedManifold N ∧
        ¬ InstantonFloer.TorusAxis.closedManifold.orientation.Diffeomorphic N.orientation ∧
        ¬ ASurgeryEquivalent 0 InstantonFloer.TorusAxis.closedManifold N := by
  obtain ⟨N, hN, h, h0⟩ := YSurgerySanity.exists_yEquivalent_one_torus_not_diffeomorphic
  exact ⟨N, Clasper.aSurgeryEquivalent_iff_yEquivalent.2 hN, h,
    fun h' => h0 (Clasper.aSurgeryEquivalent_iff_yEquivalent.1 h')⟩

/-- Example. The 3-sphere and the 3-sphere with the opposite orientation are `A_k`-surgery
equivalent for every `k`: a reflection is an orientation-preserving diffeomorphism between
them. -/
theorem aSurgeryEquivalent_unitSphere_reverse (k : ℕ) :
    ASurgeryEquivalent k (BordismB.unitSphere 3) (BordismB.unitSphere 3).reverse :=
  aSurgeryEquivalent_of_diffeomorphic k (Manifold.Orientation.diffeomorphic_neg_sphereOrientation 3)

/-- Example. The result of the `A_1`-surgery on the Y-clasper of the 3-sphere is `A_1`-surgery
equivalent to the 3-sphere. -/
theorem exists_aSurgeryEquivalent_one_unitSphere :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsASurgery 1 (BordismB.unitSphere 3) N ∧ ASurgeryEquivalent 1 (BordismB.unitSphere 3) N := by
  obtain ⟨N, hN⟩ := exists_isASurgery_one_unitSphere
  exact ⟨N, hN, (aSurgeryEquivalent_of_isASurgery hN).1⟩

/-- Property. Emptiness is an invariant of `A_k`-surgery equivalence. -/
theorem isEmpty_iff_of_aSurgeryEquivalent (h : ASurgeryEquivalent k M N) :
    IsEmpty M.carrier ↔ IsEmpty N.carrier :=
  (Clasper.aSurgeryEquivalent_iff_yEquivalent.1 h).isEmpty_iff

/-- Non-example. The empty manifold is not `A_k`-surgery equivalent to the 3-sphere. -/
theorem not_aSurgeryEquivalent_empty_unitSphere (k : ℕ) :
    ¬ ASurgeryEquivalent k (BordismB.ClosedOrientedManifold.empty 3) (BordismB.unitSphere 3) :=
  fun h => YSurgerySanity.not_yEquivalent_empty_unitSphere k
    (Clasper.aSurgeryEquivalent_iff_yEquivalent.1 h)

/-- Property. Connectedness is an invariant of `A_k`-surgery equivalence. -/
theorem connectedSpace_iff_of_aSurgeryEquivalent (h : ASurgeryEquivalent k M N) :
    ConnectedSpace M.carrier ↔ ConnectedSpace N.carrier :=
  (Clasper.aSurgeryEquivalent_iff_yEquivalent.1 h).connectedSpace_iff

/-- Non-example. The disjoint union of two 3-spheres is not `A_k`-surgery equivalent to the
3-sphere. -/
theorem not_aSurgeryEquivalent_sum_unitSphere (k : ℕ) :
    ¬ ASurgeryEquivalent k ((BordismB.unitSphere 3).sum (BordismB.unitSphere 3))
      (BordismB.unitSphere 3) :=
  fun h => YSurgerySanity.not_yEquivalent_sum_unitSphere k
    (Clasper.aSurgeryEquivalent_iff_yEquivalent.1 h)

/-- Property (the relation of the source, on connected manifolds). Two connected closed oriented
3-manifolds are `A_k`-surgery equivalent exactly when they are related by the equivalence
relation generated, among connected closed oriented 3-manifolds, by the `A_k`-surgeries and the
orientation-preserving diffeomorphisms: a chain between connected manifolds passes through
connected manifolds only. -/
theorem aSurgeryEquivalent_iff_eqvGen_connected
    {M N : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier}} :
    ASurgeryEquivalent k M.1 N.1 ↔
      Relation.EqvGen
        (fun A B : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier} =>
          IsASurgery k A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation) M N := by
  have e : (fun A B : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier} =>
      IsASurgery k A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation) =
      fun A B => IsYSurgery k A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation := by
    funext A B
    rw [Clasper.isASurgery_iff_isYSurgery]
  rw [e, Clasper.aSurgeryEquivalent_iff_yEquivalent]
  exact Clasper.yEquivalent_iff_eqvGen_connected

/-- Property. Being an integral homology sphere is an invariant of `A_k`-surgery
equivalence. -/
theorem isIntegralHomologySphere_iff_of_aSurgeryEquivalent (h : ASurgeryEquivalent k M N) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  (Clasper.aSurgeryEquivalent_iff_yEquivalent.1 h).isIntegralHomologySphere_iff

end Equivalence

/-- Non-example (connected manifolds). There is a closed oriented 3-manifold homeomorphic to
`S¹ × S²`, the result of the zero surgery on the unknot; it is connected, but for every `k` it
is not `A_k`-surgery equivalent to the 3-sphere, and no `A_k`-surgery leads from the 3-sphere
to it or from it to the 3-sphere: the first homology of the sphere is trivial, and that of
`S¹ × S²` is infinite cyclic. -/
theorem exists_connected_not_aSurgeryEquivalent_unitSphere :
    ∃ P : BordismB.ClosedOrientedManifold 3,
      Nonempty (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ P.carrier) ∧
        ConnectedSpace P.carrier ∧
        ∀ k, ¬ ASurgeryEquivalent k (BordismB.unitSphere 3) P ∧
          ¬ IsASurgery k (BordismB.unitSphere 3) P ∧ ¬ IsASurgery k P (BordismB.unitSphere 3) := by
  obtain ⟨P, hP, hc, h⟩ := YSurgerySanity.exists_connected_not_yEquivalent_unitSphere
  exact ⟨P, hP, hc, fun k => ⟨fun h' => (h k).1 (Clasper.aSurgeryEquivalent_iff_yEquivalent.1 h'),
    fun h' => (h k).2.1 (Clasper.isASurgery_iff_isYSurgery.1 h'),
    fun h' => (h k).2.2 (Clasper.isASurgery_iff_isYSurgery.1 h')⟩⟩

end Clasper.ASurgerySanity

import Canon.Jacobi.StateSurface
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.ConwayState.Vanish
import Canon.Lemmas.MelvinMorton.SymbolValues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for state surfaces of closed Jacobi diagrams

The state surface of a closed diagram is given by its ribbon graph. The tests read the surface
off the ribbon graph: its boundary circles are the cycles of the walk along the boundary, from a
band end along the band and then along the disc to the next band end, together with the discs
of the isolated vertices, and its Euler characteristic is the number of discs minus the number
of bands.

The state surface has the disc of the Wilson loop, a disc for every trivalent vertex and a band
for every edge; at a vertex marked `+` the band ends follow each other in the cyclic order of
the vertex, at a vertex marked `-` in the opposite order, and around the disc of the Wilson loop
the legs are met against the direction of the loop. Its Euler characteristic is one minus the
degree of the diagram, whatever the state.

The surfaces of small diagrams are computed: a chord gives an annulus; two chords side by side or
nested give a sphere with three holes and two crossing chords a torus with one hole; the tripod
gives a sphere with three holes in the state `+` and a torus with one hole in the state `-`; the
diagram `H` has four boundary circles when both vertices are marked `+` and two in the three
other states, so that the signed sum of `N` to the number of boundary circles is `N ^ 4 - N ^ 2`.

Changing the marking at a vertex is a regluing: two of the three bands at the vertex are cut,
the loose ends are exchanged and glued back, and the result is the state surface of the new
state with the names of the two band ends exchanged. The same regluing is the passage to the
diagram in which two slots of the vertex have exchanged their partners.

The Wilson loop of a closed diagram is presented cut at a point and the vertices and legs have
names: diagrams that differ by these choices have the same state surfaces up to the names of the
band ends and of the discs. The symbol of the Alexander–Conway power series on a closed diagram
is the sum, over the states whose surface has one boundary circle, of the products of the
markings; in a closed diagram with a trivalent vertex joined to three further trivalent
vertices these states cancel, and the diagram `fragment` of degree four is an example.
-/

namespace Jacobi

namespace StateSurfaceTest

open Combinatorics TangleDiagram RibbonGraph SmallDiagram

/-! ### The surface of a ribbon graph -/

section surfaces

variable {V H V' H' : Type*} [Finite V] [Finite H] [Finite V'] [Finite H']

/-- The walk along the boundary of the surface of a ribbon graph, the surface with a disc for
every vertex and a band for every edge: from a half-edge, the end of a band, go along the band
to its other end and then along the boundary of the disc to the next half-edge. -/
def boundaryWalk (G : RibbonGraph V H) : Equiv.Perm H :=
  G.next * Function.Involutive.toPerm G.flip G.flip_flip

/-- The number of boundary circles of the surface of a ribbon graph. The boundary circles that
run along a band are the cycles of the walk along the boundary; the others are the boundaries of
the discs of the isolated vertices. -/
noncomputable def numBoundary (G : RibbonGraph V H) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (boundaryWalk G))) +
    Nat.card {v : V // ∀ h, G.vert h ≠ v}

/-- The Euler characteristic of the surface of a ribbon graph: the number of vertices minus the
number of edges, an edge having two half-edges. -/
noncomputable def eulerChar (_ : RibbonGraph V H) : ℤ :=
  (Nat.card V : ℤ) - (Nat.card H / 2 : ℕ)

/-- The ribbon graph of the surface obtained by cutting the bands with the ends `a` and `b`
across, exchanging the two pieces that are cut off, and gluing them back: the half-edge `a` is
now joined to what was the other end of `b`, and the half-edge `b` to what was the other end of
`a`. -/
def reglue [DecidableEq H] (G : RibbonGraph V H) (a b : H) : RibbonGraph V H where
  vert := G.vert
  flip h := Equiv.swap a b (G.flip (Equiv.swap a b h))
  flip_flip h := by
    rw [Equiv.swap_apply_self, G.flip_flip, Equiv.swap_apply_self]
  flip_ne h hh := G.flip_ne (Equiv.swap a b h) ((Equiv.swap_apply_eq_iff).mp hh)
  next := G.next
  vert_next := G.vert_next
  exists_pow_next_eq := G.exists_pow_next_eq

/-- The same ribbon graph with its half-edges renamed along `e` and its vertices along `f`. -/
def relabel (G : RibbonGraph V H) (e : H ≃ H') (f : V ≃ V') : RibbonGraph V' H' where
  vert h := f (G.vert (e.symm h))
  flip h := e (G.flip (e.symm h))
  flip_flip h := by
    rw [Equiv.symm_apply_apply, G.flip_flip, Equiv.apply_symm_apply]
  flip_ne h hh := G.flip_ne (e.symm h) (e.injective (by rw [hh, Equiv.apply_symm_apply]))
  next := e.permCongr G.next
  vert_next h := by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, G.vert_next]
  exists_pow_next_eq h h' hh := by
    obtain ⟨n, hn⟩ := G.exists_pow_next_eq (e.symm h) (e.symm h') (f.injective hh)
    refine ⟨n, ?_⟩
    have hpow : e.permCongr G.next ^ n = e.permCongr (G.next ^ n) :=
      (map_pow e.permCongrHom G.next n).symm
    rw [hpow, Equiv.permCongr_apply, hn, Equiv.apply_symm_apply]

/-- Property. Two ribbon graphs with the same vertices of the half-edges, the same edges and the
same cyclic orders are equal. -/
theorem eq_of_vert_of_flip_of_next {G G' : RibbonGraph V H} (hv : G.vert = G'.vert)
    (hf : G.flip = G'.flip) (hn : G.next = G'.next) : G = G' := by
  cases G
  cases G'
  congr

/-- Property. Regluing twice at the same two band ends gives the surface back. -/
theorem reglue_reglue [DecidableEq H] (G : RibbonGraph V H) (a b : H) :
    reglue (reglue G a b) a b = G := by
  refine eq_of_vert_of_flip_of_next rfl (funext fun x => ?_) rfl
  change Equiv.swap a b (Equiv.swap a b (G.flip (Equiv.swap a b (Equiv.swap a b x)))) = G.flip x
  rw [Equiv.swap_apply_self, Equiv.swap_apply_self]

/-- Property. Renaming the band ends and the discs of a surface does not change the number of
its boundary circles. -/
theorem numBoundary_relabel (G : RibbonGraph V H) (e : H ≃ H') (f : V ≃ V') :
    numBoundary (relabel G e f) = numBoundary G := by
  have hmul : boundaryWalk (relabel G e f) = e.permCongr (boundaryWalk G) := by
    refine Equiv.ext fun x => ?_
    change e (G.next (e.symm (e (G.flip (e.symm x))))) = e (G.next (G.flip (e.symm x)))
    rw [Equiv.symm_apply_apply]
  unfold numBoundary
  rw [hmul]
  congr 1
  · exact (Nat.card_congr (Quotient.congr e fun x y =>
      (Equiv.Perm.sameCycle_permCongr e (boundaryWalk G) x y).symm)).symm
  · refine (Nat.card_congr (f.subtypeEquiv fun c => ?_)).symm
    constructor
    · intro hc h' hh
      exact hc (e.symm h') (f.injective hh)
    · intro hc h hh
      refine hc (e h) ?_
      change f (G.vert (e.symm (e h))) = f c
      rw [Equiv.symm_apply_apply, hh]

end surfaces


/-! ### The discs, the bands and the order of the band ends -/

section general

variable (D : TangleDiagram Unit) (s : D.V → ℤˣ)

/-- Property. The three band ends at a trivalent vertex are glued to the disc of the vertex, and
the ends of the legs on the Wilson loop to the disc of the loop. -/
theorem vert_stateSurface (v : D.V) (k : Fin 3) (l : D.L) :
    (D.stateSurface s).vert (Sum.inl (v, k)) = some v ∧
      (D.stateSurface s).vert (Sum.inr l) = none :=
  ⟨rfl, rfl⟩

/-- Property. At a vertex marked `+` the band ends follow each other in the cyclic order of the
vertex: after the half-edge in slot `k` comes the one in slot `k + 1`. -/
theorem next_stateSurface_of_eq_one {v : D.V} (h : s v = 1) (k : Fin 3) :
    (D.stateSurface s).next (Sum.inl (v, k)) = Sum.inl (v, k + 1) := by
  change Sum.inl (v, (finRotate 3 ^ (s v : ℤ)) k) = _
  rw [h, Units.val_one, zpow_one, finRotate_apply]

/-- Property. At a vertex marked `-` the band ends follow each other in the opposite cyclic
order: after the half-edge in slot `k` comes the one in slot `k - 1`. -/
theorem next_stateSurface_of_eq_neg_one {v : D.V} (h : s v = -1) (k : Fin 3) :
    (D.stateSurface s).next (Sum.inl (v, k)) = Sum.inl (v, k - 1) := by
  change Sum.inl (v, (finRotate 3 ^ (s v : ℤ)) k) = _
  have h3 : ∀ k : Fin 3, (finRotate 3)⁻¹ k = k - 1 := by decide
  rw [h, Units.val_neg, Units.val_one, zpow_neg_one, h3]

/-- Property. Around the disc of the Wilson loop, in the positive sense of the surface, the leg
that follows `l` along the loop is met before `l`: the boundary of the disc is run against the
loop. -/
theorem next_stateSurface_next_leg (l : D.L) (hl : l ∈ D.legs ()) :
    (D.stateSurface s).next (Sum.inr ((D.legs ()).next l hl)) = Sum.inr l := by
  change Sum.inr ((D.legs ()).formPerm⁻¹ ((D.legs ()).next l hl)) = _
  rw [← List.formPerm_apply_mem_eq_next (D.legs_nodup ()) l hl]
  exact congrArg Sum.inr (Equiv.symm_apply_apply _ _)

/-- Property. The bands are the edges of the graph: the other end of the band at a half-edge is
the other half of its edge. -/
theorem flip_stateSurface (x : HalfEdge D.V D.L) :
    (D.stateSurface s).flip x = D.graph.pair x :=
  rfl

/-- Value. The Euler characteristic of a state surface is one minus the degree of the diagram:
it does not depend on the state. -/
theorem eulerChar_stateSurface : eulerChar (D.stateSurface s) = 1 - (D.degree : ℤ) := by
  unfold eulerChar TangleDiagram.degree
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  have h : (Fintype.card D.V * 3 + Fintype.card D.L) / 2 =
      Fintype.card D.V + (Fintype.card D.V + Fintype.card D.L) / 2 := by omega
  rw [h]
  push_cast
  ring

end general


/-! ### The surfaces of small diagrams -/

section values

/-- The diagram `H` on the Wilson loop: two trivalent vertices joined by an edge, each with two
legs. The legs `0` and `1` are at the vertex `0`, the legs `3` and `2` at the vertex `1`, and
the loop meets the legs in the order `2, 0, 1, 3`, so that the diagram can be drawn in the plane
inside the loop, loop and vertices counterclockwise. -/
def hDiagram : TangleDiagram Unit where
  V := Fin 2
  L := Fin 4
  graph :=
    { pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
        Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 1) *
        Equiv.swap (Sum.inl (1, 1)) (Sum.inr 3) * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 2)
      pair_pair := by decide
      pair_ne := by decide }
  legs := fun _ => [2, 0, 1, 3]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := by
    intro v
    fin_cases v
    · exact ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (0, 1), rfl, by decide⟩⟩
    · exact ⟨3, Relation.ReflTransGen.single ⟨Sum.inl (1, 1), rfl, by decide⟩⟩

/-- The closed diagram of degree four in which the trivalent vertex `0` is joined to the three
further trivalent vertices `1`, `2` and `3`. The vertices `1` and `2` are joined by an edge and
carry the legs `0` and `1`, the vertex `3` carries the legs `2` and `3`, and the loop meets the
legs in the order `0, 2, 1, 3`. -/
def fragment : TangleDiagram Unit where
  V := Fin 4
  L := Fin 4
  graph :=
    { pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
        Equiv.swap (Sum.inl (0, 1)) (Sum.inl (2, 0)) *
        Equiv.swap (Sum.inl (0, 2)) (Sum.inl (3, 0)) *
        Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 0) *
        Equiv.swap (Sum.inl (2, 1)) (Sum.inr 1) * Equiv.swap (Sum.inl (3, 1)) (Sum.inr 2) *
        Equiv.swap (Sum.inl (3, 2)) (Sum.inr 3)
      pair_pair := by decide
      pair_ne := by decide }
  legs := fun _ => [0, 2, 1, 3]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := by
    intro v
    fin_cases v
    · exact ⟨0, Relation.ReflTransGen.head (b := Sum.inl 1) ⟨Sum.inl (0, 0), rfl, by decide⟩
        (Relation.ReflTransGen.single ⟨Sum.inl (1, 2), rfl, by decide⟩)⟩
    · exact ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (1, 2), rfl, by decide⟩⟩
    · exact ⟨1, Relation.ReflTransGen.single ⟨Sum.inl (2, 1), rfl, by decide⟩⟩
    · exact ⟨2, Relation.ReflTransGen.single ⟨Sum.inl (3, 1), rfl, by decide⟩⟩

/-- A labelling of the band ends of a closed diagram: the half-edge in slot `k` of the trivalent
vertex `v` gets the label `g v k` and the end of the leg `l` the label `f l`. -/
def face (D : TangleDiagram Unit) {β : Type} (g : D.V → Fin 3 → β) (f : D.L → β) :
    HalfEdge D.V D.L → β :=
  Sum.elim (fun x => g x.1 x.2) f

/-- Example. The state surface of a chord on the Wilson loop is an annulus: two boundary circles
and Euler characteristic zero. -/
theorem numBoundary_strut (s : strut.V → ℤˣ) :
    numBoundary (strut.stateSurface s) = 2 ∧ eulerChar (strut.stateSurface s) = 0 := by
  refine ⟨?_, by rw [eulerChar_stateSurface]; decide⟩
  have : IsEmpty strut.V := inferInstanceAs (IsEmpty Empty)
  obtain rfl : s = fun v => Empty.elim v := Subsingleton.elim _ _
  refine Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 1) _ _
    (face strut (fun v => Empty.elim v) ![0, 1]) ?_ ?_ ?_ ?_ <;> decide

/-- Value. Two chords side by side, and two nested chords, give a surface with three boundary
circles, a sphere with three holes; two crossing chords give a surface with one boundary circle,
a torus with one hole. -/
theorem numBoundary_chords (s : Empty → ℤˣ) :
    numBoundary (parallelChords.stateSurface s) = 3 ∧
      numBoundary (nestedChords.stateSurface s) = 3 ∧
        numBoundary (crossedChords.stateSurface s) = 1 := by
  obtain rfl : s = fun v => Empty.elim v := Subsingleton.elim _ _
  refine ⟨Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 2) _ _
      (face parallelChords (fun v => Empty.elim v) ![0, 2, 1, 2]) ?_ ?_ ?_ ?_,
    Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 2) _ _
      (face nestedChords (fun v => Empty.elim v) ![0, 1, 0, 2]) ?_ ?_ ?_ ?_,
    Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 4) _ _
      (face crossedChords (fun v => Empty.elim v) ![0, 0, 0, 0]) ?_ ?_ ?_ ?_⟩ <;> decide

/-- Example. The tripod, whose legs follow the loop in the cyclic order of its vertex, marked
`+`: the surface has three boundary circles and Euler characteristic `-1`, a sphere with three
holes, as for the diagram drawn in the plane without twists. -/
theorem numBoundary_tripod_plus :
    numBoundary (tripod.stateSurface fun _ => 1) = 3 ∧
      eulerChar (tripod.stateSurface fun _ => 1) = -1 := by
  refine ⟨Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 2) _ _
    (face tripod (fun _ k => k) fun l : Fin 3 => l + 1) ?_ ?_ ?_ ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · rw [eulerChar_stateSurface]; decide

/-- Value. The tripod marked `-`: the surface has one boundary circle, a torus with one hole. -/
theorem numBoundary_tripod_minus : numBoundary (tripod.stateSurface fun _ => -1) = 1 := by
  refine Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 6) _ _
    (face tripod (fun _ _ => 0) fun _ => 0) ?_ ?_ ?_ ?_ <;> decide

/-- Value. Cutting two chords side by side and exchanging the loose ends gives two crossing
chords: the regluing turns the sphere with three holes into the torus with one hole. -/
theorem reglue_stateSurface_parallelChords (s : Empty → ℤˣ) :
    reglue (parallelChords.stateSurface s) (Sum.inr (1 : Fin 4)) (Sum.inr (2 : Fin 4)) =
      crossedChords.stateSurface s := by
  obtain rfl : s = fun v => Empty.elim v := Subsingleton.elim _ _
  refine eq_of_vert_of_flip_of_next rfl (funext fun x => ?_) rfl
  rcases x with ⟨v, _⟩ | l
  · exact Empty.elim v
  · fin_cases l <;> decide

/-- Non-example. The two state surfaces of the tripod are different surfaces: the marking is not
ignored. -/
theorem stateSurface_tripod_ne :
    tripod.stateSurface (fun _ => 1) ≠ tripod.stateSurface fun _ => -1 := fun h => by
  have h1 := numBoundary_tripod_plus.1
  rw [h, numBoundary_tripod_minus] at h1
  exact absurd h1 (by decide)

/-- Value. The diagram `H`: four boundary circles when both vertices are marked `+`, and two in
each of the three other states. -/
theorem numBoundary_hDiagram :
    numBoundary (hDiagram.stateSurface ![1, 1]) = 4 ∧
      numBoundary (hDiagram.stateSurface ![-1, 1]) = 2 ∧
        numBoundary (hDiagram.stateSurface ![1, -1]) = 2 ∧
          numBoundary (hDiagram.stateSurface ![-1, -1]) = 2 := by
  refine ⟨Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 3) _ _
      (face hDiagram ![![0, 1, 2], ![1, 0, 3]] ![2, 0, 1, 3]) ?_ ?_ ?_ ?_,
    Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 8) _ _
      (face hDiagram ![![0, 0, 0], ![0, 0, 1]] ![0, 0, 0, 1]) ?_ ?_ ?_ ?_,
    Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 8) _ _
      (face hDiagram ![![0, 0, 1], ![0, 0, 0]] ![1, 0, 0, 0]) ?_ ?_ ?_ ?_,
    Equiv.Perm.natCard_cycles_add_natCard_unmet (m := 6) _ _
      (face hDiagram ![![0, 1, 0], ![0, 1, 0]] ![0, 1, 1, 0]) ?_ ?_ ?_ ?_⟩ <;> decide

/-- Example. The diagram `fragment`, in which a trivalent vertex is joined to three further
trivalent vertices: with all vertices marked `+` the surface has one boundary circle; it still
has one when the marking of the vertex `3` is switched, and it has three when the marking of
the vertex `0` is switched instead. -/
theorem numBoundary_fragment :
    numBoundary (fragment.stateSurface ![1, 1, 1, 1]) = 1 ∧
      numBoundary (fragment.stateSurface ![1, 1, 1, -1]) = 1 ∧
        numBoundary (fragment.stateSurface ![-1, 1, 1, 1]) = 3 := by
  refine ⟨Equiv.Perm.natCard_cycles_add_natCard_unmet_of_pow _ _
      (face fragment (fun _ _ => (0 : Fin 1)) fun _ => 0)
      (fun _ => Sum.inl ((0 : Fin 4), (0 : Fin 3)))
      (face fragment ![![0, 7, 3], ![6, 1, 13], ![2, 8, 12], ![15, 4, 10]] ![5, 11, 9, 14])
      ?_ ?_ ?_ ?_,
    Equiv.Perm.natCard_cycles_add_natCard_unmet_of_pow _ _
      (face fragment (fun _ _ => (0 : Fin 1)) fun _ => 0)
      (fun _ => Sum.inl ((0 : Fin 4), (0 : Fin 3)))
      (face fragment ![![0, 12, 3], ![11, 1, 7], ![2, 13, 6], ![15, 9, 4]] ![10, 5, 14, 8])
      ?_ ?_ ?_ ?_,
    Equiv.Perm.natCard_cycles_add_natCard_unmet_of_pow _ _
      (face fragment ![![0, 1, 2], ![2, 0, 1], ![0, 1, 1], ![1, 2, 1]] ![2, 1, 1, 1])
      ![Sum.inl ((0 : Fin 4), (0 : Fin 3)), Sum.inl ((0 : Fin 4), (1 : Fin 3)),
        Sum.inl ((0 : Fin 4), (2 : Fin 3))]
      (face fragment ![![0, 0, 0], ![3, 1, 6], ![2, 1, 5], ![8, 1, 3]] ![2, 4, 2, 7])
      ?_ ?_ ?_ ?_⟩ <;> decide +kernel

/-- Value. The signed sum, over the states, of `N` to the number of boundary circles of the state
surface is `N ^ 3 - N` for the tripod and `N ^ 4 - N ^ 2` for the diagram `H`. -/
theorem sum_pow_numBoundary_stateSurface (N : ℤ) :
    ∑ s : tripod.V → ℤˣ, (∏ v, (s v : ℤ)) * N ^ numBoundary (tripod.stateSurface s) = N ^ 3 - N ∧
      ∑ s : hDiagram.V → ℤˣ, (∏ v, (s v : ℤ)) * N ^ numBoundary (hDiagram.stateSurface s) =
        N ^ 4 - N ^ 2 := by
  constructor
  · have hu : (Finset.univ : Finset (tripod.V → ℤˣ)) = {fun _ => 1, fun _ => -1} := by decide
    have p1 : ∏ _v : tripod.V, ((1 : ℤˣ) : ℤ) = 1 := by decide
    have p2 : ∏ _v : tripod.V, ((-1 : ℤˣ) : ℤ) = -1 := by decide
    rw [hu, Finset.sum_pair (by decide)]
    beta_reduce
    rw [p1, p2, numBoundary_tripod_plus.1, numBoundary_tripod_minus]
    ring
  · obtain ⟨h1, h2, h3, h4⟩ := numBoundary_hDiagram
    have hsum : ∀ F : (Fin 2 → ℤˣ) → ℤ,
        ∑ s, F s = F ![1, 1] + F ![-1, 1] + F ![1, -1] + F ![-1, -1] := fun F => by
      rw [← (finTwoArrowEquiv ℤˣ).symm.sum_comp, Fintype.sum_prod_type, UnitsInt.univ,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp only [finTwoArrowEquiv_symm_apply]
      ring
    have p1 : ∏ v : hDiagram.V, (((![1, 1] : Fin 2 → ℤˣ) v : ℤˣ) : ℤ) = 1 := by decide
    have p2 : ∏ v : hDiagram.V, (((![-1, 1] : Fin 2 → ℤˣ) v : ℤˣ) : ℤ) = -1 := by decide
    have p3 : ∏ v : hDiagram.V, (((![1, -1] : Fin 2 → ℤˣ) v : ℤˣ) : ℤ) = -1 := by decide
    have p4 : ∏ v : hDiagram.V, (((![-1, -1] : Fin 2 → ℤˣ) v : ℤˣ) : ℤ) = 1 := by decide
    refine (hsum _).trans ?_
    rw [p1, p2, p3, p4, h1, h2, h3, h4]
    ring

end values


/-! ### Switching the marking at a vertex -/

section switching

variable (D : TangleDiagram Unit) (s : D.V → ℤˣ)

/-- Property. Switching the marking at a vertex `v` is a regluing: cut the bands at two of the
three half-edges of `v`, exchange the two pieces that are cut off, and glue them back. The result
is the state surface of the state with the opposite marking at `v`, the two band ends at `v`
having exchanged their names. -/
theorem stateSurface_update_neg (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    D.stateSurface (Function.update s v (-s v)) =
      relabel (reglue (D.stateSurface s) (Sum.inl (v, i)) (Sum.inl (v, j)))
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) (Equiv.refl _) := by
  have hrot : ∀ i j : Fin 3, i ≠ j → ∀ k,
      Equiv.swap i j (finRotate 3 (Equiv.swap i j k)) = (finRotate 3)⁻¹ k := by decide
  have hrot' : ∀ i j : Fin 3, i ≠ j → ∀ k,
      Equiv.swap i j ((finRotate 3)⁻¹ (Equiv.swap i j k)) = finRotate 3 k := by decide
  have hin : ∀ p : D.V × Fin 3,
      Equiv.swap (Sum.inl (v, i) : HalfEdge D.V D.L) (Sum.inl (v, j)) (Sum.inl p) =
        Sum.inl (Equiv.swap (v, i) (v, j) p) := fun p => Sum.inl_injective.swap_apply _ _ _
  have hv : ∀ k, Equiv.swap (v, i) (v, j) (v, k) = (v, Equiv.swap i j k) := fun k =>
    (Prod.mk_right_injective v).swap_apply _ _ _
  have hw : ∀ w k, w ≠ v → Equiv.swap (v, i) (v, j) (w, k) = (w, k) := fun w k h =>
    Equiv.swap_apply_of_ne_of_ne (fun h' => h (congrArg Prod.fst h'))
      fun h' => h (congrArg Prod.fst h')
  have hr : ∀ l : D.L,
      Equiv.swap (Sum.inl (v, i) : HalfEdge D.V D.L) (Sum.inl (v, j)) (Sum.inr l) = Sum.inr l :=
    fun l => Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  refine eq_of_vert_of_flip_of_next ?_ ?_ ?_
  · funext x
    change _ = (D.stateSurface s).vert (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)
    rcases x with ⟨w, k⟩ | l
    · by_cases h : w = v
      · subst h; rw [hin, hv]; rfl
      · rw [hin, hw w k h]; rfl
    · rw [hr]; rfl
  · funext x
    change _ = Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) ((D.stateSurface s).flip
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
          (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x))))
    rw [Equiv.swap_apply_self, Equiv.swap_apply_self]
    rfl
  · refine Equiv.ext fun x => ?_
    change _ = Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
      ((D.stateSurface s).next (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x))
    rcases x with ⟨w, k⟩ | l
    · by_cases h : w = v
      · subst h
        rw [hin, hv]
        change Sum.inl (w, (finRotate 3 ^ ((Function.update s w (-s w) w : ℤˣ) : ℤ)) k) =
          Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j))
            (Sum.inl (w, (finRotate 3 ^ (s w : ℤ)) (Equiv.swap i j k)))
        rw [hin, hv, Function.update_self]
        rcases Int.units_eq_one_or (s w) with h1 | h1
        · rw [h1, Units.val_neg, Units.val_one, zpow_neg_one, zpow_one, hrot i j hij]
        · rw [h1, neg_neg, Units.val_neg, Units.val_one, zpow_neg_one, zpow_one, hrot' i j hij]
      · rw [hin, hw w k h]
        change Sum.inl (w, (finRotate 3 ^ ((Function.update s v (-s v) w : ℤˣ) : ℤ)) k) =
          Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (w, (finRotate 3 ^ (s w : ℤ)) k))
        rw [hin, hw w _ h, Function.update_of_ne h]
    · rw [hr]
      exact (hr _).symm

/-- Link. The regluing at two half-edges of a vertex is the passage to the diagram in which the
two slots of the vertex have exchanged their partners, the diagram of the antisymmetry
relation. -/
theorem stateSurface_swapSlots (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).stateSurface s =
      reglue (D.stateSurface s) (Sum.inl (v, i)) (Sum.inl (v, j)) :=
  eq_of_vert_of_flip_of_next rfl rfl rfl

/-- Property. Switching the marking at a vertex does not change the Euler characteristic, and
the number of boundary circles of the new surface is that of the reglued one. -/
theorem numBoundary_stateSurface_update_neg (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    numBoundary (D.stateSurface (Function.update s v (-s v))) =
        (numBoundary (reglue (D.stateSurface s) (Sum.inl (v, i)) (Sum.inl (v, j)))) ∧
      eulerChar (D.stateSurface (Function.update s v (-s v))) = eulerChar (D.stateSurface s) := by
  refine ⟨?_, ?_⟩
  · rw [stateSurface_update_neg D s v hij, numBoundary_relabel]
  · rw [eulerChar_stateSurface, eulerChar_stateSurface]

end switching


/-! ### Harmless choices and the Alexander–Conway weight system -/

section harmless

variable (D : TangleDiagram Unit)

/-- Property. Two closed diagrams that are identified in the space of closed diagrams, by
bijections of their vertices and legs that carry the graph to the graph and the legs along the
loop to the legs along the loop up to a rotation, have the same state surfaces up to the names
of the band ends and of the discs: the cut of the Wilson loop and the names are harmless. -/
theorem exists_stateSurface_eq_map_of_iso {D E : TangleDiagram Unit}
    (h : TangleDiagram.Iso (fun _ : Unit => SiteKind.circle) D E) :
    ∃ (f : D.V ≃ E.V) (e : HalfEdge D.V D.L ≃ HalfEdge E.V E.L), ∀ s : D.V → ℤˣ,
      E.stateSurface (s ∘ f.symm) = relabel (D.stateSurface s) e (Equiv.optionCongr f) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hperm : ∀ x : D.L, (E.legs ()).formPerm (g x) = g ((D.legs ()).formPerm x) := fun x => by
    rw [List.formPerm_eq_of_isRotated (E.legs_nodup ()) (hlegs ()),
      List.formPerm_map_apply g.injective]
  refine ⟨f, Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g, fun s => ?_⟩
  refine eq_of_vert_of_flip_of_next ?_ ?_ ?_
  · funext x
    rcases x with ⟨w, k⟩ | l
    · change some w = some (f (f.symm w))
      rw [Equiv.apply_symm_apply]
    · rfl
  · funext x
    change E.graph.pair x = _
    rw [hgraph]
    rfl
  · refine Equiv.ext fun x => ?_
    rcases x with ⟨w, k⟩ | l
    · change Sum.inl (w, (finRotate 3 ^ (s (f.symm w) : ℤ)) k) =
        Sum.inl (f (f.symm w), (finRotate 3 ^ (s (f.symm w) : ℤ)) k)
      rw [Equiv.apply_symm_apply]
    · change Sum.inr ((E.legs ()).formPerm⁻¹ l) =
        Sum.inr (g ((D.legs ()).formPerm⁻¹ (g.symm l)))
      refine congrArg Sum.inr ?_
      rw [Equiv.Perm.inv_eq_iff_eq, hperm]
      exact ((congrArg g (Equiv.apply_symm_apply (D.legs ()).formPerm (g.symm l))).trans
        (g.apply_symm_apply l)).symm

/-- Property. The state surface has one boundary circle exactly when the walk along its
boundary, from a band end along the band and then along the disc to the next band end, runs
through all the band ends in one cycle. -/
theorem numBoundary_stateSurface_eq_one_iff (s : D.V → ℤˣ) :
    numBoundary (D.stateSurface s) = 1 ↔
      ∀ x y, (boundaryWalk (D.stateSurface s)).SameCycle x y := by
  unfold numBoundary
  rcases isEmpty_or_nonempty D.L with hL | ⟨⟨l⟩⟩
  · have hV : IsEmpty D.V := ⟨fun v => by
      obtain ⟨l, -⟩ := D.linked_leg v
      exact hL.false l⟩
    have hH : IsEmpty (HalfEdge D.V D.L) := ⟨fun x => x.elim (fun y => hV.false y.1) hL.false⟩
    have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        (boundaryWalk (D.stateSurface s)))) = 0 := by
      have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid
          (boundaryWalk (D.stateSurface s)))) :=
        ⟨fun q => Quotient.inductionOn q fun x => hH.false x⟩
      exact Nat.card_of_isEmpty
    have h2 : Nat.card {c : Option D.V // ∀ h, (D.stateSurface s).vert h ≠ c} = 1 := by
      have : Unique {c : Option D.V // ∀ h, (D.stateSurface s).vert h ≠ c} :=
        { default := ⟨none, fun h => hH.elim h⟩
          uniq := fun c => by
            rcases c with ⟨c, hc⟩
            cases c with
            | none => rfl
            | some v => exact (hV.false v).elim }
      exact Nat.card_unique
    rw [h1, h2]
    exact ⟨fun _ x => hH.elim x, fun _ => rfl⟩
  · have h2 : Nat.card {c : Option D.V // ∀ h, (D.stateSurface s).vert h ≠ c} = 0 := by
      have : IsEmpty {c : Option D.V // ∀ h, (D.stateSurface s).vert h ≠ c} := ⟨fun c => by
        rcases c with ⟨_ | v, hc⟩
        · exact hc (Sum.inr l) rfl
        · exact hc (Sum.inl (v, 0)) rfl⟩
      exact Nat.card_of_isEmpty
    rw [h2, add_zero, Nat.card_eq_one_iff_unique]
    constructor
    · rintro ⟨hsub, -⟩ x y
      exact Quotient.exact (hsub.elim (Quotient.mk _ x) (Quotient.mk _ y))
    · intro h
      exact ⟨⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (h x y)⟩,
        ⟨Quotient.mk _ (Sum.inr l)⟩⟩

/-- Property. A closed diagram without legs has no vertices either, and its surface is the disc
of the Wilson loop, with one boundary circle and Euler characteristic one. -/
theorem numBoundary_stateSurface_of_isEmpty [IsEmpty D.L] (s : D.V → ℤˣ) :
    numBoundary (D.stateSurface s) = 1 ∧ eulerChar (D.stateSurface s) = 1 := by
  have hH : IsEmpty (HalfEdge D.V D.L) :=
    ⟨fun x => x.elim (fun y => by
      obtain ⟨l, -⟩ := D.linked_leg y.1
      exact isEmptyElim l) isEmptyElim⟩
  refine ⟨(numBoundary_stateSurface_eq_one_iff D s).mpr fun x => hH.elim x, ?_⟩
  have hV : Fintype.card D.V = 0 := Fintype.card_eq_zero_iff.mpr
    ⟨fun v => hH.false (Sum.inl (v, 0))⟩
  have hL : Fintype.card D.L = 0 := Fintype.card_eq_zero_iff.mpr inferInstance
  rw [eulerChar_stateSurface, TangleDiagram.degree, hV, hL]
  rfl

/-- Example. The Wilson loop alone, without any diagram on it: the surface is a disc. -/
theorem numBoundary_stateSurface_empty (s : Empty → ℤˣ) :
    numBoundary ((TangleDiagram.empty Unit).stateSurface s) = 1 ∧
      eulerChar ((TangleDiagram.empty Unit).stateSurface s) = 1 :=
  haveI : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
  numBoundary_stateSurface_of_isEmpty (TangleDiagram.empty Unit) s

/-- Link. The state sum of the Alexander–Conway weight system on a closed diagram, the sum of
the signs of the states in which the walk along the boundary of the ribbon graph has one cycle,
is the sum, over the states whose surface has one boundary circle, of the products of the
markings. -/
theorem conwayState_eq_sum_stateSurface :
    D.conwayState =
      ∑ s : D.V → ℤˣ, if numBoundary (D.stateSurface s) = 1 then ∏ v, (s v : ℤ) else 0 := by
  unfold TangleDiagram.conwayState
  let b : ℤˣ ≃ Bool :=
    { toFun := fun u => decide (u = 1)
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b => by cases b <;> decide }
  refine (Fintype.sum_equiv ((Equiv.refl D.V).arrowCongr b) _ _ fun s => ?_).symm
  have hrot : D.ribbonFace ((Equiv.refl D.V).arrowCongr b s) =
      (boundaryWalk (D.stateSurface s)) := by
    have hfun : (fun v => if ((Equiv.refl D.V).arrowCongr b s) v then finRotate 3
        else (finRotate 3).symm) = fun v => finRotate 3 ^ (s v : ℤ) := by
      funext v
      change (if decide (s v = 1) then finRotate 3 else (finRotate 3).symm) = _
      rcases Int.units_eq_one_or (s v) with h | h
      · rw [h]; simp
      · rw [h]
        rw [if_neg (by decide), Units.val_neg, Units.val_one, zpow_neg_one]
        rfl
    unfold TangleDiagram.ribbonFace TangleDiagram.ribbonRot
    rw [hfun]
    exact Equiv.ext fun _ => rfl
  have hsign : D.stateSign ((Equiv.refl D.V).arrowCongr b s) = ∏ v, (s v : ℤ) := by
    unfold TangleDiagram.stateSign
    refine Finset.prod_congr rfl fun v _ => ?_
    change (if decide (s v = 1) then (1 : ℤ) else -1) = _
    rcases Int.units_eq_one_or (s v) with h | h <;> rw [h] <;> simp
  rw [hrot, hsign]
  by_cases h : numBoundary (D.stateSurface s) = 1
  · rw [if_pos h, if_pos ((numBoundary_stateSurface_eq_one_iff D s).mp h)]
  · rw [if_neg h, if_neg fun h' => h ((numBoundary_stateSurface_eq_one_iff D s).mpr h')]

/-- Link. The symbol of the Alexander–Conway power series on a closed diagram is the sum, over
the states whose surface has one boundary circle, of the products of the markings. -/
theorem alexanderConwaySymbol_of_eq_sum_stateSurface :
    MelvinMorton.alexanderConwaySymbol (TangleSpace.of ℚ _ D) =
      ∑ s : D.V → ℤˣ,
        if numBoundary (D.stateSurface s) = 1 then ((∏ v, (s v : ℤ) : ℤ) : ℚ) else 0 := by
  rw [MelvinMorton.alexanderConwaySymbol_eq_conwayWeight, conwayWeight_of,
    conwayState_eq_sum_stateSurface, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · exact Int.cast_zero

/-- Property. In a closed diagram with a trivalent vertex `v` whose three edges end at three
further trivalent vertices, the states whose surface has one boundary circle cancel: the sum of
the products of their markings is zero. -/
theorem sum_stateSurface_eq_zero_of_pair_inl (v : D.V) (n : Fin 3 → D.V × Fin 3)
    (hn : ∀ i, D.graph.pair (Sum.inl (v, i)) = Sum.inl (n i)) (hv : ∀ i, (n i).1 ≠ v)
    (hinj : Function.Injective fun i => (n i).1) :
    ∑ s : D.V → ℤˣ, (if numBoundary (D.stateSurface s) = 1 then ∏ w, (s w : ℤ) else 0) = 0 := by
  rw [← conwayState_eq_sum_stateSurface]
  exact D.conwayState_eq_zero_of_tripod v n hn hv hinj

/-- Example. The diagram `fragment` has such a vertex, the vertex `0`: its eight states with one
boundary circle cancel in pairs. -/
theorem sum_stateSurface_fragment :
    ∑ s : fragment.V → ℤˣ,
      (if numBoundary (fragment.stateSurface s) = 1 then ∏ w, (s w : ℤ) else 0) = 0 :=
  sum_stateSurface_eq_zero_of_pair_inl fragment (0 : Fin 4) (fun i => (i.succ, 0))
    (fun i => by fin_cases i <;> rfl) (fun i => Fin.succ_ne_zero i) (Fin.succ_injective 3)

end harmless

end StateSurfaceTest

end Jacobi

/-
Tests of the definitions of surgery on links along graph claspers, of `C_k`-moves and of
`C_k`-equivalence.
-/
import Canon.Clasper.CMove
import Canon.Clasper.Link.Sanity
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.SurgeryEquivalent
import Canon.Lemmas.Clasper.SurgeryPush
import Canon.Lemmas.Clasper.TreeSurgery.Tame
import Canon.Lemmas.Clasper.LinkSurgeryIndependence
import Canon.Lemmas.Clasper.TrivialLeafEdge
import Canon.Lemmas.Clasper.LeafLoops
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.MoveLinking
import Canon.Lemmas.Clasper.SimpleMoveLinking
import Canon.Lemmas.Clasper.YTree
import Canon.Lemmas.Clasper.YTreeLinking
import Canon.Lemmas.Clasper.YTreeBorromean
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Clasper.CylinderEdge
import Canon.Clasper.StringLink
import Canon.Models.AxisCircles

/-!
# Tests for surgery on links and `C_k`-moves

* Surgery on a link: the result is the image of the link; surgery on the empty clasper and
  surgery outside dimension three change nothing.
* The degree of a tree clasper: its value on the Y-claspers and on the standard tree clasper.
* `C_k`-moves: there is no `C_0`-move and no move outside dimension three; in a Hausdorff
  manifold the tree clasper of a `C_k`-move has `k + 1` disk-leaves, `k - 1` nodes and `2k - 1`
  edges; a simple move is a move and needs a link that crosses a disk-leaf; the result of a move
  is taken up to equivalence.
* A `C_k`-move changes a link within the term `J_k` of the Vassiliev–Goussarov filtration; each
  disk-leaf of the tree clasper of a simple move meets the link in exactly one point.
* `C_k`-equivalence: it is an equivalence relation that contains equivalence of links and the
  moves; for `k = 0` and outside dimension three it is equivalence of links; the trefoil and the
  unknot.  Simple `C_k`-equivalence likewise; for the empty link it is equivalence of links.
  In space without a line, the circle around the line and a circle beside it are
  `C_k`-equivalent for no `k`.
* Tame claspers: in a Hausdorff manifold, with or without boundary, surgery on a tame graph
  clasper has a result, and surgery on a tame strict tree clasper of degree `k` is a `C_k`-move.
* The result of surgery: the results are the links `f ∘ γ` for the maps `f` that realise the
  surgery along some system of solid tori of the clasper; in every Hausdorff manifold, with or
  without boundary, any two results are equivalent links, whatever atlas, system of solid tori,
  new solid tori and map they are formed with.  This is also proved separately for two results
  through one system and through two systems which a diffeomorphism fixing the link carries to
  one another.
* For a strict tree clasper of any degree, surgery has a result through every system of solid
  tori, it is a move of that degree, and it is unique up to equivalence.
* A trivial disk-leaf at a tree clasper of degree `1`: every result of surgery, through every
  system of solid tori, is equivalent to the link, in every Hausdorff manifold.
* Surgery on the standard edge is a simple `C_1`-move for every link that runs once through
  each of its two disk-leaves.
* The link of two loops through the disk-leaves of the standard edge, with the standard edge as
  a simple strict tree clasper of degree `1` for it; surgery on it is a simple `C_1`-move.
* The result of that move, for the surgery map `claspSurgery` given by formulas: the two loops
  become clasped, their linking number changes from `0` to `1`, so the move is not an
  equivalence, surgery can change the type of a link, and `C_1`-equivalence is strictly coarser
  than equivalence of links.  Every map that realises the surgery along the two standard solid
  tori gives a link equivalent to this clasped one, and so not equivalent to the two loops; so
  does every result of surgery on the standard edge, and its linking integral is `4π`.
* A simple `C_1`-move changes linking numbers only of pairs of components that contain both
  components through its disk-leaves: the disk-leaves of a simple move are crossed once.
* For `k ≥ 2`, `C_k`-equivalence keeps the linking numbers of links without arcs in the model
  space, so the two loops are `C_1`-equivalent and `C_k`-equivalent for no `k ≥ 2` to every
  result of surgery on the standard edge: the moves of lower degree do not count.
* A trivial disk-leaf: for the knot through the first disk-leaf of the standard edge, whose
  second disk-leaf no strand crosses, surgery gives back the knot, an instance of the source's
  Proposition 3.4; every result of surgery, through every system of solid tori, is equivalent
  to it.
* The Y-tree, with one node and three disk-leaves, for the link of three loops: a simple strict
  tree clasper of degree `2` which is tame, the surgery being realised by the surgery maps of the
  clasps of its three edges; surgery on it is a simple `C_2`-move, which changes the link only
  near the three clasps and keeps the linking number of any two components equal to `0`.  Every
  result is equivalent to the link of the three cores at a node, the Borromean rings, and none
  is equivalent to the link of three loops: in the Borromean rings one ring does not shrink in
  the complement of the other two.  So a simple `C_2`-move can be non-trivial, and
  `C_2`-equivalence is strictly coarser than equivalence of links.
* String links: in a thickened surface `S × [0, 1]`, a manifold with boundary, the trivial string
  link on two strings over two points of an embedded plane admits a simple `C_1`-move, surgery
  on the image of the standard edge; in particular in the thickened plane, for either
  orientation, around every point of an oriented surface without boundary, and in the thickened
  2-sphere.  That the result is not equivalent to the trivial string link is not proved.
-/

namespace Clasper

namespace Link

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-! ### Surgery on a link -/

/-- The identity realises the surgery along no solid tori. -/
private theorem isTubeExchange_id_of_empty (κ ν : Fin 0 × Bool → ℝ × ℂ → M) :
    IsTubeExchange o κ ν id := by
  have h : GraphClasper.tubeCores κ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
    unfold GraphClasper.tubeCores at hp
    first
      | (obtain ⟨x, -⟩ := Set.mem_iUnion.1 hp; exact x.1.elim0)
      | (obtain ⟨x, -⟩ := hp; exact x.1.elim0)
      | (obtain ⟨x, -⟩ := hp; exact x.1.1.elim0)
      | (simp at hp; done)
      | assumption
  unfold IsTubeExchange
  try unfold IsTubeRegluing
  refine ⟨contMDiffOn_id, Function.injective_id.injOn,
    fun p _ => Manifold.Orientation.preservesAt_id _ p, fun x => x.1.elim0, fun x => x.1.elim0,
    fun x => x.1.elim0, fun x => x.1.elim0, ?_, fun x => x.1.elim0⟩
  rw [h]
  simp

/-- The empty clasper has the empty system of solid tori. -/
private theorem isSurgeryTube_empty (S : Set M)
    (κ : Fin (GraphClasper.empty o S).numEdges × Bool → ℝ × ℂ → M) :
    (GraphClasper.empty o S).IsSurgeryTube ∅ κ := by
  have e1 : IsEmpty (Fin (GraphClasper.empty o S).numLeaves) := ⟨fun x => Fin.elim0 x⟩
  have e2 : IsEmpty (Fin (GraphClasper.empty o S).numDiskLeaves) := ⟨fun x => Fin.elim0 x⟩
  have e3 : IsEmpty (Fin (GraphClasper.empty o S).numNodes) := ⟨fun x => Fin.elim0 x⟩
  have e4 : IsEmpty (Fin (GraphClasper.empty o S).numEdges) := ⟨fun x => Fin.elim0 x⟩
  refine ⟨Equiv.equivOfIsEmpty _ _, fun x => (IsEmpty.false x).elim,
    fun x => (IsEmpty.false x).elim,
    ⟨fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim⟩,
    (Set.iUnion_of_empty _).symm, ?_⟩
  first
    | exact fun x => (IsEmpty.false x).elim
    | exact funext fun x => (IsEmpty.false x).elim
    | (repeat' apply And.intro
       all_goals first
         | exact fun x => (IsEmpty.false x).elim
         | exact funext fun x => (IsEmpty.false x).elim
         | (simp; done))
    | (simp; done)
    | assumption

/-- Only the identity realises surgery on the empty clasper. -/
private theorem isSurgeryMap_empty_iff {S : Set M} (f : M → M) :
    (GraphClasper.empty o S).IsSurgeryMap f ↔ f = id := by
  constructor
  · rintro ⟨N, κ, ν, ⟨ends, twist, χ, -, hN, -⟩, ⟨K, -, hKN, hout⟩, -⟩
    funext p
    refine hout p fun hpK => ?_
    have hpN := hKN hpK
    rw [hN] at hpN
    obtain ⟨c, -⟩ := Set.mem_iUnion.1 hpN
    rcases c with c | c | c
    · exact Fin.elim0 c
    · exact Fin.elim0 c
    · exact Fin.elim0 c
  · rintro rfl
    exact GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2
      ⟨∅, fun x => Fin.elim0 x.1, fun x => Fin.elim0 x.1, isSurgeryTube_empty S _,
        ⟨∅, isCompact_empty, Set.Subset.rfl, fun _ _ => rfl⟩, isTubeExchange_id_of_empty _ _⟩

/-- Surgery on the empty clasper leaves a link as it is. -/
theorem isSurgery_emptyClasper_iff (γ γ' : Link I M P c) :
    γ.IsSurgery (GraphClasper.empty o γ.carrier) γ' ↔ γ' = γ := by
  constructor
  · rintro ⟨f, hf, harc, hcirc⟩
    rw [isSurgeryMap_empty_iff] at hf
    subst hf
    exact Link.ext harc hcirc
  · rintro rfl
    exact ⟨id, (isSurgeryMap_empty_iff id).2 rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩

/-- Surgery on the graph clasper without constituents, in the form `GraphClasper.empty`, leaves
a link as it is: the link itself is the only result. -/
theorem isSurgery_empty_iff (o : Manifold.Orientation I M) (γ γ' : Link I M P c) :
    γ.IsSurgery (GraphClasper.empty o γ.carrier) γ' ↔ γ' = γ :=
  isSurgery_emptyClasper_iff γ γ'

/-- The result of surgery is, as a set, the image of the link under a map that realises the
surgery. -/
theorem IsSurgery.exists_carrier_eq {γ γ' : Link I M P c} {G : GraphClasper o γ.carrier}
    (h : γ.IsSurgery G γ') : ∃ f : M → M, G.IsSurgeryMap f ∧ γ'.carrier = f '' γ.carrier := by
  obtain ⟨f, hf, harc, hcirc⟩ := h
  refine ⟨f, hf, ?_⟩
  ext x
  rw [mem_carrier, Set.mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, s, rfl⟩)
    · exact ⟨_, arc_mem_carrier γ i t, (harc i t).symm⟩
    · exact ⟨_, circle_mem_carrier γ j s, (hcirc j s).symm⟩
  · rintro ⟨y, hy, rfl⟩
    rcases mem_carrier.1 hy with ⟨i, t, rfl⟩ | ⟨j, s, rfl⟩
    · exact Or.inl ⟨i, t, harc i t⟩
    · exact Or.inr ⟨j, s, hcirc j s⟩

/-- The charts of a graph clasper are modelled on `ℝ × ℂ`, so the manifold has dimension three
if they cover a point. -/
private theorem finrank_eq_of_isSurgeryTube {S : Set M} {G : GraphClasper o S} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) (hne : N.Nonempty) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨ends, twist, χ, hχ, hN, -⟩ := h
  obtain ⟨p, hp⟩ := hne
  rw [hN] at hp
  obtain ⟨c, q, hq, -⟩ := Set.mem_iUnion.1 hp
  obtain ⟨-, h2, -⟩ := hχ
  have h4 := (h2 c q hq).2
  have h3 : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E := by
    first
      | (obtain ⟨A, -⟩ := h4; exact A.finrank_eq)
      | (obtain ⟨A, -⟩ := h4; exact A.toLinearEquiv.finrank_eq)
      | (unfold Manifold.Orientation.PreservesAt at h4; assumption)
  rw [← h3]
  simp

/-- A graph clasper in a manifold whose dimension is not three has no constituents, so surgery
on it changes nothing. -/
theorem IsSurgery.eq_of_finrank_ne {γ γ' : Link I M P c} {G : GraphClasper o γ.carrier}
    (h : γ.IsSurgery G γ') (hdim : Module.finrank ℝ E ≠ 3) : γ' = γ := by
  obtain ⟨f, ⟨N, κ, ν, hκ, ⟨K, -, hKN, hout⟩, -⟩, harc, hcirc⟩ := h
  have hf : ∀ p, f p = p := fun p =>
    hout p fun hpK => hdim (finrank_eq_of_isSurgeryTube hκ ⟨p, hKN hpK⟩)
  exact Link.ext (fun i t => by rw [harc, hf]) (fun j s => by rw [hcirc, hf])

/-! ### Moves -/

/-- The degree of a graph clasper exceeds its number of nodes by one. -/
theorem degree_eq_iff {S : Set M} (T : GraphClasper o S) (k : ℕ) :
    T.degree = k + 1 ↔ T.numNodes = k := by
  unfold GraphClasper.degree
  omega

/-- There is no `C_0`-move: a tree clasper with `k - 1` nodes has degree `k ≥ 1`. -/
theorem not_isCMove_zero (γ γ' : Link I M P c) : ¬ γ.IsCMove o 0 γ' := by
  rintro ⟨T, γ₁, -, -, h, -⟩
  exact Nat.succ_ne_zero _ h

/-- A `C_k`-move is surgery on a strict tree clasper with `k - 1` nodes and without leaves. -/
theorem IsCMove.exists_numNodes {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsCMove o k γ') :
    ∃ (T : GraphClasper o γ.carrier) (γ₁ : Link I M P c), T.IsTree ∧ T.IsStrict ∧
      T.numNodes = k - 1 ∧ T.numLeaves = 0 ∧ γ.IsSurgery T γ₁ ∧ γ₁.Equivalent γ' := by
  obtain ⟨T, γ₁, htree, hstrict, hdeg, hsurg, heq⟩ := h
  have hdeg' : T.numNodes + 1 = k := hdeg
  exact ⟨T, γ₁, htree, hstrict, by omega, hstrict.2, hsurg, heq⟩

/-- In a Hausdorff manifold, a `C_k`-move is surgery on a strict tree clasper with `k + 1`
disk-leaves, which `2k - 1` edges join through `k - 1` nodes. -/
theorem IsCMove.exists_numDiskLeaves [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.IsCMove o k γ') :
    ∃ (T : GraphClasper o γ.carrier) (γ₁ : Link I M P c), T.IsTree ∧ T.IsStrict ∧
      T.numDiskLeaves = k + 1 ∧ T.numNodes + 1 = k ∧ T.numEdges + 1 = 2 * k ∧
      γ.IsSurgery T γ₁ ∧ γ₁.Equivalent γ' := by
  obtain ⟨T, γ₁, htree, hstrict, hdeg, hsurg, heq⟩ := h
  have hdeg' : T.numNodes + 1 = k := hdeg
  have h1 := htree.numDiskLeaves_eq hstrict
  have h2 := htree.numEdges_add_one
  have h3 := hstrict.2
  exact ⟨T, γ₁, htree, hstrict, by omega, hdeg', by omega, hsurg, heq⟩

/-- A strict tree clasper has a disk-leaf. -/
private theorem numDiskLeaves_pos_of_isTree_of_isStrict {γ : Set M} {T : GraphClasper o γ}
    (hT : T.IsTree) (hS : T.IsStrict) : 0 < T.numDiskLeaves := by
  have hc : IsConnected T.carrier := hT.1
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨d, -⟩ := hS.1 x hx
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) d.isLt

/-- The ends of the edges of a graph clasper correspond to the slots of its constituents. -/
private theorem nonempty_ends {S : Set M} (T : GraphClasper o S) :
    Nonempty (Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes × Fin 3 ≃
      Fin T.numEdges × Bool) := by
  cases T
  first
    | (rename_i h; obtain ⟨ends, -⟩ := h; exact ⟨ends⟩)
    | (rename_i h _; obtain ⟨ends, -⟩ := h; exact ⟨ends⟩)
    | (rename_i h _ _; obtain ⟨ends, -⟩ := h; exact ⟨ends⟩)
    | (rename_i h; obtain ⟨_, ends, -⟩ := h; exact ⟨ends⟩)
    | exact ⟨by assumption⟩
    | assumption

/-- A strict tree clasper has an edge. -/
theorem numEdges_pos_of_isTree_of_isStrict {γ : Set M} {T : GraphClasper o γ}
    (hT : T.IsTree) (hS : T.IsStrict) : 0 < T.numEdges := by
  have h1 : 0 < T.numDiskLeaves := numDiskLeaves_pos_of_isTree_of_isStrict hT hS
  obtain ⟨ends⟩ := nonempty_ends T
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (ends (Sum.inr (Sum.inl ⟨0, h1⟩))).1.isLt

/-- `C_k`-moves exist in manifolds of dimension three only: a strict tree clasper has a
disk-leaf, which lies in a chart modelled on `ℝ × ℂ`. -/
theorem IsCMove.finrank_eq_three {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsCMove o k γ') :
    Module.finrank ℝ E = 3 := by
  obtain ⟨T, γ₁, hT, hS, -, ⟨f, ⟨N, κ, ν, hκ, -⟩, -⟩, -⟩ := h
  refine finrank_eq_of_isSurgeryTube hκ ?_
  obtain ⟨ends, twist, χ, -, hN, -⟩ := hκ
  rw [hN]
  exact ⟨_, Set.mem_iUnion.2
    ⟨Sum.inr (Sum.inl ⟨0, numDiskLeaves_pos_of_isTree_of_isStrict hT hS⟩), 0,
      stdDisc_subset_diskLeafDomain zero_mem_stdDisc, rfl⟩⟩

/-- A simple `C_k`-move is a `C_k`-move. -/
theorem IsSimpleCMove.isCMove {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsSimpleCMove o k γ') :
    γ.IsCMove o k γ' := by
  obtain ⟨T, γ₁, hT, hS, -, hk, hs, he⟩ := h
  exact ⟨T, γ₁, hT, hS, hk, hs, he⟩

/-- A simple `C_k`-move needs a link: the disk-leaves of the tree clasper cross it. -/
theorem IsSimpleCMove.carrier_nonempty {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.IsSimpleCMove o k γ') : γ.carrier.Nonempty := by
  obtain ⟨T, γ₁, hT, hS, hsimple, -⟩ := h
  have h1 : 0 < T.numDiskLeaves := numDiskLeaves_pos_of_isTree_of_isStrict hT hS
  obtain ⟨x, hx⟩ := hsimple ⟨0, h1⟩
  have hx' : x ∈ T.diskLeaf ⟨0, h1⟩ ∩ γ.carrier := by
    rw [hx]
    exact Set.mem_singleton x
  exact ⟨x, hx'.2⟩

/-- In a Hausdorff manifold a simple `C_k`-move is surgery on a strict tree clasper with `k + 1`
disk-leaves, each of which meets the link in exactly one point. -/
theorem IsSimpleCMove.exists_ncard_eq_one [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.IsSimpleCMove o k γ') :
    ∃ (T : GraphClasper o γ.carrier) (γ₁ : Link I M P c), T.IsTree ∧ T.IsStrict ∧
      T.numDiskLeaves = k + 1 ∧ (∀ d, (T.diskLeaf d ∩ γ.carrier).ncard = 1) ∧
      γ.IsSurgery T γ₁ ∧ γ₁.Equivalent γ' := by
  obtain ⟨T, γ₁, htree, hstrict, hsimple, hdeg, hsurg, heq⟩ := h
  have hdeg' : T.numNodes + 1 = k := hdeg
  have h1 := htree.numDiskLeaves_eq hstrict
  refine ⟨T, γ₁, htree, hstrict, by omega, fun d => ?_, hsurg, heq⟩
  obtain ⟨x, hx⟩ := hsimple d
  rw [hx, Set.ncard_singleton]

/-- The result of a `C_k`-move is taken up to equivalence of links. -/
theorem IsCMove.trans_equivalent {k : ℕ} {γ γ' γ'' : Link I M P c} (h : γ.IsCMove o k γ')
    (h' : γ'.Equivalent γ'') : γ.IsCMove o k γ'' := by
  obtain ⟨T, γ₁, hT, hS, hk, hs, he⟩ := h
  exact ⟨T, γ₁, hT, hS, hk, hs, he.trans h'⟩

/-! ### The equivalence relations -/

/-- Equivalent links are `C_k`-equivalent. -/
theorem Equivalent.cEquivalent {k : ℕ} {γ γ' : Link I M P c} (h : γ.Equivalent γ') :
    CEquivalent o k γ γ' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Equivalent links are `C_k`-equivalent, for every `k` and every orientation. -/
theorem cEquivalent_of_equivalent (o : Manifold.Orientation I M) (k : ℕ) {γ γ' : Link I M P c}
    (h : γ.Equivalent γ') : CEquivalent o k γ γ' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Equivalent links are simply `C_k`-equivalent, for every `k` and every orientation. -/
theorem simpleCEquivalent_of_equivalent (o : Manifold.Orientation I M) (k : ℕ)
    {γ γ' : Link I M P c} (h : γ.Equivalent γ') : SimpleCEquivalent o k γ γ' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Links related by a `C_k`-move are `C_k`-equivalent. -/
theorem IsCMove.cEquivalent {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsCMove o k γ') :
    CEquivalent o k γ γ' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- `C_k`-equivalence is an equivalence relation. -/
theorem cEquivalent_equivalence (k : ℕ) :
    Equivalence (CEquivalent (P := P) (c := c) o k) :=
  Relation.EqvGen.is_equivalence _

/-- Simply `C_k`-equivalent links are `C_k`-equivalent. -/
theorem SimpleCEquivalent.cEquivalent {k : ℕ} {γ γ' : Link I M P c}
    (h : SimpleCEquivalent o k γ γ') : CEquivalent o k γ γ' := by
  induction h with
  | rel x y hxy =>
    rcases hxy with hxy | hxy
    · exact hxy.isCMove.cEquivalent
    · exact hxy.cEquivalent
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

omit [IsManifold I 1 M] in
/-- A relation generated by moves that do not exist and by equivalence of links is equivalence
of links. -/
theorem eqvGen_or_equivalent_iff {R : Link I M P c → Link I M P c → Prop}
    (hR : ∀ γ γ', ¬ R γ γ') (γ γ' : Link I M P c) :
    Relation.EqvGen (fun γ₁ γ₂ => R γ₁ γ₂ ∨ γ₁.Equivalent γ₂) γ γ' ↔ γ.Equivalent γ' := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact hxy.resolve_left (hR x y)
    | refl x => exact Equivalent.refl x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    exact Relation.EqvGen.rel _ _ (Or.inr h)

/-- `C_0`-equivalence is equivalence of links: there is no `C_0`-move. -/
theorem cEquivalent_zero_iff (γ γ' : Link I M P c) :
    CEquivalent o 0 γ γ' ↔ γ.Equivalent γ' :=
  eqvGen_or_equivalent_iff (fun γ₁ γ₂ => not_isCMove_zero γ₁ γ₂) γ γ'

/-- Simple `C_0`-equivalence is equivalence of links. -/
theorem simpleCEquivalent_zero_iff (γ γ' : Link I M P c) :
    SimpleCEquivalent o 0 γ γ' ↔ γ.Equivalent γ' :=
  eqvGen_or_equivalent_iff (fun γ₁ γ₂ h => not_isCMove_zero γ₁ γ₂ h.isCMove) γ γ'

/-- Outside dimension three, `C_k`-equivalence is equivalence of links. -/
theorem cEquivalent_iff_of_finrank_ne {k : ℕ} (hdim : Module.finrank ℝ E ≠ 3)
    (γ γ' : Link I M P c) : CEquivalent o k γ γ' ↔ γ.Equivalent γ' :=
  eqvGen_or_equivalent_iff (fun _ _ h => hdim h.finrank_eq_three) γ γ'

/-- Links related by a simple `C_k`-move are simply `C_k`-equivalent. -/
theorem IsSimpleCMove.simpleCEquivalent {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.IsSimpleCMove o k γ') : SimpleCEquivalent o k γ γ' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Simple `C_k`-equivalence is an equivalence relation. -/
theorem simpleCEquivalent_equivalence (k : ℕ) :
    Equivalence (SimpleCEquivalent (P := P) (c := c) o k) :=
  Relation.EqvGen.is_equivalence _

/-- Outside dimension three, simple `C_k`-equivalence is equivalence of links. -/
theorem simpleCEquivalent_iff_of_finrank_ne {k : ℕ} (hdim : Module.finrank ℝ E ≠ 3)
    (γ γ' : Link I M P c) : SimpleCEquivalent o k γ γ' ↔ γ.Equivalent γ' :=
  eqvGen_or_equivalent_iff (fun _ _ h => hdim h.isCMove.finrank_eq_three) γ γ'

/-- For the empty link, without arcs and without circles, simple `C_k`-equivalence is
equivalence of links, for every `k`: the disk-leaves of a simple tree clasper have to cross the
link, so the empty link admits no simple `C_k`-move. -/
theorem simpleCEquivalent_iff_of_empty {k : ℕ} {P₀ : Fin 0 × Bool → M}
    (γ γ' : Link I M P₀ 0) : SimpleCEquivalent o k γ γ' ↔ γ.Equivalent γ' := by
  refine eqvGen_or_equivalent_iff (fun γ₁ γ₂ h => ?_) γ γ'
  obtain ⟨x, hx⟩ := h.carrier_nonempty
  rcases mem_carrier.1 hx with ⟨i, -⟩ | ⟨j, -⟩
  · exact i.elim0
  · exact j.elim0

end General

/-! ### The degree of the standard claspers -/

/-- The flat Y-clasper, a graph clasper with one node and three leaves in the model space, has
degree `2`. -/
theorem degree_flatY (γ : Set (ℝ × ℂ))
    (hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ)
    (hn : ∀ p ∈ nodeDomain, p ∉ γ) : (flatY γ hl hn).degree = 2 := rfl

/-- The Y-clasper in the 3-sphere has degree `2`. -/
theorem degree_sphereY : sphereY.degree = 2 := rfl

/-- The standard strict tree clasper without nodes, an edge joining two disk-leaves in the model
space, has degree `1`: surgery on such a clasper is what a `C_1`-move is. -/
theorem degree_stdTree : stdTree.degree = 1 := rfl

/-! ### Knots in space -/

/-- The trefoil and the unknot are not `C_0`-equivalent, for either orientation of space. -/
theorem not_cEquivalent_zero_leftTrefoil_unknot
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ CEquivalent o 0 Sanity.leftTrefoil Sanity.unknot := by
  rw [cEquivalent_zero_iff]
  exact Sanity.not_equivalent_leftTrefoil_unknot

/-- A translate of the unknot is `C_k`-equivalent to the unknot, for every `k`. -/
theorem cEquivalent_translate_unknot
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin 3))
    (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1)
    (hγ : ∀ t, γ.toFun 0 t = Knot.unknot 0 t + v) : CEquivalent o k γ Sanity.unknot :=
  (Sanity.equivalent_translate_unknot v γ hγ).cEquivalent

/-- Non-example in a connected 3-manifold, for every `k`.  Space without the vertical axis is
connected.  There the unit circle around the axis, `t ↦ (cos t, sin t, 0)`, and the unit circle
beside the axis, `t ↦ (3 + cos t, sin t, 0)`, are `C_k`-equivalent for no `k` and no
orientation: the first circle goes once around the axis and the second does not, and neither a
`C_k`-move nor an isotopy changes how often a closed component goes around the axis.  In the
whole space the second circle is a translate of the first, and the two are `C_k`-equivalent for
every `k` by `cEquivalent_translate_unknot`. -/
theorem not_cEquivalent_roundCircle_sideCircle :
    ConnectedSpace offAxis ∧
      (∀ t, ((roundCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, ((sideCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[3 + Real.cos t, Real.sin t, 0]) ∧
      ∀ o k, ¬ CEquivalent o k roundCircle sideCircle :=
  ⟨inferInstance, roundCircle_apply, sideCircle_apply,
    _root_.Clasper.not_cEquivalent_roundCircle_sideCircle⟩

/-! ### Surgery on a tame clasper -/

section Tame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- In a Hausdorff manifold, with or without boundary, surgery on a tame graph clasper for a link
has a result: the image of the link, arcs and circles, under any map that realises the surgery
is a link with the same end points.  The map moves only points of a compact subset of the
interior, so that the arcs meet the boundary as before. -/
theorem exists_isSurgery [T2Space M] {γ : Link I M P c}
    {G : GraphClasper o γ.carrier} {f : M → M} (hf : G.IsSurgeryMap f) :
    ∃ γ' : Link I M P c, γ.IsSurgery G γ' ∧ (∀ i t, γ'.arc i t = f (γ.arc i t)) ∧
      ∀ j s, γ'.toFun j s = f (γ.toFun j s) :=
  exists_isSurgery_of_isSurgeryMap hf

/-- In a Hausdorff manifold, with or without boundary, surgery on a tame strict tree clasper of
degree `k` for a link is a `C_k`-move, and a simple `C_k`-move if the clasper is simple. -/
theorem exists_isCMove_of_isSurgeryMap [T2Space M] {γ : Link I M P c}
    {T : GraphClasper o γ.carrier} (hT : T.IsTree) (hS : T.IsStrict) {f : M → M}
    (hf : T.IsSurgeryMap f) :
    ∃ γ' : Link I M P c, γ.IsSurgery T γ' ∧ γ.IsCMove o T.degree γ' ∧
      (T.IsSimple → γ.IsSimpleCMove o T.degree γ') := by
  obtain ⟨γ', hγ', -⟩ := exists_isSurgery_of_isSurgeryMap hf
  exact ⟨γ', hγ', ⟨T, γ', hT, hS, rfl, hγ', Equivalent.refl γ'⟩,
    fun hs => ⟨T, γ', hT, hS, hs, rfl, hγ', Equivalent.refl γ'⟩⟩

end Tame

/-! ### The result of surgery through one system of solid tori -/

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- The results of surgery on a graph clasper `G` from a link `γ` are the links `f ∘ γ` for the
maps `f` which, for some system `κ` of solid tori of `G` in a neighbourhood `N`, are the identity
outside a compact subset of `N` and realise, with new solid tori `ν`, the surgery along `κ`. -/
theorem isSurgery_iff_exists_isTubeExchange {γ γ' : Link I M P c}
    {G : GraphClasper o γ.carrier} :
    γ.IsSurgery G γ' ↔ ∃ (N : Set M) (κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M) (f : M → M),
      G.IsSurgeryTube N κ ∧ (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧
        IsTubeExchange o κ ν f ∧ (∀ i t, γ'.arc i t = f (γ.arc i t)) ∧
          ∀ j s, γ'.toFun j s = f (γ.toFun j s) := by
  constructor
  · rintro ⟨f, hf, ha, hc⟩
    obtain ⟨N, κ, ν, hκ, hK, hex⟩ := GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.1 hf
    exact ⟨N, κ, ν, f, hκ, hK, hex, ha, hc⟩
  · rintro ⟨N, κ, ν, f, hκ, hK, hex, ha, hc⟩
    exact ⟨f, GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2 ⟨N, κ, ν, hκ, hK, hex⟩,
      ha, hc⟩

end Unique

section UniqueTubes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- **Through one system of solid tori the result of surgery is unique up to equivalence of
links.**  In a Hausdorff manifold, with or without boundary, let `f` and `f'` realise the surgery
along one system `κ` of solid tori of a graph clasper `G` for the link `γ`, which may have arcs
with ends on the boundary, and let both be the identity outside compact subsets of the
neighbourhood `N` of the clasper.  Then `f ∘ γ` and `f' ∘ γ` are results of surgery on `G` from
`γ`, and an ambient isotopy that fixes the end points carries one to the other. -/
theorem isSurgery_and_equivalent_of_isTubeExchange {γ γ₁ γ₂ : Link I M P c}
    {G : GraphClasper o γ.carrier} {N : Set M}
    {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M} (hκ : G.IsSurgeryTube N κ)
    (hf : IsTubeExchange o κ ν f) (hf' : IsTubeExchange o κ ν' f') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p)
    (h₁a : ∀ i t, γ₁.arc i t = f (γ.arc i t)) (h₁ : ∀ j s, γ₁.toFun j s = f (γ.toFun j s))
    (h₂a : ∀ i t, γ₂.arc i t = f' (γ.arc i t)) (h₂ : ∀ j s, γ₂.toFun j s = f' (γ.toFun j s)) :
    γ.IsSurgery G γ₁ ∧ γ.IsSurgery G γ₂ ∧ γ₁.Equivalent γ₂ :=
  ⟨isSurgery_iff_exists_isTubeExchange.2 ⟨N, κ, ν, f, hκ, ⟨K, hK, hKN, hfK⟩, hf, h₁a, h₁⟩,
    isSurgery_iff_exists_isTubeExchange.2 ⟨N, κ, ν', f', hκ, ⟨K', hK', hKN', hfK'⟩, hf', h₂a, h₂⟩,
    equivalent_of_isTubeRegluing hκ hf hf' hK hKN hfK hK' hKN' hfK' h₁a h₁ h₂a h₂⟩

/-- **Two systems of solid tori that a diffeomorphism fixing the link carries to one another give
equivalent results.**  Let `Φ` be an orientation-preserving diffeomorphism which is the identity
outside a compact subset of the neighbourhood `N` of the system `κ`, fixes `γ`, and carries `κ`,
up to the numbering `e` and the directions `S`, to the system `κ'`.  Then the results of surgery
along `κ` and along `κ'`, by maps supported in `N`, are equivalent results of surgery. -/
theorem isSurgery_and_equivalent_of_diffeomorph {γ γ₁ γ₂ : Link I M P c}
    {G : GraphClasper o γ.carrier} {N N' : Set M}
    {κ ν κ' ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M} (hκ : G.IsSurgeryTube N κ)
    (hκ' : G.IsSurgeryTube N' κ') (hNN : N' ⊆ N)
    (hf : IsTubeExchange o κ ν f) (hf' : IsTubeExchange o κ' ν' f') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N') (hfK' : ∀ p, p ∉ K' → f' p = p)
    (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) {C : Set M} (hC : IsCompact C) (hCN : C ⊆ N)
    (hΦC : ∀ p, p ∉ C → Φ p = p) (hΦγ : ∀ p ∈ γ.carrier, Φ p = p)
    (e : Fin G.numEdges × Bool ≃ Fin G.numEdges × Bool) (S : Fin G.numEdges × Bool → Bool)
    (hΦκ : ∀ z t (w : ℂ), ‖w‖ < 1 → Φ (κ z (t, w)) = κ' (e z) (turn (S z) (t, w)))
    (h₁a : ∀ i t, γ₁.arc i t = f (γ.arc i t)) (h₁ : ∀ j s, γ₁.toFun j s = f (γ.toFun j s))
    (h₂a : ∀ i t, γ₂.arc i t = f' (γ.arc i t)) (h₂ : ∀ j s, γ₂.toFun j s = f' (γ.toFun j s)) :
    γ.IsSurgery G γ₁ ∧ γ.IsSurgery G γ₂ ∧ γ₁.Equivalent γ₂ :=
  ⟨isSurgery_iff_exists_isTubeExchange.2 ⟨N, κ, ν, f, hκ, ⟨K, hK, hKN, hfK⟩, hf, h₁a, h₁⟩,
    isSurgery_iff_exists_isTubeExchange.2
      ⟨N', κ', ν', f', hκ', ⟨K', hK', hKN', hfK'⟩, hf', h₂a, h₂⟩,
    equivalent_of_isTubeRegluing_of_diffeomorph hκ hf hf' hκ'.isCompact_tubeCores.isClosed
      hK hKN hfK hK' (hKN'.trans hNN) hfK' Φ hor hC hCN hΦC hΦγ e S hΦκ h₁a h₁ h₂a h₂⟩

/-- **The result of surgery is unique up to equivalence of links.**  In a Hausdorff manifold, with
or without boundary, any two results of surgery on one graph clasper from one link are equivalent
links, whatever atlases of star charts, solid tori, new solid tori and maps they are formed with. -/
theorem equivalent_of_isSurgery {γ γ₁ γ₂ : Link I M P c} {G : GraphClasper o γ.carrier}
    (h₁ : γ.IsSurgery G γ₁) (h₂ : γ.IsSurgery G γ₂) : γ₁.Equivalent γ₂ :=
  h₁.equivalent h₂

/-- **Surgery has a result for every choice** (the source's Proposition 3.3).  In a Hausdorff
manifold, with or without boundary, let `T` be a strict tree clasper for a link `γ`, with any
number of nodes.  For every system `κ` of solid tori of `T`, in the neighbourhood `N`, some map
which is the identity outside a compact subset of `N` realises the surgery along `κ`, and the
image of `γ` under it is a link, the result. -/
theorem exists_isSurgery_of_isTree {γ : Link I M P c}
    {T : GraphClasper o γ.carrier} (hT : T.IsTree) (hS : T.IsStrict)
    {N : Set M} {κ : Fin T.numEdges × Bool → ℝ × ℂ → M} (hκ : T.IsSurgeryTube N κ) :
    ∃ (γ' : Link I M P c) (f : M → M) (ν : Fin T.numEdges × Bool → ℝ × ℂ → M),
      γ.IsSurgery T γ' ∧ (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧
        IsTubeExchange o κ ν f ∧ (∀ i t, γ'.arc i t = f (γ.arc i t)) ∧
          ∀ j s, γ'.toFun j s = f (γ.toFun j s) := by
  obtain ⟨f, ν, hK, hex⟩ := hκ.exists_isTubeExchange_of_isStrict hT hS
  obtain ⟨γ', hs, ha, hc⟩ := exists_isSurgery_of_isSurgeryMap (γ := γ) (G := T)
    (GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2 ⟨N, κ, ν, hκ, hK, hex⟩)
  exact ⟨γ', f, ν, hs, hK, hex, ha, hc⟩

/-- **Every strict tree clasper gives a move of its degree.**  In a Hausdorff manifold, with or
without boundary, surgery on a strict tree clasper `T` with `k - 1` nodes, for any `k ≥ 1`, has a
result, it is a `C_k`-move of the link, and every other result is equivalent to it. -/
theorem existsUnique_isSurgery_of_isTree {γ : Link I M P c} {T : GraphClasper o γ.carrier}
    (hT : T.IsTree) (hS : T.IsStrict) :
    ∃ γ' : Link I M P c, γ.IsSurgery T γ' ∧ γ.IsCMove o (T.numNodes + 1) γ' ∧
      ∀ γ'' : Link I M P c, γ.IsSurgery T γ'' → γ''.Equivalent γ' := by
  obtain ⟨f, hf⟩ := hT.exists_isSurgeryMap_of_isStrict hS
  obtain ⟨γ', hγ', hmove, -⟩ := exists_isCMove_of_isSurgeryMap hT hS hf
  exact ⟨γ', hγ', hmove, fun γ'' h => equivalent_of_isSurgery h hγ'⟩

/-- **A trivial disk-leaf gives back the link** (the source's Proposition 3.4 for the trees of
degree one).  In a Hausdorff manifold, with or without boundary, let `T` be a strict tree
clasper of degree `1` for a link `γ`, one of whose disk-leaves does not meet `γ`.  Then every
result of surgery on `T` from `γ`, for whatever neighbourhood, solid tori and map it is formed
with, is equivalent to `γ`. -/
theorem equivalent_of_isSurgery_of_trivial_diskLeaf {γ γ' : Link I M P c}
    {T : GraphClasper o γ.carrier} (hT : T.IsTree) (hS : T.IsStrict) (hk : T.degree = 1)
    {d : Fin T.numDiskLeaves} (hd : T.diskLeaf d ∩ γ.carrier = ∅)
    (h : γ.IsSurgery T γ') : γ'.Equivalent γ :=
  h.equivalent_of_trivial_diskLeaf_of_isTree hT hS hk hd

end UniqueTubes

/-! ### The filtration -/

section Filtration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {a c k : ℕ} {P : Fin a × Bool → M}
  {o : Manifold.Orientation I M}

/-- **A `C_k`-move changes a link within `J_k`**, the `k`-th term of the Vassiliev–Goussarov
filtration, and so does a simple `C_k`-move. -/
theorem IsCMove.sub_mem_vassilievFiltration {γ γ' : Link I M P c}
    (h : γ.IsCMove o k γ' ∨ γ.IsSimpleCMove o k γ') :
    FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      vassilievFiltration o γ k :=
  h.elim IsCMove.sub_mem fun h => h.isCMove.sub_mem

end Filtration

/-! ### Surgery on the standard edge -/

/-- Surgery on the standard edge is a simple `C_1`-move.  For every link without arcs in `ℝ × ℂ`
that meets the chart domains of the two disk-leaves of the standard edge in the vertical
segments over their centres, the standard edge is a tree clasper of degree `1`, surgery on it
has a result, and the result is obtained from the link by a simple `C_1`-move. -/
theorem isSimpleCMove_edgeTree {c : ℕ}
    (γ : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) c)
    (h0 : ∀ p ∈ diskLeafDomain, p ∈ γ.carrier ↔ p.2 = 0)
    (h1 : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ.carrier ↔ p.2 = 0) :
    (edgeTree γ.carrier (exChart_mem_iff_of_segments h0 h1)).degree = 1 ∧
      ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) c,
        γ.IsSurgery (edgeTree γ.carrier (exChart_mem_iff_of_segments h0 h1)) γ' ∧
          γ.IsSimpleCMove stdOr 1 γ' ∧ γ.IsCMove stdOr 1 γ' := by
  obtain ⟨f, hf, -⟩ := exists_isSurgeryMap_edgeTree γ.carrier (exChart_mem_iff_of_segments h0 h1)
  obtain ⟨γ', hs, hc, hsimple⟩ := exists_isCMove_of_isSurgeryMap (isTree_edgeTree _ _)
    (isStrict_edgeTree _ _) hf
  exact ⟨rfl, γ', hs, hsimple (isSimple_edgeTree h0 h1), hc⟩

/-! ### Two loops through the standard edge -/

/-- The trivial link of two loops in `ℝ × ℂ` that run through the two disk-leaves of the
standard edge, as a link without arcs. -/
noncomputable def loopLink :
    Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2 :=
  ofLink leafLoops

/-- The image of the link of two loops is the union of the two loops. -/
theorem carrier_loopLink : loopLink.carrier = leafLoops.carrier :=
  carrier_eq_toLink_carrier _

/-- The link of two loops meets the chart domain of the first disk-leaf of the standard edge in
the vertical segment over its centre. -/
theorem mem_carrier_loopLink_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    p ∈ loopLink.carrier ↔ p.2 = 0 := by
  rw [carrier_loopLink]
  exact mem_carrier_leafLoops_iff hp

/-- The link of two loops meets the chart domain of the second disk-leaf of the standard edge in
the vertical segment over its centre. -/
theorem stdFlip_mem_carrier_loopLink_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    stdFlip false p ∈ loopLink.carrier ↔ p.2 = 0 := by
  rw [carrier_loopLink]
  exact stdFlip_mem_carrier_leafLoops_iff hp

/-- The standard edge as a graph clasper for the link of two loops: each loop runs once through
one of the two disk-leaves. -/
noncomputable def loopTree : GraphClasper stdOr loopLink.carrier :=
  edgeTree loopLink.carrier (exChart_mem_iff_of_segments
    (fun _ hp => mem_carrier_loopLink_iff hp) fun _ hp => stdFlip_mem_carrier_loopLink_iff hp)

/-- The clasper `loopTree` is a simple strict tree clasper of degree `1` for the link of two
loops. -/
theorem loopTree_spec :
    loopTree.IsTree ∧ loopTree.IsStrict ∧ loopTree.IsSimple ∧ loopTree.degree = 1 :=
  ⟨isTree_edgeTree _ _, isStrict_edgeTree _ _,
    isSimple_edgeTree (fun _ hp => mem_carrier_loopLink_iff hp)
      fun _ hp => stdFlip_mem_carrier_loopLink_iff hp, rfl⟩

/-- Surgery on the standard edge changes the link of two loops into a link, and only inside the
two chart domains: the clasper `loopTree` is tame. -/
theorem exists_isSurgery_loopTree :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      loopLink.IsSurgery loopTree γ' ∧
      ∀ j s, loopLink.toFun j s ∉ diskLeafDomain ∪ stdFlip false '' diskLeafDomain →
        γ'.toFun j s = loopLink.toFun j s := by
  obtain ⟨f, hf, hout⟩ := exists_isSurgeryMap_edgeTree loopLink.carrier
    (exChart_mem_iff_of_segments (fun _ hp => mem_carrier_loopLink_iff hp)
      fun _ hp => stdFlip_mem_carrier_loopLink_iff hp)
  obtain ⟨γ', h, -, hγ'⟩ := exists_isSurgery_of_isSurgeryMap (γ := loopLink) (G := loopTree) hf
  exact ⟨γ', h, fun j s hjs => by rw [hγ' j s, hout _ hjs]⟩

/-- A `C_1`-move: surgery on the standard edge is a simple `C_1`-move from the link of two
loops, so its result is `C_1`-equivalent, and simply so, to the link of two loops. -/
theorem exists_isSimpleCMove_loopLink :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      loopLink.IsSurgery loopTree γ' ∧ loopLink.IsSimpleCMove stdOr 1 γ' ∧
      loopLink.IsCMove stdOr 1 γ' ∧ loopLink.SimpleCEquivalent stdOr 1 γ' ∧
      loopLink.CEquivalent stdOr 1 γ' := by
  obtain ⟨γ', h, -⟩ := exists_isSurgery_loopTree
  obtain ⟨hT, hS, hs, hd⟩ := loopTree_spec
  have h1 : loopLink.IsSimpleCMove stdOr 1 γ' :=
    ⟨loopTree, γ', hT, hS, hs, hd, h, Equivalent.refl γ'⟩
  exact ⟨γ', h, h1, h1.isCMove, Relation.EqvGen.rel _ _ (Or.inl h1), h1.isCMove.cEquivalent⟩

/-! ### The result of the `C_1`-move: a clasp -/

/-- The map `claspSurgery`, which is given by formulas, realises surgery on the standard edge
for the link of two loops. -/
theorem isSurgeryMap_loopTree_claspSurgery : loopTree.IsSurgeryMap claspSurgery :=
  .of_isTubeRegluing (isSurgeryTube_edgeTree _ _)
    ⟨claspSurgery_spec.1, isTubeRegluing_of_t2 claspSurgery_spec.2⟩

/-- **A `C_1`-move clasps two strands, and is not an equivalence.**  Surgery on the standard
edge from the link of two loops, realised by the map `claspSurgery`, is a simple `C_1`-move.
The Gauss linking integral of the two components is `0` before the move and `4π` after it: the
linking number changes from `0` to `1`, as for a crossing change between the two loops.  So the
result of the move is not equivalent to the link of two loops. -/
theorem exists_isSimpleCMove_loopLink_not_equivalent :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      loopLink.IsSurgery loopTree γ' ∧ loopLink.IsSimpleCMove stdOr 1 γ' ∧
      modelLinking (loopLink.toFun 0) (loopLink.toFun 1) = 0 ∧
      modelLinking (γ'.toFun 0) (γ'.toFun 1) = 4 * Real.pi ∧ ¬ γ'.Equivalent loopLink := by
  obtain ⟨γ', h, -, hγ'⟩ := exists_isSurgery_of_isSurgeryMap (γ := loopLink) (G := loopTree)
    isSurgeryMap_loopTree_claspSurgery
  obtain ⟨hT, hS, hs, hd⟩ := loopTree_spec
  have e0 : γ'.toFun 0 = fun t => claspSurgery (leafLoops 0 t) := funext (hγ' 0)
  have e1 : γ'.toFun 1 = fun t => claspSurgery (leafLoops 1 t) := funext (hγ' 1)
  refine ⟨γ', h, ⟨loopTree, γ', hT, hS, hs, hd, h, Equivalent.refl γ'⟩, modelLinking_leafLoops,
    ?_, not_equivalent_of_eq_claspSurgery (fun _ _ => rfl) hγ'⟩
  rw [e0, e1]
  exact modelLinking_claspSurgery_leafLoops

/-- **Every realisation of the surgery through the standard solid tori clasps the two loops.**
Let a map `f`, which is the identity outside a compact subset of the two chart domains, realise
with some new solid tori `ν` the surgery along the two standard solid tori `stdTube` and
`stdFlip false ∘ stdTube` of the standard edge.  Then the link `f ∘ loopLink` is a result of
surgery on the standard edge from the link of two loops, and it is not equivalent to the link of
two loops: it is equivalent to the clasped link that the map `claspSurgery` gives. -/
theorem isSurgery_loopTree_not_equivalent_of_isTubeExchange
    {ν : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ} {f : ℝ × ℂ → ℝ × ℂ}
    (hf : IsTubeExchange stdOr
      (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) ν f)
    {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKN : K ⊆ diskLeafDomain ∪ stdFlip false '' diskLeafDomain) (hfK : ∀ p, p ∉ K → f p = p)
    {γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2}
    (hγ' : ∀ j s, γ'.toFun j s = f (loopLink.toFun j s)) :
    loopLink.IsSurgery loopTree γ' ∧ ¬ γ'.Equivalent loopLink := by
  obtain ⟨γ₀, -, -, hγ₀⟩ := exists_isSurgery_of_isSurgeryMap (γ := loopLink) (G := loopTree)
    isSurgeryMap_loopTree_claspSurgery
  obtain ⟨K₀, hK₀, hKN₀, hfK₀⟩ := claspSurgery_spec.1
  obtain ⟨h, -, he⟩ := isSurgery_and_equivalent_of_isTubeExchange (γ := loopLink)
    (G := loopTree) (γ₁ := γ') (γ₂ := γ₀) (isSurgeryTube_edgeTree _ _) hf
    (isTubeRegluing_of_t2 claspSurgery_spec.2)
    hK hKN hfK hK₀ hKN₀ hfK₀ (fun i => i.elim0) hγ' (fun i => i.elim0) hγ₀
  exact ⟨h, fun h' =>
    not_equivalent_of_eq_claspSurgery (fun _ _ => rfl) hγ₀ (he.symm.trans h')⟩

/-- **Every result of surgery on the standard edge clasps the two loops positively.**  Whatever
atlas, solid tori and map a result of surgery on the standard edge from the link of two loops is
formed with, the Gauss linking integral of its two components is `4π`. -/
theorem modelLinking_of_isSurgery_loopTree :
    ∀ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      loopLink.IsSurgery loopTree γ' →
        modelLinking (γ'.toFun 0) (γ'.toFun 1) = 4 * Real.pi := by
  intro γ' h
  obtain ⟨γ₀, h₀, -, -, hlk, -⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  rw [← hlk]
  exact (h.equivalent h₀).modelLinking_eq (by decide)

/-- No result of surgery on the standard edge from the link of two loops is equivalent to it. -/
theorem not_equivalent_of_isSurgery_loopTree
    {γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2}
    (h : loopLink.IsSurgery loopTree γ') : ¬ γ'.Equivalent loopLink := by
  intro h'
  obtain ⟨γ₀, h₀, -, -, -, hne⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  exact hne ((h₀.equivalent h).trans h')

/-- **For `k ≥ 2`, `C_k`-equivalence keeps the linking numbers** of links without arcs in the
model space. -/
theorem modelLinking_eq_of_cEquivalent {c k : ℕ} (hk : 2 ≤ k)
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    {γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) c}
    (h : CEquivalent o k γ γ') {i j : Fin c} (hij : i ≠ j) :
    modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ'.toFun i) (γ'.toFun j) :=
  h.modelLinking_eq hk hij

/-- **A simple `C_1`-move is a clasp of two strands only**: apart from the pairs of components
that contain both of two components `l`, `l'`, it keeps the linking numbers.  A tree clasper
whose disk-leaves are crossed twice can change more. -/
theorem exists_modelLinking_eq_of_isSimpleCMove :
    ∀ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 4,
      γ.IsSimpleCMove stdOr 1 γ' → ∃ l l' : Fin 4, ∀ i j, i ≠ j →
        (i ≠ l ∧ j ≠ l ∨ i ≠ l' ∧ j ≠ l') →
          modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ'.toFun i) (γ'.toFun j) :=
  fun _ _ h => h.exists_modelLinking_eq

/-- **Only the moves of degree `k` generate `C_k`-equivalence.**  For `k ≥ 2` no result of
surgery on the standard edge, a strict tree clasper of degree `1`, is `C_k`-equivalent to the
link of two loops. -/
theorem not_cEquivalent_of_isSurgery_loopTree :
    ∀ k : ℕ, 2 ≤ k → ∀ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      loopLink.IsSurgery loopTree γ' → ¬ CEquivalent stdOr k loopLink γ' := by
  intro k hk γ' h hc
  have h1 := modelLinking_eq_of_cEquivalent hk hc (i := 0) (j := 1) (by decide)
  have h0 : modelLinking (loopLink.toFun 0) (loopLink.toFun 1) = 0 := modelLinking_leafLoops
  rw [h0, modelLinking_of_isSurgery_loopTree γ' h] at h1
  linarith [Real.pi_pos]

/-- **Only the simple moves of degree `k` generate simple `C_k`-equivalence.**  For `k ≥ 2` no
result of surgery on the standard edge, a simple strict tree clasper of degree `1`, is simply
`C_k`-equivalent to the link of two loops. -/
theorem not_simpleCEquivalent_of_isSurgery_loopTree :
    ∀ k : ℕ, 2 ≤ k → ∀ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      loopLink.IsSurgery loopTree γ' → ¬ SimpleCEquivalent stdOr k loopLink γ' :=
  fun k hk γ' h hc => not_cEquivalent_of_isSurgery_loopTree k hk γ' h hc.cEquivalent

/-- `C_1`-equivalence, also in its simple form, is strictly coarser than equivalence of links:
the link of two loops and its image under surgery on the standard edge are `C_1`-equivalent and
not equivalent. -/
theorem exists_cEquivalent_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      CEquivalent stdOr 1 γ γ' ∧ SimpleCEquivalent stdOr 1 γ γ' ∧ ¬ γ.Equivalent γ' := by
  obtain ⟨γ', -, h1, -, -, hne⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  exact ⟨loopLink, γ', h1.isCMove.cEquivalent, Relation.EqvGen.rel _ _ (Or.inl h1),
    fun h => hne h.symm⟩

/-- A `C_1`-move need not be an equivalence of links: surgery on the standard edge clasps the
two loops. -/
theorem exists_isCMove_one_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.IsCMove stdOr 1 γ' ∧ ¬ γ.Equivalent γ' := by
  obtain ⟨γ', -, h1, -, -, hne⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  exact ⟨loopLink, γ', h1.isCMove, fun h => hne h.symm⟩

/-- A simple `C_1`-move need not be an equivalence of links. -/
theorem exists_isSimpleCMove_one_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.IsSimpleCMove stdOr 1 γ' ∧ ¬ γ.Equivalent γ' := by
  obtain ⟨γ', -, h1, -, -, hne⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  exact ⟨loopLink, γ', h1, fun h => hne h.symm⟩

/-- Surgery on a graph clasper can change the type of a link: the result of surgery on the
standard edge from the link of two loops is not equivalent to it. -/
theorem exists_isSurgery_not_equivalent :
    ∃ (γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2)
      (G : GraphClasper stdOr γ.carrier), γ.IsSurgery G γ' ∧ ¬ γ.Equivalent γ' := by
  obtain ⟨γ', h, -, -, -, hne⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  exact ⟨loopLink, γ', loopTree, h, fun h' => hne h'.symm⟩

/-! ### A trivial disk-leaf -/

/-- The knot in `ℝ × ℂ` that runs once through the first disk-leaf of the standard edge, as a
link without arcs: the first of the two loops. -/
noncomputable def oneLoopLink :
    Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofLink (leafLoops.component 0)

/-- The image of the knot is the image of the loop. -/
theorem carrier_oneLoopLink : oneLoopLink.carrier = Set.range leafLoop := by
  rw [oneLoopLink, carrier_eq_toLink_carrier, toLink_ofLink]
  ext p
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range]
  exact ⟨fun ⟨_, t, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨0, t, ht⟩⟩

/-- The knot meets the chart domain of the first disk-leaf of the standard edge in the vertical
segment over its centre, and it does not meet the chart domain of the second disk-leaf. -/
theorem exChart_mem_carrier_oneLoopLink (d : Fin 2) :
    ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ oneLoopLink.carrier ↔ p.2 ∈ F := by
  rw [carrier_oneLoopLink]
  have h0 : ∀ p ∈ diskLeafDomain, p ∈ Set.range leafLoop ↔ p.2 = 0 := by
    intro p hp
    rw [← mem_carrier_leafLoops_iff hp]
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨0, t, ht⟩
    · rintro ⟨i, t, ht⟩
      fin_cases i
      · exact ⟨t, ht⟩
      · have ht' : stdFlip false (leafLoop t) = p := ht
        exact (stdFlip_leafLoop_notMem t (by rw [ht']; exact hp)).elim
  revert d
  refine Fin.forall_fin_two.2 ⟨⟨{0}, by simp, fun p hp => ?_⟩, ⟨∅, by simp, fun p hp => ?_⟩⟩
  · rw [Finset.mem_singleton]
    exact h0 p hp
  · refine iff_of_false ?_ (Finset.notMem_empty _)
    rintro ⟨t, ht⟩
    have ht' : leafLoop t = stdFlip false p := ht
    apply stdFlip_leafLoop_notMem t
    rw [ht', stdFlip_stdFlip]
    exact hp

/-- The standard edge as a graph clasper for the knot: the knot runs once through the first
disk-leaf, and the second disk-leaf is trivial, no strand runs through it. -/
noncomputable def oneLoopTree : GraphClasper stdOr oneLoopLink.carrier :=
  edgeTree oneLoopLink.carrier exChart_mem_carrier_oneLoopLink

/-- The clasper `oneLoopTree` is a strict tree clasper of degree `1` whose second disk-leaf does
not meet the knot; it is not simple. -/
theorem oneLoopTree_spec :
    oneLoopTree.IsTree ∧ oneLoopTree.IsStrict ∧ oneLoopTree.degree = 1 ∧
      oneLoopTree.diskLeaf (1 : Fin 2) ∩ oneLoopLink.carrier = ∅ ∧ ¬ oneLoopTree.IsSimple := by
  have hempty : oneLoopTree.diskLeaf (1 : Fin 2) ∩ oneLoopLink.carrier = ∅ := by
    have h : oneLoopTree.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
    rw [h, carrier_oneLoopLink, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨⟨q, hq, rfl⟩, t, ht⟩
    apply stdFlip_leafLoop_notMem t
    rw [ht, stdFlip_stdFlip]
    exact stdDisc_subset_diskLeafDomain hq
  refine ⟨isTree_edgeTree _ _, isStrict_edgeTree _ _, rfl, hempty, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h (1 : Fin 2)
  have hx' : oneLoopTree.diskLeaf (1 : Fin 2) ∩ oneLoopLink.carrier = {x} := hx
  rw [hempty] at hx'
  exact Set.singleton_ne_empty x hx'.symm

/-- **A trivial disk-leaf** (the source's Proposition 3.4 in an instance).  Surgery on a strict
tree clasper with a disk-leaf that no strand crosses gives back the link: for the standard edge
and the knot through its first disk-leaf, the surgery map `claspSurgery` of the clasp realises
the surgery and fixes every point of the knot, so the knot itself is the result.  The
`C_1`-move through this clasper relates the knot to itself; it is the second strand that the
move would clasp. -/
theorem isSurgery_oneLoopTree_self :
    oneLoopTree.IsSurgeryMap claspSurgery ∧ oneLoopLink.IsSurgery oneLoopTree oneLoopLink ∧
      oneLoopLink.IsCMove stdOr 1 oneLoopLink := by
  have hf : oneLoopTree.IsSurgeryMap claspSurgery :=
    .of_isTubeRegluing (isSurgeryTube_edgeTree _ _)
    ⟨claspSurgery_spec.1, isTubeRegluing_of_t2 claspSurgery_spec.2⟩
  have hs : oneLoopLink.IsSurgery oneLoopTree oneLoopLink :=
    ⟨claspSurgery, hf, fun i => i.elim0, fun j s => (claspSurgery_leafLoop s).symm⟩
  obtain ⟨hT, hS, hd, -, -⟩ := oneLoopTree_spec
  exact ⟨hf, hs, oneLoopTree, oneLoopLink, hT, hS, hd, hs, Equivalent.refl _⟩

/-- **A trivial disk-leaf, for every choice**: every result of surgery on the standard edge
from the knot through its first disk-leaf, for whatever neighbourhood, solid tori and map, is
equivalent to the knot. -/
theorem equivalent_of_isSurgery_oneLoopTree
    {γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 1}
    (h : oneLoopLink.IsSurgery oneLoopTree γ') : γ'.Equivalent oneLoopLink := by
  obtain ⟨hT, hS, hd, hempty, -⟩ := oneLoopTree_spec
  exact equivalent_of_isSurgery_of_trivial_diskLeaf hT hS hd hempty h

/-! ### The Y-tree: a simple `C_2`-move -/

/-- The link of three loops through the disk-leaves of the Y-tree, as a link without arcs. -/
noncomputable def yLink :
    Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3 :=
  ofLink yLoops

/-- The image of the link of three loops is the union of the three loops. -/
theorem carrier_yLink : yLink.carrier = yLoops.carrier :=
  carrier_eq_toLink_carrier _

/-- The link of three loops meets the chart of the `d`-th disk-leaf of the Y-tree exactly in the
vertical segment over its centre. -/
theorem slotRot_stdFlip_mem_carrier_yLink_iff (d : Fin 3) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    slotRot d (stdFlip false p) ∈ yLink.carrier ↔ p.2 = 0 := by
  rw [carrier_yLink]
  exact slotRot_stdFlip_mem_carrier_yLoops_iff d hp

/-- The Y-tree as a graph clasper for the link of three loops: one node, three edges and three
disk-leaves, each of which is crossed once by one of the loops. -/
noncomputable def yLinkTree : GraphClasper stdOr yLink.carrier :=
  yTree yLink.carrier (fun p hp => by rw [carrier_yLink]; exact yLoops_notMem_nodeDomain hp)
    fun d => ⟨{0}, by simp, fun p hp => by
      rw [Finset.mem_singleton]
      exact slotRot_stdFlip_mem_carrier_yLink_iff d hp⟩

/-- The rotations of the slots commute with scaling. -/
private theorem slotRot_smul (k : Fin 3) (a : ℝ) (p : ℝ × ℂ) :
    slotRot k (a • p) = a • slotRot k p := by
  first
    | (refine Prod.ext ?_ ?_ <;> simp [slotRot] <;> ring; done)
    | (refine Prod.ext ?_ ?_ <;> simp [slotRot, mul_left_comm]; done)
    | exact map_smul (slotRot k) a p
    | (unfold slotRot; assumption)

/-- The coordinates of the directions of the slots, from their exponential form. -/
private theorem exists_slotDir_of_exp
    (h : ∀ k : Fin 3, slotDir k =
      Complex.exp (((2 * Real.pi * ((k : ℕ) : ℝ) / 3 : ℝ) : ℂ) * Complex.I)) :
    ∃ s : ℝ, s ^ 2 = 3 / 4 ∧ slotDir 0 = 1 ∧ slotDir 1 = ⟨-1 / 2, s⟩ ∧
      slotDir 2 = ⟨-1 / 2, -s⟩ := by
  have hs : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have e1 : 2 * Real.pi * (((1 : Fin 3) : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 := by
    have h1 : (((1 : Fin 3) : ℕ) : ℝ) = 1 := by simp
    rw [h1]
    ring
  have e2 : 2 * Real.pi * (((2 : Fin 3) : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi := by
    have h2 : (((2 : Fin 3) : ℕ) : ℝ) = 2 := by simp
    rw [h2]
    ring
  have c1 : Real.cos (Real.pi - Real.pi / 3) = -1 / 2 := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have c2 : Real.cos (Real.pi / 3 + Real.pi) = -1 / 2 := by
    rw [Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have s1 : Real.sin (Real.pi - Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [Real.sin_pi_sub, Real.sin_pi_div_three]
  have s2 : Real.sin (Real.pi / 3 + Real.pi) = -(Real.sqrt 3 / 2) := by
    rw [Real.sin_add_pi, Real.sin_pi_div_three]
  refine ⟨Real.sqrt 3 / 2, hs, ?_, ?_, ?_⟩
  · rw [h 0]
    simp
  · rw [h 1, e1]
    exact Complex.ext ((Complex.exp_ofReal_mul_I_re _).trans c1)
      ((Complex.exp_ofReal_mul_I_im _).trans s1)
  · rw [h 2, e2]
    exact Complex.ext ((Complex.exp_ofReal_mul_I_re _).trans c2)
      ((Complex.exp_ofReal_mul_I_im _).trans s2)

/-- The directions of the slots are the third roots of unity. -/
private theorem exists_slotDir :
    ∃ s : ℝ, s ^ 2 = 3 / 4 ∧ slotDir 0 = 1 ∧ slotDir 1 = ⟨-1 / 2, s⟩ ∧
      slotDir 2 = ⟨-1 / 2, -s⟩ := by
  have hs : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  first
    | (refine exists_slotDir_of_exp fun k => ?_
       unfold slotDir
       refine congrArg Complex.exp ?_
       push_cast <;> ring1)
    | (refine exists_slotDir_of_exp fun k => ?_
       unfold slotDir
       rw [← Complex.exp_nat_mul]
       refine congrArg Complex.exp ?_
       push_cast <;> ring1)
    | (refine ⟨Real.sqrt 3 / 2, hs, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
         simp [slotDir] <;> ring1)
    | (refine exists_slotDir_of_exp fun k => ?_
       unfold slotDir
       assumption)

/-- The coordinates of the direction of any slot. -/
private theorem slotDir_cases {s : ℝ} (d0 : slotDir 0 = 1) (d1 : slotDir 1 = ⟨-1 / 2, s⟩)
    (d2 : slotDir 2 = ⟨-1 / 2, -s⟩) (k : Fin 3) :
    ((slotDir k).re = 1 ∧ (slotDir k).im = 0) ∨ ((slotDir k).re = -1 / 2 ∧ (slotDir k).im = s) ∨
      ((slotDir k).re = -1 / 2 ∧ (slotDir k).im = -s) := by
  fin_cases k
  · exact Or.inl ⟨congrArg Complex.re d0, congrArg Complex.im d0⟩
  · exact Or.inr (Or.inl ⟨congrArg Complex.re d1, congrArg Complex.im d1⟩)
  · exact Or.inr (Or.inr ⟨congrArg Complex.re d2, congrArg Complex.im d2⟩)

/-- The real part of `conj d * z` is the scalar product of `d` and `z`. -/
private theorem re_conj_mul (d z : ℂ) :
    ((starRingEnd ℂ) d * z).re = d.re * z.re + d.im * z.im := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The standard disc is star-shaped. -/
private theorem smul_mem_stdDisc {p : ℝ × ℂ} (hp : p ∈ stdDisc) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : a • p ∈ stdDisc := by
  obtain ⟨h1, h2⟩ := hp
  have h3 : ‖(a • p).2‖ ≤ ‖p.2‖ := by
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg ha0]
    exact mul_le_of_le_one_left (norm_nonneg _) ha1
  have h4 : (a • p).1 = 0 := by
    rw [Prod.smul_fst, show p.1 = 0 from h1, smul_zero]
  refine ⟨h4, h3.trans h2.1, fun k => ?_⟩
  have h5 : ((starRingEnd ℂ) (slotDir k) * (a • p).2).re =
      a * ((starRingEnd ℂ) (slotDir k) * p.2).re := by
    simp only [Prod.smul_snd, Complex.mul_re, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  exact h5.le.trans ((mul_le_mul_of_nonneg_left (h2.2 k) ha0).trans (by linarith))

/-- The rotations of the slots keep the standard disc. -/
private theorem slotRot_mem_stdDisc (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ stdDisc) :
    slotRot k p ∈ stdDisc := by
  obtain ⟨h1, h2, h5⟩ := hp
  obtain ⟨s, hs, d0, d1, d2⟩ := exists_slotDir
  have hd := slotDir_cases d0 d1 d2
  have h6 : ‖slotDir k‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases hd k with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ <;> rw [e, f] <;> nlinarith
  have h7 : ‖slotDir k‖ = 1 :=
    le_antisymm (by nlinarith) (by nlinarith [norm_nonneg (slotDir k)])
  have h3 : ‖(slotRot k p).2‖ = ‖p.2‖ := by
    change ‖slotDir k * p.2‖ = ‖p.2‖
    rw [norm_mul, h7, one_mul]
  have h4 : (slotRot k p).1 = p.1 := by
    first
      | rfl
      | (simp [slotRot]; done)
  refine ⟨h4.trans h1, h3.le.trans h2, fun j => ?_⟩
  have i0 := h5 0
  have i1 := h5 1
  have i2 := h5 2
  simp only [re_conj_mul, d0, Complex.one_re, Complex.one_im] at i0
  simp only [re_conj_mul, d1] at i1
  simp only [re_conj_mul, d2] at i2
  have hx : s ^ 2 * p.2.re = 3 / 4 * p.2.re := by rw [hs]
  have hy : s ^ 2 * p.2.im = 3 / 4 * p.2.im := by rw [hs]
  change ((starRingEnd ℂ) (slotDir j) * (slotDir k * p.2)).re ≤ 2
  rw [re_conj_mul, Complex.mul_re, Complex.mul_im]
  rcases hd j with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ <;>
    rcases hd k with ⟨e', f'⟩ | ⟨e', f'⟩ | ⟨e', f'⟩ <;>
      simp only [e, f, e', f'] <;> nlinarith

/-- A point of the standard band moves to the centre through the band and the disc. -/
private theorem smul_mem_of_mem_stdBand {q : ℝ × ℂ} (hq : q ∈ stdBand) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : a • q ∈ stdDisc ∨ a • q ∈ stdBand := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have e0 : (a • q).1 = 0 := by
    rw [Prod.smul_fst, show q.1 = 0 from h1, smul_zero]
  have e1 : (a • q).2.re = a * q.2.re := by
    simp only [Prod.smul_snd, Complex.smul_re, smul_eq_mul]
  have e2 : (a • q).2.im = a * q.2.im := by
    simp only [Prod.smul_snd, Complex.smul_im, smul_eq_mul]
  have hre : 0 ≤ q.2.re := by linarith
  have h5 : |(a • q).2.im| ≤ 21 / 10 := by
    rw [e2, abs_mul, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans h4
  have h9 : 0 ≤ (a • q).2.re := by
    rw [e1]
    exact mul_nonneg ha0 hre
  rcases le_total 2 (a • q).2.re with h6 | h6
  · exact Or.inr ⟨e0, h6, e1.le.trans ((mul_le_of_le_one_left hre ha1).trans h3), h5⟩
  · obtain ⟨h7, h8⟩ := abs_le.1 h5
    have h10 : (a • q).2.im ^ 2 ≤ 441 / 100 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h8)]
    refine Or.inl ⟨e0, ?_, fun k => ?_⟩
    · have h11 := Complex.sq_norm (a • q).2
      rw [Complex.normSq_apply] at h11
      by_contra h12
      have h13 := not_le.1 h12
      nlinarith [mul_nonneg h9 (sub_nonneg.2 h6), mul_pos (sub_pos.2 h13) (sub_pos.2 h13)]
    · obtain ⟨s, hs, d0, d1, d2⟩ := exists_slotDir
      rw [re_conj_mul]
      rcases slotDir_cases d0 d1 d2 k with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ <;> rw [e, f] <;>
        nlinarith [sq_nonneg (2 * s - (a • q).2.im), sq_nonneg (2 * s + (a • q).2.im)]

/-- The standard disc with the three bands at it is star-shaped. -/
private theorem starConvex_stdDisc_union_bands :
    StarConvex ℝ (0 : ℝ × ℂ) (stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand) := by
  refine starConvex_zero_iff.2 ?_
  rintro x (hx | hx) a ha0 ha1
  · exact Or.inl (smul_mem_stdDisc hx ha0 ha1)
  · obtain ⟨k, q, hq, rfl⟩ := Set.mem_iUnion.1 hx
    rw [← slotRot_smul]
    rcases smul_mem_of_mem_stdBand hq ha0 ha1 with h | h
    · exact Or.inl (slotRot_mem_stdDisc k h)
    · exact Or.inr (Set.mem_iUnion.2 ⟨k, _, h, rfl⟩)

/-- The clasper `yLinkTree` is a simple strict tree clasper of degree `2` for the link of three
loops: it has one node, three edges and three disk-leaves, its surface is connected, its node
with its three edges is star-shaped, and each disk-leaf meets the link in its centre only. -/
theorem yLinkTree_spec :
    yLinkTree.IsTree ∧ yLinkTree.IsStrict ∧ yLinkTree.IsSimple ∧ yLinkTree.degree = 2 ∧
      yLinkTree.numNodes = 1 ∧ yLinkTree.numEdges = 3 ∧ yLinkTree.numDiskLeaves = 3 := by
  have hc : IsConnected yLinkTree.carrier := isConnected_yTree_carrier
  refine ⟨⟨hc, ?_⟩, ⟨fun x hx => ⟨(0 : Fin 3), ?_⟩, rfl⟩,
    fun d => ⟨_, yTree_diskLeaf_inter d fun p hp => slotRot_stdFlip_mem_carrier_yLink_iff d hp⟩,
    rfl, rfl, rfl, rfl⟩
  · have h : (⋃ v, yLinkTree.node v) ∪ ⋃ e, yLinkTree.edge e =
        stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand := by
      have h2 : (⋃ v, yLinkTree.node v) = stdDisc := by
        ext p
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨v, h⟩ => (yTree_node v).subset h,
          fun h => ⟨(0 : Fin 1), (yTree_node 0).superset h⟩⟩
      rw [h2]
      exact congrArg _ (Set.iUnion_congr fun e => yTree_edge e)
    rw [h]
    have := starConvex_stdDisc_union_bands.contractibleSpace ⟨_, Or.inl zero_mem_stdDisc⟩
    infer_instance
  · rw [hc.isPreconnected.connectedComponentIn hx]
    exact fun p hp => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(0 : Fin 3), hp⟩)))

/-- **A tame tree clasper with a node.**  Surgery on the Y-tree for the link of three loops is
realised by a map of `ℝ × ℂ`: near the clasp of each of the three edges it is the surgery map
of that clasp, and elsewhere it is the identity.  The three Borromean circles at the node lie in
pairwise disjoint neighbourhoods of the three clasps, which is why the three maps fit
together. -/
theorem exists_isSurgeryMap_yLinkTree :
    ∃ f : ℝ × ℂ → ℝ × ℂ, yLinkTree.IsSurgeryMap f ∧
      (∀ k, ∀ p ∈ slotRot k '' claspSupport, f p = slotSurgery k p) ∧
      ∀ p, (∀ k, p ∉ slotRot k '' claspSupport) → f p = p :=
  exists_isSurgeryMap_yTree _ _ _

/-- **A simple `C_2`-move.**  Surgery on the Y-tree from the link of three loops has a result,
which differs from the link of three loops only inside the neighbourhoods of the three clasps,
and which is obtained from it by a simple `C_2`-move: the relations `IsSimpleCMove` and `IsCMove`
hold for `k = 2`, for a tree clasper with a node. -/
theorem exists_isSimpleCMove_yLink :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3,
      yLink.IsSurgery yLinkTree γ' ∧ yLink.IsSimpleCMove stdOr 2 γ' ∧
      yLink.IsCMove stdOr 2 γ' ∧ yLink.SimpleCEquivalent stdOr 2 γ' ∧
      yLink.CEquivalent stdOr 2 γ' ∧
      ∀ j s, (∀ k, yLink.toFun j s ∉ slotRot k '' claspSupport) →
        γ'.toFun j s = yLink.toFun j s := by
  obtain ⟨f, hf, -, hout⟩ := exists_isSurgeryMap_yLinkTree
  obtain ⟨γ', h, -, hγ'⟩ := exists_isSurgery_of_isSurgeryMap (γ := yLink) (G := yLinkTree) hf
  obtain ⟨hT, hS, hs, hd, -⟩ := yLinkTree_spec
  have h1 : yLink.IsSimpleCMove stdOr 2 γ' :=
    ⟨yLinkTree, γ', hT, hS, hs, hd, h, Equivalent.refl γ'⟩
  exact ⟨γ', h, h1, h1.isCMove, Relation.EqvGen.rel _ _ (Or.inl h1), h1.isCMove.cEquivalent,
    fun j s hjs => by rw [hγ' j s, hout _ hjs]⟩

/-- **A `C_2`-move keeps the linking numbers.**  Surgery on the Y-tree from the link of three
loops, realised by the surgery maps of the three clasps performed together, is a simple
`C_2`-move, and any two components have Gauss linking integral `0` before it and after it.  By
contrast the `C_1`-move of surgery on the standard edge changes the linking number of the two
loops from `0` to `1`. -/
theorem exists_isSimpleCMove_yLink_modelLinking :
    ∃ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3,
      yLink.IsSurgery yLinkTree γ' ∧ yLink.IsSimpleCMove stdOr 2 γ' ∧
      (∀ i j, i ≠ j → modelLinking (yLink.toFun i) (yLink.toFun j) = 0) ∧
      ∀ i j, i ≠ j → modelLinking (γ'.toFun i) (γ'.toFun j) = 0 := by
  obtain ⟨f, hf, hS, hout⟩ := exists_isSurgeryMap_yLinkTree
  obtain ⟨γ', h, -, hγ'⟩ := exists_isSurgery_of_isSurgeryMap (γ := yLink) (G := yLinkTree) hf
  obtain ⟨hT, hS', hs, hd, -⟩ := yLinkTree_spec
  have e : ∀ k, γ'.toFun k =
      fun s => slotRot k (claspSurgery (stdFlip false (leafLoop s))) := fun k =>
    funext fun s => (hγ' k s).trans (eq_slotRot_claspSurgery_of_yLoop hS hout k s)
  refine ⟨γ', h, ⟨yLinkTree, γ', hT, hS', hs, hd, h, Equivalent.refl γ'⟩,
    fun i j hij => modelLinking_yLoop hij, fun i j hij => ?_⟩
  rw [e i, e j]
  exact modelLinking_slotRot_claspSurgery_leafLoop hij

/-- **Surgery on a node gives Borromean rings** (the source's example of a simple `C_2`-move).
Every result of surgery on the Y-tree from the link of three loops, whatever atlas, solid tori
and map it is formed with, is equivalent to the link of the three cores at a node. -/
theorem equivalent_nodeRings_of_isSurgery_yLinkTree
    {γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3}
    (h : yLink.IsSurgery yLinkTree γ') : γ'.Equivalent nodeRings := by
  obtain ⟨f, hf, hS, hout⟩ := exists_isSurgeryMap_yLinkTree
  obtain ⟨γ₀, h₀, -, hγ₀⟩ := exists_isSurgery_of_isSurgeryMap (γ := yLink) (G := yLinkTree) hf
  exact (h.equivalent h₀).trans (equivalent_nodeRings_of_eq fun k s =>
    (hγ₀ k s).trans (eq_slotRot_claspSurgery_of_yLoop hS hout k s))

/-- **Surgery at a node is not trivial**: no result of surgery on the Y-tree from the link of
three loops is equivalent to that link. -/
theorem not_equivalent_of_isSurgery_yLinkTree
    {γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3}
    (h : yLink.IsSurgery yLinkTree γ') : ¬ γ'.Equivalent yLink := fun h' =>
  not_equivalent_nodeRings_yLoops (fun _ _ => rfl)
    ((equivalent_nodeRings_of_isSurgery_yLinkTree h).symm.trans h')

/-- The link of three loops is related to the Borromean rings by a simple `C_2`-move, and they
are not equivalent. -/
theorem isSimpleCMove_yLink_nodeRings :
    yLink.IsSimpleCMove stdOr 2 nodeRings ∧ ¬ yLink.Equivalent nodeRings := by
  obtain ⟨γ', h, -⟩ := exists_isSimpleCMove_yLink
  obtain ⟨hT, hS, hs, hd, -⟩ := yLinkTree_spec
  exact ⟨⟨yLinkTree, γ', hT, hS, hs, hd, h, equivalent_nodeRings_of_isSurgery_yLinkTree h⟩,
    fun he => not_equivalent_nodeRings_yLoops (fun _ _ => rfl) he.symm⟩

/-- **A simple `C_2`-move can change the type of a link.**  Some link of three components
without linking is related by a simple `C_2`-move to a link to which it is not equivalent. -/
theorem exists_isSimpleCMove_two_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3,
      γ.IsSimpleCMove stdOr 2 γ' ∧ ¬ γ.Equivalent γ' :=
  ⟨yLink, nodeRings, isSimpleCMove_yLink_nodeRings⟩

/-- **A `C_2`-move can change the type of a link**, by surgery on a tree clasper with a node. -/
theorem exists_isCMove_two_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3,
      γ.IsCMove stdOr 2 γ' ∧ ¬ γ.Equivalent γ' :=
  ⟨yLink, nodeRings, isSimpleCMove_yLink_nodeRings.1.isCMove, isSimpleCMove_yLink_nodeRings.2⟩

/-- The Borromean rings and the link of three loops are `C_2`-equivalent, and simply so, though
not equivalent. -/
theorem exists_cEquivalent_two_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 3,
      γ.SimpleCEquivalent stdOr 2 γ' ∧ γ.CEquivalent stdOr 2 γ' ∧ ¬ γ.Equivalent γ' :=
  ⟨yLink, nodeRings, isSimpleCMove_yLink_nodeRings.1.simpleCEquivalent,
    isSimpleCMove_yLink_nodeRings.1.isCMove.cEquivalent, isSimpleCMove_yLink_nodeRings.2⟩

/-! ### A `C_1`-move between string links -/

section StringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I 1 S] [BoundarylessManifold I S]

/-- Example (string links in a thickened surface).  Let `e` be a smooth embedding of the plane
in an oriented surface `S` without boundary which preserves orientation.  The thickened surface
`S × [0, 1]` is a manifold with boundary; give it the product orientation.  The trivial string
link on two strings over the points `e 0` and `e (26/5)` admits a simple `C_1`-move: the image
of the standard edge under `(h, ζ) ↦ (e ζ, 1/2 + arctan h / π)` is a simple strict tree clasper
of degree `1` for it in the interior, one string running once through each disk-leaf; it is
tame, and surgery on it gives a string link over the same points. -/
theorem exists_isSimpleCMove_trivialStringLink_of_isEmbedding [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {e : ℂ → S} (he : ContMDiff 𝓘(ℝ, ℂ) I ∞ e)
    (hemb : Topology.IsEmbedding e)
    (hor : PlanarDomain.planeOrientation.Preserves o e) (x : Fin 2 → S)
    (hx : Function.Injective x) (h0 : x 0 = e 0) (h1 : x 1 = e (26 / 5)) :
    ∃ γ' : StringLink I x,
      (trivialStringLink (I := I) x hx).IsSimpleCMove
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' ∧
        (trivialStringLink (I := I) x hx).IsCMove (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' ∧
        (trivialStringLink (I := I) x hx).CEquivalent
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' := by
  obtain rfl : x = cylinderPoints e := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  obtain ⟨f, hf⟩ := exists_isSurgeryMap_cylinderEdge he hemb hor
  obtain ⟨hT, hS, hsimple, -, -, hn⟩ := cylinderEdge_spec he hemb hor
  obtain ⟨γ', hs, -⟩ := exists_isSurgery_of_isSurgeryMap hf
  have hd : (cylinderEdge he hemb hor).degree = 1 := by rw [GraphClasper.degree, hn]
  have hmove : (trivialStringLink (I := I) (cylinderPoints e) hx).IsSimpleCMove
      (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' :=
    ⟨cylinderEdge he hemb hor, γ', hT, hS, hsimple, hd, hs, Equivalent.refl γ'⟩
  exact ⟨γ', hmove, hmove.isCMove, hmove.isCMove.cEquivalent⟩

/-- Example (string links in the thickened plane).  In `ℂ × [0, 1]`, with the product of either
orientation of the plane and the orientation of the interval, the trivial string link on two
strings over the points `0` and `26/5` admits a simple `C_1`-move to a string link over the same
points: the relations `IsSimpleCMove`, `IsCMove` and `CEquivalent` have instances for links with
arcs in a manifold with boundary. -/
theorem exists_isSimpleCMove_trivialStringLink (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (hx : Function.Injective ![(0 : ℂ), 26 / 5]) :
    ∃ γ' : StringLink 𝓘(ℝ, ℂ) ![(0 : ℂ), 26 / 5],
      (trivialStringLink (I := 𝓘(ℝ, ℂ)) ![(0 : ℂ), 26 / 5] hx).IsSimpleCMove
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' ∧
        (trivialStringLink (I := 𝓘(ℝ, ℂ)) ![(0 : ℂ), 26 / 5] hx).IsCMove
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' ∧
        (trivialStringLink (I := 𝓘(ℝ, ℂ)) ![(0 : ℂ), 26 / 5] hx).CEquivalent
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' := by
  rcases Manifold.Orientation.eq_or_eq_neg o PlanarDomain.planeOrientation with rfl | rfl
  · exact exists_isSimpleCMove_trivialStringLink_of_isEmbedding (e := id) contMDiff_id
      Topology.IsEmbedding.id (fun z => Manifold.Orientation.preservesAt_id _ z) _ hx rfl rfl
  · exact exists_isSimpleCMove_trivialStringLink_of_isEmbedding (e := starRingEnd ℂ)
      Complex.conjCLE.contDiff.contMDiff Complex.conjCLE.toHomeomorph.isEmbedding
      preserves_neg_conj _ hx (map_zero _).symm
      (Complex.conj_eq_iff_im.2 (by norm_num)).symm

/-- Example (string links in every thickened surface).  Let `S` be an oriented surface without
boundary, modelled on an inner product space of dimension two, and `x₀` a point of `S`.  In the
thickened surface `S × [0, 1]` with the product orientation there is a trivial string link on
two strings, one of them over `x₀`, which admits a simple `C_1`-move: a plane is embedded in `S`
around `x₀`, preserving orientation, and carries the standard edge. -/
theorem exists_isSimpleCMove_trivialStringLink_surface {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {S : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
    (o : Manifold.Orientation 𝓘(ℝ, E) S) (x₀ : S) :
    ∃ (x : Fin 2 → S) (hx : Function.Injective x) (γ' : StringLink 𝓘(ℝ, E) x),
      x 0 = x₀ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).IsSimpleCMove
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).CEquivalent
          (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' := by
  obtain ⟨e, he, hemb, hor, he0⟩ := exists_planeEmbedding hE o x₀
  obtain ⟨γ', h1, -, h2⟩ := exists_isSimpleCMove_trivialStringLink_of_isEmbedding he hemb hor
    (cylinderPoints e) (injective_cylinderPoints hemb.injective) rfl rfl
  exact ⟨cylinderPoints e, injective_cylinderPoints hemb.injective, γ', he0, h1, h2⟩

/-- Example (string links in the thickened sphere).  The thickened 2-sphere `S² × [0, 1]`, with
the product of the orientation of the sphere and of the orientation of the interval, is a
compact oriented 3-manifold with boundary; over every point of the sphere and a second point
there is a trivial string link on two strings which admits a simple `C_1`-move. -/
theorem exists_isSimpleCMove_trivialStringLink_sphere
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (x : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hx : Function.Injective x) (γ' : StringLink (𝓡 2) x),
      x 0 = x₀ ∧
        (trivialStringLink (I := 𝓡 2) x hx).IsSimpleCMove
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 1 γ' ∧
        (trivialStringLink (I := 𝓡 2) x hx).CEquivalent
          ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.icc 0 1)) 1 γ' :=
  exists_isSimpleCMove_trivialStringLink_surface finrank_euclideanSpace_fin _ x₀

end StringLink

end Link

end Clasper

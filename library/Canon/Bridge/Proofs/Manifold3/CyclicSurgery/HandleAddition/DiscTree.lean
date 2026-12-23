/-
The tree of a simply connected collared set and the part that a subspace spans in it.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.CutInjective
import Canon.Lemmas.GroupTheory.TreeAction.HandleAddition

/-!
# Trees of discs

The fundamental group acts freely on the edges of the tree of a connected, simply connected
collared set, such as a disc, and has one orbit of them.  A space with a connected collared set
over the disc, such as a surface with the rim of the disc, spans a subtree: in it the image of its
group has one orbit of edges that no other element matches, and the stabiliser of a vertex is the
image of the group of the piece.  A path round the rim moves every vertex of the tree.

## Main results

* `CyclicSurgery.isFreeOnEdges_graph`, `CyclicSurgery.exists_smul_piece_eq`: the tree of a disc;
* `CyclicSurgery.SubTree.mem_range`, `CyclicSurgery.SubTree.exists_adj`,
  `CyclicSurgery.SubTree.stabilizer_le`: the subtree;
* `CyclicSurgery.forall_smul_ne_of_smul_eq_of_adj`: an element turning an edge round moves all.
-/

open Set Topology Canon MulAction
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

variable {X : Type*} [TopologicalSpace X] (C : TwoSidedCut X) {x₀ : X}

/-- The group moves each piece of a path connected set to each other one. -/
theorem exists_smul_piece_eq {A : Set X} (hA : IsPathConnected A) (e e' : Piece x₀ A) :
    ∃ g : FundamentalGroup X x₀, g • e = e' := by
  obtain ⟨s, hs, p, rfl⟩ := e.exists_of
  obtain ⟨s', hs', p', rfl⟩ := e'.exists_of
  obtain ⟨η, hη⟩ := hA.joinedIn s hs s' hs'
  refine ⟨(FundamentalGroup.fromPath (p'.trans (p.trans (qmk η)).symm))⁻¹, ?_⟩
  rw [Piece.smul_of, inv_inv, Piece.of_eq_of_iff]
  refine ⟨η, hη, ?_⟩
  show p' = ((p'.trans (p.trans (qmk η)).symm).trans p).trans (qmk η)
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
include hloc

/-- The group acts freely on the edges of the tree of a simply connected collared set. -/
theorem isFreeOnEdges_graph [SimplyConnectedSpace C.surface] :
    TreeAction.IsFreeOnEdges (FundamentalGroup X x₀) (C.graph x₀) := by
  refine ⟨C.isTree_graph hloc, fun g u v h => ?_, fun g u v h hg => ?_⟩
  · rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [← C.minus_smul, ← C.plus_smul]
      exact C.adj_ends hloc _
    · rw [← C.minus_smul, ← C.plus_smul]
      exact (C.adj_ends hloc _).symm
  · have hfix : g • u = u ∧ g • v = v := by
      rcases Sym2.eq_iff.1 hg with hh | ⟨h1, h2⟩
      exacts [hh, (C.noInversion hloc g h h1 h2).elim]
    obtain ⟨e, he⟩ : ∃ e, g • C.minus e = C.minus e ∧ g • C.plus e = C.plus e := by
      rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [⟨e, hfix⟩, ⟨e, hfix.2, hfix.1⟩]
    have hge : g • e = e := C.ends_injective hloc (by rw [C.minus_smul, he.1])
      (by rw [C.plus_smul, he.2])
    obtain ⟨s, hs, p, rfl⟩ := e.exists_of
    rw [Piece.smul_of, Piece.of_eq_of_iff] at hge
    obtain ⟨η, hη, hp⟩ := hge
    have hη1 : qmk η = Quotient.refl s := by
      let l : Path (⟨s, hs⟩ : C.surface) ⟨s, hs⟩ :=
        ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
          Subtype.ext η.target⟩
      exact congrArg (fun r => r.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, X)))
        (Subsingleton.elim (qmk l) (Quotient.refl _))
    rw [hη1, Path.Homotopic.Quotient.trans_refl] at hp
    have h1 := congrArg (fun r => r.trans p.symm) hp
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h1
    exact inv_eq_one.1 h1.symm

/-- An element which carries one end of an edge to the other fixes no vertex. -/
theorem forall_smul_ne_of_smul_eq_of_adj {u v : Piece x₀ C.surfaceᶜ}
    (g : FundamentalGroup X x₀) (huv : (C.graph x₀).Adj u v) (hg : g • u = v)
    (w : Piece x₀ C.surfaceᶜ) : g • w ≠ w := by
  intro hw
  have hT := C.isTree_graph hloc (x₀ := x₀)
  have hadj : ∀ (k : FundamentalGroup X x₀) ⦃a b⦄, (C.graph x₀).Adj a b →
      (C.graph x₀).Adj (k • a) (k • b) := by
    intro k a b h
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [← C.minus_smul, ← C.plus_smul]
      exact C.adj_ends hloc _
    · rw [← C.minus_smul, ← C.plus_smul]
      exact (C.adj_ends hloc _).symm
  have := TreeAction.dist_smul hadj hT.connected g w u
  rw [hw, hg] at this
  exact hT.dist_ne_of_adj w huv this.symm

variable {F : Type*} [TopologicalSpace F] [T2Space F] [PathConnectedSpace F]
  [LocallyPathConnectedSpace F] (D : TwoSidedCut F) (ι : C(F, X)) {y₀ : F}

namespace SubTree

variable (hlocF : ∀ y : F, ∃ N ∈ 𝓝 y, ∀ (a : F) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hD : MapsTo ι D.surface C.surface) (hDc : MapsTo ι D.surfaceᶜ C.surfaceᶜ)
  (hcol : ∀ (s : D.surface) t, ι (D.collar (s, t)) = C.collar (⟨ι s, hD s.2⟩, t))
  [SimplyConnectedSpace C.surface]

omit hloc [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space F]
  [PathConnectedSpace F] [LocallyPathConnectedSpace F] in
/-- Pieces of the subspace with one image differ by an element that the map kills. -/
theorem exists_smul_edge_of_map_eq (hrim : IsPathConnected D.surface)
    {e e' : Piece y₀ D.surface} (h : Piece.map ι hD e = Piece.map ι hD e') :
    ∃ a : FundamentalGroup F y₀, FundamentalGroup.map ι y₀ a = 1 ∧ a • e = e' := by
  obtain ⟨s, hs, p, rfl⟩ := e.exists_of
  obtain ⟨s', hs', p', rfl⟩ := e'.exists_of
  obtain ⟨ξ, hξ⟩ := hrim.joinedIn s hs s' hs'
  rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at h
  obtain ⟨η, hη, hp⟩ := h
  have hηξ : qmk η = (qmk ξ).map ι := by
    let l : Path (⟨ι s, hD hs⟩ : C.surface) ⟨ι s', hD hs'⟩ :=
      ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
        Subtype.ext η.target⟩
    let m : Path (⟨ι s, hD hs⟩ : C.surface) ⟨ι s', hD hs'⟩ :=
      ⟨⟨fun t => ⟨ι (ξ t), hD (hξ t)⟩, (ι.continuous.comp ξ.continuous).subtype_mk _⟩,
        Subtype.ext (congrArg ι ξ.source), Subtype.ext (congrArg ι ξ.target)⟩
    exact congrArg (fun r => r.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, X)))
      (Subsingleton.elim (qmk l) (qmk m))
  refine ⟨(FundamentalGroup.fromPath (p'.trans (p.trans (qmk ξ)).symm))⁻¹, ?_, ?_⟩
  · rw [map_inv, inv_eq_one]
    show (p'.trans (p.trans (qmk ξ)).symm).map ι = Quotient.refl _
    rw [← Path.Homotopic.Quotient.trans_symm (p'.map ι)]
    conv_rhs => arg 2; rw [hp, hηξ, ← quotient_map_trans]
    rw [quotient_map_trans, quotient_map_symm]
  · rw [Piece.smul_of, inv_inv, Piece.of_eq_of_iff]
    refine ⟨ξ, hξ, ?_⟩
    show p' = ((p'.trans (p.trans (qmk ξ)).symm).trans p).trans (qmk ξ)
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

include hlocF hcol in
/-- Pieces of the complement with one image differ by an element that the map kills. -/
theorem exists_smul_of_map_eq (hrim : IsPathConnected D.surface)
    {u v : Piece y₀ D.surfaceᶜ} (h : Piece.map ι hDc u = Piece.map ι hDc v) :
    ∃ a : FundamentalGroup F y₀, FundamentalGroup.map ι y₀ a = 1 ∧ a • u = v := by
  let K := (FundamentalGroup.map ι y₀).ker
  have hq : ∀ u v : Piece y₀ D.surfaceᶜ, orbit K u = orbit K v →
      Piece.map ι hDc u = Piece.map ι hDc v := fun u v huv => by
    obtain ⟨k, rfl⟩ := orbit_eq_iff.1 huv
    show Piece.map ι hDc ((k : FundamentalGroup F y₀) • v) = _
    rw [piece_map_smul, MonoidHom.mem_ker.1 k.2, one_smul]
  obtain ⟨k, hk⟩ := orbit_eq_iff.1 <| D.apply_eq_of_map_compl_eq C ι hlocF hloc hD hDc hcol
    (fun u => orbit K u) hq (fun e e' he _ => by
      obtain ⟨a, ha, rfl⟩ := exists_smul_edge_of_map_eq C D ι hD hrim he
      rw [D.minus_smul, D.plus_smul]
      exact ⟨(orbit_eq_iff.2 (mem_orbit (D.minus e) (⟨a, ha⟩ : K))).symm,
        (orbit_eq_iff.2 (mem_orbit (D.plus e) (⟨a, ha⟩ : K))).symm⟩) h.symm
  exact ⟨k, k.2, hk⟩

omit hloc [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space F]
  [PathConnectedSpace F] [LocallyPathConnectedSpace F] [SimplyConnectedSpace C.surface] in
/-- The image of the group keeps the subtree. -/
theorem mem_range {g : FundamentalGroup X (ι y₀)} (hg : g ∈ (FundamentalGroup.map ι y₀).range)
    {w : Piece (ι y₀) C.surfaceᶜ} (hw : w ∈ range (Piece.map ι hDc)) :
    g • w ∈ range (Piece.map (x₀ := y₀) ι hDc) := by
  obtain ⟨a, rfl⟩ := hg
  obtain ⟨u, rfl⟩ := hw
  exact ⟨a • u, piece_map_smul ι hDc a u⟩

include hlocF hcol in
omit [SimplyConnectedSpace C.surface] in
/-- The subtree is connected. -/
theorem preconnected_induce :
    ((C.graph (ι y₀)).induce (range (Piece.map (x₀ := y₀) ι hDc))).Preconnected := by
  rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
  obtain ⟨p⟩ := (D.isTree_graph hlocF (x₀ := y₀)).connected.preconnected u v
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
    refine (SimpleGraph.Adj.reachable ?_).trans ih
    show (C.graph (ι y₀)).Adj (Piece.map ι hDc u) (Piece.map ι hDc w)
    rcases (D.graph_adj_iff hlocF).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [TwoSidedCut.minus, TwoSidedCut.plus, D.map_side C ι hD hDc hcol,
        D.map_side C ι hD hDc hcol]
      exact C.adj_ends hloc _
    · rw [TwoSidedCut.minus, TwoSidedCut.plus, D.map_side C ι hD hDc hcol,
        D.map_side C ι hD hDc hcol]
      exact (C.adj_ends hloc _).symm

include hlocF hcol in
omit [SimplyConnectedSpace C.surface] in
/-- Each edge of the subtree is the image of an edge. -/
theorem exists_edge_of_adj {u v : Piece y₀ D.surfaceᶜ}
    (h : (C.graph (ι y₀)).Adj (Piece.map ι hDc u) (Piece.map ι hDc v)) :
    ∃ e : Piece y₀ D.surface, s(C.minus (Piece.map ι hD e), C.plus (Piece.map ι hD e)) =
      s(Piece.map ι hDc u, Piece.map ι hDc v) := by
  obtain ⟨p⟩ := (D.isTree_graph hlocF (x₀ := y₀)).connected.preconnected u v
  let f : D.graph y₀ →g C.graph (ι y₀) := ⟨Piece.map ι hDc, fun {a b} hab => by
    rcases (D.graph_adj_iff hlocF).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [TwoSidedCut.minus, TwoSidedCut.plus, D.map_side C ι hD hDc hcol,
        D.map_side C ι hD hDc hcol]
      exact C.adj_ends hloc _
    · rw [TwoSidedCut.minus, TwoSidedCut.plus, D.map_side C ι hD hDc hcol,
        D.map_side C ι hD hDc hcol]
      exact (C.adj_ends hloc _).symm⟩
  have hmem : s(Piece.map ι hDc u, Piece.map ι hDc v) ∈ (p.map f).edges :=
    SimpleGraph.isBridge_iff_forall_walk_mem_edges.1
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 (C.isTree_graph hloc).isAcyclic h) (p.map f)
  rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
  obtain ⟨d, hd, hd'⟩ := hmem
  induction d using Sym2.ind with | _ a b => ?_
  have hab := p.adj_of_mem_edges hd
  rcases (D.graph_adj_iff hlocF).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · refine ⟨e, ?_⟩
    rw [← hd']
    show s(_, _) = s(Piece.map ι hDc _, Piece.map ι hDc _)
    rw [TwoSidedCut.minus, TwoSidedCut.plus, D.map_side C ι hD hDc hcol,
        D.map_side C ι hD hDc hcol]
  · refine ⟨e, ?_⟩
    rw [← hd', Sym2.eq_swap]
    show s(_, _) = s(Piece.map ι hDc _, Piece.map ι hDc _)
    rw [TwoSidedCut.minus, TwoSidedCut.plus, D.map_side C ι hD hDc hcol,
        D.map_side C ι hD hDc hcol]

include hlocF hcol in
/-- An element that carries an edge of the subtree into it comes from the subspace. -/
theorem mem_range_of_adj (hrim : IsPathConnected D.surface) {x y : Piece (ι y₀) C.surfaceᶜ}
    (hxy : (C.graph (ι y₀)).Adj x y) (hx : x ∈ range (Piece.map (x₀ := y₀) ι hDc))
    (hy : y ∈ range (Piece.map (x₀ := y₀) ι hDc)) (g : FundamentalGroup X (ι y₀))
    (hgx : g • x ∈ range (Piece.map (x₀ := y₀) ι hDc))
    (hgy : g • y ∈ range (Piece.map (x₀ := y₀) ι hDc)) :
    g ∈ (FundamentalGroup.map ι y₀).range := by
  have hT := isFreeOnEdges_graph C hloc (x₀ := ι y₀)
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨u', hu'⟩ := hgx
  obtain ⟨v', hv'⟩ := hgy
  obtain ⟨e, he⟩ := exists_edge_of_adj C hloc D ι hlocF hD hDc hcol hxy
  obtain ⟨e', he'⟩ := exists_edge_of_adj C hloc D ι hlocF hD hDc hcol (u := u') (v := v')
    (by rw [hu', hv']; exact hT.adj g hxy)
  obtain ⟨a, rfl⟩ := exists_smul_piece_eq hrim e e'
  refine ⟨a, hT.eq_of_sym2_eq (C.adj_ends hloc (Piece.map ι hD e)) ?_⟩
  rw [← C.minus_smul, ← C.plus_smul, ← piece_map_smul, he', hu', hv']
  exact (TreeAction.smul_sym2_eq he).symm

include hlocF hcol in
/-- The stabiliser of a vertex of the subtree comes from that of its piece. -/
theorem stabilizer_le (hrim : IsPathConnected D.surface) (u : Piece y₀ D.surfaceᶜ)
    {g : FundamentalGroup X (ι y₀)} (hg : g ∈ (FundamentalGroup.map ι y₀).range)
    (hgu : g • Piece.map ι hDc u = Piece.map ι hDc u) :
    ∃ a ∈ stabilizer (FundamentalGroup F y₀) u, FundamentalGroup.map ι y₀ a = g := by
  obtain ⟨a, rfl⟩ := hg
  obtain ⟨k, hk, hku⟩ := exists_smul_of_map_eq C hloc D ι hlocF hD hDc hcol hrim
    (u := a • u) (v := u) (by rw [piece_map_smul, hgu])
  exact ⟨k * a, by rw [mem_stabilizer_iff, mul_smul, hku], by rw [map_mul, hk, one_mul]⟩

end SubTree

end CyclicSurgery

end

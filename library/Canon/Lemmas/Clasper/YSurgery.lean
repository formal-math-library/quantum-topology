/-
Basic facts on allowable graph claspers, on surgery on graph claspers in closed 3-manifolds
and on `Y_n`-equivalence.
-/
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.SplitY
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Allowable claspers, `Y_n`-surgery and `Y_n`-equivalence: basic facts

## Main results

* `Clasper.GraphClasper.isAllowable_iff_of_isConnected`: a connected graph clasper is allowable
  exactly when it has no disk-leaf and at least one node.
* `Clasper.GraphClasper.IsAllowable.numLeaves_le`: a connected allowable graph clasper has at
  most two leaves more than nodes.
* `Clasper.GraphClasper.not_isAllowable_splitY`: a Y-clasper together with a basic clasper is
  not allowable.
* `Clasper.GraphClasper.IsSurgeryResult.congr_right`, `Clasper.IsYSurgery.congr_right`: the
  results of a surgery are closed under orientation-preserving diffeomorphism.
* `Clasper.GraphClasper.exists_isSurgeryResult`: every graph clasper in a closed oriented
  3-manifold has a surgery result which is a closed oriented 3-manifold.
* `Clasper.GraphClasper.IsSurgeryMap.isSurgeryResult`: a tame graph clasper, one with a map
  realising its surgery inside the manifold, has the manifold itself as a surgery result.
* `Clasper.GraphClasper.IsSurgeryTube.isSurgeryResult_map_of_isTubeExchange`: a surgery realised
  inside a piece of a manifold, by a map which is the identity outside a compact set, gives the
  manifold back.
* `Clasper.exists_isYSurgery`: a connected allowable graph clasper with `n` nodes gives a
  `Y_n`-surgery.
* `Clasper.isAllowable_sphereY`: the Y-clasper in the 3-sphere is allowable.
* `Clasper.IsYSurgery.pos`: there is no `Y_0`-surgery.
* `Clasper.IsYSurgery.exists_family_one`: a `Y_k`-surgery gives a family of claspers with one
  member, with the manifolds obtained by surgery on its two subfamilies.
* `Clasper.YEquivalent.refl`, `Clasper.YEquivalent.symm`, `Clasper.YEquivalent.trans`.
* `Clasper.yEquivalent_zero_iff`: `Y_0`-equivalence is orientation-preserving diffeomorphism.
* `Clasper.YEquivalent.isEmpty_iff`: a manifold equivalent to the empty manifold is empty.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace GraphClasper

section Allowable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- An allowable graph clasper with non-empty surface has a node. -/
theorem IsAllowable.numNodes_pos {G : GraphClasper o γ} (h : G.IsAllowable)
    (hne : G.carrier.Nonempty) : 0 < G.numNodes := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := h.2 x hx
  exact i.pos

/-- A connected graph clasper is allowable exactly when it has no disk-leaf and at least one
node. -/
theorem isAllowable_iff_of_isConnected {G : GraphClasper o γ} (hc : IsConnected G.carrier) :
    G.IsAllowable ↔ G.numDiskLeaves = 0 ∧ 0 < G.numNodes := by
  refine ⟨fun h => ⟨h.1, h.numNodes_pos hc.nonempty⟩, fun h => ⟨h.1, fun x hx => ?_⟩⟩
  refine ⟨⟨0, h.2⟩, ?_⟩
  rw [hc.isPreconnected.connectedComponentIn hx]
  exact G.node_subset_carrier _

/-- A graph clasper without disk-leaves whose surface is empty is allowable: the condition on
the components is void. -/
theorem isAllowable_of_carrier_eq_empty {G : GraphClasper o γ} (h0 : G.numDiskLeaves = 0)
    (h : G.carrier = ∅) : G.IsAllowable :=
  ⟨h0, fun x hx => by rw [h] at hx; exact hx.elim⟩

/-- The empty graph clasper is allowable. -/
theorem isAllowable_empty (o : Manifold.Orientation I M) (γ : Set M) : (empty o γ).IsAllowable :=
  isAllowable_of_carrier_eq_empty rfl (carrier_empty o γ)

/-- A graph clasper with a disk-leaf is not allowable. -/
theorem not_isAllowable_of_numDiskLeaves_pos {G : GraphClasper o γ} (h : 0 < G.numDiskLeaves) :
    ¬ G.IsAllowable := fun hG => h.ne' hG.1

/-- A graph clasper with non-empty surface and without nodes is not allowable. -/
theorem not_isAllowable_of_numNodes_eq_zero {G : GraphClasper o γ} (h : G.numNodes = 0)
    (hne : G.carrier.Nonempty) : ¬ G.IsAllowable := fun hG =>
  (hG.numNodes_pos hne).ne' h

/-- Allowable graph claspers, used for 3-manifolds, and admissible graph claspers, used for
links, are different things: an allowable graph clasper with non-empty surface is not
admissible. -/
theorem IsAllowable.not_isAdmissible {G : GraphClasper o γ} (h : G.IsAllowable)
    (hne : G.carrier.Nonempty) : ¬ G.IsAdmissible := fun hA => by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨d, -⟩ := hA x hx
  exact absurd h.1 d.pos.ne'

/-- A connected allowable graph clasper in a Hausdorff manifold has at most two leaves more
than it has nodes: its `S`-degree, half of the difference (number of nodes minus number of leaves), is
at least `-1`. -/
theorem IsAllowable.numLeaves_le [T2Space M] {G : GraphClasper o γ} (h : G.IsAllowable)
    (hc : IsConnected G.carrier) : G.numLeaves ≤ G.numNodes + 2 := by
  have h1 := G.numLeaves_add_numDiskLeaves_le hc
  have h2 := h.1
  omega

/-- The split Y-clasper, a Y-clasper together with a basic clasper far from it, is not
allowable, although it has a node and no disk-leaf: the component of the basic clasper contains
no node. -/
theorem not_isAllowable_splitY : ¬ splitY.IsAllowable := fun h => by
  obtain ⟨i, hi⟩ := h.2 _ splitY_mem_carrier
  exact splitY_node_not_subset i hi

/-- A graph clasper with a node has an edge. -/
theorem numEdges_pos_of_numNodes_pos (G : GraphClasper o γ) (h : 0 < G.numNodes) :
    0 < G.numEdges := by
  obtain ⟨ends, -, -, -⟩ := G.exists_atlas'
  exact (ends (Sum.inr (Sum.inr (⟨0, h⟩, 0)))).1.pos

end Allowable

section Surgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {oM : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}

/-- The results of surgery on a graph clasper are closed under orientation-preserving
diffeomorphism. -/
theorem IsSurgeryResult.congr_right {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN)
    (hN : oN.Diffeomorphic oN') : G.IsSurgeryResult oN' := by
  obtain ⟨U, κ, hκ, hS⟩ := h
  exact ⟨U, κ, hκ, hS.congr_right hN⟩

/-- The result of surgery on a graph clasper with a node is not empty. -/
theorem IsSurgeryResult.nonempty {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN)
    (hn : 0 < G.numNodes) : Nonempty N := by
  obtain ⟨U, κ, -, hS⟩ := h
  have : Nonempty (Fin G.numEdges × Bool) := ⟨(⟨0, G.numEdges_pos_of_numNodes_pos hn⟩, false)⟩
  exact hS.nonempty

/-- Locality of surgery on a graph clasper: a result contains a copy of the complement of the
components of the framed link of the clasper, and is the union of this copy and of new solid
tori, whose cores are not in the copy; off the cores the solid torus around each component is
carried onto the new solid torus with the two angular coordinates exchanged, so that the
parallels of the components become meridians of the new solid tori. -/
theorem IsSurgeryResult.exists_regluing {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN) :
    ∃ (U : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M)
      (f : ↥(tubeCores κ)ᶜ → N) (ν : Fin G.numEdges × Bool → ℝ × ℂ → N),
      G.IsSurgeryTube U κ ∧ Topology.IsOpenEmbedding f ∧
      (∀ x, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ν x)) ∧
      (∀ x s, ν x (s, 0) ∉ Set.range f) ∧ (Set.range f ∪ ⋃ x, Set.range (ν x)) = Set.univ ∧
      (∀ x (t : ℝ) (w : ℂ), w ≠ 0 → κ x (t, w) ∉ tubeCores κ) ∧
      ∀ (x : Fin G.numEdges × Bool) (t φ r : ℝ) (_ : 0 < r)
        (hm : κ x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈ (tubeCores κ)ᶜ),
        f ⟨_, hm⟩ = ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  obtain ⟨U, κ, hκ, hS⟩ := h
  obtain ⟨f, ν, hf, hν, hcore, hcov, hglue⟩ := hS.exists_regluing
  exact ⟨U, κ, f, ν, hκ, hf, hν, hcore, hcov, fun x t w hw => hS.notMem_tubeCores x t hw, hglue⟩

/-- A result of surgery on a graph clasper is Hausdorff, and it is compact if the manifold
is. -/
theorem IsSurgeryResult.t2Space_and_compactSpace {G : GraphClasper oM γ}
    (h : G.IsSurgeryResult oN) : T2Space N ∧ (CompactSpace M → CompactSpace N) := by
  obtain ⟨U, κ, -, hS⟩ := h
  exact ⟨hS.t2Space, fun _ => hS.compactSpace⟩

/-- A result of surgery on a graph clasper is the result of the surgery along some system of
solid tori of the clasper, and the results of the surgery along this system are the oriented
manifolds related to it by an orientation-preserving diffeomorphism. -/
theorem IsSurgeryResult.exists_tube_forall_iff {G : GraphClasper oM γ}
    (h : G.IsSurgeryResult oN) :
    ∃ (U : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M), G.IsSurgeryTube U κ ∧
      ∀ oN' : Manifold.Orientation (𝓡 3) N', IsTubeSurgery oM κ oN' ↔ oN.Diffeomorphic oN' := by
  obtain ⟨U, κ, hκ, hS⟩ := h
  exact ⟨U, κ, hκ, fun oN' => hS.iff_diffeomorphic⟩

/-- The result of surgery on a graph clasper is connected exactly when the manifold is. -/
theorem IsSurgeryResult.connectedSpace_iff {G : GraphClasper oM γ} (h : G.IsSurgeryResult oN) :
    ConnectedSpace M ↔ ConnectedSpace N := by
  obtain ⟨U, κ, -, hS⟩ := h
  exact hS.connectedSpace_iff

/-- If a map `f : M → N` and solid tori `ν x` present the oriented manifold `(N, oN)` as
`(M, oM)` reglued along a system of solid tori `κ` of the graph clasper `G`, then `(N, oN)` is a
result of surgery on `G`.  The solid tori of the surgery are those of the atlas of `κ`, with the
disc coordinate compressed outside the unit disc; `f` embeds the complement of their cores, and
the new solid tori are the maps `ν x`. -/
theorem IsSurgeryTube.isSurgeryResult_of_isTubeRegluing [T2Space N] {G : GraphClasper oM γ}
    {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hU : G.IsSurgeryTube U κ) {f : M → N}
    {ν : Fin G.numEdges × Bool → ℝ × ℂ → N} (hf : IsTubeRegluing oM κ oN f ν) :
    G.IsSurgeryResult oN := by
  obtain ⟨ends, twist, χ, hχ, hU, hκ⟩ := hU
  obtain ⟨hsm, hinj, hor, hνs, hνo, -, -, hcov, hglue⟩ := hf
  have hρ := isDiscCompression_discCompress
  obtain ⟨c, e, L, T, hT, hTo⟩ := hχ.exists_tube hρ
  -- on the closed unit disc the solid tori of the tube are those of the given system
  have hTκ : ∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = κ (e j) (t, w) := by
    intro j t w hw
    rw [hT j, placeTube_of_norm_le_one χ hρ _ t hw]
    have h1 := hκ (ends.symm (e j)) t w hw
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hcar : L.carrier = tubeCores κ := by
    ext y
    simp only [Knot.Link.carrier, tubeCores, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨e j, t, by rw [← T.core j t, hTκ j t 0 (by simp)]⟩
    · rintro ⟨x, t, rfl⟩
      refine ⟨e.symm x, t, ?_⟩
      rw [← T.core, hTκ _ t 0 (by simp), Equiv.apply_symm_apply]
  refine ⟨U, fun y => placeTube χ discCompress (ends.symm y),
    ⟨ends, twist, χ, hχ, hU, fun x t w hw => ?_⟩, c, e, L, T, hT, ?_⟩
  · change placeTube χ discCompress (ends.symm (ends x)) (t, w) = _
    rw [Equiv.symm_apply_apply]
    exact placeTube_of_norm_le_one χ hρ x t hw
  · refine TubeSurgery.isOrientedDehnSurgery_of_exchange T hTo (f := f)
      (ν := fun j => ν (e j)) ?_ ?_ ?_ (fun j => hνs (e j)) (fun j => hνo (e j)) ?_ ?_
    · rw [hcar]
      exact hsm
    · rw [hcar]
      exact hinj
    · rw [hcar]
      exact hor
    · rw [hcar, ← hcov]
      congr 1
      ext y
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩,
        fun ⟨x, hx⟩ => ⟨e.symm x, by rwa [Equiv.apply_symm_apply]⟩⟩
    · intro j t φ r hr
      rw [hTκ j t _ ?_]
      · exact hglue (e j) t φ r hr
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2.le

/-- A surgery realised inside the manifold gives the manifold back: if a map `f : M → M` and
solid tori `ν x` realise inside `M` the surgery along a system of solid tori `κ` of the graph
clasper `G`, as in `IsTubeExchange`, then the oriented manifold `(M, oM)` itself is a result of
surgery on `G`. -/
theorem IsSurgeryTube.isSurgeryResult_of_isTubeExchange {G : GraphClasper oM γ} {U : Set M}
    {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M} (hU : G.IsSurgeryTube U κ) {f : M → M}
    (hf : IsTubeExchange oM κ ν f) : G.IsSurgeryResult oM :=
  hU.isSurgeryResult_of_isTubeRegluing hf

/-- A tame graph clasper gives the manifold back: if a map `f : M → M` realises surgery on the
graph clasper `G` inside `M`, as in `IsSurgeryMap`, then the oriented manifold `(M, oM)` itself
is a result of surgery on `G`. -/
theorem IsSurgeryMap.isSurgeryResult {G : GraphClasper oM γ} {f : M → M}
    (hf : G.IsSurgeryMap f) : G.IsSurgeryResult oM := by
  obtain ⟨U, κ, ν, hκ, -, h⟩ := isSurgeryMap_iff_exists_isTubeExchange.1 hf
  exact hκ.isSurgeryResult_of_isTubeExchange h

/-- A surgery realised inside a piece of a manifold gives the manifold back: let `κ` be a system
of solid tori of the graph clasper `G` in a manifold `M₀`, let `f` and solid tori `ν x` realise
inside `M₀` the surgery along `κ`, with `f` the identity outside a compact set, and let `j` be a
smooth injective map of `M₀` into the oriented 3-manifold `(M, oM)` which preserves orientation.
Then `(M, oM)` itself is a result of surgery on the image of `G`. -/
theorem IsSurgeryTube.isSurgeryResult_map_of_isTubeExchange {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace E M₀] [IsManifold 𝓘(ℝ, E) 1 M₀] {o₀ : Manifold.Orientation 𝓘(ℝ, E) M₀}
    {γ₀ : Set M₀} {G : GraphClasper o₀ γ₀} {U : Set M₀}
    {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M₀} (hU : G.IsSurgeryTube U κ) {f : M₀ → M₀}
    (hf : IsTubeExchange o₀ κ ν f) {K : Set M₀} (hK : IsCompact K)
    (hfK : ∀ p, p ∉ K → f p = p) {j : M₀ → M} (hj : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ j)
    (hinj : Function.Injective j) (hor : o₀.Preserves oM j)
    (hint : ∀ x, j x ∈ (𝓡 3).interior M) (hγ : ∀ x, j x ∈ γ ↔ x ∈ γ₀) :
    (G.map oM γ j hj hinj hor hint hγ).IsSurgeryResult oM :=
  (hU.map (o' := oM) (γ' := γ) (hj := hj) (hinj := hinj) (hor := hor) (hint := hint)
    (hγ := hγ)).isSurgeryResult_of_isTubeExchange
    (hf.map hU.isCompact_tubeCores.isClosed hK hfK hj hinj hor)

/-- Tameness is local: let `f` realise surgery on the graph clasper `G` inside a manifold `M₀`,
and let `j` be a smooth injective map of `M₀` into the oriented 3-manifold `(M, oM)` which
preserves orientation.  Then `(M, oM)` itself is a result of surgery on the image of `G`. -/
theorem IsSurgeryMap.isSurgeryResult_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace E M₀]
    [IsManifold 𝓘(ℝ, E) 1 M₀] {o₀ : Manifold.Orientation 𝓘(ℝ, E) M₀} {γ₀ : Set M₀}
    {G : GraphClasper o₀ γ₀} {f : M₀ → M₀} (hf : G.IsSurgeryMap f) {j : M₀ → M}
    (hj : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (hor : o₀.Preserves oM j) (hint : ∀ x, j x ∈ (𝓡 3).interior M)
    (hγ : ∀ x, j x ∈ γ ↔ x ∈ γ₀) :
    (G.map oM γ j hj hinj hor hint hγ).IsSurgeryResult oM :=
  (hf.map hj hinj hor hint hγ).isSurgeryResult

/-- The results of surgery on the empty graph clasper are the oriented manifolds related to the
given one by an orientation-preserving diffeomorphism. -/
theorem isSurgeryResult_empty_iff (oM : Manifold.Orientation (𝓡 3) M) (γ : Set M)
    (oN : Manifold.Orientation (𝓡 3) N) :
    (empty oM γ).IsSurgeryResult oN ↔ oM.Diffeomorphic oN := by
  have : IsEmpty (Fin (empty oM γ).numEdges × Bool) :=
    inferInstanceAs (IsEmpty (Fin 0 × Bool))
  constructor
  · rintro ⟨U, κ, -, hS⟩
    exact (isTubeSurgery_of_isEmpty_iff oM κ oN).1 hS
  · intro h
    exact ⟨∅, _, isSurgeryTube_empty oM γ, (isTubeSurgery_of_isEmpty_iff oM _ oN).2 h⟩

end Surgery

/-- Every graph clasper in a closed oriented 3-manifold has a surgery result which is a closed
oriented 3-manifold. -/
theorem exists_isSurgeryResult (M : BordismB.ClosedOrientedManifold 3) {γ : Set M.carrier}
    (G : GraphClasper M.orientation γ) :
    ∃ N : BordismB.ClosedOrientedManifold 3, G.IsSurgeryResult N.orientation := by
  obtain ⟨U, κ, hκ, c, e, L, T, hT, hpres⟩ := G.exists_isSurgeryTube_tube
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery M T hpres
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  exact ⟨N, U, κ, hκ, c, e, L, T, hT, hN⟩

end GraphClasper

/-- The Y-clasper in the 3-sphere is allowable: it is connected, has no disk-leaf and has a
node. -/
theorem isAllowable_sphereY : sphereY.IsAllowable :=
  (GraphClasper.isAllowable_iff_of_isConnected isConnected_sphereY_carrier).2 ⟨rfl, Nat.one_pos⟩

section YSurgery

variable {n : ℕ} {M N N' P : BordismB.ClosedOrientedManifold 3}

/-- A connected allowable graph clasper with `n` nodes in a closed oriented 3-manifold `M` gives
a `Y_n`-surgery on `M`. -/
theorem exists_isYSurgery (G : GraphClasper M.orientation (∅ : Set M.carrier))
    (hc : IsConnected G.carrier) (hG : G.IsAllowable) :
    ∃ N : BordismB.ClosedOrientedManifold 3, IsYSurgery G.numNodes M N := by
  obtain ⟨N, hN⟩ := G.exists_isSurgeryResult M
  exact ⟨N, G, hc, hG, rfl, hN⟩

/-- A `Y_n`-surgery has `n ≥ 1`: there is no `Y_0`-surgery. -/
theorem IsYSurgery.pos (h : IsYSurgery n M N) : 0 < n := by
  obtain ⟨G, hc, hG, hn, -⟩ := h
  rw [← hn]
  exact hG.numNodes_pos hc.nonempty

/-- There is no `Y_0`-surgery. -/
theorem not_isYSurgery_zero (M N : BordismB.ClosedOrientedManifold 3) : ¬ IsYSurgery 0 M N :=
  fun h => absurd h.pos (lt_irrefl 0)

/-- A manifold on which a `Y_n`-surgery is done is not empty. -/
theorem IsYSurgery.nonempty_left (h : IsYSurgery n M N) : Nonempty M.carrier := by
  obtain ⟨G, hc, -⟩ := h
  exact hc.nonempty.to_type

/-- The result of a `Y_n`-surgery is not empty. -/
theorem IsYSurgery.nonempty_right (h : IsYSurgery n M N) : Nonempty N.carrier := by
  have hpos := h.pos
  obtain ⟨G, hc, hG, hn, hS⟩ := h
  exact hS.nonempty (hn ▸ hpos)

/-- The results of a `Y_n`-surgery on `M` are closed under orientation-preserving
diffeomorphism. -/
theorem IsYSurgery.congr_right (h : IsYSurgery n M N)
    (hN : N.orientation.Diffeomorphic N'.orientation) : IsYSurgery n M N' := by
  obtain ⟨G, hc, hG, hn, hS⟩ := h
  exact ⟨G, hc, hG, hn, hS.congr_right hN⟩

/-- A `Y_k`-surgery from `N` to `N'` gives a family of claspers with one member in `N`: a
connected allowable graph clasper with `k` nodes, with its solid tori, and for each set `s` of
indices a manifold `W s` obtained from `N` by the surgery along the solid tori of the members
in `s`, where `W ∅` is `N` and `W {0}` is `N'`. -/
theorem IsYSurgery.exists_family_one {k : ℕ} (h : IsYSurgery k N N') :
    ∃ (S : Fin 1 → GraphClasper N.orientation (∅ : Set N.carrier)) (U : Fin 1 → Set N.carrier)
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier)
      (W : Finset (Fin 1) → BordismB.ClosedOrientedManifold 3),
      W ∅ = N ∧ W {0} = N' ∧
      (∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).IsSurgeryTube (U i) (κ i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∑ i, (S i).numNodes = k ∧
      ∀ s : Finset (Fin 1), IsTubeSurgery N.orientation
        (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation := by
  obtain ⟨G, hc, hG, hk, U, κ, hκ, hS⟩ := h
  have hs : ∀ s : Finset (Fin 1), s = ∅ ∨ s = {0} := by decide
  obtain ⟨W, h0, h1⟩ : ∃ W : Finset (Fin 1) → BordismB.ClosedOrientedManifold 3,
      W ∅ = N ∧ W {0} = N' :=
    ⟨fun s => if s = ∅ then N else N', if_pos rfl, if_neg (by decide)⟩
  refine ⟨fun _ => G, fun _ => U, fun _ => κ, W, h0, h1, fun _ => ⟨hc, hG, hκ⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, by simpa using hk, fun s => ?_⟩
  rcases hs s with rfl | rfl
  · have : IsEmpty (Σ _ : (∅ : Finset (Fin 1)), Fin G.numEdges × Bool) :=
      ⟨fun p => absurd p.1.2 (Finset.notMem_empty _)⟩
    exact h0.symm ▸ isTubeSurgery_of_isEmpty_self _ _
  · let f : Fin G.numEdges × Bool ≃ (Σ _ : ({0} : Finset (Fin 1)), Fin G.numEdges × Bool) :=
      { toFun := fun x => ⟨⟨0, Finset.mem_singleton_self 0⟩, x⟩
        invFun := fun p => p.2
        left_inv := fun x => rfl
        right_inv := fun p => by
          obtain ⟨⟨i, hi⟩, x⟩ := p
          have : i = 0 := Subsingleton.elim _ _
          subst this
          rfl }
    have h2 : IsTubeSurgery N.orientation
        (fun p : (Σ _ : ({0} : Finset (Fin 1)), Fin G.numEdges × Bool) => κ p.2)
        N'.orientation := (isTubeSurgery_reindex_iff f).1 hS
    exact h1.symm ▸ h2

/-- `Y_n`-equivalence is reflexive. -/
theorem YEquivalent.refl (n : ℕ) (M : BordismB.ClosedOrientedManifold 3) : YEquivalent n M M :=
  Relation.EqvGen.refl M

/-- `Y_n`-equivalence is symmetric. -/
theorem YEquivalent.symm (h : YEquivalent n M N) : YEquivalent n N M :=
  Relation.EqvGen.symm _ _ h

/-- `Y_n`-equivalence is transitive. -/
theorem YEquivalent.trans (h : YEquivalent n M N) (h' : YEquivalent n N P) :
    YEquivalent n M P :=
  Relation.EqvGen.trans _ _ _ h h'

/-- `Y_n`-equivalence is an equivalence relation. -/
theorem yEquivalent_equivalence (n : ℕ) : Equivalence (YEquivalent n) :=
  Relation.EqvGen.is_equivalence _

/-- A `Y_n`-surgery is a `Y_n`-equivalence. -/
theorem YEquivalent.of_isYSurgery (h : IsYSurgery n M N) : YEquivalent n M N :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Oriented manifolds related by an orientation-preserving diffeomorphism are
`Y_n`-equivalent, for every `n`. -/
theorem YEquivalent.of_diffeomorphic (n : ℕ)
    (h : M.orientation.Diffeomorphic N.orientation) : YEquivalent n M N :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- `Y_0`-equivalence is orientation-preserving diffeomorphism. -/
theorem yEquivalent_zero_iff :
    YEquivalent 0 M N ↔ M.orientation.Diffeomorphic N.orientation := by
  refine ⟨fun h => ?_, YEquivalent.of_diffeomorphic 0⟩
  induction h with
  | rel M N h =>
    rcases h with h | h
    · exact absurd h (not_isYSurgery_zero M N)
    · exact h
  | refl M => exact ⟨Diffeomorph.refl _ _ _, M.orientation.preserves_diffeomorph_refl⟩
  | symm M N _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f.symm, hf.diffeomorph_symm⟩
  | trans M N P _ _ ih ih' =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := ih'
    exact ⟨f.trans g, hf.diffeomorph_trans hg⟩

/-- Emptiness is an invariant of `Y_n`-equivalence. -/
theorem YEquivalent.isEmpty_iff (h : YEquivalent n M N) :
    IsEmpty M.carrier ↔ IsEmpty N.carrier := by
  induction h with
  | rel M N h =>
    rcases h with h | ⟨f, -⟩
    · have h1 := h.nonempty_left
      have h2 := h.nonempty_right
      simp only [not_isEmpty_of_nonempty]
    · exact f.toEquiv.isEmpty_congr
  | refl M => exact Iff.rfl
  | symm M N _ ih => exact ih.symm
  | trans M N P _ _ ih ih' => exact ih.trans ih'

/-- The result of a `Y_n`-surgery is connected exactly when the manifold is. -/
theorem IsYSurgery.connectedSpace_iff (h : IsYSurgery n M N) :
    ConnectedSpace M.carrier ↔ ConnectedSpace N.carrier := by
  obtain ⟨G, -, -, -, hG⟩ := h
  exact hG.connectedSpace_iff

/-- Connectedness is an invariant of `Y_n`-equivalence. -/
theorem YEquivalent.connectedSpace_iff (h : YEquivalent n M N) :
    ConnectedSpace M.carrier ↔ ConnectedSpace N.carrier := by
  induction h with
  | rel M N h =>
    rcases h with h | ⟨f, -⟩
    · exact h.connectedSpace_iff
    · exact ⟨fun _ => f.toEquiv.surjective.connectedSpace f.continuous,
        fun _ => f.symm.toEquiv.surjective.connectedSpace f.symm.continuous⟩
  | refl M => exact Iff.rfl
  | symm M N _ ih => exact ih.symm
  | trans M N P _ _ ih ih' => exact ih.trans ih'

/-- On connected manifolds `Y_n`-equivalence is the equivalence relation generated among the
connected closed oriented 3-manifolds by the `Y_n`-surgeries and the orientation-preserving
diffeomorphisms: a chain between connected manifolds passes through connected manifolds only. -/
theorem yEquivalent_iff_eqvGen_connected
    {M N : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier}} :
    YEquivalent n M.1 N.1 ↔
      Relation.EqvGen
        (fun A B : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier} =>
          IsYSurgery n A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation) M N := by
  constructor
  · have key : ∀ P Q : BordismB.ClosedOrientedManifold 3, YEquivalent n P Q →
        ∀ (hP : ConnectedSpace P.carrier) (hQ : ConnectedSpace Q.carrier),
          Relation.EqvGen
            (fun A B : {P : BordismB.ClosedOrientedManifold 3 // ConnectedSpace P.carrier} =>
              IsYSurgery n A.1 B.1 ∨ A.1.orientation.Diffeomorphic B.1.orientation)
            ⟨P, hP⟩ ⟨Q, hQ⟩ := by
      intro P Q hPQ
      induction hPQ with
      | rel P Q h => exact fun hP hQ => Relation.EqvGen.rel _ _ h
      | refl P => exact fun _ _ => Relation.EqvGen.refl _
      | symm P Q _ ih => exact fun hP hQ => (ih hQ hP).symm
      | trans P Q R hPQ _ ih ih' =>
        exact fun hP hR => (ih hP ((YEquivalent.connectedSpace_iff hPQ).1 hP)).trans _ _ _
          (ih' ((YEquivalent.connectedSpace_iff hPQ).1 hP) hR)
    exact fun h => key M.1 N.1 h M.2 N.2
  · intro h
    induction h with
    | rel A B h => exact Relation.EqvGen.rel _ _ h
    | refl A => exact YEquivalent.refl n A.1
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih ih' => exact ih.trans ih'

end YSurgery

end Clasper

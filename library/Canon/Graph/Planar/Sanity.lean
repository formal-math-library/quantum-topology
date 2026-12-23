import Canon.Graph.Planar
import Canon.Graph.EdgeList
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Graph.ComponentLabelling
import Canon.Lemmas.Graph.TutteDeletionContraction
import Canon.Lemmas.Perm.SwapCycles
import Mathlib.Tactic

/-!
# Tests for planar multigraphs

* The darts and their orbit counts: the flip is an involution without fixed points and has one
  orbit for each edge; the count agrees with `CombinatorialMapB.numOrbits`.
* Rotation systems: the base of a dart and of its flip are the two ends of the edge, the cycles
  of the rotation are the vertices that meet an edge, and Euler's inequality `V + F ≤ E + 2 C`.
* A certificate for planarity on any finite type of darts in bijection with `E(G) × Bool`.
* Planarity does not depend on the names of vertices and edges: it passes along an injection of
  the vertices and a bijection of the edges that keep the ends of every edge.
* Planar graphs: graphs without edges, a single edge, a single loop; on edge lists the complete
  graph on four vertices, two loops at one vertex, a triangle with a separate edge and an
  isolated vertex; the complete simple graph on four vertices.
* A rotation system of two loops that is not planar (a torus).
* Euler's bounds `E + 6 ≤ 3 V` for simple planar graphs and `E + 4 ≤ 2 V` for bipartite ones,
  without vertices of degree one.
* Graphs that are not planar: infinite graphs, the complete graphs on five or more vertices,
  the complete bipartite graphs with three or more vertices on either side.
* Subgraphs of planar graphs are planar: deleting edges or vertices keeps planarity, every
  simple graph on four vertices is planar, and no multigraph that contains one of the graphs
  of the previous item is planar.
* Euler's formula `V - E + F = 2` for connected planar graphs with an edge; planarity as
  equality in Euler's inequality.
* Plane duality: the faces of an embedding of a connected planar graph are the vertices of a
  connected planar graph on the same edges, an edge joining the two faces on its sides; the rank
  functions of the two graphs are dual to each other and their Tutte polynomials differ by the
  exchange of the two variables; the dual of the dual is the graph itself.
* Duals that are not isomorphic: a 2-connected planar graph with two embeddings in the plane
  whose duals are not isomorphic.
-/

namespace Graph

open CombinatorialMapB

variable {α β : Type*}

/-! ### Darts -/

theorem dartFlip_apply (G : Graph α β) (e : ↥G.edgeSet) (b : Bool) :
    G.dartFlip (e, b) = (e, !b) := rfl

theorem dartFlip_dartFlip (G : Graph α β) (d : ↥G.edgeSet × Bool) :
    G.dartFlip (G.dartFlip d) = d := by
  obtain ⟨e, b⟩ := d
  simp [dartFlip_apply]

theorem dartFlip_ne (G : Graph α β) (d : ↥G.edgeSet × Bool) : G.dartFlip d ≠ d := by
  obtain ⟨e, b⟩ := d
  simp [dartFlip_apply]

/-- The orbit count of the definition is the orbit count of the lemma library on combinatorial
maps. -/
theorem numDartOrbits_eq_numOrbits (G : Graph α β) (S : Set (Equiv.Perm (↥G.edgeSet × Bool))) :
    G.numDartOrbits S = numOrbits S := rfl

/-- The flip has one orbit for each edge. -/
theorem numDartOrbits_dartFlip (G : Graph α β) :
    G.numDartOrbits {G.dartFlip} = G.edgeSet.ncard :=
  numOrbits_prodCongr_boolNot ↥G.edgeSet

/-- Without edges there are no darts and no orbits. -/
theorem numDartOrbits_of_edgeSet_empty (G : Graph α β) (hE : G.edgeSet = ∅)
    (S : Set (Equiv.Perm (↥G.edgeSet × Bool))) : G.numDartOrbits S = 0 := by
  have : IsEmpty (↥G.edgeSet × Bool) := by
    rw [hE]
    infer_instance
  exact numOrbits_of_isEmpty S

/-! ### Rotation systems -/

/-- The base of a dart and the base of its flip are the two ends of its edge. -/
theorem IsRotationSystem.isLink_base {G : Graph α β} {base : ↥G.edgeSet × Bool → α}
    {σ : Equiv.Perm (↥G.edgeSet × Bool)} (h : G.IsRotationSystem base σ)
    (d : ↥G.edgeSet × Bool) : G.IsLink d.1 (base d) (base (G.dartFlip d)) := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact h.1 e
  · exact (h.1 e).symm

/-- The base of a dart is a vertex on its edge. -/
theorem IsRotationSystem.inc_base {G : Graph α β} {base : ↥G.edgeSet × Bool → α}
    {σ : Equiv.Perm (↥G.edgeSet × Bool)} (h : G.IsRotationSystem base σ)
    (d : ↥G.edgeSet × Bool) : G.Inc d.1 (base d) :=
  (h.isLink_base d).inc_left

/-- The bases of the darts are the vertices that meet an edge. -/
theorem IsRotationSystem.range_base {G : Graph α β} {base : ↥G.edgeSet × Bool → α}
    {σ : Equiv.Perm (↥G.edgeSet × Bool)} (h : G.IsRotationSystem base σ) :
    Set.range base = {v | ∃ e, G.Inc e v} := by
  ext v
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.1, h.inc_base d⟩
  · rintro ⟨e, w, hw⟩
    have hl := h.1 ⟨e, hw.edge_mem⟩
    rcases hw.left_eq_or_eq hl with h1 | h1
    · exact ⟨_, h1.symm⟩
    · exact ⟨_, h1.symm⟩

/-- Two darts lie on one cycle of the rotation exactly when they have the same base. -/
theorem IsRotationSystem.sameCycle_iff {G : Graph α β} {base : ↥G.edgeSet × Bool → α}
    {σ : Equiv.Perm (↥G.edgeSet × Bool)} (h : G.IsRotationSystem base σ)
    (d d' : ↥G.edgeSet × Bool) : σ.SameCycle d d' ↔ base d = base d' := by
  refine ⟨fun hdd' => ?_, h.2.2 d d'⟩
  exact Equiv.Perm.SameCycle.rel_of_forall_rel_apply (r := fun a b => base a = base b)
    ⟨fun _ => rfl, fun hab => hab.symm, fun hab hbc => hab.trans hbc⟩ (fun a => (h.2.1 a).symm) hdd'

/-- The rotation has one cycle for each vertex that meets an edge. -/
theorem IsRotationSystem.numDartOrbits_eq {G : Graph α β} {base : ↥G.edgeSet × Bool → α}
    {σ : Equiv.Perm (↥G.edgeSet × Bool)} (h : G.IsRotationSystem base σ) :
    G.numDartOrbits {σ} = {v | ∃ e, G.Inc e v}.ncard := by
  rw [numDartOrbits_eq_numOrbits, ← h.range_base, ← Nat.card_coe_set_eq]
  refine numOrbits_singleton_eq_card_of_classifier σ (Set.rangeFactorization base)
    (fun d => Subtype.ext (h.2.1 d)) Set.rangeFactorization_surjective ?_
  intro d d' hdd'
  exact h.2.2 d d' (congrArg Subtype.val hdd')

/-- Euler's inequality for a finite multigraph: for every permutation of the darts, its cycles
and the faces are together at most the edges plus twice the orbits of the group generated by
the permutation and the flip. -/
theorem numDartOrbits_add_le {G : Graph α β} (hE : G.edgeSet.Finite)
    (σ : Equiv.Perm (↥G.edgeSet × Bool)) :
    G.numDartOrbits {σ} + G.numDartOrbits {σ * G.dartFlip} ≤
      G.edgeSet.ncard + 2 * G.numDartOrbits {σ, G.dartFlip} := by
  have : Finite ↥G.edgeSet := hE
  exact euler_le_prod_bool σ

/-! ### Rotation systems on another type of darts -/

/-- A rotation system given on a type `D₀` in bijection with the darts of `G`: a rotation `σ₀`,
a flip `α₀` and a base map `base₀` with the laws of a rotation system, carried along the
bijection, give a rotation system on `G` whose flip and face permutation are the carried ones,
with the same three orbit counts. -/
theorem isRotationSystem_of_certificate (G : Graph α β) {D₀ : Type*}
    (e : D₀ ≃ ↥G.edgeSet × Bool) (σ₀ α₀ : Equiv.Perm D₀) (base₀ : D₀ → α)
    (hflip : ∀ d, e (α₀ d) = G.dartFlip (e d))
    (hlink : ∀ d, G.IsLink (e d).1 (base₀ d) (base₀ (α₀ d)))
    (hbase : ∀ d, base₀ (σ₀ d) = base₀ d)
    (hcyc : ∀ d d', base₀ d = base₀ d' → σ₀.SameCycle d d') :
    G.IsRotationSystem (base₀ ∘ e.symm) (e.permCongr σ₀) ∧
      e.permCongr σ₀ * G.dartFlip = e.permCongr (σ₀ * α₀) ∧
      G.numDartOrbits {e.permCongr σ₀} = numOrbits ({σ₀} : Set (Equiv.Perm D₀)) ∧
      G.numDartOrbits {e.permCongr σ₀ * G.dartFlip} =
        numOrbits ({σ₀ * α₀} : Set (Equiv.Perm D₀)) ∧
      G.numDartOrbits {e.permCongr σ₀, G.dartFlip} =
        numOrbits ({σ₀, α₀} : Set (Equiv.Perm D₀)) := by
  have hα : G.dartFlip = e.permCongr α₀ := by
    ext1 d
    rw [Equiv.permCongr_apply, hflip, Equiv.apply_symm_apply]
  have hφ : e.permCongr σ₀ * G.dartFlip = e.permCongr (σ₀ * α₀) := by
    rw [hα]
    exact (map_mul e.permCongrHom σ₀ α₀).symm
  refine ⟨⟨?_, ?_, ?_⟩, hφ, ?_, ?_, ?_⟩
  · intro x
    have h1 := hlink (e.symm (x, false))
    rw [Equiv.apply_symm_apply] at h1
    have h2 : α₀ (e.symm (x, false)) = e.symm (x, true) := by
      apply e.injective
      rw [hflip, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [h2] at h1
    exact h1
  · intro d
    change base₀ (e.symm (e.permCongr σ₀ d)) = base₀ (e.symm d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hbase]
  · intro d d' hdd'
    obtain ⟨i, hi⟩ := hcyc (e.symm d) (e.symm d') hdd'
    refine ⟨i, ?_⟩
    have hpow : e.permCongr σ₀ ^ i = e.permCongr (σ₀ ^ i) := (map_zpow e.permCongrHom σ₀ i).symm
    rw [hpow, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]
  · have h1 : ({e.permCongr σ₀} : Set (Equiv.Perm (↥G.edgeSet × Bool))) = e.permCongr '' {σ₀} := by
      rw [Set.image_singleton]
    rw [numDartOrbits_eq_numOrbits, h1, numOrbits_image_permCongr]
  · have h2 : ({e.permCongr (σ₀ * α₀)} : Set (Equiv.Perm (↥G.edgeSet × Bool))) =
        e.permCongr '' {σ₀ * α₀} := by
      rw [Set.image_singleton]
    rw [numDartOrbits_eq_numOrbits, hφ, h2, numOrbits_image_permCongr]
  · have h3 : ({e.permCongr σ₀, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))) =
        e.permCongr '' {σ₀, α₀} := by
      rw [Set.image_pair, hα]
    rw [numDartOrbits_eq_numOrbits, h3, numOrbits_image_permCongr]

/-- The rotation system of `isRotationSystem_of_certificate`, without its names. -/
theorem exists_isRotationSystem_of_certificate (G : Graph α β) {D₀ : Type*}
    (e : D₀ ≃ ↥G.edgeSet × Bool) (σ₀ α₀ : Equiv.Perm D₀) (base₀ : D₀ → α)
    (hflip : ∀ d, e (α₀ d) = G.dartFlip (e d))
    (hlink : ∀ d, G.IsLink (e d).1 (base₀ d) (base₀ (α₀ d)))
    (hbase : ∀ d, base₀ (σ₀ d) = base₀ d)
    (hcyc : ∀ d d', base₀ d = base₀ d' → σ₀.SameCycle d d') :
    ∃ (base : ↥G.edgeSet × Bool → α) (σ : Equiv.Perm (↥G.edgeSet × Bool)),
      G.IsRotationSystem base σ ∧
      G.numDartOrbits {σ} = numOrbits ({σ₀} : Set (Equiv.Perm D₀)) ∧
      G.numDartOrbits {σ * G.dartFlip} = numOrbits ({σ₀ * α₀} : Set (Equiv.Perm D₀)) ∧
      G.numDartOrbits {σ, G.dartFlip} = numOrbits ({σ₀, α₀} : Set (Equiv.Perm D₀)) := by
  obtain ⟨hrot, -, h⟩ := isRotationSystem_of_certificate G e σ₀ α₀ base₀ hflip hlink hbase hcyc
  exact ⟨_, _, hrot, h⟩

/-- A certificate for planarity: a multigraph with finitely many vertices is planar as soon as
some finite type `D₀` in bijection with its darts carries a rotation, a flip and a base map that
form a rotation system with Euler characteristic `2` on every component. -/
theorem isPlanar_of_certificate (G : Graph α β) (hV : G.vertexSet.Finite) {D₀ : Type*} [Finite D₀]
    (e : D₀ ≃ ↥G.edgeSet × Bool) (σ₀ α₀ : Equiv.Perm D₀) (base₀ : D₀ → α)
    (hflip : ∀ d, e (α₀ d) = G.dartFlip (e d))
    (hlink : ∀ d, G.IsLink (e d).1 (base₀ d) (base₀ (α₀ d)))
    (hbase : ∀ d, base₀ (σ₀ d) = base₀ d)
    (hcyc : ∀ d d', base₀ d = base₀ d' → σ₀.SameCycle d d')
    (heuler : numOrbits ({σ₀} : Set (Equiv.Perm D₀)) + numOrbits ({σ₀ * α₀} : Set (Equiv.Perm D₀)) =
      G.edgeSet.ncard + 2 * numOrbits ({σ₀, α₀} : Set (Equiv.Perm D₀))) : G.IsPlanar := by
  have hfin : Finite ↥G.edgeSet :=
    Finite.of_injective (fun x : ↥G.edgeSet => e.symm (x, false)) fun x y hxy => by
      have := e.symm.injective hxy
      exact (Prod.ext_iff.mp this).1
  obtain ⟨base, σ, hrot, h1, h2, h3⟩ :=
    exists_isRotationSystem_of_certificate G e σ₀ α₀ base₀ hflip hlink hbase hcyc
  exact ⟨hV, Set.toFinite _, base, σ, hrot, by rw [h1, h2, h3, heuler]⟩

/-! ### Finiteness -/

theorem IsPlanar.vertexSet_finite {G : Graph α β} (h : G.IsPlanar) : G.vertexSet.Finite := h.1

theorem IsPlanar.edgeSet_finite {G : Graph α β} (h : G.IsPlanar) : G.edgeSet.Finite := h.2.1

/-! ### Planarity does not depend on names -/

/-- Planarity passes along an isomorphism, and more generally along a map of the vertices that
is injective on the vertices of `G` together with a bijection of the edges that keeps the ends:
the target may have further vertices, which are then isolated. -/
theorem IsPlanar.of_iso {α' β' : Type*} {G : Graph α β} {H : Graph α' β'} (h : G.IsPlanar)
    (hV : H.vertexSet.Finite) (fV : α → α') (hfV : Set.InjOn fV G.vertexSet)
    (fE : ↥G.edgeSet ≃ ↥H.edgeSet)
    (hlink : ∀ (e : ↥G.edgeSet) (x y : α), G.IsLink e x y → H.IsLink (fE e) (fV x) (fV y)) :
    H.IsPlanar := by
  obtain ⟨-, hE, base, σ, hrot, heq⟩ := h
  have hfin : Finite ↥G.edgeSet := hE
  refine isPlanar_of_certificate H hV (Equiv.prodCongr fE (Equiv.refl Bool)) σ G.dartFlip
    (fV ∘ base) (fun d => rfl) (fun d => hlink d.1 _ _ (hrot.isLink_base d))
    (fun d => congrArg fV (hrot.2.1 d)) (fun d d' hdd' => ?_) ?_
  · exact hrot.2.2 d d' (hfV (hrot.inc_base d).vertex_mem (hrot.inc_base d').vertex_mem hdd')
  · have hcard : H.edgeSet.ncard = G.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr fE).symm
    rw [hcard]
    exact heq

/-- Renaming the vertices by a map that is injective on them keeps a graph planar. -/
theorem IsPlanar.map {α' : Type*} {G : Graph α β} (h : G.IsPlanar) (f : α → α')
    (hf : Set.InjOn f G.vertexSet) : (G.map f).IsPlanar :=
  h.of_iso (h.vertexSet_finite.image f) f hf (Equiv.refl _) fun _ _ _ hxy => hxy.map f

/-- Isolated vertices do not matter: two graphs with the same edges and the same ends, both
with finitely many vertices, are planar together. -/
theorem IsPlanar.of_isLink_eq {G H : Graph α β} (h : G.IsPlanar) (hV : H.vertexSet.Finite)
    (hlink : ∀ e x y, G.IsLink e x y ↔ H.IsLink e x y) : H.IsPlanar := by
  have hE : G.edgeSet = H.edgeSet := by
    ext e
    rw [G.edge_mem_iff_exists_isLink, H.edge_mem_iff_exists_isLink]
    simp only [hlink]
  exact h.of_iso hV id (Set.injOn_id _) (Equiv.setCongr hE) fun e x y hxy => (hlink _ x y).1 hxy

/-! ### Planar graphs -/

/-- A finite set of vertices without any edge is a planar graph. -/
theorem isPlanar_of_edgeSet_empty (G : Graph α β) (hV : G.vertexSet.Finite)
    (hE : G.edgeSet = ∅) : G.IsPlanar := by
  have hempty : IsEmpty (↥G.edgeSet × Bool) := by
    rw [hE]
    infer_instance
  refine ⟨hV, by rw [hE]; exact Set.finite_empty, fun d => isEmptyElim d, 1,
    ⟨fun e => isEmptyElim (e, false), fun d => isEmptyElim d, fun d => isEmptyElim d⟩, ?_⟩
  rw [numDartOrbits_of_edgeSet_empty G hE, numDartOrbits_of_edgeSet_empty G hE,
    numDartOrbits_of_edgeSet_empty G hE, hE, Set.ncard_empty]

/-- The graph on a set `V` of vertices without edges is planar exactly when `V` is finite. -/
theorem isPlanar_noEdge_iff (V : Set α) : (Graph.noEdge V β).IsPlanar ↔ V.Finite :=
  ⟨fun h => h.1, fun h => isPlanar_of_edgeSet_empty _ h rfl⟩

/-- The permutation of `Bool` that exchanges the two values has one orbit. -/
theorem numOrbits_boolNot : numOrbits ({Equiv.boolNot} : Set (Equiv.Perm Bool)) = 1 := by
  refine numOrbits_eq_one false fun d => ?_
  cases d
  · exact ⟨1, one_mem _, rfl⟩
  · exact ⟨Equiv.boolNot, Subgroup.subset_closure rfl, rfl⟩

/-- One edge with ends `u` and `v` is a planar graph: a bridge when `u ≠ v`, with two vertices
and one face, and a loop when `u = v`, with one vertex and two faces. -/
theorem isPlanar_banana_singleton (u v : α) (e₀ : β) : (Graph.banana u v {e₀}).IsPlanar := by
  have hV : (Graph.banana u v ({e₀} : Set β)).vertexSet.Finite := Set.toFinite {u, v}
  have hmul : (Equiv.boolNot * Equiv.boolNot : Equiv.Perm Bool) = 1 := by
    ext b
    cases b <;> rfl
  have hN : Nat.card Bool = 2 := by simp
  by_cases huv : u = v
  · subst huv
    refine isPlanar_of_certificate _ hV (Equiv.uniqueProd Bool ↥({e₀} : Set β)).symm
      Equiv.boolNot Equiv.boolNot (fun _ => u) (fun d => rfl) (fun d => ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun d => rfl) (fun d d' _ => ?_) ?_
    · by_cases hdd' : d = d'
      · rw [hdd']
      · refine ⟨1, ?_⟩
        rw [zpow_one]
        cases d <;> cases d' <;> simp_all
    · rw [hmul, numOrbits_one, numOrbits_boolNot, Set.pair_eq_singleton, numOrbits_boolNot, hN]
      change 1 + 2 = ({e₀} : Set β).ncard + 2 * 1
      rw [Set.ncard_singleton]
  · refine isPlanar_of_certificate _ hV (Equiv.uniqueProd Bool ↥({e₀} : Set β)).symm
      1 Equiv.boolNot (fun b => if b then v else u) (fun d => rfl) (fun d => ⟨rfl, ?_⟩)
      (fun d => rfl) (fun d d' hdd' => ?_) ?_
    · cases d
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · have : d = d' := by
        cases d <;> cases d' <;> simp_all
      rw [this]
    · have hpair : numOrbits ({1, Equiv.boolNot} : Set (Equiv.Perm Bool)) = 1 := by
        refine numOrbits_eq_one false fun d => ?_
        cases d
        · exact ⟨1, one_mem _, rfl⟩
        · exact ⟨Equiv.boolNot, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
      rw [one_mul, numOrbits_one, numOrbits_boolNot, hpair, hN]
      change 2 + 1 = ({e₀} : Set β).ncard + 2 * 1
      rw [Set.ncard_singleton]

/-! ### Graphs that are not planar -/

/-- Infinitely many vertices without edges do not form a planar graph. -/
theorem not_isPlanar_noEdge_univ_nat : ¬ (Graph.noEdge (Set.univ : Set ℕ) β).IsPlanar :=
  fun h => Set.infinite_univ h.vertexSet_finite

/-- Infinitely many loops at one vertex do not form a planar graph. -/
theorem not_isPlanar_bouquet_univ_nat (v : α) :
    ¬ (Graph.bouquet v (Set.univ : Set ℕ)).IsPlanar :=
  fun h => Set.infinite_univ h.edgeSet_finite

/-! ### Euler's bounds and the two Kuratowski graphs -/

/-- In a graph without loops the two darts of an edge have different bases. -/
theorem IsRotationSystem.base_dartFlip_ne {G : Graph α β} [G.Loopless]
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (h : G.IsRotationSystem base σ) (d : ↥G.edgeSet × Bool) : base (G.dartFlip d) ≠ base d :=
  (h.isLink_base d).ne.symm

/-- In a simple graph a dart is determined by its base and the base of its flip. -/
theorem IsRotationSystem.eq_of_base_eq {G : Graph α β} [G.Simple]
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (h : G.IsRotationSystem base σ) {d d' : ↥G.edgeSet × Bool} (h1 : base d = base d')
    (h2 : base (G.dartFlip d) = base (G.dartFlip d')) : d = d' := by
  have l := h.isLink_base d
  have l' := h.isLink_base d'
  rw [h1, h2] at l
  have he : d.1 = d'.1 := Subtype.ext (l.eq l')
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := d'
  obtain rfl : e = e' := he
  by_cases hb : b = b'
  · rw [hb]
  · exfalso
    have hflip : G.dartFlip (e, b) = (e, b') := by
      rw [dartFlip_apply]
      cases b <;> cases b' <;> simp_all
    apply h.base_dartFlip_ne (e, b)
    rw [hflip, h1]

/-- If every vertex on an edge is on a second edge, the rotation fixes no dart. -/
theorem IsRotationSystem.apply_ne {G : Graph α β} {base : ↥G.edgeSet × Bool → α}
    {σ : Equiv.Perm (↥G.edgeSet × Bool)} (h : G.IsRotationSystem base σ)
    (hdeg : ∀ e v, G.Inc e v → ∃ e', e' ≠ e ∧ G.Inc e' v) (d : ↥G.edgeSet × Bool) : σ d ≠ d := by
  intro hfix
  obtain ⟨e', hne, w, hw⟩ := hdeg d.1 (base d) (h.inc_base d)
  have hl := h.1 ⟨e', hw.edge_mem⟩
  obtain ⟨d', hd'1, hd'2⟩ : ∃ d' : ↥G.edgeSet × Bool, (d'.1 : β) = e' ∧ base d' = base d := by
    rcases hw.left_eq_or_eq hl with h1 | h1
    · exact ⟨_, rfl, h1.symm⟩
    · exact ⟨_, rfl, h1.symm⟩
  obtain ⟨i, hi⟩ := h.2.2 d d' hd'2.symm
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hi
  apply hne
  rw [← hd'1, ← hi]

/-- Every face of a planar simple graph without vertices of degree one has at least three
sides, so such a graph with an edge has at most `3 V - 6` edges. -/
theorem IsPlanar.ncard_edgeSet_add_six_le {G : Graph α β} [G.Simple] (h : G.IsPlanar)
    (hne : G.edgeSet.Nonempty) (hdeg : ∀ e v, G.Inc e v → ∃ e', e' ≠ e ∧ G.Inc e' v) :
    G.edgeSet.ncard + 6 ≤ 3 * G.vertexSet.ncard := by
  obtain ⟨hV, hE, base, σ, hrot, heq⟩ := h
  have hfin : Finite ↥G.edgeSet := hE
  have hD : Nat.card (↥G.edgeSet × Bool) = 2 * G.edgeSet.ncard := by
    rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  have hF := three_mul_numOrbits_face_le (σ := σ) (α := G.dartFlip) (base := base)
    G.dartFlip_dartFlip hrot.2.1 (fun d => hrot.base_dartFlip_ne d)
    (fun d d' => hrot.eq_of_base_eq) (hrot.apply_ne hdeg)
  have hC : 0 < numOrbits ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))) := by
    obtain ⟨e, he⟩ := hne
    have : Nonempty (↥G.edgeSet × Bool) := ⟨(⟨e, he⟩, false)⟩
    exact numOrbits_pos _
  have hV' : G.numDartOrbits {σ} ≤ G.vertexSet.ncard := by
    rw [hrot.numDartOrbits_eq]
    exact Set.ncard_le_ncard (fun v ⟨e, he⟩ => he.vertex_mem) hV
  rw [numDartOrbits_eq_numOrbits] at hV'
  rw [numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits] at heq
  omega

/-- Every face of a planar bipartite simple graph without vertices of degree one has at least
four sides, so such a graph with an edge has at most `2 V - 4` edges. -/
theorem IsPlanar.ncard_edgeSet_add_four_le {G : Graph α β} [G.Simple] (h : G.IsPlanar)
    (hne : G.edgeSet.Nonempty) (hdeg : ∀ e v, G.Inc e v → ∃ e', e' ≠ e ∧ G.Inc e' v)
    (c : α → Bool) (hc : ∀ e x y, G.IsLink e x y → c x ≠ c y) :
    G.edgeSet.ncard + 4 ≤ 2 * G.vertexSet.ncard := by
  obtain ⟨hV, hE, base, σ, hrot, heq⟩ := h
  have hfin : Finite ↥G.edgeSet := hE
  have hD : Nat.card (↥G.edgeSet × Bool) = 2 * G.edgeSet.ncard := by
    rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  have hF := four_mul_numOrbits_face_le (σ := σ) (α := G.dartFlip) (base := base)
    G.dartFlip_dartFlip hrot.2.1 c
    (fun d => by
      have := hc _ _ _ (hrot.isLink_base d)
      cases h1 : c (base d) <;> cases h2 : c (base (G.dartFlip d)) <;> simp_all)
    (fun d d' => hrot.eq_of_base_eq) (hrot.apply_ne hdeg)
  have hC : 0 < numOrbits ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))) := by
    obtain ⟨e, he⟩ := hne
    have : Nonempty (↥G.edgeSet × Bool) := ⟨(⟨e, he⟩, false)⟩
    exact numOrbits_pos _
  have hV' : G.numDartOrbits {σ} ≤ G.vertexSet.ncard := by
    rw [hrot.numDartOrbits_eq]
    exact Set.ncard_le_ncard (fun v ⟨e, he⟩ => he.vertex_mem) hV
  rw [numDartOrbits_eq_numOrbits] at hV'
  rw [numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits] at heq
  omega

/-- The multigraph of a simple graph is simple. -/
theorem simple_ofSimpleGraph (H : SimpleGraph α) : (Graph.ofSimpleGraph H).Simple where
  not_isLoopAt e x := by
    rintro ⟨rfl, he⟩
    exact H.loopless.irrefl x (SimpleGraph.mem_edgeSet H |>.1 he)
  eq_of_isLink e f x y he hf := he.1.trans hf.1.symm

/-- The complete graph on five or more vertices is not planar. -/
theorem not_isPlanar_completeGraph {n : ℕ} (hn : 5 ≤ n) :
    ¬ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).IsPlanar := by
  intro h
  have := simple_ofSimpleGraph (⊤ : SimpleGraph (Fin n))
  have hE : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).edgeSet.ncard = n.choose 2 := by
    change (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hV : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).vertexSet.ncard = n := by
    change (Set.univ : Set (Fin n)).ncard = n
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbound := h.ncard_edgeSet_add_six_le
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by
      change s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      simp [Fin.ext_iff]⟩ ?_
  · rw [hE, hV, Nat.choose_two_right] at hbound
    have h2 : n * (n - 1) / 2 * 2 = n * (n - 1) :=
      Nat.div_mul_cancel (even_iff_two_dvd.1 (Nat.even_mul_pred_self n))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h3 : (m + 5) * (m + 5 - 1) = m * m + 9 * m + 20 := by
      have : m + 5 - 1 = m + 4 := by omega
      rw [this]
      ring
    nlinarith
  · rintro e v ⟨w, rfl, hadj⟩
    have hvw : v ≠ w := by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hadj
      exact hadj
    obtain ⟨z, hzv, hzw⟩ : ∃ z : Fin n, z ≠ v ∧ z ≠ w := by
      by_contra hcon
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {v, w} := by
        intro z _
        by_cases hz : z = v
        · simp [hz]
        · have hzw : z = w := by
            by_contra hzw
            exact hcon ⟨z, hz, hzw⟩
          simp [hzw]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hvw] at this
      omega
    refine ⟨s(v, z), ?_, z, rfl, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact hzw h2
      · exact hzv h2
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact hzv.symm

/-- The complete bipartite graph with at least three vertices on either side is not planar. -/
theorem not_isPlanar_completeBipartiteGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n))).IsPlanar := by
  intro h
  have := simple_ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n))
  have hmem : ∀ (i : Fin m) (j : Fin n), s((Sum.inl i : Fin m ⊕ Fin n), Sum.inr j) ∈
      (Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n))).edgeSet := by
    intro i j
    change s((Sum.inl i : Fin m ⊕ Fin n), Sum.inr j) ∈
      (completeBipartiteGraph (Fin m) (Fin n)).edgeSet
    rw [SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨rfl, rfl⟩
  have hE : m * n ≤
      (Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n))).edgeSet.ncard := by
    have hinj : Function.Injective fun p : Fin m × Fin n =>
        s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2) := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact absurd h1 (by simp)
    have hsub : (Set.range fun p : Fin m × Fin n =>
        s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2)) ⊆
        (Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n))).edgeSet := by
      rintro _ ⟨p, rfl⟩
      exact hmem p.1 p.2
    have hcard := Set.ncard_le_ncard hsub h.edgeSet_finite
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_fin] at hcard
    exact hcard
  have hV : (Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n))).vertexSet.ncard =
      m + n := by
    change (Set.univ : Set (Fin m ⊕ Fin n)).ncard = m + n
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
  have hbound := h.ncard_edgeSet_add_four_le ⟨_, hmem ⟨0, by omega⟩ ⟨0, by omega⟩⟩ ?_
    Sum.isLeft ?_
  · rw [hV] at hbound
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 3 := ⟨m - 3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 3 := ⟨n - 3, by omega⟩
    nlinarith
  · rintro e v ⟨w, rfl, hadj⟩
    rw [SimpleGraph.mem_edgeSet] at hadj
    rcases hadj with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hv
      obtain ⟨j, rfl⟩ := Sum.isRight_iff.1 hw
      obtain ⟨j', hj'⟩ : ∃ j' : Fin n, j' ≠ j :=
        ⟨if j = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
          split_ifs with hj
          · rw [hj]; simp [Fin.ext_iff]
          · exact fun h0 => hj h0.symm⟩
      refine ⟨s(Sum.inl i, Sum.inr j'), ?_, Sum.inr j', rfl, hmem i j'⟩
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hj' (Sum.inr.inj h2)
      · exact absurd h1 (by simp)
    · obtain ⟨j, rfl⟩ := Sum.isRight_iff.1 hv
      obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hw
      obtain ⟨i', hi'⟩ : ∃ i' : Fin m, i' ≠ i :=
        ⟨if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
          split_ifs with hi
          · rw [hi]; simp [Fin.ext_iff]
          · exact fun h0 => hi h0.symm⟩
      refine ⟨s(Sum.inr j, Sum.inl i'), ?_, Sum.inl i', rfl, ?_⟩
      · intro heq
        rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hi' (Sum.inl.inj h2)
        · exact absurd h1 (by simp)
      · rw [Sym2.eq_swap]
        exact hmem i' j
  · rintro e x y ⟨rfl, hadj⟩
    rw [SimpleGraph.mem_edgeSet] at hadj
    rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx]
      cases y <;> simp_all
    · cases x <;> cases y <;> simp_all

/-! ### Edge lists -/

/-- The base of a dart of an edge list: the dart `(i, false)` lies at the first entry of the
`i`-th pair and the dart `(i, true)` at the second. -/
def edgeListBase {n : ℕ} (es : List (Fin n × Fin n)) (d : Fin es.length × Bool) : Fin n :=
  if d.2 then es[d.1].2 else es[d.1].1

/-- The darts of the multigraph of an edge list: a position of the list and a direction name a
dart. -/
def edgeListDart {n : ℕ} (es : List (Fin n × Fin n)) :
    Fin es.length × Bool ≃ ↥(Code.toGraph es).edgeSet × Bool :=
  Equiv.prodCongr (Equiv.Set.univ (Fin es.length)).symm (Equiv.refl Bool)

/-- A rotation of the darts `Fin es.length × Bool` of an edge list that keeps the base and is
transitive on the darts at each vertex is a rotation system on the multigraph of the list, with
the same orbit counts. -/
theorem exists_isRotationSystem_toGraph {n : ℕ} (es : List (Fin n × Fin n))
    (σ₀ : Equiv.Perm (Fin es.length × Bool))
    (hbase : ∀ d, edgeListBase es (σ₀ d) = edgeListBase es d)
    (hcyc : ∀ d d', edgeListBase es d = edgeListBase es d' → σ₀.SameCycle d d') :
    ∃ (base : ↥(Code.toGraph es).edgeSet × Bool → Fin n)
      (σ : Equiv.Perm (↥(Code.toGraph es).edgeSet × Bool)),
      (Code.toGraph es).IsRotationSystem base σ ∧
      (Code.toGraph es).numDartOrbits {σ} =
        numOrbits ({σ₀} : Set (Equiv.Perm (Fin es.length × Bool))) ∧
      (Code.toGraph es).numDartOrbits {σ * (Code.toGraph es).dartFlip} =
        numOrbits ({σ₀ * Equiv.prodCongr (Equiv.refl _) Equiv.boolNot} :
          Set (Equiv.Perm (Fin es.length × Bool))) ∧
      (Code.toGraph es).numDartOrbits {σ, (Code.toGraph es).dartFlip} =
        numOrbits ({σ₀, Equiv.prodCongr (Equiv.refl _) Equiv.boolNot} :
          Set (Equiv.Perm (Fin es.length × Bool))) := by
  refine exists_isRotationSystem_of_certificate (Code.toGraph es) (edgeListDart es) σ₀
    (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot) (edgeListBase es) (fun d => rfl) ?_ hbase hcyc
  rintro ⟨i, b⟩
  cases b
  · exact rfl
  · exact Sym2.eq_swap

/-- The edge list of a planar rotation: if Euler's count holds for the rotation `σ₀`, the
multigraph of the list is planar. -/
theorem isPlanar_toGraph_of_rotation {n : ℕ} (es : List (Fin n × Fin n))
    (σ₀ : Equiv.Perm (Fin es.length × Bool))
    (hbase : ∀ d, edgeListBase es (σ₀ d) = edgeListBase es d)
    (hcyc : ∀ d d', edgeListBase es d = edgeListBase es d' → σ₀.SameCycle d d')
    (heuler : numOrbits ({σ₀} : Set (Equiv.Perm (Fin es.length × Bool))) +
        numOrbits ({σ₀ * Equiv.prodCongr (Equiv.refl _) Equiv.boolNot} :
          Set (Equiv.Perm (Fin es.length × Bool))) =
      es.length + 2 * numOrbits ({σ₀, Equiv.prodCongr (Equiv.refl _) Equiv.boolNot} :
          Set (Equiv.Perm (Fin es.length × Bool)))) :
    (Code.toGraph es).IsPlanar := by
  obtain ⟨base, σ, hrot, h1, h2, h3⟩ := exists_isRotationSystem_toGraph es σ₀ hbase hcyc
  refine ⟨Set.toFinite _, Set.toFinite _, base, σ, hrot, ?_⟩
  rw [h1, h2, h3, heuler]
  congr 1
  change es.length = (Set.univ : Set (Fin es.length)).ncard
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The rotation of the twelve darts of the edge list `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`
of `K₄` that comes from drawing the vertex `0` inside the triangle `1`, `2`, `3`. -/
def k4Rotation : Equiv.Perm (Fin 6 × Bool) :=
  (Equiv.swap (0, false) (1, false) * Equiv.swap (1, false) (2, false)) *
    (Equiv.swap (0, true) (4, false) * Equiv.swap (4, false) (3, false)) *
    (Equiv.swap (1, true) (3, true) * Equiv.swap (3, true) (5, false)) *
    (Equiv.swap (2, true) (5, true) * Equiv.swap (5, true) (4, true))

/-- The complete graph on four vertices is planar: four vertices, six edges, four faces. -/
theorem isPlanar_toGraph_completeGraph_four :
    (Code.toGraph (n := 4) [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).IsPlanar := by
  refine isPlanar_toGraph_of_rotation _ k4Rotation (by decide) (fun d d' h => ?_) ?_
  · have key : ∀ d d' : Fin 6 × Bool,
        edgeListBase (n := 4) [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] d =
          edgeListBase (n := 4) [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] d' →
        ∃ i : Fin 3, (k4Rotation ^ (i : ℕ)) d = d' := by decide
    obtain ⟨i, hi⟩ := key d d' h
    exact ⟨i, by rw [zpow_natCast]; exact hi⟩
  · have h1 : numOrbits ({k4Rotation} : Set (Equiv.Perm (Fin 6 × Bool))) = 4 :=
      numOrbits_singleton_eq_of_table k4Rotation
        (fun d => if d.2 then (![1, 2, 3, 2, 3, 3] : Fin 6 → Fin 4) d.1
          else (![0, 0, 0, 1, 1, 2] : Fin 6 → Fin 4) d.1)
        (![(0, false), (0, true), (1, true), (2, true)] : Fin 4 → Fin 6 × Bool) 3
        (by decide) (by decide) (by decide)
    have h2 : numOrbits ({k4Rotation * Equiv.prodCongr (Equiv.refl (Fin 6)) Equiv.boolNot} :
        Set (Equiv.Perm (Fin 6 × Bool))) = 4 :=
      numOrbits_singleton_eq_of_table _
        (fun d => if d.2 then (![1, 2, 0, 1, 3, 2] : Fin 6 → Fin 4) d.1
          else (![0, 1, 2, 3, 0, 3] : Fin 6 → Fin 4) d.1)
        (![(0, false), (0, true), (1, true), (3, false)] : Fin 4 → Fin 6 × Bool) 3
        (by decide) (by decide) (by decide)
    have h3 : numOrbits ({k4Rotation, Equiv.prodCongr (Equiv.refl (Fin 6)) Equiv.boolNot} :
        Set (Equiv.Perm (Fin 6 × Bool))) = 1 :=
      numOrbits_pair_eq_of_table _ _ (fun _ => (0 : Fin 1))
        (fun _ => ((0, false) : Fin 6 × Bool))
        (fun d => if d.2 then (![[false], [false, true], [false, true, true],
            [true, false, true], [false, true, false], [true, false, true, true]] :
              Fin 6 → List Bool) d.1
          else (![[], [true], [true, true], [true, true, false], [true, false],
            [true, true, false, true]] : Fin 6 → List Bool) d.1)
        (by decide) (by decide) (by decide) (by decide)
    exact (by rw [h1, h2, h3] :
      numOrbits ({k4Rotation} : Set (Equiv.Perm (Fin 6 × Bool))) +
        numOrbits ({k4Rotation * Equiv.prodCongr (Equiv.refl (Fin 6)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 6 × Bool))) =
      6 + 2 * numOrbits ({k4Rotation, Equiv.prodCongr (Equiv.refl (Fin 6)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 6 × Bool))))

/-- Mathlib's complete graph on four vertices is planar: it is the multigraph of the edge list
above, up to the names of the edges. -/
theorem isPlanar_completeGraph_four :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).IsPlanar := by
  have hmem : ∀ i : Fin 6,
      s(([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[i].1,
        ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[i].2) ∈
        (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    intro i
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    revert i
    decide
  have hinj : ∀ i j : Fin 6,
      s(([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[i].1,
        ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[i].2) =
      s(([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[j].1,
        ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[j].2) →
      i = j := by decide
  have hsurj : ∀ x y : Fin 4, x ≠ y → ∃ i : Fin 6,
      s(([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[i].1,
        ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))[i].2) =
      s(x, y) := by decide
  refine isPlanar_toGraph_completeGraph_four.of_iso (Set.toFinite _) id (Set.injOn_id _)
    (Equiv.ofBijective (fun i => ⟨_, hmem i.1⟩) ⟨fun i j hij => ?_, fun e => ?_⟩) ?_
  · exact Subtype.ext (hinj i.1 j.1 (congrArg Subtype.val hij))
  · obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨i, hi⟩ := hsurj x y (by
        have : (⊤ : SimpleGraph (Fin 4)).Adj x y := he
        rwa [SimpleGraph.top_adj] at this)
      exact ⟨⟨i, trivial⟩, Subtype.ext hi⟩
  · intro i x y hxy
    exact ⟨Eq.symm hxy, hmem i.1⟩

/-- The rotation of the four darts of the edge list `(0,0), (0,0)` of two loops at one vertex in
which the two darts of each loop are neighbours: the loops are drawn side by side. -/
def twoLoopsRotation : Equiv.Perm (Fin 2 × Bool) :=
  Equiv.swap (0, false) (0, true) * Equiv.swap (0, true) (1, false) *
    Equiv.swap (1, false) (1, true)

/-- The rotation of the four darts of two loops at one vertex in which the darts of the two
loops alternate: the loops cross, as the two curves of a torus do. -/
def torusRotation : Equiv.Perm (Fin 2 × Bool) :=
  Equiv.swap (0, false) (1, false) * Equiv.swap (1, false) (0, true) *
    Equiv.swap (0, true) (1, true)

/-- Two loops at one vertex are planar: one vertex, two edges, three faces. -/
theorem isPlanar_toGraph_two_loops : (Code.toGraph (n := 1) [(0, 0), (0, 0)]).IsPlanar := by
  refine isPlanar_toGraph_of_rotation _ twoLoopsRotation (by decide) (fun d d' _ => ?_) ?_
  · have key : ∀ d d' : Fin 2 × Bool, ∃ i : Fin 4, (twoLoopsRotation ^ (i : ℕ)) d = d' := by
      decide
    obtain ⟨i, hi⟩ := key d d'
    exact ⟨i, by rw [zpow_natCast]; exact hi⟩
  · have h1 : numOrbits ({twoLoopsRotation} : Set (Equiv.Perm (Fin 2 × Bool))) = 1 :=
      numOrbits_singleton_eq_of_table twoLoopsRotation (fun _ => (0 : Fin 1))
        (fun _ => ((0, false) : Fin 2 × Bool)) 4 (by decide) (by decide) (by decide)
    have h2 : numOrbits ({twoLoopsRotation * Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
        Set (Equiv.Perm (Fin 2 × Bool))) = 3 :=
      numOrbits_singleton_eq_of_table _
        (fun d => if d.2 then (![1, 2] : Fin 2 → Fin 3) d.1 else (![0, 0] : Fin 2 → Fin 3) d.1)
        (![(0, false), (0, true), (1, true)] : Fin 3 → Fin 2 × Bool) 2
        (by decide) (by decide) (by decide)
    have h3 : numOrbits ({twoLoopsRotation, Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
        Set (Equiv.Perm (Fin 2 × Bool))) = 1 :=
      numOrbits_pair_eq_of_table _ _ (fun _ => (0 : Fin 1))
        (fun _ => ((0, false) : Fin 2 × Bool))
        (fun d => if d.2 then (![[true], [true, true, true]] : Fin 2 → List Bool) d.1
          else (![[], [true, true]] : Fin 2 → List Bool) d.1)
        (by decide) (by decide) (by decide) (by decide)
    exact (by rw [h1, h2, h3] :
      numOrbits ({twoLoopsRotation} : Set (Equiv.Perm (Fin 2 × Bool))) +
        numOrbits ({twoLoopsRotation * Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 2 × Bool))) =
      2 + 2 * numOrbits ({twoLoopsRotation, Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 2 × Bool))))

/-- Not every rotation system of a planar graph is planar: with the darts of the two loops
alternating around the vertex there is only one face, and Euler's count fails by two. The
existential quantifier in the definition of planarity cannot be replaced by a universal one. -/
theorem exists_isRotationSystem_two_loops_torus :
    ∃ (base : ↥(Code.toGraph (n := 1) [(0, 0), (0, 0)]).edgeSet × Bool → Fin 1)
      (σ : Equiv.Perm (↥(Code.toGraph (n := 1) [(0, 0), (0, 0)]).edgeSet × Bool)),
      (Code.toGraph (n := 1) [(0, 0), (0, 0)]).IsRotationSystem base σ ∧
      (Code.toGraph (n := 1) [(0, 0), (0, 0)]).numDartOrbits {σ} +
          (Code.toGraph (n := 1) [(0, 0), (0, 0)]).numDartOrbits
            {σ * (Code.toGraph (n := 1) [(0, 0), (0, 0)]).dartFlip} + 2 =
        (Code.toGraph (n := 1) [(0, 0), (0, 0)]).edgeSet.ncard +
          2 * (Code.toGraph (n := 1) [(0, 0), (0, 0)]).numDartOrbits
            {σ, (Code.toGraph (n := 1) [(0, 0), (0, 0)]).dartFlip} := by
  obtain ⟨base, σ, hrot, e1, e2, e3⟩ := exists_isRotationSystem_toGraph (n := 1)
    [(0, 0), (0, 0)] torusRotation (by decide) (fun d d' _ => by
      have key : ∀ d d' : Fin 2 × Bool, ∃ i : Fin 4, (torusRotation ^ (i : ℕ)) d = d' := by
        decide
      obtain ⟨i, hi⟩ := key d d'
      exact ⟨i, by rw [zpow_natCast]; exact hi⟩)
  refine ⟨base, σ, hrot, ?_⟩
  have h1 : numOrbits ({torusRotation} : Set (Equiv.Perm (Fin 2 × Bool))) = 1 :=
    numOrbits_singleton_eq_of_table torusRotation (fun _ => (0 : Fin 1))
      (fun _ => ((0, false) : Fin 2 × Bool)) 4 (by decide) (by decide) (by decide)
  have h2 : numOrbits ({torusRotation * Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
      Set (Equiv.Perm (Fin 2 × Bool))) = 1 :=
    numOrbits_singleton_eq_of_table _ (fun _ => (0 : Fin 1))
      (fun _ => ((0, false) : Fin 2 × Bool)) 4 (by decide) (by decide) (by decide)
  have h3 : numOrbits ({torusRotation, Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
      Set (Equiv.Perm (Fin 2 × Bool))) = 1 :=
    numOrbits_pair_eq_of_table _ _ (fun _ => (0 : Fin 1))
      (fun _ => ((0, false) : Fin 2 × Bool))
      (fun d => if d.2 then (![[false], [false, true]] : Fin 2 → List Bool) d.1
        else (![[], [true]] : Fin 2 → List Bool) d.1)
      (by decide) (by decide) (by decide) (by decide)
  have hE : (Code.toGraph (n := 1) [(0, 0), (0, 0)]).edgeSet.ncard = 2 := by
    change (Set.univ : Set (Fin 2)).ncard = 2
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [e1, e2, e3, hE]
  exact (by rw [h1, h2, h3] :
    numOrbits ({torusRotation} : Set (Equiv.Perm (Fin 2 × Bool))) +
      numOrbits ({torusRotation * Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
        Set (Equiv.Perm (Fin 2 × Bool))) + 2 =
    2 + 2 * numOrbits ({torusRotation, Equiv.prodCongr (Equiv.refl (Fin 2)) Equiv.boolNot} :
        Set (Equiv.Perm (Fin 2 × Bool))))

/-- The rotation of the eight darts of the edge list `(0,1), (1,2), (2,0), (3,4)`: a triangle
and a separate edge. -/
def triangleEdgeRotation : Equiv.Perm (Fin 4 × Bool) :=
  Equiv.swap (0, false) (2, true) * Equiv.swap (0, true) (1, false) *
    Equiv.swap (1, true) (2, false)

/-- A triangle, a separate edge and an isolated vertex form a planar graph. Euler's count is
taken on each component: five vertices on edges, four edges, three faces (two of the triangle
and one of the edge) and two components with an edge. -/
theorem isPlanar_toGraph_triangle_edge :
    (Code.toGraph (n := 6) [(0, 1), (1, 2), (2, 0), (3, 4)]).IsPlanar := by
  refine isPlanar_toGraph_of_rotation _ triangleEdgeRotation (by decide) (fun d d' h => ?_) ?_
  · have key : ∀ d d' : Fin 4 × Bool,
        edgeListBase (n := 6) [(0, 1), (1, 2), (2, 0), (3, 4)] d =
          edgeListBase (n := 6) [(0, 1), (1, 2), (2, 0), (3, 4)] d' →
        ∃ i : Fin 2, (triangleEdgeRotation ^ (i : ℕ)) d = d' := by decide
    obtain ⟨i, hi⟩ := key d d' h
    exact ⟨i, by rw [zpow_natCast]; exact hi⟩
  · have h1 : numOrbits ({triangleEdgeRotation} : Set (Equiv.Perm (Fin 4 × Bool))) = 5 :=
      numOrbits_singleton_eq_of_table triangleEdgeRotation
        (fun d => if d.2 then (![1, 2, 0, 4] : Fin 4 → Fin 5) d.1
          else (![0, 1, 2, 3] : Fin 4 → Fin 5) d.1)
        (![(0, false), (0, true), (1, true), (3, false), (3, true)] : Fin 5 → Fin 4 × Bool) 2
        (by decide) (by decide) (by decide)
    have h2 : numOrbits
        ({triangleEdgeRotation * Equiv.prodCongr (Equiv.refl (Fin 4)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 4 × Bool))) = 3 :=
      numOrbits_singleton_eq_of_table _
        (fun d => if d.2 then (![1, 1, 1, 2] : Fin 4 → Fin 3) d.1
          else (![0, 0, 0, 2] : Fin 4 → Fin 3) d.1)
        (![(0, false), (0, true), (3, false)] : Fin 3 → Fin 4 × Bool) 3
        (by decide) (by decide) (by decide)
    have h3 : numOrbits
        ({triangleEdgeRotation, Equiv.prodCongr (Equiv.refl (Fin 4)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 4 × Bool))) = 2 :=
      numOrbits_pair_eq_of_table _ _
        (fun d => (![0, 0, 0, 1] : Fin 4 → Fin 2) d.1)
        (![(0, false), (3, false)] : Fin 2 → Fin 4 × Bool)
        (fun d => if d.2 then (![[false], [true, false, true], [true], [false]] :
            Fin 4 → List Bool) d.1
          else (![[], [true, false], [false, true], []] : Fin 4 → List Bool) d.1)
        (by decide) (by decide) (by decide) (by decide)
    exact (by rw [h1, h2, h3] :
      numOrbits ({triangleEdgeRotation} : Set (Equiv.Perm (Fin 4 × Bool))) +
        numOrbits ({triangleEdgeRotation * Equiv.prodCongr (Equiv.refl (Fin 4)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 4 × Bool))) =
      4 + 2 * numOrbits
        ({triangleEdgeRotation, Equiv.prodCongr (Equiv.refl (Fin 4)) Equiv.boolNot} :
          Set (Equiv.Perm (Fin 4 × Bool))))

/-! ### Subgraphs of planar graphs

Deleting an edge from a planar graph leaves a planar graph: the two darts of the edge are
taken out of the flip, skipped by the rotation and removed, and none of the three steps
changes the genus. Hence every subgraph of a planar graph is planar, and a graph that contains
one of the two Kuratowski graphs is not planar. -/

/-- For the rotation and the flip of a finite multigraph, genus zero is the count of the
definition of planarity: the flip has one cycle for each edge and there are two darts for each
edge. -/
theorem isGenusZero_dartFlip_iff {G : Graph α β} (hE : G.edgeSet.Finite)
    (σ : Equiv.Perm (↥G.edgeSet × Bool)) :
    IsGenusZero σ G.dartFlip ↔
      G.numDartOrbits {σ} + G.numDartOrbits {σ * G.dartFlip} =
        G.edgeSet.ncard + 2 * G.numDartOrbits {σ, G.dartFlip} := by
  have hfin : Finite ↥G.edgeSet := hE
  have h1 : numOrbits ({G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))) = G.edgeSet.ncard :=
    G.numDartOrbits_dartFlip
  have h2 : Nat.card (↥G.edgeSet × Bool) = 2 * G.edgeSet.ncard := by
    rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  unfold IsGenusZero
  rw [h1, h2, numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits, numDartOrbits_eq_numOrbits]
  omega

/-- Deleting an edge keeps a graph planar. -/
theorem IsPlanar.deleteEdges_singleton {G : Graph α β} (h : G.IsPlanar) (e₀ : β) :
    (G.deleteEdges {e₀}).IsPlanar := by
  classical
  by_cases he : e₀ ∈ G.edgeSet
  swap
  · refine h.of_isLink_eq h.vertexSet_finite fun e x y => ?_
    rw [deleteEdges_isLink]
    exact ⟨fun hl => ⟨hl, fun hee => he (hee ▸ hl.edge_mem)⟩, fun hl => hl.1⟩
  obtain ⟨hV, hE, base, σ, hrot, heq⟩ := h
  have hfin : Finite ↥G.edgeSet := hE
  have hgz : IsGenusZero σ G.dartFlip := (isGenusZero_dartFlip_iff hE σ).2 heq
  obtain ⟨σ₀, α₀, hα₀, hgz₀, hcyc⟩ := hgz.exists_delete_pair
    (x := ((⟨e₀, he⟩ : ↥G.edgeSet), false)) (y := ((⟨e₀, he⟩ : ↥G.edgeSet), true))
    (by simp) rfl rfl
  have hmem : ∀ d : {d : ↥G.edgeSet × Bool //
      d ≠ ((⟨e₀, he⟩ : ↥G.edgeSet), false) ∧ d ≠ ((⟨e₀, he⟩ : ↥G.edgeSet), true)},
      d.1.1.1 ∈ (G.deleteEdges {e₀}).edgeSet := by
    rintro ⟨⟨⟨e, hein⟩, b⟩, hd1, hd2⟩
    refine ⟨hein, fun hee => ?_⟩
    have hee' : e = e₀ := hee
    subst hee'
    cases b
    · exact hd1 rfl
    · exact hd2 rfl
  let ι : {d : ↥G.edgeSet × Bool //
      d ≠ ((⟨e₀, he⟩ : ↥G.edgeSet), false) ∧ d ≠ ((⟨e₀, he⟩ : ↥G.edgeSet), true)} ≃
      ↥(G.deleteEdges {e₀}).edgeSet × Bool :=
    { toFun := fun d => (⟨d.1.1.1, hmem d⟩, d.1.2)
      invFun := fun f => ⟨(⟨f.1.1, f.1.2.1⟩, f.2), by
        have hne : f.1.1 ≠ e₀ := fun hh => f.1.2.2 hh
        constructor
        · intro hh
          exact hne (congrArg (fun d : ↥G.edgeSet × Bool => d.1.1) hh)
        · intro hh
          exact hne (congrArg (fun d : ↥G.edgeSet × Bool => d.1.1) hh)⟩
      left_inv := fun d => rfl
      right_inv := fun f => rfl }
  have hflip : ∀ d, ι (α₀ d) = (G.deleteEdges {e₀}).dartFlip (ι d) := by
    intro d
    have h1 := hα₀ d
    apply Prod.ext
    · apply Subtype.ext
      change (α₀ d).1.1.1 = d.1.1.1
      rw [h1]
      rfl
    · change (α₀ d).1.2 = !d.1.2
      rw [h1]
      rfl
  have hα' : (G.deleteEdges {e₀}).dartFlip = ι.permCongr α₀ := by
    ext1 d
    rw [Equiv.permCongr_apply, hflip, Equiv.apply_symm_apply]
  have hcard : Nat.card {d : ↥G.edgeSet × Bool //
      d ≠ ((⟨e₀, he⟩ : ↥G.edgeSet), false) ∧ d ≠ ((⟨e₀, he⟩ : ↥G.edgeSet), true)} =
      2 * (G.deleteEdges {e₀}).edgeSet.ncard := by
    rw [Nat.card_congr ι, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_bool, mul_comm]
  have hnum : numOrbits ({α₀} : Set (Equiv.Perm _)) = (G.deleteEdges {e₀}).edgeSet.ncard := by
    rw [← (G.deleteEdges {e₀}).numDartOrbits_dartFlip, numDartOrbits_eq_numOrbits, hα',
      ← Set.image_singleton, numOrbits_image_permCongr]
  refine isPlanar_of_certificate (G.deleteEdges {e₀}) hV ι σ₀ α₀ (fun d => base d.1) hflip
    (fun d => ?_) (fun d => ?_) (fun d d' hdd' => ?_) ?_
  · rw [deleteEdges_isLink]
    refine ⟨?_, (hmem d).2⟩
    change G.IsLink d.1.1 (base d.1) (base (α₀ d).1)
    rw [hα₀]
    exact hrot.isLink_base d.1
  · exact ((hrot.sameCycle_iff _ _).1 ((hcyc d (σ₀ d)).1 ⟨1, by rw [zpow_one]⟩)).symm
  · exact (hcyc d d').2 (hrot.2.2 _ _ hdd')
  · unfold IsGenusZero at hgz₀
    rw [hnum, hcard] at hgz₀
    omega

/-- Deleting finitely many edges keeps a graph planar. -/
theorem IsPlanar.deleteEdges_of_finite {G : Graph α β} (h : G.IsPlanar) {F : Set β}
    (hF : F.Finite) : (G.deleteEdges F).IsPlanar := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    rw [deleteEdges_empty]
    exact h
  | @insert a s _ _ ih =>
    have hins : G.deleteEdges (insert a s) = (G.deleteEdges s).deleteEdges {a} := by
      rw [deleteEdges_deleteEdges, Set.union_singleton]
    rw [hins]
    exact ih.deleteEdges_singleton a

/-- A subgraph of a planar graph is planar. -/
theorem IsPlanar.anti {G H : Graph α β} (h : G.IsPlanar) (hHG : H ≤ G) : H.IsPlanar := by
  have h1 := h.deleteEdges_of_finite (F := G.edgeSet \ H.edgeSet)
    (h.edgeSet_finite.subset Set.sdiff_subset)
  refine h1.of_isLink_eq (h.vertexSet_finite.subset hHG.vertexSet_mono) fun e x y => ?_
  rw [deleteEdges_isLink]
  constructor
  · rintro ⟨hl, hne⟩
    have he : e ∈ H.edgeSet := by
      by_contra hc
      exact hne ⟨hl.edge_mem, hc⟩
    exact (hHG.isLink_iff he).2 hl
  · intro hl
    exact ⟨hl.mono hHG, fun hh => hh.2 hl.edge_mem⟩

/-- Deleting any set of edges keeps a graph planar. -/
theorem IsPlanar.deleteEdges {G : Graph α β} (h : G.IsPlanar) (F : Set β) :
    (G.deleteEdges F).IsPlanar :=
  h.anti deleteEdges_le

/-- Deleting any set of vertices, with the edges at them, keeps a graph planar. -/
theorem IsPlanar.deleteVerts {G : Graph α β} (h : G.IsPlanar) (X : Set α) :
    (G.deleteVerts X).IsPlanar :=
  h.anti (induce_le Set.sdiff_subset)

/-- A multigraph that contains the complete graph on five or more vertices is not planar. -/
theorem not_isPlanar_of_completeGraph_le {n : ℕ} (hn : 5 ≤ n) {G : Graph (Fin n) (Sym2 (Fin n))}
    (hG : Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n)) ≤ G) : ¬ G.IsPlanar :=
  fun h => not_isPlanar_completeGraph hn (h.anti hG)

/-- A multigraph that contains a complete bipartite graph with three or more vertices on
either side is not planar. -/
theorem not_isPlanar_of_completeBipartiteGraph_le {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {G : Graph (Fin m ⊕ Fin n) (Sym2 (Fin m ⊕ Fin n))}
    (hG : Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n)) ≤ G) : ¬ G.IsPlanar :=
  fun h => not_isPlanar_completeBipartiteGraph hm hn (h.anti hG)

/-- A simple graph with fewer edges than a planar simple graph on the same vertices is
planar. -/
theorem IsPlanar.ofSimpleGraph_anti {H₁ H₂ : SimpleGraph α}
    (h : (Graph.ofSimpleGraph H₂).IsPlanar) (hle : H₁ ≤ H₂) :
    (Graph.ofSimpleGraph H₁).IsPlanar :=
  h.anti ⟨fun _ hx => hx, fun _ _ _ hl => ⟨hl.1, SimpleGraph.edgeSet_mono hle hl.2⟩⟩

/-- Every simple graph on four vertices is planar. -/
theorem isPlanar_ofSimpleGraph_fin_four (H : SimpleGraph (Fin 4)) :
    (Graph.ofSimpleGraph H).IsPlanar :=
  isPlanar_completeGraph_four.ofSimpleGraph_anti le_top

/-! ### Euler's formula

For a connected planar graph with an edge the count of the definition is Euler's formula
`V - E + F = 2`: every vertex is the base of a dart and all darts lie in one orbit of the
rotation and the flip. In general Euler's count is an upper bound, reached exactly by the
rotation systems of genus zero. -/

/-- In a rotation system, two darts whose bases lie in one connected component of the graph are
carried to each other by the group that the rotation and the flip generate: walk along the
edges, turning at each vertex to the dart of the next edge. -/
theorem IsRotationSystem.exists_mem_closure_apply_eq {G : Graph α β}
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (h : G.IsRotationSystem base σ) (d d' : ↥G.edgeSet × Bool)
    (hr : G.toSimpleGraph.Reachable ⟨base d, (h.inc_base d).vertex_mem⟩
      ⟨base d', (h.inc_base d').vertex_mem⟩) :
    ∃ g ∈ Subgroup.closure ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))), g d = d' := by
  have hσ : σ ∈ Subgroup.closure ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hflip : G.dartFlip ∈
      Subgroup.closure ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have key : ∀ u v : ↥G.vertexSet, Relation.ReflTransGen G.toSimpleGraph.Adj u v →
      ∀ a a' : ↥G.edgeSet × Bool, base a = u → base a' = v →
        ∃ g ∈ Subgroup.closure ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))),
          g a = a' := by
    intro u v huv
    induction huv with
    | refl =>
      intro a a' ha ha'
      obtain ⟨i, hi⟩ := h.2.2 a a' (ha.trans ha'.symm)
      exact ⟨σ ^ i, zpow_mem hσ i, hi⟩
    | @tail b c _ hbc ih =>
      intro a a' ha ha'
      obtain ⟨-, e, hl⟩ := hbc
      have hl' := h.1 ⟨e, hl.edge_mem⟩
      obtain ⟨a₁, ha₁, ha₁'⟩ : ∃ a₁ : ↥G.edgeSet × Bool,
          base a₁ = b ∧ base (G.dartFlip a₁) = c := by
        rcases hl'.eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(⟨e, hl.edge_mem⟩, false), h1, h2⟩
        · exact ⟨(⟨e, hl.edge_mem⟩, true), h2, h1⟩
      obtain ⟨g₁, hg₁, hg₁a⟩ := ih a a₁ ha ha₁
      obtain ⟨i, hi⟩ := h.2.2 (G.dartFlip a₁) a' (ha₁'.trans ha'.symm)
      refine ⟨σ ^ i * G.dartFlip * g₁, mul_mem (mul_mem (zpow_mem hσ i) hflip) hg₁, ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg₁a, hi]
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  exact key _ _ hr d d' rfl rfl

/-- In a connected graph with an edge every vertex meets an edge. -/
theorem exists_inc_of_preconnected {G : Graph α β} (hconn : G.toSimpleGraph.Preconnected)
    (hne : G.edgeSet.Nonempty) : ∀ v ∈ G.vertexSet, ∃ e, G.Inc e v := by
  intro v hv
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he₀
  by_cases hvx : v = x
  · exact ⟨e₀, hvx ▸ hxy.inc_left⟩
  · have hr := hconn ⟨v, hv⟩ ⟨x, hxy.left_mem⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    rcases hr.cases_head with heq' | ⟨c, hvc, -⟩
    · exact absurd (congrArg Subtype.val heq') hvx
    · obtain ⟨-, e, he⟩ := hvc
      exact ⟨e, he.inc_left⟩

/-- In a connected graph with an edge, every vertex is the base of a dart of a rotation system,
and the rotation and the flip have a single orbit. -/
theorem IsRotationSystem.numDartOrbits_of_preconnected {G : Graph α β}
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (hrot : G.IsRotationSystem base σ) (hconn : G.toSimpleGraph.Preconnected)
    (hne : G.edgeSet.Nonempty) :
    G.numDartOrbits {σ} = G.vertexSet.ncard ∧ G.numDartOrbits {σ, G.dartFlip} = 1 := by
  have hinc : {v | ∃ e, G.Inc e v} = G.vertexSet :=
    Set.Subset.antisymm (fun v ⟨e, he⟩ => he.vertex_mem) (exists_inc_of_preconnected hconn hne)
  obtain ⟨e₀, he₀⟩ := hne
  refine ⟨by rw [hrot.numDartOrbits_eq, hinc], ?_⟩
  exact numOrbits_eq_one ((⟨e₀, he₀⟩ : ↥G.edgeSet), false) fun d =>
    hrot.exists_mem_closure_apply_eq _ d (hconn _ _)

/-- Euler's formula: a connected planar graph with an edge has an embedding whose numbers of
vertices, edges and faces satisfy `V - E + F = 2`. -/
theorem IsPlanar.exists_euler {G : Graph α β} (h : G.IsPlanar)
    (hconn : G.toSimpleGraph.Preconnected) (hne : G.edgeSet.Nonempty) :
    ∃ (base : ↥G.edgeSet × Bool → α) (σ : Equiv.Perm (↥G.edgeSet × Bool)),
      G.IsRotationSystem base σ ∧
        G.vertexSet.ncard + G.numDartOrbits {σ * G.dartFlip} = G.edgeSet.ncard + 2 := by
  obtain ⟨-, -, base, σ, hrot, heq⟩ := h
  obtain ⟨h1, h3⟩ := hrot.numDartOrbits_of_preconnected hconn hne
  rw [h1, h3] at heq
  exact ⟨base, σ, hrot, heq⟩

/-- Planarity through Euler's inequality: every rotation system has at most as many vertices
and faces as Euler's formula allows, and the graph is planar when some rotation system reaches
the bound. -/
theorem isPlanar_iff_exists_le (G : Graph α β) :
    G.IsPlanar ↔ G.vertexSet.Finite ∧ G.edgeSet.Finite ∧
      ∃ (base : ↥G.edgeSet × Bool → α) (σ : Equiv.Perm (↥G.edgeSet × Bool)),
        G.IsRotationSystem base σ ∧
          G.edgeSet.ncard + 2 * G.numDartOrbits {σ, G.dartFlip} ≤
            G.numDartOrbits {σ} + G.numDartOrbits {σ * G.dartFlip} := by
  constructor
  · rintro ⟨hV, hE, base, σ, hrot, heq⟩
    exact ⟨hV, hE, base, σ, hrot, heq.ge⟩
  · rintro ⟨hV, hE, base, σ, hrot, hle⟩
    exact ⟨hV, hE, base, σ, hrot, le_antisymm (numDartOrbits_add_le hE σ) hle⟩

/-- Two loops at one vertex form a planar graph that also has a rotation system which is not
planar: the definition asks for one rotation system of genus zero, not for all. -/
theorem isPlanar_two_loops_and_exists_torus :
    (Code.toGraph (n := 1) [(0, 0), (0, 0)]).IsPlanar ∧
    ∃ (base : ↥(Code.toGraph (n := 1) [(0, 0), (0, 0)]).edgeSet × Bool → Fin 1)
      (σ : Equiv.Perm (↥(Code.toGraph (n := 1) [(0, 0), (0, 0)]).edgeSet × Bool)),
      (Code.toGraph (n := 1) [(0, 0), (0, 0)]).IsRotationSystem base σ ∧
      (Code.toGraph (n := 1) [(0, 0), (0, 0)]).numDartOrbits {σ} +
          (Code.toGraph (n := 1) [(0, 0), (0, 0)]).numDartOrbits
            {σ * (Code.toGraph (n := 1) [(0, 0), (0, 0)]).dartFlip} + 2 =
        (Code.toGraph (n := 1) [(0, 0), (0, 0)]).edgeSet.ncard +
          2 * (Code.toGraph (n := 1) [(0, 0), (0, 0)]).numDartOrbits
            {σ, (Code.toGraph (n := 1) [(0, 0), (0, 0)]).dartFlip} :=
  ⟨isPlanar_toGraph_two_loops, exists_isRotationSystem_two_loops_torus⟩

/-! ### Plane duality

The faces of a rotation system are the cycles of the face permutation `σ * dartFlip`. The dual
has these cycles as vertices and the edges of the graph as edges, every edge joining the faces of
its two darts. For a connected planar graph the dual is again connected and planar, with the
face permutation as a rotation system, the rank functions of the two graphs are dual to each
other, and the dual of the dual, taken for that rotation system, is the graph itself. -/

/-- The dual of a multigraph `G` for a permutation `φ` of its darts: the vertices are the cycles
of `φ` (the faces, when `φ` is the face permutation of a rotation system), the edges are the
edges of `G`, and an edge joins the cycles of its two darts. -/
def faceDual (G : Graph α β) (φ : Equiv.Perm (↥G.edgeSet × Bool)) :
    Graph (MulAction.orbitRel.Quotient
      (Subgroup.closure ({φ} : Set (Equiv.Perm (↥G.edgeSet × Bool)))) (↥G.edgeSet × Bool)) β where
  vertexSet := Set.univ
  edgeSet := G.edgeSet
  IsLink e x y := ∃ he : e ∈ G.edgeSet,
    s(x, y) = s(Quotient.mk'' ((⟨e, he⟩ : ↥G.edgeSet), false),
      Quotient.mk'' ((⟨e, he⟩ : ↥G.edgeSet), true))
  isLink_symm := fun e _ => ⟨fun x y h => ⟨h.1, Sym2.eq_swap.trans h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun e x y v w h h' => by
    obtain ⟨he, h⟩ := h
    obtain ⟨he', h'⟩ := h'
    rcases Sym2.eq_iff.1 (h.trans h'.symm) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  edge_mem_iff_exists_isLink := fun e =>
    ⟨fun he => ⟨_, _, he, rfl⟩, fun h => h.choose_spec.choose_spec.1⟩
  left_mem_of_isLink := fun _ _ _ _ => trivial

/-- In the dual, the edge of a dart joins the cycle of the dart to the cycle of its flip. -/
theorem faceDual_isLink_mk (G : Graph α β) (φ : Equiv.Perm (↥G.edgeSet × Bool))
    (d : ↥G.edgeSet × Bool) :
    (G.faceDual φ).IsLink d.1 (Quotient.mk'' d) (Quotient.mk'' (G.dartFlip d)) := by
  obtain ⟨e, b⟩ := d
  refine ⟨e.2, ?_⟩
  cases b
  · rfl
  · exact Sym2.eq_swap

/-- A dart and its image under `φ` lie on the same cycle of `φ`. -/
theorem faceDual_mk_apply (G : Graph α β) (φ : Equiv.Perm (↥G.edgeSet × Bool))
    (d : ↥G.edgeSet × Bool) :
    (Quotient.mk'' (φ d) : MulAction.orbitRel.Quotient
      (Subgroup.closure ({φ} : Set (Equiv.Perm (↥G.edgeSet × Bool)))) (↥G.edgeSet × Bool)) =
      Quotient.mk'' d :=
  Quotient.sound' (orbitRel_closure_of_mem (Set.mem_singleton φ) d)

/-- The permutation `φ` is a rotation system of the dual for `φ`: the base of a dart is its
cycle. -/
theorem isRotationSystem_faceDual (G : Graph α β) (φ : Equiv.Perm (↥G.edgeSet × Bool)) :
    (G.faceDual φ).IsRotationSystem (fun d => Quotient.mk'' d) φ := by
  refine ⟨fun e => ⟨e.2, rfl⟩, fun d => faceDual_mk_apply G φ d, fun d d' h => ?_⟩
  exact (orbitRel_closure_singleton_iff φ d d').1 (Quotient.exact' h)

/-- The dual of a finite multigraph for the face permutation of a rotation system of genus zero
is planar. -/
theorem isPlanar_faceDual {G : Graph α β} (hE : G.edgeSet.Finite)
    {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (heq : G.numDartOrbits {σ} + G.numDartOrbits {σ * G.dartFlip} =
      G.edgeSet.ncard + 2 * G.numDartOrbits {σ, G.dartFlip}) :
    (G.faceDual (σ * G.dartFlip)).IsPlanar := by
  have : Finite ↥G.edgeSet := hE
  refine ⟨Set.toFinite _, hE, _, _, isRotationSystem_faceDual G (σ * G.dartFlip), ?_⟩
  have h1 : σ * G.dartFlip * G.dartFlip = σ :=
    Equiv.ext fun d => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, dartFlip_dartFlip]
  have h2 : G.numDartOrbits {σ * G.dartFlip, G.dartFlip} = G.numDartOrbits {σ, G.dartFlip} :=
    numOrbits_congr (closure_mul_pair σ G.dartFlip G.dartFlip_dartFlip)
  change G.numDartOrbits {σ * G.dartFlip} + G.numDartOrbits {σ * G.dartFlip * G.dartFlip} =
    G.edgeSet.ncard + 2 * G.numDartOrbits {σ * G.dartFlip, G.dartFlip}
  rw [h1, h2, ← heq, add_comm]

/-- The dual has one vertex for each cycle of `φ`. -/
theorem ncard_vertexSet_faceDual (G : Graph α β) (φ : Equiv.Perm (↥G.edgeSet × Bool)) :
    (G.faceDual φ).vertexSet.ncard = G.numDartOrbits {φ} := by
  change (Set.univ : Set (MulAction.orbitRel.Quotient
    (Subgroup.closure ({φ} : Set (Equiv.Perm (↥G.edgeSet × Bool)))) (↥G.edgeSet × Bool))).ncard = _
  rw [Set.ncard_univ]
  rfl


/-- If the rotation and the flip carry every dart to every other dart, the dual for the face
permutation is connected: the flip moves a face to a face that shares an edge with it. -/
theorem preconnected_faceDual (G : Graph α β) (σ : Equiv.Perm (↥G.edgeSet × Bool))
    (h : ∀ d d' : ↥G.edgeSet × Bool,
      ∃ g ∈ Subgroup.closure ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))), g d = d') :
    (G.faceDual (σ * G.dartFlip)).toSimpleGraph.Preconnected := by
  have hflip : ∀ d : ↥G.edgeSet × Bool, (G.faceDual (σ * G.dartFlip)).toSimpleGraph.Reachable
      ⟨Quotient.mk'' d, trivial⟩ ⟨Quotient.mk'' (G.dartFlip d), trivial⟩ :=
    fun d => (faceDual_isLink_mk G (σ * G.dartFlip) d).reachable_toSimpleGraph
  have hσ : ∀ d : ↥G.edgeSet × Bool, (G.faceDual (σ * G.dartFlip)).toSimpleGraph.Reachable
      ⟨Quotient.mk'' d, trivial⟩ ⟨Quotient.mk'' (σ d), trivial⟩ := by
    intro d
    have h1 := faceDual_mk_apply G (σ * G.dartFlip) (G.dartFlip d)
    rw [Equiv.Perm.mul_apply, dartFlip_dartFlip] at h1
    have h2 := hflip d
    rwa [← h1] at h2
  have key : ∀ g ∈ Subgroup.closure ({σ, G.dartFlip} : Set (Equiv.Perm (↥G.edgeSet × Bool))),
      ∀ d : ↥G.edgeSet × Bool, (G.faceDual (σ * G.dartFlip)).toSimpleGraph.Reachable
        ⟨Quotient.mk'' d, trivial⟩ ⟨Quotient.mk'' (g d), trivial⟩ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact hσ
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hflip
    | one => exact fun d => SimpleGraph.Reachable.refl _
    | mul x y _ _ hx hy => exact fun d => (hy d).trans (hx (y d))
    | inv x _ hx =>
      intro d
      have h1 := hx (x⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
      exact h1.symm
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  induction x using Quotient.inductionOn' with
  | h d =>
    induction y using Quotient.inductionOn' with
    | h d' =>
      obtain ⟨g, hg, rfl⟩ := h d d'
      exact key g hg d

/-- A cut of a graph and a cut of its dual cannot both separate the two sides of one edge. For a
rotation system with rotation `σ`, an edge `e` and two sets `A`, `C` of edges that together with
`e` contain all edges: either the two ends of `e` are joined by a path of edges in `C`, or the
two faces at `e` are joined in the dual by a path of edges in `A`. -/
theorem IsRotationSystem.reachable_or_reachable_faceDual {G : Graph α β}
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (hrot : G.IsRotationSystem base σ) (hE : G.edgeSet.Finite) (e : ↥G.edgeSet) (A C : Set β)
    (hAC : ∀ e' ∈ G.edgeSet, e' = e ∨ e' ∈ A ∨ e' ∈ C) :
    (G.restrict C).toSimpleGraph.Reachable ⟨base (e, false), (hrot.1 e).left_mem⟩
        ⟨base (e, true), (hrot.1 e).right_mem⟩ ∨
      ((G.faceDual (σ * G.dartFlip)).restrict A).toSimpleGraph.Reachable
        ⟨Quotient.mk'' (e, false), trivial⟩ ⟨Quotient.mk'' (e, true), trivial⟩ := by
  have : Finite ↥G.edgeSet := hE
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hG, hH⟩ := hcon
  set P : ↥G.edgeSet × Bool → Prop := fun x => ∃ hx : base x ∈ G.vertexSet,
    (G.restrict C).toSimpleGraph.Reachable ⟨base (e, false), (hrot.1 e).left_mem⟩ ⟨base x, hx⟩
    with hPdef
  set O : ↥G.edgeSet × Bool → Prop := fun x =>
    ((G.faceDual (σ * G.dartFlip)).restrict A).toSimpleGraph.Reachable
      ⟨Quotient.mk'' (e, false), trivial⟩ ⟨Quotient.mk'' x, trivial⟩ with hOdef
  have hO : ∀ d, O ((σ * G.dartFlip) d) ↔ O d := by
    intro d
    simp only [hOdef, faceDual_mk_apply]
  have hP : ∀ d, P (σ d) ↔ P d := by
    intro d
    simp only [hPdef, hrot.2.1 d]
  have hcut := ncard_cut_eq σ G.dartFlip G.dartFlip_dartFlip O P hO hP
  have hO0 : O (e, false) := SimpleGraph.Reachable.refl _
  have hP0 : P (e, false) := ⟨(hrot.1 e).left_mem, SimpleGraph.Reachable.refl _⟩
  have hnO1 : ¬ O (e, true) := hH
  have hnP1 : ¬ P (e, true) := fun ⟨_, h⟩ => hG h
  have hstep : ∀ x : ↥G.edgeSet × Bool, O x → ¬ O (G.dartFlip x) → x ≠ (e, false) →
      (P x ↔ P (G.dartFlip x)) := by
    intro x hxO hxnO hx
    rcases hAC x.1 x.1.2 with h1 | h1 | h1
    · exfalso
      obtain ⟨e', b⟩ := x
      have he' : e' = e := Subtype.ext h1
      subst he'
      cases b
      · exact hx rfl
      · exact hnO1 hxO
    · exfalso
      have hl : ((G.faceDual (σ * G.dartFlip)).restrict A).IsLink x.1 (Quotient.mk'' x)
          (Quotient.mk'' (G.dartFlip x)) := ⟨h1, faceDual_isLink_mk G (σ * G.dartFlip) x⟩
      exact hxnO (hxO.trans hl.reachable_toSimpleGraph)
    · have hl : (G.restrict C).IsLink x.1 (base x) (base (G.dartFlip x)) :=
        ⟨h1, hrot.isLink_base x⟩
      constructor
      · rintro ⟨_, h⟩
        exact ⟨hl.right_mem, h.trans hl.reachable_toSimpleGraph⟩
      · rintro ⟨_, h⟩
        exact ⟨hl.left_mem, h.trans hl.reachable_toSimpleGraph.symm⟩
  have hset : {x | O x ∧ ¬ O (G.dartFlip x) ∧ P x} =
      insert (e, false) {x | O x ∧ ¬ O (G.dartFlip x) ∧ P (G.dartFlip x)} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hx : x = (e, false)
      · exact Or.inl hx
      · exact Or.inr ⟨h1, h2, (hstep x h1 h2 hx).1 h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hO0, hnO1, hP0⟩
      · by_cases hx : x = (e, false)
        · subst hx
          exact ⟨h1, h2, hP0⟩
        · exact ⟨h1, h2, (hstep x h1 h2 hx).2 h3⟩
  have hnot : ((e, false) : ↥G.edgeSet × Bool) ∉
      {x | O x ∧ ¬ O (G.dartFlip x) ∧ P (G.dartFlip x)} := fun h => hnP1 h.2.2
  rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _)] at hcut
  omega


/-- One step of the comparison of the rank of a graph with the rank of its dual: when an edge
`e` is added to a set `A` of edges of the dual and to a set `C` of edges of the graph that
together with `e` contain all edges, one of the two ranks does not grow. -/
theorem IsRotationSystem.rank_insert_faceDual {G : Graph α β}
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (hrot : G.IsRotationSystem base σ) (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    {e : β} (he : e ∈ G.edgeSet) (A C : Set β)
    (hAC : ∀ e' ∈ G.edgeSet, e' = e ∨ e' ∈ A ∨ e' ∈ C) :
    (G.rank (insert e C) = G.rank C ∧
        (G.faceDual (σ * G.dartFlip)).rank (insert e A) ≤
          (G.faceDual (σ * G.dartFlip)).rank A + 1) ∨
      ((G.faceDual (σ * G.dartFlip)).rank (insert e A) = (G.faceDual (σ * G.dartFlip)).rank A ∧
        G.rank (insert e C) ≤ G.rank C + 1) := by
  have : Finite ↥G.edgeSet := hE
  have hVH : (G.faceDual (σ * G.dartFlip)).vertexSet.Finite := Set.toFinite _
  have hl : G.IsLink e (base (⟨e, he⟩, false)) (base (⟨e, he⟩, true)) := hrot.1 ⟨e, he⟩
  have hl' : (G.faceDual (σ * G.dartFlip)).IsLink e
      (Quotient.mk'' ((⟨e, he⟩ : ↥G.edgeSet), false))
      (Quotient.mk'' ((⟨e, he⟩ : ↥G.edgeSet), true)) := ⟨he, rfl⟩
  rcases hrot.reachable_or_reachable_faceDual hE ⟨e, he⟩ A C hAC with h | h
  · refine Or.inl ⟨rank_insert_of_reachable hl h, ?_⟩
    by_cases hr : ((G.faceDual (σ * G.dartFlip)).restrict A).toSimpleGraph.Reachable
        ⟨_, hl'.left_mem⟩ ⟨_, hl'.right_mem⟩
    · exact (rank_insert_of_reachable hl' hr).le.trans (Nat.le_succ _)
    · exact (rank_insert_of_not_reachable hVH hl' hr).le
  · refine Or.inr ⟨rank_insert_of_reachable hl' h, ?_⟩
    by_cases hr : (G.restrict C).toSimpleGraph.Reachable ⟨_, hl.left_mem⟩ ⟨_, hl.right_mem⟩
    · exact (rank_insert_of_reachable hl hr).le.trans (Nat.le_succ _)
    · exact (rank_insert_of_not_reachable hV hl hr).le

/-- The rank of the dual is at most the dual of the rank. -/
theorem IsRotationSystem.rank_faceDual_add_le {G : Graph α β}
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (hrot : G.IsRotationSystem base σ) (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    {A : Set β} (hA : A ⊆ G.edgeSet) :
    (G.faceDual (σ * G.dartFlip)).rank A + G.rank G.edgeSet ≤
      A.ncard + G.rank (G.edgeSet \ A) := by
  refine Set.Finite.induction_on_subset
    (motive := fun t _ => (G.faceDual (σ * G.dartFlip)).rank t + G.rank G.edgeSet ≤
      t.ncard + G.rank (G.edgeSet \ t)) A (hE.subset hA) ?_ ?_
  · rw [rank_empty_eq_zero, Set.sdiff_empty, Set.ncard_empty]
  · intro a t ha hts hat ih
    have haE : a ∈ G.edgeSet := hA ha
    have hdiff : G.edgeSet \ t = insert a (G.edgeSet \ insert a t) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, not_or]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨h1, hxa, h2⟩
      · rintro (rfl | ⟨h1, -, h2⟩)
        · exact ⟨haE, hat⟩
        · exact ⟨h1, h2⟩
    have hcard : (insert a t).ncard = t.ncard + 1 :=
      Set.ncard_insert_of_notMem hat ((hE.subset hA).subset hts)
    have hAC : ∀ e' ∈ G.edgeSet, e' = a ∨ e' ∈ t ∨ e' ∈ G.edgeSet \ insert a t := by
      intro e' he'
      by_cases h1 : e' = a
      · exact Or.inl h1
      · by_cases h2 : e' ∈ t
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨he', fun h => h.elim h1 h2⟩)
    rw [hdiff] at ih
    rw [hcard]
    rcases hrot.rank_insert_faceDual hV hE haE t (G.edgeSet \ insert a t) hAC with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ih
      omega
    · rw [h1]
      omega

/-- The dual of the rank is at most the rank of the dual, as soon as this holds for the set of
all edges. -/
theorem IsRotationSystem.le_rank_faceDual_add {G : Graph α β}
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (hrot : G.IsRotationSystem base σ) (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    (hall : G.edgeSet.ncard ≤
      (G.faceDual (σ * G.dartFlip)).rank G.edgeSet + G.rank G.edgeSet)
    {C : Set β} (hC : C ⊆ G.edgeSet) :
    (G.edgeSet \ C).ncard + G.rank C ≤
      (G.faceDual (σ * G.dartFlip)).rank (G.edgeSet \ C) + G.rank G.edgeSet := by
  refine Set.Finite.induction_on_subset
    (motive := fun t _ => (G.edgeSet \ t).ncard + G.rank t ≤
      (G.faceDual (σ * G.dartFlip)).rank (G.edgeSet \ t) + G.rank G.edgeSet) C (hE.subset hC) ?_ ?_
  · rw [rank_empty_eq_zero, Set.sdiff_empty]
    exact hall
  · intro c t hc hts hct ih
    have hcE : c ∈ G.edgeSet := hC hc
    have hdiff : G.edgeSet \ t = insert c (G.edgeSet \ insert c t) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, not_or]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hxc : x = c
        · exact Or.inl hxc
        · exact Or.inr ⟨h1, hxc, h2⟩
      · rintro (rfl | ⟨h1, -, h2⟩)
        · exact ⟨hcE, hct⟩
        · exact ⟨h1, h2⟩
    have hcard : (G.edgeSet \ t).ncard = (G.edgeSet \ insert c t).ncard + 1 := by
      rw [hdiff]
      exact Set.ncard_insert_of_notMem (fun h => h.2 (Set.mem_insert c t))
        (hE.subset Set.sdiff_subset)
    have hAC : ∀ e' ∈ G.edgeSet, e' = c ∨ e' ∈ G.edgeSet \ insert c t ∨ e' ∈ t := by
      intro e' he'
      by_cases h1 : e' = c
      · exact Or.inl h1
      · by_cases h2 : e' ∈ t
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl ⟨he', fun h => h.elim h1 h2⟩)
    rw [hcard, hdiff] at ih
    rcases hrot.rank_insert_faceDual hV hE hcE (G.edgeSet \ insert c t) t hAC with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      omega
    · rw [h1] at ih
      omega

/-- Plane duality. A connected planar multigraph `G` has a dual `H`: a connected planar
multigraph with the same edges and with one vertex for each face of an embedding of `G`, so
that `|V(H)| + |V(G)| = |E| + 2`. The rank functions are dual to each other,
`r_H(A) = |A| - r_G(E) + r_G(E \ A)` and `r_G(A) = |A| - r_H(E) + r_H(E \ A)` for every set `A`
of edges; a set `A` of edges is a spanning tree of `G` (connected, with `|V(G)| - 1` edges)
exactly when its complement is a spanning tree of `H`, so that `G` and `H` have the same number
of spanning trees; and the Tutte polynomial of `H` is that of `G` with the two variables
exchanged. -/
theorem IsPlanar.exists_dual.{u, v} {α : Type u} {β : Type v} {G : Graph α β} (h : G.IsPlanar)
    (hconn : G.toSimpleGraph.Preconnected) (hne : G.vertexSet.Nonempty) :
    ∃ (γ : Type v) (H : Graph γ β), H.IsPlanar ∧ H.toSimpleGraph.Preconnected ∧
      H.edgeSet = G.edgeSet ∧ H.vertexSet.ncard + G.vertexSet.ncard = G.edgeSet.ncard + 2 ∧
      (∀ A ⊆ G.edgeSet, H.rank A + G.rank G.edgeSet = A.ncard + G.rank (G.edgeSet \ A)) ∧
      (∀ A ⊆ G.edgeSet, G.rank A + H.rank G.edgeSet = A.ncard + H.rank (G.edgeSet \ A)) ∧
      (∀ A ⊆ G.edgeSet, (G.restrict A).numComponentsB = 1 ∧ A.ncard + 1 = G.vertexSet.ncard ↔
        (H.restrict (G.edgeSet \ A)).numComponentsB = 1 ∧
          (G.edgeSet \ A).ncard + 1 = H.vertexSet.ncard) ∧
      {A | A ⊆ G.edgeSet ∧ (G.restrict A).numComponentsB = 1 ∧
          A.ncard + 1 = G.vertexSet.ncard}.ncard =
        {B | B ⊆ G.edgeSet ∧ (H.restrict B).numComponentsB = 1 ∧
          B.ncard + 1 = H.vertexSet.ncard}.ncard ∧
      H.tuttePolynomialB = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G.tuttePolynomialB := by
  have hfin := h.vertexSet_finite
  have hEfin := h.edgeSet_finite
  have hVpos : 0 < G.vertexSet.ncard := (Set.ncard_pos hfin).2 hne
  have hrG : G.rank G.edgeSet = G.vertexSet.ncard - 1 := by
    obtain ⟨w, hw⟩ := hne
    rw [rank_edgeSet, numComponents_eq_natCard, Nat.card_eq_one_iff_unique.2
      ⟨hconn.subsingleton_connectedComponent, ⟨G.toSimpleGraph.connectedComponentMk ⟨w, hw⟩⟩⟩]
  suffices hmain : ∃ (γ : Type v) (H : Graph γ β), H.IsPlanar ∧ H.toSimpleGraph.Preconnected ∧
      H.edgeSet = G.edgeSet ∧ H.vertexSet.ncard + G.vertexSet.ncard = G.edgeSet.ncard + 2 ∧
      ∀ A ⊆ G.edgeSet, H.rank A + G.rank G.edgeSet = A.ncard + G.rank (G.edgeSet \ A) by
    obtain ⟨γ, H, hH, hHconn, hEH, hcount, hr⟩ := hmain
    have htree : ∀ A ⊆ G.edgeSet,
        (G.restrict A).numComponentsB = 1 ∧ A.ncard + 1 = G.vertexSet.ncard ↔
          (H.restrict (G.edgeSet \ A)).numComponentsB = 1 ∧
            (G.edgeSet \ A).ncard + 1 = H.vertexSet.ncard := by
      intro A hA
      have h1 := hr (G.edgeSet \ A) Set.sdiff_subset
      rw [Set.sdiff_sdiff_cancel_left hA, hrG, rank_eq_sub_numComponents H,
        rank_eq_sub_numComponents G A] at h1
      have h3 : (G.edgeSet \ A).ncard + A.ncard = G.edgeSet.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hA hEfin
      have h4 := numComponents_restrict_le_ncard hfin A
      have h5 := numComponents_restrict_le_ncard hH.vertexSet_finite (G.edgeSet \ A)
      omega
    refine ⟨γ, H, hH, hHconn, hEH, hcount, hr, fun A hA => ?_, htree, ?_,
      tuttePolynomial_eq_rename_swap_of_dual_rank hfin hH.vertexSet_finite hEfin hEH hr⟩
    · have h1 := hr (G.edgeSet \ A) Set.sdiff_subset
      rw [Set.sdiff_sdiff_cancel_left hA] at h1
      have h2 := hr G.edgeSet subset_rfl
      rw [Set.sdiff_self, rank_empty_eq_zero] at h2
      have h3 : (G.edgeSet \ A).ncard + A.ncard = G.edgeSet.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hA hEfin
      omega
    · refine Set.ncard_congr (fun A _ => G.edgeSet \ A) (fun A hA => ?_) (fun A A' hA hA' h => ?_)
        fun B hB => ?_
      · exact ⟨Set.sdiff_subset, (htree A hA.1).1 hA.2⟩
      · rw [← Set.sdiff_sdiff_cancel_left hA.1, ← Set.sdiff_sdiff_cancel_left hA'.1]
        exact congrArg (G.edgeSet \ ·) h
      · refine ⟨G.edgeSet \ B, ⟨Set.sdiff_subset, (htree _ Set.sdiff_subset).2 ?_⟩,
          Set.sdiff_sdiff_cancel_left hB.1⟩
        rw [Set.sdiff_sdiff_cancel_left hB.1]
        exact hB.2
  by_cases hE : G.edgeSet = ∅
  · obtain ⟨v, hv⟩ := hne
    have hsub : ∀ x ∈ G.vertexSet, x = v := by
      intro x hx
      have hr := hconn ⟨x, hx⟩ ⟨v, hv⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      rcases hr.cases_head with heq' | ⟨c, hxc, -⟩
      · exact congrArg Subtype.val heq'
      · obtain ⟨-, e, he⟩ := hxc
        have := he.edge_mem
        rw [hE] at this
        exact this.elim
    have hVG : G.vertexSet.ncard = 1 :=
      Set.ncard_eq_one.2 ⟨v, Set.eq_singleton_iff_unique_mem.2 ⟨hv, hsub⟩⟩
    refine ⟨PUnit, Graph.noEdge {PUnit.unit} β,
      (isPlanar_noEdge_iff _).2 (Set.finite_singleton _), ?_, hE.symm, ?_, ?_⟩
    · intro x y
      have hxy : x = y := Subtype.ext rfl
      rw [hxy]
    · rw [hVG, hE, Set.ncard_empty]
      exact congrArg (· + 1) (Set.ncard_singleton PUnit.unit)
    · intro A hA
      have hA' : A = ∅ := Set.subset_empty_iff.1 (hE ▸ hA)
      subst hA'
      rw [rank_empty_eq_zero, Set.sdiff_empty, Set.ncard_empty]
  · have hEne : G.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.2 hE
    obtain ⟨hV, hEf, base, σ, hrot, heq⟩ := h
    have : Finite ↥G.edgeSet := hEf
    obtain ⟨h1, h3⟩ := hrot.numDartOrbits_of_preconnected hconn hEne
    rw [h1, h3] at heq
    have hpre : (G.faceDual (σ * G.dartFlip)).toSimpleGraph.Preconnected :=
      preconnected_faceDual G σ fun d d' => hrot.exists_mem_closure_apply_eq d d' (hconn _ _)
    have hVH := ncard_vertexSet_faceDual G (σ * G.dartFlip)
    obtain ⟨e₀, he₀⟩ := hEne
    have hHne : (G.faceDual (σ * G.dartFlip)).vertexSet.Nonempty :=
      ⟨Quotient.mk'' ((⟨e₀, he₀⟩ : ↥G.edgeSet), false), trivial⟩
    have hHpos : 0 < (G.faceDual (σ * G.dartFlip)).vertexSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 hHne
    have hrH : (G.faceDual (σ * G.dartFlip)).rank G.edgeSet =
        (G.faceDual (σ * G.dartFlip)).vertexSet.ncard - 1 := by
      obtain ⟨w, hw⟩ := hHne
      have h4 := rank_edgeSet (G.faceDual (σ * G.dartFlip))
      rw [numComponents_eq_natCard, Nat.card_eq_one_iff_unique.2
        ⟨hpre.subsingleton_connectedComponent,
          ⟨(G.faceDual (σ * G.dartFlip)).toSimpleGraph.connectedComponentMk ⟨w, hw⟩⟩⟩] at h4
      exact h4
    have hall : G.edgeSet.ncard ≤
        (G.faceDual (σ * G.dartFlip)).rank G.edgeSet + G.rank G.edgeSet := by
      rw [hrG, hrH]
      omega
    refine ⟨_, G.faceDual (σ * G.dartFlip), isPlanar_faceDual hEf (by rw [h1, h3]; exact heq),
      hpre, rfl, by omega, fun A hA => ?_⟩
    refine le_antisymm (hrot.rank_faceDual_add_le hV hEf hA) ?_
    have h5 := hrot.le_rank_faceDual_add hV hEf hall (C := G.edgeSet \ A) Set.sdiff_subset
    rwa [Set.sdiff_sdiff_cancel_left hA] at h5

/-- The dual of the dual. Let `σ` be a rotation system of `G` such that every vertex meets an
edge, and let `φ` be any permutation of the darts. The dual for `σ` of the dual for `φ` has the
cycles of `σ` as vertices; naming each cycle by the common base of its darts turns it into
`G`. -/
theorem IsRotationSystem.exists_map_faceDual_faceDual {G : Graph α β}
    {base : ↥G.edgeSet × Bool → α} {σ : Equiv.Perm (↥G.edgeSet × Bool)}
    (hrot : G.IsRotationSystem base σ) (hV : ∀ v ∈ G.vertexSet, ∃ e, G.Inc e v)
    (φ ψ : Equiv.Perm (↥G.edgeSet × Bool)) (hψ : ψ = σ) :
    ∃ f : MulAction.orbitRel.Quotient
        (Subgroup.closure ({ψ} : Set (Equiv.Perm (↥G.edgeSet × Bool)))) (↥G.edgeSet × Bool) → α,
      Function.Injective f ∧ ((G.faceDual φ).faceDual ψ).map f = G := by
  subst hψ
  have hwell : ∀ a b : ↥G.edgeSet × Bool,
      MulAction.orbitRel (Subgroup.closure ({ψ} : Set (Equiv.Perm (↥G.edgeSet × Bool))))
        (↥G.edgeSet × Bool) a b → base a = base b := fun a b hab =>
    (hrot.sameCycle_iff a b).1 ((orbitRel_closure_singleton_iff ψ a b).1 hab)
  refine ⟨Quotient.lift base hwell, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.inductionOn' with
    | h a =>
      induction y using Quotient.inductionOn' with
      | h b =>
        exact Quotient.sound' ((orbitRel_closure_singleton_iff ψ a b).2 (hrot.2.2 a b hxy))
  · refine Graph.ext ?_ fun e x y => ⟨?_, ?_⟩
    · ext v
      constructor
      · rintro ⟨q, -, rfl⟩
        induction q using Quotient.inductionOn' with
        | h a => exact (hrot.inc_base a).vertex_mem
      · intro hv
        obtain ⟨e, he⟩ := hV v hv
        have hmem : v ∈ Set.range base := by
          rw [hrot.range_base]
          exact ⟨e, he⟩
        obtain ⟨d, rfl⟩ := hmem
        exact ⟨Quotient.mk'' d, trivial, rfl⟩
    · rintro ⟨u, v, ⟨he, huv⟩, rfl, rfl⟩
      rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrot.1 ⟨e, he⟩
      · exact (hrot.1 ⟨e, he⟩).symm
    · intro hl
      have he : e ∈ G.edgeSet := hl.edge_mem
      rcases (hrot.1 ⟨e, he⟩).eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Quotient.mk'' (⟨e, he⟩, false), Quotient.mk'' (⟨e, he⟩, true), ⟨he, rfl⟩, rfl, rfl⟩
      · exact ⟨Quotient.mk'' (⟨e, he⟩, true), Quotient.mk'' (⟨e, he⟩, false),
          ⟨he, Sym2.eq_swap⟩, rfl, rfl⟩

/-- The dual of the dual is the graph itself. A connected planar multigraph `G` with an edge has
an embedding, a rotation system `σ`, for which the dual `H` for the face permutation
`σ * dartFlip` is planar and has `φ = σ * dartFlip` as a rotation system, the base of a dart
being its face. The faces of that rotation system of `H` are the cycles of `σ`, and the dual of
`H` for its face permutation, each cycle named by the vertex of `G` at which its darts are
based, is `G`. -/
theorem IsPlanar.exists_map_faceDual_faceDual {G : Graph α β} (h : G.IsPlanar)
    (hconn : G.toSimpleGraph.Preconnected) (hne : G.edgeSet.Nonempty) :
    ∃ (base : ↥G.edgeSet × Bool → α) (σ : Equiv.Perm (↥G.edgeSet × Bool)),
      G.IsRotationSystem base σ ∧ (G.faceDual (σ * G.dartFlip)).IsPlanar ∧
      ∃ φ : Equiv.Perm (↥(G.faceDual (σ * G.dartFlip)).edgeSet × Bool), φ = σ * G.dartFlip ∧
        (G.faceDual (σ * G.dartFlip)).IsRotationSystem (fun d => Quotient.mk'' d) φ ∧
        ∃ f, Function.Injective f ∧
          ((G.faceDual (σ * G.dartFlip)).faceDual
            (φ * (G.faceDual (σ * G.dartFlip)).dartFlip)).map f = G := by
  obtain ⟨-, hE, base, σ, hrot, heq⟩ := h
  refine ⟨base, σ, hrot, isPlanar_faceDual hE heq, σ * G.dartFlip, rfl,
    isRotationSystem_faceDual G (σ * G.dartFlip),
    hrot.exists_map_faceDual_faceDual (exists_inc_of_preconnected hconn hne) _ _ ?_⟩
  exact Equiv.ext fun d => congrArg σ (G.dartFlip_dartFlip d)

/-! ### Duals that are not isomorphic

A planar graph may have several embeddings, and their duals may differ. Two vertices joined by
two edges and by two paths of length two form a 2-connected planar graph. When the parallel
edges are drawn next to each other they bound a face; when the two paths separate them, every
face has three edges. The two duals are not isomorphic. -/

/-- The edges at a vertex of the dual, read from a table `c` of the cycles of `φ`: an edge meets
the cycle of a dart `d` exactly when one of its two darts has the same entry as `d`. -/
theorem faceDual_inc_mk_iff {K : Type*} (G : Graph α β) (φ : Equiv.Perm (↥G.edgeSet × Bool))
    (c : ↥G.edgeSet × Bool → K) (hinv : ∀ d, c (φ d) = c d)
    (hconn : ∀ d d', c d = c d' → φ.SameCycle d d') (d : ↥G.edgeSet × Bool) (x : β) :
    (G.faceDual φ).Inc x (Quotient.mk'' d) ↔ ∃ d' : ↥G.edgeSet × Bool, d'.1.1 = x ∧ c d' = c d := by
  have hsc : ∀ a b : ↥G.edgeSet × Bool,
      (Quotient.mk'' a : MulAction.orbitRel.Quotient
        (Subgroup.closure ({φ} : Set (Equiv.Perm (↥G.edgeSet × Bool)))) (↥G.edgeSet × Bool)) =
        Quotient.mk'' b → c a = c b := by
    intro a b hab
    exact Equiv.Perm.SameCycle.rel_of_forall_rel_apply (r := fun a b => c a = c b)
      ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun a => (hinv a).symm)
      ((orbitRel_closure_singleton_iff φ a b).1 (Quotient.exact' hab))
  constructor
  · rintro ⟨y, he, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨(⟨x, he⟩, false), rfl, (hsc _ _ h1).symm⟩
    · exact ⟨(⟨x, he⟩, true), rfl, (hsc _ _ h1).symm⟩
  · rintro ⟨d', rfl, hd'⟩
    have h1 : (Quotient.mk'' d : MulAction.orbitRel.Quotient
        (Subgroup.closure ({φ} : Set (Equiv.Perm (↥G.edgeSet × Bool)))) (↥G.edgeSet × Bool)) =
        Quotient.mk'' d' :=
      Quotient.sound' ((orbitRel_closure_singleton_iff φ d d').2 (hconn d d' hd'.symm))
    rw [h1]
    exact (faceDual_isLink_mk G φ d').inc_left

/-- The edges at a vertex of the dual, read from a table on another type of darts. -/
theorem faceDual_inc_mk_iff_of_certificate {K D₀ : Type*} (G : Graph α β)
    (e : D₀ ≃ ↥G.edgeSet × Bool) (φ : Equiv.Perm (↥G.edgeSet × Bool)) (φ₀ : Equiv.Perm D₀)
    (hφ : φ = e.permCongr φ₀) (c : D₀ → K) (hinv : ∀ d, c (φ₀ d) = c d)
    (hconn : ∀ d d', c d = c d' → φ₀.SameCycle d d') (d₀ : D₀) (x : β) :
    (G.faceDual φ).Inc x (Quotient.mk'' (e d₀)) ↔ ∃ d : D₀, (e d).1.1 = x ∧ c d = c d₀ := by
  subst hφ
  rw [faceDual_inc_mk_iff G (e.permCongr φ₀) (c ∘ e.symm) (fun d => ?_) (fun d d' hdd' => ?_)]
  · constructor
    · rintro ⟨d', h1, h2⟩
      refine ⟨e.symm d', by rwa [Equiv.apply_symm_apply], ?_⟩
      simpa using h2
    · rintro ⟨d, h1, h2⟩
      exact ⟨e d, h1, by simpa using h2⟩
  · change c (e.symm (e.permCongr φ₀ d)) = c (e.symm d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hinv]
  · obtain ⟨i, hi⟩ := hconn (e.symm d) (e.symm d') hdd'
    refine ⟨i, ?_⟩
    have hpow : e.permCongr φ₀ ^ i = e.permCongr (φ₀ ^ i) := (map_zpow e.permCongrHom φ₀ i).symm
    rw [hpow, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]

/-- A multigraph is connected when every vertex other than a root `r` is joined to the root by an
edge. -/
theorem preconnected_of_forall_isLink {G : Graph α β} (r : α)
    (h : ∀ x ∈ G.vertexSet, x ≠ r → ∃ e, G.IsLink e x r) : G.toSimpleGraph.Preconnected := by
  have key : ∀ x : ↥G.vertexSet, x.1 ≠ r → ∀ hr : r ∈ G.vertexSet,
      G.toSimpleGraph.Reachable x ⟨r, hr⟩ := by
    intro x hx hr
    obtain ⟨e, he⟩ := h x.1 x.2 hx
    exact he.reachable_toSimpleGraph
  intro x y
  by_cases hx : x.1 = r
  · by_cases hy : y.1 = r
    · have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      rw [hxy]
    · have hxr : x = ⟨r, hx ▸ x.2⟩ := Subtype.ext hx
      rw [hxr]
      exact (key y hy _).symm
  · obtain ⟨e, he⟩ := h x.1 x.2 hx
    by_cases hy : y.1 = r
    · have hyr : y = ⟨r, he.right_mem⟩ := Subtype.ext hy
      rw [hyr]
      exact key x hx _
    · exact (key x hx he.right_mem).trans (key y hy he.right_mem).symm

/-- An isomorphism of multigraphs, a bijection of the vertices together with a bijection of the
edges that carries links to links, keeps the number of edges at every vertex. -/
theorem ncard_inc_eq_of_iso {α' β' : Type*} {H₁ : Graph α β} {H₂ : Graph α' β'} (f : α ≃ α')
    (g : β ≃ β') (h : ∀ e x y, H₁.IsLink e x y ↔ H₂.IsLink (g e) (f x) (f y)) (x : α) :
    {e | H₂.Inc e (f x)}.ncard = {e | H₁.Inc e x}.ncard := by
  have hinc : ∀ e, H₁.Inc e x ↔ H₂.Inc (g e) (f x) := by
    intro e
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨f y, (h e x y).1 hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨f.symm y, (h e x _).2 ?_⟩
      rwa [Equiv.apply_symm_apply]
  have himage : {e | H₂.Inc e (f x)} = g '' {e | H₁.Inc e x} := by
    ext e
    constructor
    · intro he
      exact ⟨g.symm e, (hinc _).2 (by rwa [Equiv.apply_symm_apply]), g.apply_symm_apply e⟩
    · rintro ⟨e', he', rfl⟩
      exact (hinc _).1 he'
  rw [himage, Set.ncard_image_of_injective _ g.injective]

/-- An embedding of an edge list and the edges around its faces, from decidable tables: a
rotation `σ₀` of the darts `Fin es.length × Bool` that keeps the base and is transitive on the
darts at each vertex, and a table `c` of its faces with values in `Fin k`, constant on the cycles
of the face permutation, onto, and different on different cycles. Then `σ₀` gives a rotation
system with `k` faces, and the number of edges at the face of a dart `d₀`, a vertex of the dual,
is the number of edges with a dart whose entry is that of `d₀`. -/
theorem isRotationSystem_toGraph_of_table {n k : ℕ} (es : List (Fin n × Fin n))
    (σ₀ : Equiv.Perm (Fin es.length × Bool)) (c : Fin es.length × Bool → Fin k) (L : ℕ)
    (hbase : ∀ d, edgeListBase es (σ₀ d) = edgeListBase es d)
    (hcyc : ∀ d d', edgeListBase es d = edgeListBase es d' → ∃ i : Fin L, (σ₀ ^ (i : ℕ)) d = d')
    (hc : ∀ d, c ((σ₀ * Equiv.prodCongr (Equiv.refl (Fin es.length)) Equiv.boolNot) d) = c d)
    (hsurj : ∀ j, ∃ d, c d = j)
    (hconn : ∀ d d', c d = c d' → ∃ i : Fin L,
      ((σ₀ * Equiv.prodCongr (Equiv.refl (Fin es.length)) Equiv.boolNot) ^ (i : ℕ)) d = d') :
    (Code.toGraph es).IsRotationSystem (edgeListBase es ∘ (edgeListDart es).symm)
        ((edgeListDart es).permCongr σ₀) ∧
      (Code.toGraph es).numDartOrbits
        {(edgeListDart es).permCongr σ₀ * (Code.toGraph es).dartFlip} = k ∧
      ∀ d₀ : Fin es.length × Bool,
        {i | ((Code.toGraph es).faceDual
          ((edgeListDart es).permCongr σ₀ * (Code.toGraph es).dartFlip)).Inc i
            (Quotient.mk'' (edgeListDart es d₀))}.ncard =
          (Finset.univ.filter fun i : Fin es.length => ∃ b, c (i, b) = c d₀).card := by
  have hlink : ∀ d : Fin es.length × Bool, (Code.toGraph es).IsLink (edgeListDart es d).1
      (edgeListBase es d)
      (edgeListBase es (Equiv.prodCongr (Equiv.refl (Fin es.length)) Equiv.boolNot d)) := by
    rintro ⟨i, b⟩
    cases b
    · exact rfl
    · exact Sym2.eq_swap
  have hcyc' : ∀ d d', edgeListBase es d = edgeListBase es d' → σ₀.SameCycle d d' := by
    intro d d' h
    obtain ⟨i, hi⟩ := hcyc d d' h
    exact ⟨i, by rw [zpow_natCast]; exact hi⟩
  have hconn' : ∀ d d', c d = c d' →
      (σ₀ * Equiv.prodCongr (Equiv.refl (Fin es.length)) Equiv.boolNot).SameCycle d d' := by
    intro d d' h
    obtain ⟨i, hi⟩ := hconn d d' h
    exact ⟨i, by rw [zpow_natCast]; exact hi⟩
  obtain ⟨hrot, hφ, -, hF, -⟩ := isRotationSystem_of_certificate (Code.toGraph es) (edgeListDart es)
    σ₀ (Equiv.prodCongr (Equiv.refl (Fin es.length)) Equiv.boolNot) (edgeListBase es)
    (fun d => rfl) hlink hbase hcyc'
  refine ⟨hrot, ?_, fun d₀ => ?_⟩
  · rw [hF, numOrbits_singleton_eq_card_of_classifier _ c hc hsurj hconn',
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    rw [Set.mem_ofPred_eq, faceDual_inc_mk_iff_of_certificate _ _ _ _ hφ c hc hconn' d₀ i]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨j, b⟩, rfl, h⟩
      exact ⟨b, h⟩
    · rintro ⟨b, h⟩
      exact ⟨(i, b), rfl, h⟩

/-- The edge list of two vertices `0` and `1` joined by two edges and by two paths of length
two, through the vertices `2` and `3`. -/
abbrev thetaEdges : List (Fin 4 × Fin 4) := [(0, 1), (0, 1), (0, 2), (2, 1), (0, 3), (3, 1)]

/-- An embedding of the multigraph of `thetaEdges` in which the two parallel edges are neighbours
at both of their ends: around the vertex `0` the edges come in the order `0, 1, 2, 4`, around
the vertex `1` in the order `0, 5, 3, 1`. -/
def thetaRotation : Equiv.Perm (Fin 6 × Bool) :=
  (Equiv.swap (0, false) (1, false) * Equiv.swap (1, false) (2, false) *
      Equiv.swap (2, false) (4, false)) *
    (Equiv.swap (0, true) (5, true) * Equiv.swap (5, true) (3, true) *
      Equiv.swap (3, true) (1, true)) *
    (Equiv.swap (2, true) (3, false) * Equiv.swap (4, true) (5, false))

/-- An embedding of the multigraph of `thetaEdges` in which the two parallel edges are separated
by the two paths of length two: around the vertex `0` the edges come in the order `0, 2, 1, 4`,
around the vertex `1` in the order `0, 5, 1, 3`. -/
def thetaRotationAlt : Equiv.Perm (Fin 6 × Bool) :=
  (Equiv.swap (0, false) (2, false) * Equiv.swap (2, false) (1, false) *
      Equiv.swap (1, false) (4, false)) *
    (Equiv.swap (0, true) (5, true) * Equiv.swap (5, true) (1, true) *
      Equiv.swap (1, true) (3, true)) *
    (Equiv.swap (2, true) (3, false) * Equiv.swap (4, true) (5, false))

/-- The plane duals of a planar graph need not be isomorphic. The multigraph of `thetaEdges`,
two vertices joined by two edges and by two paths of length two, is planar and 2-connected: it
is connected and stays connected when any one vertex is deleted. It has two embeddings in the
plane, rotation systems `σ₁` and `σ₂` with the same bases that satisfy Euler's formula
`V + F = E + 2`, whose duals are not isomorphic: no bijection between the faces of the two
embeddings, together with a permutation of the edges, carries the links of the first dual onto
the links of the second. In the first embedding the two parallel edges bound a face, which
meets no other edge; in the second every face meets three edges. -/
theorem exists_faceDual_not_iso :
    (Code.toGraph thetaEdges).IsPlanar ∧ (Code.toGraph thetaEdges).toSimpleGraph.Preconnected ∧
    (∀ v, ((Code.toGraph thetaEdges).deleteVerts {v}).toSimpleGraph.Preconnected) ∧
    ∃ (base : ↥(Code.toGraph thetaEdges).edgeSet × Bool → Fin 4)
      (σ₁ σ₂ : Equiv.Perm (↥(Code.toGraph thetaEdges).edgeSet × Bool)),
      (Code.toGraph thetaEdges).IsRotationSystem base σ₁ ∧
      (Code.toGraph thetaEdges).IsRotationSystem base σ₂ ∧
      (Code.toGraph thetaEdges).vertexSet.ncard +
          (Code.toGraph thetaEdges).numDartOrbits {σ₁ * (Code.toGraph thetaEdges).dartFlip} =
        (Code.toGraph thetaEdges).edgeSet.ncard + 2 ∧
      (Code.toGraph thetaEdges).vertexSet.ncard +
          (Code.toGraph thetaEdges).numDartOrbits {σ₂ * (Code.toGraph thetaEdges).dartFlip} =
        (Code.toGraph thetaEdges).edgeSet.ncard + 2 ∧
      ¬ ∃ (f : _ ≃ _) (g : Equiv.Perm (Fin thetaEdges.length)), ∀ e x y,
        ((Code.toGraph thetaEdges).faceDual (σ₁ * (Code.toGraph thetaEdges).dartFlip)).IsLink e x y ↔
          ((Code.toGraph thetaEdges).faceDual (σ₂ * (Code.toGraph thetaEdges).dartFlip)).IsLink
            (g e) (f x) (f y) := by
  obtain ⟨hrot₁, hF₁, hdeg₁⟩ := isRotationSystem_toGraph_of_table thetaEdges thetaRotation
    (fun d => if d.2 then (![1, 2, 3, 3, 0, 0] : Fin 6 → Fin 4) d.1
      else (![0, 1, 2, 2, 3, 3] : Fin 6 → Fin 4) d.1) 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hrot₂, hF₂, hdeg₂⟩ := isRotationSystem_toGraph_of_table thetaEdges thetaRotationAlt
    (fun d => if d.2 then (![1, 3, 2, 2, 0, 0] : Fin 6 → Fin 4) d.1
      else (![0, 2, 1, 1, 3, 3] : Fin 6 → Fin 4) d.1) 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hconn : (Code.toGraph thetaEdges).toSimpleGraph.Preconnected :=
    preconnected_of_forall_isLink 0 fun x _ hx => by
      have key : ∀ x : Fin 4, x ≠ 0 →
          ∃ i : Fin 6, s(x, 0) = s(thetaEdges[i].1, thetaEdges[i].2) := by decide
      exact key x hx
  have hconn' : ∀ v : Fin 4,
      ((Code.toGraph thetaEdges).deleteVerts {v}).toSimpleGraph.Preconnected := by
    intro v
    refine preconnected_of_forall_isLink (if v = 0 then 1 else 0) fun x hx hxr => ?_
    have key : ∀ v x : Fin 4, x ≠ v → x ≠ (if v = 0 then 1 else 0) →
        ∃ i : Fin 6, s(x, if v = 0 then (1 : Fin 4) else 0) =
            s(thetaEdges[i].1, thetaEdges[i].2) ∧
          (if v = 0 then (1 : Fin 4) else 0) ≠ v := by decide
    rw [vertexSet_deleteVerts] at hx
    obtain ⟨i, hi, hr⟩ := key v x hx.2 hxr
    exact ⟨i, (deleteVerts_isLink _ _).2 ⟨hi, hx.2, hr⟩⟩
  have hV : (Code.toGraph thetaEdges).vertexSet.ncard = 4 := by
    change (Set.univ : Set (Fin 4)).ncard = 4
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hE : (Code.toGraph thetaEdges).edgeSet.ncard = 6 := by
    change (Set.univ : Set (Fin 6)).ncard = 6
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨⟨Set.toFinite _, Set.toFinite _, _, _, hrot₁, ?_⟩, hconn, hconn', _, _, _, hrot₁, hrot₂,
    by rw [hV, hE, hF₁], by rw [hV, hE, hF₂], ?_⟩
  · obtain ⟨h1, h3⟩ := hrot₁.numDartOrbits_of_preconnected hconn ⟨(0 : Fin 6), trivial⟩
    rw [h1, h3, hV, hE, hF₁]
  rintro ⟨f, g, hfg⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : Fin 6 × Bool,
      f (Quotient.mk'' (edgeListDart thetaEdges (0, true))) =
        Quotient.mk'' (edgeListDart thetaEdges d₂) := by
    induction f (Quotient.mk'' (edgeListDart thetaEdges (0, true))) using
      Quotient.inductionOn' with
    | h a => exact ⟨(edgeListDart thetaEdges).symm a, by rw [Equiv.apply_symm_apply]⟩
  have h3 := ncard_inc_eq_of_iso f g hfg (Quotient.mk'' (edgeListDart thetaEdges (0, true)))
  rw [hd₂, hdeg₁, hdeg₂] at h3
  clear hd₂
  revert d₂
  decide

end Graph

/-
Graph claspers whose incidence graph is a tree are tree claspers.
-/
import Canon.Bridge.Proofs.Clasper.Incidence
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.RankedTree
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# From the incidences to the surface of a tree clasper

If the incidence graph of an atlas of star charts is connected, the surface is connected.  If
moreover there is one edge less than there are constituents, every constituent other than a root
has exactly one edge towards the root, and every edge is the edge towards the root of one
constituent.  Oriented away from a root that is a leaf or a disk-leaf the edges are then ranked, so
the nodes and the edges form a simply connected set.

## Main results

* `Clasper.IsAtlas.isConnected_of_incidenceGraph`: connected incidences give a connected surface.
* `Clasper.exists_away_from_root`: the edge of each constituent towards the root.
* `Clasper.GraphClasper.isTree_of_incidence`: the criterion for tree claspers.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ}

/-- A constituent other than `c₀` has a neighbour one step nearer to `c₀`. -/
theorem exists_adj_dist_succ {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {c c₀ : V}
    (h : c ≠ c₀) : ∃ w, G.Adj c w ∧ G.dist w c₀ + 1 = G.dist c c₀ := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c c₀
  cases p with
  | nil => exact absurd rfl h
  | @cons _ w _ hw q =>
    refine ⟨w, hw, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hp
    have h1 := SimpleGraph.dist_le q
    obtain ⟨r, hr⟩ := hG.exists_walk_length_eq_dist w c₀
    have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hw r)
    rw [SimpleGraph.Walk.length_cons] at h2
    omega

/-- With connected incidences and one edge less than constituents, the edges correspond to the
constituents other than `c₀`: each joins its constituent with one that is nearer to `c₀`. -/
theorem exists_away_from_root {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    (hconn : (incidenceGraph ends).Connected) (hcount : ne + 1 = nl + nd + nn)
    (c₀ : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    ∃ (child : Fin ne → Fin nl ⊕ Fin nd ⊕ Fin nn) (flip : Fin ne → Bool),
      Function.Injective child ∧ (∀ e, endConstituent (ends.symm (e, flip e)) = child e) ∧
        (∀ e, (incidenceGraph ends).dist (endConstituent (ends.symm (e, !flip e))) c₀ + 1 =
          (incidenceGraph ends).dist (child e) c₀) ∧
        ∀ c, c ≠ c₀ → ∃ e, child e = c := by
  classical
  set δ := fun c => (incidenceGraph ends).dist c c₀
  have hex : ∀ c : {c // c ≠ c₀}, ∃ e : Fin ne × Bool, endConstituent (ends.symm e) = c.1 ∧
      δ (endConstituent (ends.symm (e.1, !e.2))) + 1 = δ c.1 := by
    rintro ⟨c, hc⟩
    obtain ⟨w, ⟨hne, x, y, hx, hy, hxy⟩, hw⟩ := exists_adj_dist_succ hconn hc
    refine ⟨ends x, by rw [Equiv.symm_apply_apply, hx], ?_⟩
    have hb : (ends y).2 = !(ends x).2 := by
      by_contra hb
      have h2 : (ends x).2 = (ends y).2 := by
        revert hb
        cases (ends x).2 <;> cases (ends y).2 <;> simp
      exact hne (by rw [← hx, ← hy, ends.injective (Prod.ext hxy h2)])
    rw [show ((ends x).1, !(ends x).2) = ends y from Prod.ext hxy hb.symm,
      Equiv.symm_apply_apply, hy]
    exact hw
  choose par hpar hdist using hex
  have hinj : Function.Injective fun c => (par c).1 := by
    intro c c' h
    by_cases hb : (par c).2 = (par c').2
    · exact Subtype.ext (by rw [← hpar c, ← hpar c', Prod.ext h hb])
    · have hb' : (par c').2 = !(par c).2 := by
        revert hb
        cases (par c).2 <;> cases (par c').2 <;> simp
      have h' : (par c).1 = (par c').1 := h
      have h1 := hdist c
      have h2 := hdist c'
      rw [show ((par c).1, !(par c).2) = par c' from Prod.ext h' hb'.symm, hpar c'] at h1
      rw [show ((par c').1, !(par c').2) = par c from Prod.ext h'.symm (by simp [hb']),
        hpar c] at h2
      omega
  have hbij : Function.Bijective fun c => (par c).1 := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let E := Equiv.ofBijective _ hbij
  have hE : ∀ e, (par (E.symm e)).1 = e := fun e => E.apply_symm_apply e
  refine ⟨fun e => (E.symm e).1, fun e => (par (E.symm e)).2, fun e e' h => ?_, fun e => ?_,
    fun e => ?_, fun c hc => ⟨E ⟨c, hc⟩, ?_⟩⟩
  · exact E.symm.injective (Subtype.ext h)
  · have h1 := hpar (E.symm e)
    rwa [show par (E.symm e) = (e, (par (E.symm e)).2) from Prod.ext (hE e) rfl] at h1
  · have h1 := hdist (E.symm e)
    rw [hE e] at h1
    exact h1
  · show (E.symm (E ⟨c, hc⟩)).1 = c
    rw [Equiv.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The two ends of an edge may be exchanged, edge by edge. -/
theorem IsAtlas.exchangeEnds (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (flip : Fin ne → Bool) :
    ∃ ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool,
      (∀ e, ends'.symm (e, true) = ends.symm (e, flip e)) ∧
      (∀ e, ends'.symm (e, false) = ends.symm (e, !flip e)) ∧
      IsAtlas o γ leaf diskLeaf node edge ends' twist χ := by
  let σ : Fin ne × Bool ≃ Fin ne × Bool :=
    { toFun := fun p => (p.1, p.2 == flip p.1)
      invFun := fun p => (p.1, p.2 == flip p.1)
      left_inv := fun p => by rcases p with ⟨e, b⟩; cases b <;> cases hf : flip e <;> simp [hf]
      right_inv := fun p => by rcases p with ⟨e, b⟩; cases b <;> cases hf : flip e <;> simp [hf] }
  refine ⟨ends.trans σ, fun e => ?_, fun e => ?_, h⟩
  · show ends.symm (e, true == flip e) = _
    cases flip e <;> rfl
  · show ends.symm (e, false == flip e) = _
    cases flip e <;> rfl

/-- If the incidence graph is connected, the surface is connected. -/
theorem IsAtlas.isConnected_of_incidenceGraph [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hconn : (incidenceGraph ends).Connected) :
    IsConnected ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) := by
  obtain ⟨c₀⟩ := hconn.nonempty
  have hp : ((0 : ℝ), (1 : ℂ)) ∈ stdStar c₀ := Or.inl (zero_one_mem_stdPiece c₀)
  have hmem : χ c₀ (0, 1) ∈ (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e :=
    h.iUnion_image_stdStar.subset (mem_iUnion.2 ⟨c₀, mem_image_of_mem _ hp⟩)
  refine ⟨⟨_, hmem⟩, ?_⟩
  have heq : connectedComponentIn ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)
      (χ c₀ (0, 1)) = (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e := by
    rw [h.connectedComponentIn_eq c₀ hp]
    refine Eq.trans ?_ h.iUnion_image_stdStar
    exact iUnion_congr fun c => by simp [hconn c₀ c]
  exact heq ▸ isPreconnected_connectedComponentIn

/-- If the incidence graph is connected and has one edge less than constituents, the nodes and
the edges form a simply connected set. -/
theorem IsAtlas.simplyConnectedSpace_of_incidenceGraph [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hconn : (incidenceGraph ends).Connected) (hcount : ne + 1 = nl + nd + nn) :
    SimplyConnectedSpace ↥((⋃ v, node v) ∪ ⋃ e, edge e) := by
  classical
  have hcard := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  -- the root is a leaf or a disk-leaf
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      ∀ y, endConstituent y = endConstituent x₀ → y = x₀ := by
    rcases Nat.eq_zero_or_pos nl with hl | hl
    · refine ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), ?_⟩
      rintro (l | d | v) hy <;> simp [endConstituent] at hy
      rw [hy]
    · refine ⟨Sum.inl ⟨0, hl⟩, ?_⟩
      rintro (l | d | v) hy <;> simp [endConstituent] at hy
      rw [hy]
  set c₀ := endConstituent x₀
  obtain ⟨child, flip, hinj, hchild, hdist, hsurj⟩ := exists_away_from_root hconn hcount c₀
  obtain ⟨ends', htrue, hfalse, h'⟩ := h.exchangeEnds flip
  set δ := fun c => (incidenceGraph ends).dist c c₀
  have hne0 : ∀ e, child e ≠ c₀ := fun e he => by
    have h1 := hdist e
    rw [he, SimpleGraph.dist_self] at h1
    omega
  -- the ends of an edge
  have hend : ∀ y, endConstituent y = child (ends' y).1 ∧ (ends' y).2 = true ∨
      δ (endConstituent y) + 1 = δ (child (ends' y).1) ∧ (ends' y).2 = false := by
    intro y
    have hy : ends'.symm (ends' y) = y := ends'.symm_apply_apply y
    rcases hp : ends' y with ⟨e, _ | _⟩
    · rw [hp, hfalse] at hy
      exact Or.inr ⟨by rw [← hy]; exact hdist e, rfl⟩
    · rw [hp, htrue] at hy
      exact Or.inl ⟨by rw [← hy]; exact hchild e, rfl⟩
  have htrue' : ∀ e, (ends' (ends'.symm (e, true))).2 = true ∧
      (ends' (ends'.symm (e, true))).1 = e ∧ endConstituent (ends'.symm (e, true)) = child e :=
    fun e => ⟨by rw [Equiv.apply_symm_apply], by rw [Equiv.apply_symm_apply],
      by rw [htrue]; exact hchild e⟩
  -- the rank
  let N := Finset.univ.sup δ
  have hN : ∀ c, δ c ≤ N := fun c => Finset.le_sup (Finset.mem_univ c)
  let r : Fin ne → ℕ := fun e => (N - δ (child e)) * ne + e
  have hrinj : Function.Injective r := fun e e' he => by
    have h1 := congrArg (· % ne) he
    simp only [r, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt e.isLt,
      Nat.mod_eq_of_lt e'.isLt] at h1
    exact Fin.ext h1
  have hrlt : ∀ e e', δ (child e') + 1 = δ (child e) → r e < r e' := fun e e' he => by
    have h2 : (N - δ (child e) + 1) * ne ≤ (N - δ (child e')) * ne :=
      Nat.mul_le_mul_right _ (by have := hN (child e); omega)
    rw [add_mul, one_mul] at h2
    have := e.isLt
    show (N - δ (child e)) * ne + (e : ℕ) < (N - δ (child e')) * ne + (e' : ℕ)
    omega
  -- the edge at the root
  have hroot0 : ∀ e, endConstituent (ends'.symm (e, false)) = c₀ ↔ e = (ends' x₀).1 := by
    intro e
    refine ⟨fun he => by rw [← hx₀ _ he, Equiv.apply_symm_apply], fun he => ?_⟩
    rcases hend x₀ with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1.symm (hne0 _)
    · rw [he, ← h2, Prod.mk.eta, Equiv.symm_apply_apply]
  refine h'.simplyConnectedSpace_of_rank r hrinj (fun x y hy hxy hc => ?_) (ends' x₀).1
    (fun v s hvs => ?_) fun e he => ?_
  · have hyc : endConstituent y = child (ends' y).1 :=
      (hend y).elim (·.1) fun h2 => by simp [hy] at h2
    rcases hend x with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (hinj (h1.symm.trans (hc.trans hyc))) hxy
    · refine hrlt _ _ ?_
      rw [hc, hyc] at h1
      exact h1
  · have h1 := (hroot0 _).2 rfl
    rw [← hvs, Equiv.symm_apply_apply] at h1
    have h2 := hx₀ _ h1
    have h3 := hx₀ (Sum.inr (Sum.inr (v, s + 1))) (by show _ = endConstituent x₀; rw [← h2]; rfl)
    rw [← h2] at h3
    simp at h3
  · have hh : endConstituent (ends'.symm (e, false)) ≠ c₀ := fun h1 => he ((hroot0 e).1 h1)
    obtain ⟨e', he'⟩ := hsurj _ hh
    refine ⟨ends'.symm (e', true), (htrue' e').1, ?_, by rw [(htrue' e').2.2, he']⟩
    rw [(htrue' e').2.1]
    intro hee
    rcases hend (ends'.symm (e, false)) with ⟨-, h2⟩ | ⟨h1, -⟩
    · simp at h2
    · rw [Equiv.apply_symm_apply, ← he', hee] at h1
      simp only at h1
      omega

namespace GraphClasper

/-- A graph clasper with connected incidences and one edge less than constituents is a tree
clasper. -/
theorem isTree_of_incidence [T2Space M] {G : GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hconn : (incidenceGraph ends).Connected)
    (hcount : G.numEdges + 1 = G.numLeaves + G.numDiskLeaves + G.numNodes) : G.IsTree :=
  ⟨h.isConnected_of_incidenceGraph hconn,
    h.simplyConnectedSpace_of_incidenceGraph hconn hcount⟩

end GraphClasper

end Clasper

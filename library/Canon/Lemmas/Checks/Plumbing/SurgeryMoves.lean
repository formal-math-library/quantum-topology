/-
The surgery sum of a plumbing graph under the Neumann moves.
-/
import Canon.Lemmas.Checks.Plumbing.ColourSums
import Canon.Lemmas.Checks.Plumbing.NeumannMoves

/-!
# The surgery sum under the Neumann moves

Each Neumann move multiplies the sum over the colourings of a plumbing graph by a constant: the sum
of the one vertex that the move adds, or, when it pulls a vertex apart, the sum of one vertex of
weight `0`.

## Main results

* `NeumannMoves.surgerySum_addLeaf`, `surgerySum_subdivide`: a new vertex of weight `±1`.
* `NeumannMoves.surgerySum_split`: a vertex pulled apart.
* `NeumannMoves.surgerySum_renumber`: the numbering of the vertices does not matter.
-/

open Complex Finset Plumbing Plumbing.Graph Checks.ColourSums

namespace Checks.NeumannMoves

variable {s t k : ℕ}

/-- The quantum integers of the colours are not zero. -/
theorem qNumber_ne_zero {a : ℕ} (ha : a ∈ Icc 1 (k - 1)) : qNumber k a ≠ 0 := by
  rw [mem_Icc] at ha
  rw [qNumber_eq]
  refine div_ne_zero (fun h ↦ ?_) (quantumSine_one_ne_zero (by omega))
  have := Int.le_of_dvd (by omega) ((quantumSine_eq_zero_iff (by omega) _).1 h)
  omega

/-- Twists multiply. -/
theorem twist_add (w w' n : ℤ) : twist k (w + w') n = twist k w n * twist k w' n := by
  simp only [twist, ← exp_add]
  congr 1
  push_cast
  ring

/-- Opposite twists cancel. -/
theorem twist_mul_neg (w n : ℤ) : twist k w n * twist k (-w) n = 1 := by
  rw [← twist_add, add_neg_cancel, twist]
  simp

section Factors

variable {V W : Type*} {G H : SimpleGraph V} {n : V → ℕ}

/-- The product of the factors `[n_v] ^ 2 ζ ^ (w_v (n_v² - 1) / 4)` of the vertices. -/
noncomputable def vertexProd (k : ℕ) [Fintype V] (w : V → ℤ) (n : V → ℕ) : ℂ :=
  ∏ v, qNumber k (n v) ^ 2 * twist k (w v) (n v)

/-- The factor `[n_u n_v] / ([n_u] [n_v])` of the edge between `u` and `v`. -/
noncomputable def edgeFactor (k : ℕ) (n : V → ℕ) : Sym2 V → ℂ :=
  Sym2.lift ⟨fun u v ↦ qNumber k (n u * n v) / (qNumber k (n u) * qNumber k (n v)),
    fun u v ↦ by simp only [mul_comm]⟩

/-- The product of the factors of the edges. -/
noncomputable def edgeProd (k : ℕ) (G : SimpleGraph V) (n : V → ℕ) : ℂ :=
  ∏ᶠ e ∈ G.edgeSet, edgeFactor k n e

/-- The edges of a graph on more vertices. -/
theorem edgeProd_map (f : V ↪ W) (n : W → ℕ) :
    edgeProd k (G.map f) n = edgeProd k G (n ∘ f) := by
  rw [edgeProd, SimpleGraph.edgeSet_map, finprod_mem_image f.sym2Map.injective.injOn]
  refine finprod_mem_congr rfl fun e _ ↦ ?_
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Some edges at one vertex apart from the others. -/
theorem edgeProd_deleteEdges [Finite V] (G : SimpleGraph V) (w : V) {B : Set V} {N : Finset V}
    (hN : ∀ b, b ∈ N ↔ b ∈ B ∧ G.Adj w b) (n : V → ℕ) :
    edgeProd k (G.deleteEdges ((s(w, ·)) '' B)) n * ∏ b ∈ N, edgeFactor k n s(w, b) =
      edgeProd k G n := by
  have h : G.edgeSet = (G.edgeSet \ (s(w, ·)) '' B) ∪ (s(w, ·)) '' N := by
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, mem_coe, hN]
    constructor
    · intro he
      by_cases hB : ∃ b ∈ B, s(w, b) = e
      · obtain ⟨b, hb, rfl⟩ := hB
        exact .inr ⟨b, ⟨hb, he⟩, rfl⟩
      · exact .inl ⟨he, hB⟩
    · rintro (⟨he, -⟩ | ⟨b, ⟨-, hb⟩, rfl⟩)
      · exact he
      · exact hb
  have h1 : Function.Injective (s(w, ·)) := fun a b hab ↦ Sym2.congr_right.1 hab
  rw [edgeProd, edgeProd, h, finprod_mem_union _ (Set.toFinite _) (Set.toFinite _),
    SimpleGraph.edgeSet_deleteEdges, finprod_mem_image h1.injOn, finprod_mem_coe_finset]
  exact Set.disjoint_left.2 fun e he h' ↦ he.2 (Set.image_mono (fun b hb ↦ ((hN b).1 hb).1) h')

end Factors

open Classical in
/-- The product over the edges, each counted once at its smaller end. -/
theorem edgeProd_eq (G : SimpleGraph (Fin s)) (n : Fin s → ℕ) : edgeProd k G n =
    ∏ u, ∏ v, if u < v ∧ G.Adj u v then edgeFactor k n s(u, v) else 1 := by
  have h := G.prod_neighborFinset_eq_prod_edgeFinset fun u v ↦
    if u < v then edgeFactor k n s(u, v) else 1
  rw [edgeProd, ← G.coe_edgeFinset, finprod_mem_coe_finset]
  refine Eq.trans (prod_congr rfl fun e he ↦ ?_) (h.symm.trans ?_)
  · induction e using Sym2.inductionOn with
    | hf u v =>
      have hne : u ≠ v := (SimpleGraph.mem_edgeFinset.1 he : G.Adj u v).ne
      simp only [Sym2.lift_mk]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_pos h, if_neg h.not_gt, mul_one]
      · rw [if_neg h.not_gt, if_pos h, one_mul, Sym2.eq_swap]
  · refine prod_congr rfl fun u _ ↦ ?_
    rw [SimpleGraph.neighborFinset_eq_filter, prod_filter]
    refine prod_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v <;> simp [hadj]

/-- The surgery sum with a factor for every vertex and one for every edge. -/
theorem surgerySum_eq (Γ : Graph s) : Γ.surgerySum k =
    ∑ n ∈ Fintype.piFinset fun _ : Fin s ↦ Icc 1 (k - 1),
      vertexProd k Γ.weight n * edgeProd k Γ.graph n := by
  classical
  refine sum_congr rfl fun n hn ↦ ?_
  have h0 (v) : qNumber k (n v) ≠ 0 := qNumber_ne_zero (Fintype.mem_piFinset.1 hn v)
  have h := Γ.graph.prod_neighborFinset_eq_prod_edgeFinset fun u v ↦
    (qNumber k (n u))⁻¹ * if u < v then qNumber k (n u * n v) else 1
  have h1 : edgeProd k Γ.graph n = ∏ u, ∏ v ∈ Γ.graph.neighborFinset u,
      ((qNumber k (n u))⁻¹ * if u < v then qNumber k (n u * n v) else 1) := by
    rw [h, edgeProd, ← Γ.graph.coe_edgeFinset, finprod_mem_coe_finset]
    refine prod_congr rfl fun e he ↦ ?_
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hne : u ≠ v := (SimpleGraph.mem_edgeFinset.1 he : Γ.graph.Adj u v).ne
      simp only [Sym2.lift_mk, edgeFactor]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_pos h, if_neg h.not_gt, div_eq_mul_inv, mul_inv]
        ring
      · rw [if_neg h.not_gt, if_pos h, div_eq_mul_inv, mul_inv, mul_comm (n v : ℤ)]
        ring
  rw [h1, vertexProd, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun u _ ↦ ?_
  have h2 : Γ.degree u = #(Γ.graph.neighborFinset u) := Set.ncard_eq_toFinset_card' _
  rw [prod_mul_distrib, prod_const, h2, zpow_sub₀ (h0 u), SimpleGraph.neighborFinset_eq_filter,
    prod_filter, twist, inv_pow, zpow_natCast, zpow_ofNat, div_eq_mul_inv]
  simp only [and_comm (a := u < _), ite_and]
  ring

/-- A sum over the colourings of `s + 1` vertices, with the sum over the last colour inside. -/
theorem sum_snoc (A : Finset ℕ) (F : (Fin (s + 1) → ℕ) → ℂ) :
    ∑ n ∈ Fintype.piFinset fun _ ↦ A, F n =
      ∑ n ∈ Fintype.piFinset fun _ ↦ A, ∑ m ∈ A, F (Fin.snoc n m) := by
  rw [← sum_product']
  refine sum_nbij' (fun n ↦ (Fin.init n, n (Fin.last s))) (fun p ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · exact fun n hn ↦ mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.1 hn _,
      Fintype.mem_piFinset.1 hn _⟩
  · intro p hp
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simpa using (mem_product.1 hp).2
    | cast i => simpa using Fintype.mem_piFinset.1 (mem_product.1 hp).1 i
  · exact fun n _ ↦ Fin.snoc_init_self n
  · exact fun p _ ↦ by simp
  · exact fun n _ ↦ by simp

/-- The last vertex apart from the others. -/
theorem vertexProd_snoc (w : Fin s → ℤ) (a : ℤ) (n : Fin s → ℕ) (m : ℕ) :
    vertexProd k (Fin.snoc w a) (Fin.snoc n m) =
      vertexProd k w n * (qNumber k m ^ 2 * twist k a m) := by
  simp only [vertexProd, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- A change of the weight of one vertex. -/
theorem vertexProd_update (w : Fin s → ℤ) (v : Fin s) (a : ℤ) (n : Fin s → ℕ) :
    vertexProd k (Function.update w v (w v + a)) n = vertexProd k w n * twist k a (n v) := by
  rw [vertexProd, vertexProd, ← Fintype.prod_ite_eq v fun _ ↦ twist k a (n v), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne v i with rfl | h
  · rw [if_pos rfl, Function.update_self, twist_add, mul_assoc]
  · rw [if_neg h, Function.update_of_ne h.symm, mul_one]

open Classical in
/-- The edges at the last vertex apart from the others. -/
theorem edgeProd_snoc (G : SimpleGraph (Fin (s + 1))) (n : Fin s → ℕ) (m : ℕ) :
    edgeProd k G (Fin.snoc n m) = edgeProd k (G.comap Fin.castSucc) n *
      ∏ i with G.Adj i.castSucc (Fin.last s),
        qNumber k (n i * m) / (qNumber k (n i) * qNumber k m) := by
  simp only [edgeProd_eq, edgeFactor, Sym2.lift_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, prod_mul_distrib, Fin.castSucc_lt_castSucc_iff, SimpleGraph.comap_adj,
    Fin.castSucc_lt_last, true_and, prod_filter, (Fin.castSucc_lt_last _).not_gt, lt_irrefl,
    false_and, if_false, prod_const_one, mul_one]

/-- The numbering of the vertices does not matter. -/
theorem surgerySum_renumber (Γ : Graph s) (σ : Fin s ≃ Fin t) :
    (⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩ : Graph t).surgerySum k = Γ.surgerySum k := by
  rw [surgerySum_eq, surgerySum_eq]
  refine sum_nbij' (· ∘ σ) (· ∘ σ.symm) ?_ ?_ ?_ ?_ fun n _ ↦ ?_
  · exact fun n hn ↦ Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.1 hn _
  · exact fun n hn ↦ Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.1 hn _
  · exact fun n _ ↦ by simp [Function.comp_assoc]
  · exact fun n _ ↦ by simp [Function.comp_assoc]
  · rw [edgeProd_map]
    congr 1
    exact (Fintype.prod_equiv σ _ _ fun i ↦ by simp).symm

open Classical in
/-- The surgery sum, with the sum over the colour of the last vertex inside. -/
theorem surgerySum_succ (Γ : Graph (s + 1)) : Γ.surgerySum k =
    ∑ n ∈ Fintype.piFinset fun _ : Fin s ↦ Icc 1 (k - 1),
      vertexProd k (Fin.init Γ.weight) n * edgeProd k (Γ.graph.comap Fin.castSucc) n *
        ∑ m ∈ Icc 1 (k - 1), qNumber k m ^ 2 * twist k (Γ.weight (Fin.last s)) m *
          ∏ i with Γ.graph.Adj i.castSucc (Fin.last s),
            qNumber k (n i * m) / (qNumber k (n i) * qNumber k m) := by
  rw [surgerySum_eq, sum_snoc]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [edgeProd_snoc, ← Fin.snoc_init_self (α := fun _ ↦ ℤ) Γ.weight, vertexProd_snoc]
  simp only [Fin.snoc_last, Fin.init_snoc]
  ring

variable {ε : ℤ}

/-- The old vertices of a graph with a new leaf. -/
theorem comap_addLeaf (Γ : Graph s) (v : Fin s) :
    (addLeaf Γ ε v).graph.comap Fin.castSucc = Γ.graph := by
  ext a b
  simp [addLeaf, SimpleGraph.edge_adj, map_castSucc_adj]

/-- The neighbour of a new leaf. -/
theorem addLeaf_adj_last (Γ : Graph s) {v i : Fin s} :
    (addLeaf Γ ε v).graph.Adj i.castSucc (Fin.last s) ↔ i = v := by
  simp [addLeaf, SimpleGraph.edge_adj, not_map_castSucc_adj_last]

/-- The old vertices of a graph with a new vertex in the middle of an edge. -/
theorem comap_subdivide (Γ : Graph s) (u v : Fin s) :
    (subdivide Γ ε u v).graph.comap Fin.castSucc = Γ.graph.deleteEdges {s(u, v)} := by
  ext a b
  simp [subdivide, SimpleGraph.edge_adj, map_castSucc_adj]

/-- The neighbours of a new vertex in the middle of an edge. -/
theorem subdivide_adj_last (Γ : Graph s) {u v i : Fin s} :
    (subdivide Γ ε u v).graph.Adj i.castSucc (Fin.last s) ↔ i = u ∨ i = v := by
  simp [subdivide, SimpleGraph.edge_adj, not_map_castSucc_adj_last]

/-- **A new leaf of weight `±1`** multiplies the surgery sum by that of the leaf. -/
theorem surgerySum_addLeaf (hk : 2 ≤ k) (hε : ε = 1 ∨ ε = -1) (Γ : Graph s) (v : Fin s) :
    (addLeaf Γ ε v).surgerySum k = (singleVertex ε).surgerySum k * Γ.surgerySum k := by
  classical
  have h1 : (addLeaf Γ ε v).weight (Fin.last s) = ε := Fin.snoc_last (α := fun _ ↦ ℤ) _ _
  have h2 : Fin.init (addLeaf Γ ε v).weight = Function.update Γ.weight v (Γ.weight v + ε) :=
    Fin.init_snoc (α := fun _ ↦ ℤ) _ _
  rw [surgerySum_succ, surgerySum_eq Γ, mul_sum, comap_addLeaf, h1, h2]
  refine sum_congr rfl fun n hn ↦ ?_
  have hv : qNumber k (n v) ≠ 0 := qNumber_ne_zero (Fintype.mem_piFinset.1 hn v)
  have h3 : ∑ m ∈ Icc 1 (k - 1), qNumber k m ^ 2 * twist k ε m *
      (qNumber k (n v * m) / (qNumber k (n v) * qNumber k m)) =
      (singleVertex ε).surgerySum k * twist k (-ε) (n v) := by
    have h := sum_twist hk hε 1 (n v)
    rw [one_mul, show twist k (-ε) 1 = 1 by simp [twist], mul_one] at h
    rw [← mul_right_inj' hv, mul_left_comm, ← h, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have := qNumber_ne_zero hm
    rw [mul_one, mul_comm (n v : ℤ)]
    field_simp
  simp only [addLeaf_adj_last, filter_eq', mem_univ, if_true, prod_singleton, vertexProd_update, h3]
  linear_combination (singleVertex ε).surgerySum k * vertexProd k Γ.weight n *
    edgeProd k Γ.graph n * twist_mul_neg (k := k) ε (n v)

/-- **A new vertex of weight `±1` in the middle of an edge** multiplies the surgery sum by that of
the vertex. -/
theorem surgerySum_subdivide (hk : 2 ≤ k) (hε : ε = 1 ∨ ε = -1) (Γ : Graph s) {u v : Fin s}
    (huv : Γ.graph.Adj u v) :
    (subdivide Γ ε u v).surgerySum k = (singleVertex ε).surgerySum k * Γ.surgerySum k := by
  classical
  have h1 : (subdivide Γ ε u v).weight (Fin.last s) = ε := by simp [subdivide]
  have h2 : Fin.init (subdivide Γ ε u v).weight =
      Function.update (Function.update Γ.weight u (Γ.weight u + ε)) v (Γ.weight v + ε) := by
    ext i
    simp only [subdivide, Fin.init_snoc]
    rcases eq_or_ne i v with rfl | hv
    · simp
    · rcases eq_or_ne i u with rfl | hu
      · simp [hv]
      · simp [hu, hv]
  rw [surgerySum_succ, surgerySum_eq Γ, mul_sum, comap_subdivide, h1, h2]
  refine sum_congr rfl fun n hn ↦ ?_
  have hu : qNumber k (n u) ≠ 0 := qNumber_ne_zero (Fintype.mem_piFinset.1 hn u)
  have hv : qNumber k (n v) ≠ 0 := qNumber_ne_zero (Fintype.mem_piFinset.1 hn v)
  have h3 : ∑ m ∈ Icc 1 (k - 1), qNumber k m ^ 2 * twist k ε m *
      (qNumber k (n u * m) / (qNumber k (n u) * qNumber k m) *
        (qNumber k (n v * m) / (qNumber k (n v) * qNumber k m))) =
      (singleVertex ε).surgerySum k * twist k (-ε) (n u) * twist k (-ε) (n v) *
        edgeFactor k n s(u, v) := by
    rw [edgeFactor, Sym2.lift_mk, mul_div_assoc', eq_div_iff (mul_ne_zero hu hv)]
    refine (sum_mul ..).trans (Eq.trans (sum_congr rfl fun m hm ↦ ?_)
      ((sum_twist hk hε (n u) (n v)).trans (by ring)))
    have := qNumber_ne_zero hm
    rw [mul_comm (n u : ℤ), mul_comm (n v : ℤ)]
    field_simp
  have h4 := edgeProd_deleteEdges (k := k) Γ.graph u (B := {v}) (N := {v})
    (fun b ↦ by simp +contextual [huv]) n
  rw [Set.image_singleton, prod_singleton] at h4
  simp only [subdivide_adj_last, filter_or, filter_eq', mem_univ, if_true, ← insert_eq,
    prod_pair huv.ne, h3]
  have h5 := vertexProd_update (k := k) (Function.update Γ.weight u (Γ.weight u + ε)) v ε n
  rw [Function.update_of_ne huv.ne'] at h5
  rw [← h4, h5, vertexProd_update]
  linear_combination (singleVertex ε).surgerySum k * vertexProd k Γ.weight n *
    edgeProd k (Γ.graph.deleteEdges {s(u, v)}) n * edgeFactor k n s(u, v) *
    (twist k ε (n v) * twist k (-ε) (n v) * twist_mul_neg (k := k) ε (n u) +
      twist_mul_neg (k := k) ε (n v))

/-- The first `s + 1` vertices of a graph with a vertex pulled apart. -/
theorem comap_split (Γ : Graph s) (w : Fin s) (B : Set (Fin s)) (m : ℤ) :
    (split Γ w B m).graph.comap Fin.castSucc =
      (addLeaf ⟨Γ.graph.deleteEdges ((s(w, ·)) '' B), Γ.weight⟩ 0 w).graph := by
  ext a b
  simp [split, addLeaf, SimpleGraph.edge_adj, map_castSucc_adj, Fin.castSucc_ne_last,
    eq_comm (a := Fin.last (s + 1))]

open Classical in
/-- A product over the neighbours of the last vertex of a graph with a vertex pulled apart. -/
theorem prod_split_adj (Γ : Graph s) {w : Fin s} {B : Set (Fin s)} (m : ℤ) {N : Finset (Fin s)}
    (hN : ∀ b, b ∈ N ↔ b ∈ B ∧ Γ.graph.Adj w b) (f : Fin (s + 1) → ℂ) :
    ∏ i with (split Γ w B m).graph.Adj i.castSucc (Fin.last (s + 1)), f i =
      f (Fin.last s) * ∏ b ∈ N, f b.castSucc := by
  have h : ({i | (split Γ w B m).graph.Adj i.castSucc (Fin.last (s + 1))} : Finset (Fin (s + 1))) =
      insert (Fin.last s) (N.map Fin.castSuccEmb) := by
    ext i
    simp [split, SimpleGraph.edge_adj, not_map_castSucc_adj_last, hN]
  rw [h, prod_insert (by simp [Fin.castSucc_ne_last]), prod_map]
  rfl

/-- **A vertex pulled apart** multiplies the surgery sum by that of one vertex of weight `0`. -/
theorem surgerySum_split (Γ : Graph s) (w : Fin s) (B : Set (Fin s)) (m : ℤ) :
    (split Γ w B m).surgerySum k = (singleVertex 0).surgerySum k * Γ.surgerySum k := by
  classical
  let N : Finset (Fin s) := {b | b ∈ B ∧ Γ.graph.Adj w b}
  have hN (b) : b ∈ N ↔ b ∈ B ∧ Γ.graph.Adj w b := by simp [N]
  have h1 : (split Γ w B m).weight (Fin.last (s + 1)) = m := Fin.snoc_last (α := fun _ ↦ ℤ) _ _
  have h2 : Fin.init (split Γ w B m).weight =
      Fin.snoc (α := fun _ ↦ ℤ) (Function.update Γ.weight w (Γ.weight w + -m)) 0 :=
    Fin.init_snoc (α := fun _ ↦ ℤ) _ _
  rw [surgerySum_succ, surgerySum_eq Γ, sum_snoc, mul_sum, comap_split, h1, h2]
  refine sum_congr rfl fun n hn ↦ ?_
  have hw : qNumber k (n w) ≠ 0 := qNumber_ne_zero (Fintype.mem_piFinset.1 hn w)
  simp only [vertexProd_snoc, edgeProd_snoc, comap_addLeaf, addLeaf_adj_last, prod_split_adj Γ m hN,
    filter_eq', mem_univ, if_true, prod_singleton, Fin.snoc_last, Fin.snoc_castSucc,
    vertexProd_update]
  have h3 (q) (hq : q ∈ Icc 1 (k - 1)) (c : ℂ) : ∑ p ∈ Icc 1 (k - 1),
      vertexProd k Γ.weight n * twist k (-m) (n w) * (qNumber k p ^ 2 * twist k 0 p) *
        (edgeProd k (Γ.graph.deleteEdges ((s(w, ·)) '' B)) n *
          (qNumber k (n w * p) / (qNumber k (n w) * qNumber k p))) *
        (qNumber k q ^ 2 * twist k m q * (qNumber k (p * q) / (qNumber k p * qNumber k q) * c)) =
      vertexProd k Γ.weight n * twist k (-m) (n w) * twist k m q *
        edgeProd k (Γ.graph.deleteEdges ((s(w, ·)) '' B)) n * c * (qNumber k q / qNumber k (n w)) *
        if n w = q then (singleVertex 0).surgerySum k else 0 := by
    rw [← sum_sine (Fintype.mem_piFinset.1 hn w) hq, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp := qNumber_ne_zero hp
    have hq := qNumber_ne_zero hq
    rw [show twist k 0 p = 1 by simp [twist], mul_comm (n w : ℤ)]
    field_simp
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun q hq ↦ h3 q hq _,
    sum_eq_single_of_mem (n w) (Fintype.mem_piFinset.1 hn w) fun q _ hq ↦ by simp [hq.symm],
    if_pos rfl, div_self hw, ← edgeProd_deleteEdges Γ.graph w hN n]
  have h4 : ∏ x ∈ N, qNumber k (n x * n w) / (qNumber k (n x) * qNumber k (n w)) =
      ∏ b ∈ N, edgeFactor k n s(w, b) := prod_congr rfl fun b _ ↦ by rw [Sym2.eq_swap]; rfl
  rw [h4]
  linear_combination (singleVertex 0).surgerySum k * vertexProd k Γ.weight n *
    edgeProd k (Γ.graph.deleteEdges ((s(w, ·)) '' B)) n * (∏ b ∈ N, edgeFactor k n s(w, b)) *
    twist_mul_neg (k := k) m (n w)

/-- The sum of one vertex of weight `0` is the product of those of the weights `1` and `-1`. -/
theorem surgerySum_zero (hk : 2 ≤ k) : (singleVertex 0).surgerySum k =
    (singleVertex 1).surgerySum k * (singleVertex (-1)).surgerySum k := by
  have h1 : 1 ∈ Icc 1 (k - 1) := mem_Icc.2 ⟨le_rfl, by omega⟩
  have h2 (n : ℕ) : qNumber k n ^ 2 * twist k 1 n * (singleVertex (-1)).surgerySum k =
      ∑ m ∈ Icc 1 (k - 1), qNumber k m * twist k (-1) m * (qNumber k (n * m) * qNumber k n) := by
    have h := sum_twist hk (.inr rfl) n 1
    simp only [mul_one, neg_neg, show twist k 1 1 = 1 by simp [twist]] at h
    trans qNumber k n * ((singleVertex (-1)).surgerySum k * (qNumber k n * twist k 1 n))
    · ring
    · rw [← h, mul_sum]
      exact sum_congr rfl fun m _ ↦ by rw [mul_comm (m : ℤ)]; ring
  have h3 (m) (hm : m ∈ Icc 1 (k - 1)) : ∑ n ∈ Icc 1 (k - 1), qNumber k (n * m) * qNumber k n =
      if m = 1 then (singleVertex 0).surgerySum k else 0 := by
    simpa using sum_sine hm h1
  rw [surgerySum_singleVertex 1, sum_mul, sum_congr rfl fun n _ ↦ h2 n, sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun m hm ↦ by rw [h3 m hm], sum_eq_single_of_mem 1 h1 fun m _ hm ↦ by simp [hm]]
  have h4 : qNumber k (1 : ℕ) = 1 := by
    rw [qNumber_eq, Nat.cast_one, div_self (quantumSine_one_ne_zero hk)]
  rw [if_pos rfl, h4]
  simp [twist]

end Checks.NeumannMoves

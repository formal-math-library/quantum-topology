/-
Subgroups keeping a subtree of a tree with finite edge stabilisers.
-/
import Canon.Lemmas.CubeComplex.Cubulation.Trees
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Canon.Lemmas.GroupTheory.QuasiconvexWalks

/-!
# Quasiconvexity from invariant subtrees

A finitely generated group acts on a tree with finite edge stabilisers.  A subgroup keeps a
subtree, cofinitely on its nodes and on the edges leaving it, and meets the stabiliser of each of
its nodes in finite index.  Then the subgroup is quasiconvex: the elements carrying a node of the
subtree into it are boundedly near the subgroup, and a path between two of them leaves them only
through the frontier of one edge leaving the subtree, a bounded set near one element of the
subgroup.

## Main result

* `CubeComplex.Filling.isQuasiconvex_of_invariant_subtree`.
-/

open MulAction SimpleGraph CubeComplex.WallFamily

namespace CubeComplex.Filling

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

/-- Finitely many elements carry one edge to another. -/
private theorem finite_setOf_smul_eq {a b c d : α}
    (h : ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite) :
    {g : G | g • a = c ∧ g • b = d}.Finite := by
  rcases Set.eq_empty_or_nonempty {g : G | g • a = c ∧ g • b = d} with he | ⟨g₀, h₀⟩
  · rw [he]
    exact Set.finite_empty
  refine (h.image (g₀ * ·)).subset fun g hg =>
    ⟨g₀⁻¹ * g, ⟨?_, ?_⟩, mul_inv_cancel_left _ _⟩
  · show (g₀⁻¹ * g) • a = a
    rw [mul_smul, hg.1, inv_smul_eq_iff, h₀.1]
  · show (g₀⁻¹ * g) • b = b
    rw [mul_smul, hg.2, inv_smul_eq_iff, h₀.2]

/-- **Subtrees give quasiconvex subgroups.**  A subgroup keeping a subtree of a tree with finite
edge stabilisers, cofinitely on its nodes and on the edges leaving it, is quasiconvex when it has
finite index in the stabilisers of those nodes. -/
theorem isQuasiconvex_of_invariant_subtree {S : Set G} (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hedge : ∀ a b, T.Adj a b →
      ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite)
    {H : Subgroup G} {U : Set α} (hconn : (T.induce U).Connected)
    (hU : ∀ h ∈ H, ∀ u ∈ U, h • u ∈ U)
    (hnodes : ∃ F : Set α, F.Finite ∧ ∀ u ∈ U, ∃ h ∈ H, h • u ∈ F)
    (hleave : ∃ B : Set (α × α), B.Finite ∧
      ∀ u ∈ U, ∀ w ∉ U, T.Adj u w → ∃ h ∈ H, (h • u, h • w) ∈ B)
    (hindex : ∀ u ∈ U, H.relIndex (stabilizer G u) ≠ 0) : H.IsQuasiconvex S := by
  classical
  obtain ⟨⟨o, ho⟩⟩ := hconn.nonempty
  obtain ⟨F, hF, hFU⟩ := hnodes
  obtain ⟨B, hB, hBU⟩ := hleave
  have hc := connected_mulCayley (S := S) hS
  -- elements carrying the base node into the subtree are in finitely many cosets
  let c : α → G := fun f => if h : ∃ g : G, g • o = f then h.choose else 1
  have hq : ∀ f, f ∈ U → Finite (stabilizer G f ⧸ H.subgroupOf (stabilizer G f)) := fun f hf =>
    Nat.finite_of_card_ne_zero (hindex f hf)
  let R : Set G := ⋃ f ∈ F, if hf : f ∈ U then
    haveI := hq f hf
    Set.range fun q : stabilizer G f ⧸ H.subgroupOf (stabilizer G f) => (q.out : G)⁻¹ * c f
    else ∅
  have hR : R.Finite := hF.biUnion fun f _ => by
    by_cases hf : f ∈ U
    · have := hq f hf
      simp only [dif_pos hf]
      exact Set.finite_range _
    · simp [hf]
  have hnear : ∀ g : G, g • o ∈ U → ∃ h ∈ H, h⁻¹ * g ∈ R := fun g hg => by
    obtain ⟨h, hh, hhF⟩ := hFU _ hg
    have hex : ∃ x : G, x • o = h • g • o := ⟨h * g, mul_smul h g o⟩
    have hcf : c (h • g • o) • o = h • g • o := by
      simp only [c, dif_pos hex]
      exact hex.choose_spec
    let s : stabilizer G (h • g • o) := ⟨c (h • g • o) * g⁻¹ * h⁻¹, by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul, hcf]⟩
    let q : stabilizer G (h • g • o) ⧸ H.subgroupOf (stabilizer G (h • g • o)) :=
      QuotientGroup.mk s
    have hqs : (q.out : G)⁻¹ * s ∈ H := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
      simpa [Subgroup.mem_subgroupOf] using this
    refine ⟨h⁻¹ * ((q.out : G)⁻¹ * s)⁻¹, H.mul_mem (H.inv_mem hh) (H.inv_mem hqs),
      Set.mem_iUnion₂.2 ⟨_, hhF, ?_⟩⟩
    rw [dif_pos (hU h hh _ hg)]
    refine ⟨q, ?_⟩
    simp [s, mul_assoc]
  -- frontiers of the edges leaving the subtree
  obtain ⟨E, hE, hEfr⟩ := exists_finite_frontier_edges (S := S) hadj hT hfin o
  let R' : Set G := ⋃ d ∈ {d ∈ E | T.Adj d.1 d.2}, ⋃ b ∈ B, {g | g • d.1 = b.1 ∧ g • d.2 = b.2}
  have hR' : R'.Finite := (hE.subset fun _ h => h.1).biUnion fun d hd =>
    hB.biUnion fun b _ => finite_setOf_smul_eq (hedge _ _ hd.2)
  obtain ⟨ρ, hρ⟩ := ((hR.union hR').image fun g => (mulCayley S).dist 1 g).bddAbove
  have hρ' : ∀ {g : G}, g ∈ R ∪ R' → (mulCayley S).dist 1 g ≤ ρ := fun hg =>
    hρ ⟨_, hg, rfl⟩
  have hdist : ∀ h g : G, (mulCayley S).dist g h = (mulCayley S).dist 1 (h⁻¹ * g) := fun h g => by
    rw [← dist_mulCayley_mul_left hS h⁻¹, inv_mul_cancel, SimpleGraph.dist_comm]
  refine Subgroup.isQuasiconvex_of_forall_slack hS (k := 3 * ρ + 2) fun a ha b hb t ht => ?_
  by_cases htU : t • o ∈ U
  · obtain ⟨h, hh, hhR⟩ := hnear t htU
    exact ⟨h, hh, (hdist h t).le.trans ((hρ' (Or.inl hhR)).trans (by omega))⟩
  -- the edge by which the image of `t` is seen from the subtree
  have hex : ∃ n, ∃ u ∈ U, T.dist u (t • o) = n := ⟨_, o, ho, rfl⟩
  obtain ⟨u, hu, hut⟩ := Nat.find_spec hex
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u (t • o)
  cases hp' : p with
  | nil => exact absurd hu htU
  | @cons _ w _ huw p' =>
    rw [hp', Walk.length_cons] at hp
    have hwt := dist_le p'
    have hwU : w ∉ U := fun hw => by
      have := Nat.find_le (h := hex) ⟨w, hw, rfl⟩
      omega
    -- the subtree is on the side of `u`
    have hside : ∀ z ∈ U, T.dist z u < T.dist z w := fun z hz => by
      by_contra hne
      obtain ⟨q⟩ := hconn ⟨u, hu⟩ ⟨z, hz⟩
      have huu : T.dist u u < T.dist u w := by
        rw [SimpleGraph.dist_self]
        exact hT.connected.pos_dist_of_ne huw.ne
      have hmem := (mem_support_of_sides hT huw (q.map (Embedding.induce U).toHom)
        fun h => hne (h.1 huu)).2
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := List.mem_map.1 (Walk.support_map _ _ ▸ hmem)
      exact hwU hy
    have htside : t ∉ edgeSide G T o u w := by
      simp only [edgeSide, Set.mem_ofPred_eq]
      rw [SimpleGraph.dist_comm (u := t • o), SimpleGraph.dist_comm (u := t • o)]
      omega
    -- geodesics from the ends to `t` pass the frontier of that edge
    have hcross : ∀ x ∈ H, ∃ y, (mulCayley S).dist x y + (mulCayley S).dist y t =
        (mulCayley S).dist x t ∧ y ∈ frontier (mulCayley S) (edgeSide G T o u w) := by
      intro x hx
      have hxs : x ∈ edgeSide G T o u w := hside _ (hU x hx o ho)
      obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist x t
      obtain ⟨i, hi, h₁, h₂⟩ : ∃ i, i < q.length ∧ q.getVert i ∈ edgeSide G T o u w ∧
          q.getVert (i + 1) ∉ edgeSide G T o u w := by
        by_contra hno
        push Not at hno
        have : ∀ i ≤ q.length, q.getVert i ∈ edgeSide G T o u w := fun i => by
          induction i with
          | zero => exact fun _ => by rwa [Walk.getVert_zero]
          | succ i ih => exact fun hi => hno i (by omega) (ih (by omega))
        exact htside (q.getVert_length ▸ this _ le_rfl)
      obtain ⟨h₃, h₄⟩ := q.dist_getVert_of_length_eq_dist hq hc hi.le
      exact ⟨_, by omega, _, q.adj_getVert_succ hi, fun h => h₂ (h.1 h₁)⟩
    obtain ⟨x, hax, hx⟩ := hcross a ha
    obtain ⟨y, hby, hy⟩ := hcross b hb
    obtain ⟨h, hh, hhB⟩ := hBU u hu w hwU huw
    have hR'mem : ∀ {z}, z ∈ frontier (mulCayley S) (edgeSide G T o u w) → h * z ∈ R ∪ R' :=
      fun {z} hz => Or.inr (Set.mem_iUnion₂.2 ⟨_, ⟨hEfr u w huw z hz, hadj _ _ _ huw⟩,
        Set.mem_iUnion₂.2 ⟨_, hhB, by simp [mul_smul], by simp [mul_smul]⟩⟩)
    have hxh : (mulCayley S).dist x h⁻¹ ≤ ρ := by
      rw [hdist, inv_inv]
      exact hρ' (hR'mem hx)
    have hyh : (mulCayley S).dist y h⁻¹ ≤ ρ := by
      rw [hdist, inv_inv]
      exact hρ' (hR'mem hy)
    refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
    have e₁ := hc.dist_triangle (u := a) (v := x) (w := b)
    have e₂ := hc.dist_triangle (u := x) (v := h⁻¹) (w := b)
    have e₃ := hc.dist_triangle (u := h⁻¹) (v := y) (w := b)
    have e₄ := hc.dist_triangle (u := t) (v := x) (w := h⁻¹)
    have e₅ := SimpleGraph.dist_comm (G := mulCayley S) (u := t) (v := x)
    have e₆ := SimpleGraph.dist_comm (G := mulCayley S) (u := y) (v := h⁻¹)
    have e₇ := SimpleGraph.dist_comm (G := mulCayley S) (u := y) (v := b)
    have e₈ := SimpleGraph.dist_comm (G := mulCayley S) (u := t) (v := b)
    omega

end CubeComplex.Filling

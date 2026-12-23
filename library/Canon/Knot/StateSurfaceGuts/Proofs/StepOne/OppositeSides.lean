/-
The two sides of a square between different blocks of the upper ball.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Clusters

/-!
# Squares between two blocks

Two edges of one white face and two edges of a white face in another block, joined in pairs in
the upper ball, leave the first block at one circle, and they do so on its two sides: one of
them by the far end of its band, the other at a corner.

## Main results

* `SkeinStructure.Guts.Clusters.false_of_exit_nodes`: two corners of one block at one circle do
  not both lead to one white face of another block.
* `SkeinStructure.Guts.Clusters.exists_edge_between`: so an edge of the first block runs from the
  circle at which one side leaves to the far circle of the other.
-/

open SimpleGraph

namespace SkeinStructure.Guts.Clusters

variable {α φ β γ N : Type*} {C : Clusters α φ β γ N}

/-- The graph of circles and blocks is a forest. -/
theorem isAcyclic_tree' : C.tree.IsAcyclic :=
  C.isAcyclic_tree

/-- Different edges of one white face end at different circles. -/
theorem next_ne_of_disc_eq {a b : α} (hd : C.disc a = C.disc b) (hne : a ≠ b) :
    C.next a ≠ C.next b := fun h =>
  hne (C.succ.injective (C.lo_inj (by rw [C.disc_succ, C.disc_succ, hd]) h))

/-- A walk avoids a block, or from its last edge in the block goes on avoiding it. -/
theorem avoids_or_exits {S : Set β} (K : β) : ∀ {x y : N} (p : (C.upper S).Walk x y),
    (∃ q : (C.upper (insert K S)).Walk x y, q.length ≤ p.length ∧ q.support ⊆ p.support) ∨
      ∃ (f : α) (z : N) (q : (C.upper (insert K S)).Walk z y),
        C.block f = K ∧ C.IsEnd f z ∧ (C.upper S).Reachable x z ∧
          q.length ≤ p.length ∧ q.support ⊆ p.support
  | x, _, .nil => Or.inl ⟨.nil, le_rfl, fun _ h => h⟩
  | x, y, .cons (v := z) h p => by
    obtain ⟨e, he, hx, hz, hends⟩ := exists_edge_of_adj h
    rcases avoids_or_exits K p with ⟨q, hq, hs⟩ | ⟨f, w, q, hf, hw, hr, hq, hs⟩
    · by_cases hK : C.block e = K
      · exact Or.inr ⟨e, z, q, hK, hz, h.reachable, by simp only [Walk.length_cons]; omega,
          fun v hv => by simp [hs hv]⟩
      · have hadj : (C.upper (insert K S)).Adj x z := by
          rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact adj_node_parent (by simp [hK, he])
          · exact (adj_node_parent (by simp [hK, he])).symm
        refine Or.inl ⟨.cons hadj q, by simp [hq], fun v hv => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hv ⊢
        exact hv.imp id (@hs v)
    · exact Or.inr ⟨f, w, q, hf, hw, h.reachable.trans hr, by simp only [Walk.length_cons]; omega,
        fun v hv => by simp [hs hv]⟩

/-- A walk from an end of an edge leaves its block at an edge with the same far circle, and goes
on avoiding the block. -/
theorem exists_exit {S : Set β} {K : β} {a : α} {x y : N} (ha : C.IsEnd a x)
    (hK : C.block a = K) (p : (C.upper S).Walk x y) :
    ∃ (f : α) (z : N) (q : (C.upper {K}).Walk z y), C.block f = K ∧
      C.IsEnd f z ∧ C.next f = C.next a ∧ q.length ≤ p.length ∧ q.support ⊆ p.support := by
  subst hK
  have hle : C.upper (insert (C.block a) S) ≤ C.upper {C.block a} :=
    upper_mono (by simp)
  rcases avoids_or_exits (C.block a) p with ⟨q, hq, hs⟩ | ⟨f, z, q, hf, hz, hr, hq, hs⟩
  · exact ⟨a, x, q.mapLe hle, rfl, ha, rfl, by simpa using hq, by simpa using hs⟩
  · exact ⟨f, z, q.mapLe hle, hf, hz, (next_eq_of_reachable hr hf.symm ha hz).symm,
      by simpa using hq, by simpa using hs⟩

/-- The circles at which two walks to one block leave another block are one circle. -/
theorem circ_eq_of_exits {K : β} {a b f g : α} {x y : N} (hab : C.block a = C.block b)
    (hK : C.block a ≠ K) (hf : C.block f = K) (hg : C.block g = K) (hx : C.IsEnd f x)
    (hy : C.IsEnd g y) (p : (C.upper {K}).Walk x (C.node a))
    (q : (C.upper {K}).Walk y (C.node b)) : C.circ x = C.circ y := by
  obtain ⟨s, hs⟩ := exists_treeWalk p
  obtain ⟨t, ht⟩ := exists_treeWalk q
  have ha : C.tree.Adj (Sum.inl (C.circ (C.node a))) (Sum.inr (C.block a)) :=
    IsEnd.tree_adj (Or.inl rfl)
  have hb : C.tree.Adj (Sum.inr (C.block a)) (Sum.inl (C.circ (C.node b))) := by
    rw [hab]
    exact (IsEnd.tree_adj (C := C) (a := b) (Or.inl rfl)).symm
  refine Sum.inl_injective (eq_of_walk_avoiding (isAcyclic_tree' (C := C)) (hx.tree_adj).symm
    (hf ▸ hg ▸ hy.tree_adj).symm (s.append (.cons ha (.cons hb t.reverse))) fun h => ?_)
  simp only [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_reverse,
    List.mem_cons, List.mem_reverse] at h
  rcases h with h | h | h | h
  · rcases hs _ h with ⟨z, -, e⟩ | ⟨V, hV, e⟩
    · exact Sum.inr_ne_inl e
    · exact hV (Sum.inr_injective e ▸ hf)
  · exact Sum.inr_ne_inl h
  · exact hK (Sum.inr_injective (h.symm.trans (congrArg Sum.inr hf)))
  · rcases ht _ h with ⟨z, -, e⟩ | ⟨V, hV, e⟩
    · exact Sum.inr_ne_inl e
    · exact hV (Sum.inr_injective e ▸ hf)

/-- A walk from a corner at the circle `c` to a node off it meets that circle for the last time
at an end of an edge, after which it avoids it. -/
theorem exists_last_hit {S : Set β} {c : γ} {x y : N} (p : (C.upper S).Walk x y)
    (hx : C.circ x = c) (hy : C.circ y ≠ c) :
    ∃ (e : α) (u w : N) (r : (C.upper S).Walk u y), C.block e ∉ S ∧ C.IsEnd e u ∧
      C.IsEnd e w ∧ C.circ w = c ∧ (C.upper S).Reachable x w ∧
        (∀ z ∈ r.support, C.circ z ≠ c) ∧ r.length < p.length := by
  obtain ⟨u, w, p₁, huw, p₂, h₁, hw, l₁, -⟩ := exists_first_hit p.reverse hy hx
  obtain ⟨e, he, heu, hew, -⟩ := exists_edge_of_adj huw
  exact ⟨e, u, w, p₁.reverse, he, heu, hew, hw, p₂.reachable.symm, by simpa using h₁,
    by simpa using l₁⟩

/-- The block by which a walk leaves a circle for good is joined in the forest to its last block,
off that circle. -/
theorem exists_branch {S : Set β} {c : γ} {e a : α} {u : N} (hu : C.IsEnd e u)
    (r : (C.upper S).Walk u (C.node a)) (hr : ∀ z ∈ r.support, C.circ z ≠ c) :
    ∃ w : C.tree.Walk (Sum.inr (C.block e)) (Sum.inr (C.block a)), Sum.inl c ∉ w.support := by
  obtain ⟨s, hs⟩ := exists_treeWalk r
  have ha : C.tree.Adj (Sum.inl (C.circ (C.node a))) (Sum.inr (C.block a)) :=
    IsEnd.tree_adj (Or.inl rfl)
  refine ⟨.cons hu.tree_adj.symm (s.concat ha), fun h => ?_⟩
  simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact Sum.inl_ne_inr h
  · rcases hs _ h with ⟨z, hz, e⟩ | ⟨V, -, e⟩
    · exact hr z hz (Sum.inl_injective e).symm
    · exact Sum.inl_ne_inr e
  · exact Sum.inl_ne_inr h

/-- Beside a circle, two corners joined to one node are joined to each other. -/
theorem reachable_beside_of_sameSide {S : Set β} {x y : N} {e f : α}
    (hx : C.SameSide S x (C.node e)) (hy : C.SameSide S y (C.node f))
    (hxe : C.circ x = C.lo e) (hyf : C.circ y = C.lo f) (hef : C.lo e = C.lo f)
    (hb : C.block e = C.block f) (he : C.block e ∉ S) :
    (C.beside S (C.circ x)).Reachable (Sum.inl x) (Sum.inl y) := by
  have h₁ := beside_adj (C := C) (S := S) he
  have h₂ := beside_adj (C := C) (S := S) (a := f) (hb ▸ he)
  have hxy : C.circ y = C.circ x := by rw [hxe, hyf, hef]
  rw [← hef, ← hb, ← hxe] at h₂
  rw [← hxe] at h₁
  exact hx.2.trans ((h₁.reachable.trans h₂.reachable.symm).trans (hxy ▸ hy.2).symm)

/-- Two corners of one block at one circle do not both lead, avoiding the block, to one white face
of another block. -/
theorem false_of_exit_nodes {a b : α} (hd : C.disc a = C.disc b) (hne : a ≠ b) :
    ∀ (n : ℕ) {K : β} {f g : α} (p : (C.upper {K}).Walk (C.node f) (C.node a))
      (q : (C.upper {K}).Walk (C.node g) (C.node b)), p.length + q.length ≤ n →
      C.block f = K → C.block g = K → C.lo f = C.lo g → C.block a ≠ K → False := by
  have hab : C.block a = C.block b := congrArg C.ball hd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K f g p q hn hf hg hlo hK
  have hsideK : C.nodeSide (C.node f) = C.nodeSide (C.node g) := by
    rw [C.nodeSide_node, C.nodeSide_node, hlo,
      show C.ball (C.disc f) = C.ball (C.disc g) from hf.trans hg.symm]
  -- two edges at the circle joined beside it would join the two corners
  have hsame : ∀ {e e' : α}, (C.upper {K}).Reachable (C.node f) (C.node e) →
      (C.upper {K}).Reachable (C.node g) (C.node e') → C.lo e = C.lo f → C.lo e' = C.lo f →
      C.block e = C.block e' → C.block e ≠ K → False := by
    intro e e' h h' he he' hee heK
    have hfc : C.circ (C.node f) = C.lo e := (C.circ_node' f).trans he.symm
    have hgc : C.circ (C.node g) = C.lo e' :=
      (C.circ_node' g).trans (hlo.symm.trans he'.symm)
    have hfg := reachable_beside_of_sameSide (S := {K})
      (sameSide_of_reachable h (hfc.trans (C.circ_node' e).symm))
      (sameSide_of_reachable h' (hgc.trans (C.circ_node' e').symm))
      hfc hgc (he.trans he'.symm) hee (by simpa using heK)
    rw [C.circ_node'] at hfg
    obtain rfl : f = g := eq_of_reachable_beside (hf.trans hg.symm)
      (by simp [hf]) hlo hfg
    exact next_ne_of_disc_eq hd hne
      (next_eq_of_reachable (p.reachable.symm.trans q.reachable) hab (Or.inl rfl) (Or.inl rfl))
  -- an edge ending at the circle on the far side is not also a corner there
  have hmixed : ∀ {e e' : α} {x y : N}, (C.upper {K}).Reachable x (C.node e) →
      (C.upper {K}).Reachable y (C.parent e') → C.circ x = C.lo f → C.circ y = C.lo f →
      C.nodeSide x = C.nodeSide y → C.lo e = C.lo f → C.next e' = C.lo f →
      C.block e = C.block e' → False := by
    intro e e' x y h h' hx hy hxy he he' hee
    have h₁ := (sameSide_of_reachable h (by rw [hx, C.circ_node', he])).1
    have h₂ := (sameSide_of_reachable h' (by rw [hy, C.circ_parent', he'])).1
    rw [C.nodeSide_node, he] at h₁
    rw [C.nodeSide_parent, show C.lo (C.succ e') = C.lo f from he',
      ← (show C.ball (C.disc e) = C.ball (C.disc e') from hee), ← h₁, ← hxy] at h₂
    simp at h₂
  by_cases ha : C.lo a = C.lo f <;> by_cases hb : C.lo b = C.lo f
  · exact hsame p.reachable q.reachable ha hb hab hK
  · obtain ⟨e, u, w, r, heS, hu, hw, hwc, hwr, hr, -⟩ := exists_last_hit q
      (by rw [C.circ_node', ← hlo]) (by rwa [C.circ_node'])
    obtain ⟨t, ht⟩ := exists_branch hu r hr
    have hblock : C.block e = C.block b := Sum.inr_injective (eq_of_walk_avoiding (isAcyclic_tree' (C := C))
      (hwc ▸ hw.tree_adj) (hab ▸ ha ▸ C.tree_adj_lo a) t ht)
    rcases hw with rfl | rfl
    · exact hsame p.reachable hwr ha (by rwa [← C.circ_node']) (hab.trans hblock.symm) hK
    · exact hmixed p.reachable hwr (C.circ_node' f) (by rw [C.circ_node', ← hlo]) hsideK ha
        (by rwa [← C.circ_parent']) (hab.trans hblock.symm)
  · obtain ⟨e, u, w, r, heS, hu, hw, hwc, hwr, hr, -⟩ := exists_last_hit p
      (C.circ_node' f) (by rwa [C.circ_node'])
    obtain ⟨t, ht⟩ := exists_branch hu r hr
    have hblock : C.block e = C.block a := Sum.inr_injective (eq_of_walk_avoiding (isAcyclic_tree' (C := C))
      (hwc ▸ hw.tree_adj) (hab.symm ▸ hb ▸ C.tree_adj_lo b) t ht)
    rcases hw with rfl | rfl
    · exact hsame hwr q.reachable (by rwa [← C.circ_node']) hb (hblock.trans hab) (hblock ▸ hK)
    · exact hmixed q.reachable hwr (by rw [C.circ_node', ← hlo]) (C.circ_node' f) hsideK.symm hb
        (by rwa [← C.circ_parent']) (hab.symm.trans hblock.symm)
  · obtain ⟨e, u, w, r, heS, hu, hw, hwc, hwr, hr, hl⟩ := exists_last_hit p
      (C.circ_node' f) (by rwa [C.circ_node'])
    obtain ⟨e', u', w', r', heS', hu', hw', hwc', hwr', hr', hl'⟩ := exists_last_hit q
      (by rw [C.circ_node', ← hlo]) (by rwa [C.circ_node'])
    obtain ⟨t, ht⟩ := exists_branch hu r hr
    obtain ⟨t', ht'⟩ := exists_branch hu' r' hr'
    have hee : C.block e = C.block e' := Sum.inr_injective (eq_of_walk_avoiding (isAcyclic_tree' (C := C))
      (hwc ▸ hw.tree_adj) (hwc' ▸ hw'.tree_adj) (t.append ((t'.copy rfl (by rw [hab])).reverse))
      (by simp only [Walk.mem_support_append_iff, Walk.support_reverse, Walk.support_copy,
            List.mem_reverse, not_or]; exact ⟨ht, ht'⟩))
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact hsame hwr hwr' (by rwa [← C.circ_node']) (by rwa [← C.circ_node']) hee
        (by simpa using heS)
    · exact hmixed hwr hwr' (C.circ_node' f) (by rw [C.circ_node', ← hlo]) hsideK
        (by rwa [← C.circ_node']) (by rwa [← C.circ_parent']) hee
    · exact hmixed hwr' hwr (by rw [C.circ_node', ← hlo]) (C.circ_node' f) hsideK.symm
        (by rwa [← C.circ_node']) (by rwa [← C.circ_parent']) hee.symm
    · rw [C.circ_parent'] at hwc hwc'
      by_cases he : C.block e = C.block a
      · exact next_ne_of_disc_eq hd hne
          ((next_eq_of_reachable r.reachable he hu (Or.inl rfl)).symm.trans
            ((hwc.trans hwc'.symm).trans
              (next_eq_of_reachable r'.reachable (hee.symm.trans (he.trans hab)) hu'
                (Or.inl rfl))))
      · obtain ⟨f₁, x, p', hf₁, hx, hnx, hpl, hps⟩ := exists_exit hu rfl r
        obtain ⟨g₁, y, q', hg₁, hy, hny, hql, hqs⟩ := exists_exit hu' hee.symm r'
        have hxy := circ_eq_of_exits hab (Ne.symm he) hf₁ hg₁ hx hy p' q'
        have hxne := hr x (hps p'.start_mem_support)
        have hyne := hr' y (hqs q'.start_mem_support)
        rcases hx with rfl | rfl
        · rcases hy with rfl | rfl
          · rw [C.circ_node', C.circ_node'] at hxy
            exact ih (p'.length + q'.length) (by omega) p' q' le_rfl hf₁ hg₁ hxy (Ne.symm he)
          · rw [C.circ_parent'] at hyne
            exact hyne (hny.trans hwc')
        · rw [C.circ_parent'] at hxne
          exact hxne (hnx.trans hwc)

/-- **A square between two blocks leaves a block on both sides of one circle**: for one of its
sides, the far circle of its edge is the corner of an edge of the same block that runs to the far
circle of the other side. -/
theorem exists_edge_between {a b a' b' : α} (hd : C.disc a = C.disc b) (hne : a ≠ b)
    (hd' : C.disc a' = C.disc b') (hne' : a' ≠ b') (hK : C.block a' ≠ C.block a)
    (ha : C.UpRel a a') (hb : C.UpRel b b') :
    ∃ g, C.block g = C.block a ∧
      (C.lo g = C.next a ∧ C.next g = C.next b ∨ C.lo g = C.next b ∧ C.next g = C.next a) := by
  have hab : C.block b = C.block a := congrArg C.ball hd.symm
  obtain ⟨p₀⟩ := ha
  obtain ⟨q₀⟩ := hb
  obtain ⟨f, x, p, hf, hx, hnf, -, -⟩ := exists_exit (Or.inl rfl) rfl p₀
  obtain ⟨g, y, q, hg, hy, hng, -, -⟩ := exists_exit (Or.inl rfl) hab q₀
  have hxy := circ_eq_of_exits (congrArg C.ball hd') hK hf hg hx hy p q
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [C.circ_node', C.circ_parent'] at hxy
  · exact (false_of_exit_nodes hd' hne' _ p q le_rfl hf hg hxy hK).elim
  · exact ⟨f, hf, Or.inr ⟨hxy.trans hng, hnf⟩⟩
  · exact ⟨g, hg, Or.inl ⟨hxy.symm.trans hnf, hng⟩⟩
  · exact absurd ((hnf.symm.trans hxy).trans hng) (next_ne_of_disc_eq hd hne)

end SkeinStructure.Guts.Clusters

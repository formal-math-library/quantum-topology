/-
Short moves of colour walks.
-/
import Canon.Lemmas.CubeComplex.ExactCover.Basic
import Canon.Lemmas.CubeComplex.ExactCover.Colouring
import Canon.Lemmas.CubeComplex.Filling.PrepareCores

/-!
# Hyperplanes that stay near one another

Two hyperplanes cutting a convex set `C` are near when they have edges in `C` close together.
Hyperplanes that separate two vertices and are pairwise near are boundedly many, and so a colour
walk whose coloured hyperplanes are pairwise near whenever they are within reach moves a bounded
way. A convex set that overlaps `C` boundedly cuts, along with `C`, only hyperplanes near one
another.

## Main results

* `CubeComplex.HalfspaceSystem.card_le_of_nearIn`: boundedly many.
* `CubeComplex.HalfspaceSystem.dist_colourWalk_le`: the walk moves a bounded way.
* `CubeComplex.HalfspaceSystem.nearIn_of_cuts_both`: bounded overlaps give nearness.
-/

open scoped Classical

namespace CubeComplex.HalfspaceSystem

variable {V P κ : Type*} (X : HalfspaceSystem V P)

/-- Two hyperplanes have edges in `C` at most `n` apart. -/
def NearIn (C : Set V) (n : ℕ) (p q : P) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, (∃ w ∈ C, X.Step x p w) ∧ (∃ w ∈ C, X.Step y q w) ∧ X.graph.dist x y ≤ n

variable {X} {C : Set V}

/-- A hyperplane separating two vertices of a convex set has an edge in it between them. -/
theorem exists_edge_between (hC : X.IsConvex C) {v w : V} (hv : v ∈ C) (hw : w ∈ C) {p : P}
    (hp : X.side p v ≠ X.side p w) :
    ∃ x ∈ C, (∃ y ∈ C, X.Step x p y) ∧ X.Between v x w := by
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := X) v w
  obtain ⟨m, m', rfl⟩ := List.append_of_mem (hl.mem_of_side_ne hp)
  obtain ⟨x, hm, hm'⟩ := hl.split
  have hbet := between_of_isPath hm hm' hnd
  cases hm' with
  | @cons _ y _ _ _ hs hrest =>
    have hx := hC v hv w hw x hbet
    exact ⟨x, hx, ⟨y, hC.mem_of_step hx ⟨v, hv, w, hw, hp⟩ hs, hs⟩, hbet⟩

theorem NearIn.mono {n m : ℕ} (h : n ≤ m) {p q : P} (hpq : X.NearIn C n p q) :
    X.NearIn C m p q :=
  let ⟨x, hx, y, hy, hp, hq, hd⟩ := hpq
  ⟨x, hx, y, hy, hp, hq, hd.trans h⟩

theorem NearIn.symm {n : ℕ} {p q : P} (h : X.NearIn C n p q) : X.NearIn C n q p :=
  let ⟨x, hx, y, hy, hp, hq, hd⟩ := h
  ⟨y, hy, x, hx, hq, hp, by rwa [SimpleGraph.dist_comm]⟩

/-- Hyperplanes separating two vertices of `C` are near as far as the vertices are. -/
theorem nearIn_of_separates (hC : X.IsConvex C) {v w : V} (hv : v ∈ C) (hw : w ∈ C) {p q : P}
    (hp : X.side p v ≠ X.side p w) (hq : X.side q v ≠ X.side q w) :
    X.NearIn C (X.graph.dist v w) p q := by
  obtain ⟨x, hx, hxp, hxb⟩ := exists_edge_between hC hv hw hp
  obtain ⟨y, hy, hyq, hyb⟩ := exists_edge_between hC hv hw hq
  refine ⟨x, hx, y, hy, hxp, hyq, ?_⟩
  rw [dist_eq_ncard, dist_eq_ncard]
  refine Set.ncard_le_ncard (fun r hr hr' => hr ?_) (X.finite_separating v w)
  rw [hxb r hr', hyb r hr']

/-- Pairwise near hyperplanes separating two vertices are boundedly many. -/
theorem card_le_of_nearIn {K D : ℕ}
    (hD : ∀ s : Finset P, (s : Set P).Pairwise X.Crosses → s.card ≤ D) {v w : V} {T : Finset P}
    (hT : ∀ p ∈ T, X.side p v ≠ X.side p w) (hnear : ∀ p ∈ T, ∀ q ∈ T, X.NearIn C K p q) :
    T.card ≤ (K + 2) * D := by
  let lt : P → P → Prop := fun p q => p ≠ q ∧ ∀ x, X.side p x = X.side p v → X.side q x = X.side q v
  have hasymm : ∀ {p q}, p ∈ T → lt p q → ¬lt q p := fun {p q} hp h h' =>
    h.1 (eq_of_side_ne_iff (hT p hp) fun x => ⟨h.2 x, h'.2 x⟩)
  have htrans : ∀ {p q r}, p ∈ T → lt p q → lt q r → lt p r := fun {p q r} hp h h' =>
    ⟨fun e => hasymm hp h (e ▸ h'), fun x hx => h'.2 x (h.2 x hx)⟩
  -- a hyperplane strictly between two others separates their edges
  have hbetween : ∀ p ∈ T, ∀ q ∈ T,
      (T.filter fun j => lt p j ∧ lt j q).card ≤ K := by
    intro p hp q hq
    obtain ⟨x, -, y, -, ⟨x', -, hx⟩, ⟨y', -, hy⟩, hxy⟩ := hnear p hp q hq
    rw [dist_eq_ncard, Set.ncard_eq_toFinset_card _ (X.finite_separating x y)] at hxy
    refine (Finset.card_le_card fun j hj => ?_).trans hxy
    obtain ⟨hjT, hpj, hjq⟩ := Finset.mem_filter.1 hj
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have h1 : X.side j x = X.side j v := by
      by_cases e : X.side p x = X.side p v
      · exact hpj.2 x e
      · rw [hx.side_eq hpj.1.symm]
        refine hpj.2 x' ?_
        have := hx.side_ne
        revert this e
        cases X.side p x <;> cases X.side p x' <;> cases X.side p v <;> simp
    have h2 : X.side j y ≠ X.side j v := by
      intro e
      have hy1 := hjq.2 y e
      have hy2 := hjq.2 y' ((hy.side_eq hjq.1).symm.trans e)
      exact hy.side_ne (hy1.trans hy2.symm)
    exact fun e => h2 (e.symm.trans h1)
  let depth : P → ℕ := fun q => if ∃ p ∈ T, lt p q then
    1 + (T.filter fun p => lt p q).sup (fun p => (T.filter fun j => lt p j ∧ lt j q).card)
    else 0
  have hdepth : ∀ q ∈ T, depth q ≤ K + 1 := by
    intro q hq
    simp only [depth]
    split_ifs
    · have : (T.filter fun p => lt p q).sup
          (fun p => (T.filter fun j => lt p j ∧ lt j q).card) ≤ K :=
        Finset.sup_le fun p hp => hbetween p (Finset.mem_filter.1 hp).1 q hq
      omega
    · omega
  have hmono : ∀ q ∈ T, ∀ r ∈ T, lt q r → depth q < depth r := by
    intro q hq r hr hqr
    simp only [depth, if_pos (⟨q, hq, hqr⟩ : ∃ p ∈ T, lt p r)]
    split_ifs with h
    · obtain ⟨p₀, hp₀, hp₀q⟩ := h
      obtain ⟨p, hp, hps⟩ := Finset.exists_mem_eq_sup (T.filter fun p => lt p q)
        ⟨p₀, Finset.mem_filter.2 ⟨hp₀, hp₀q⟩⟩
        (fun p => (T.filter fun j => lt p j ∧ lt j q).card)
      obtain ⟨hpT, hpq⟩ := Finset.mem_filter.1 hp
      rw [hps, Nat.add_lt_add_iff_left]
      refine lt_of_lt_of_le (Finset.card_lt_card ?_)
        (Finset.le_sup (f := fun p => (T.filter fun j => lt p j ∧ lt j r).card)
          (Finset.mem_filter.2 ⟨hpT, htrans hpT hpq hqr⟩))
      refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨q, ?_, ?_⟩
      · obtain ⟨hjT, hpj, hjq⟩ := Finset.mem_filter.1 hj
        exact Finset.mem_filter.2 ⟨hjT, hpj, htrans hjT hjq hqr⟩
      · exact Finset.mem_filter.2 ⟨hq, hpq, hqr⟩
      · exact fun hqm => (Finset.mem_filter.1 hqm).2.2.1 rfl
    · omega
  calc T.card ≤ ((Finset.range (K + 2)).biUnion fun n => T.filter fun q => depth q = n).card :=
        Finset.card_le_card fun q hq => Finset.mem_biUnion.2
          ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le (hdepth q hq)),
            Finset.mem_filter.2 ⟨hq, rfl⟩⟩
    _ ≤ ∑ n ∈ Finset.range (K + 2), (T.filter fun q => depth q = n).card := Finset.card_biUnion_le
    _ ≤ (Finset.range (K + 2)).card • D := by
        refine Finset.sum_le_card_nsmul _ _ _ fun n _ => hD _ fun p hp q hq hpq => ?_
        obtain ⟨hpT, hpn⟩ := Finset.mem_filter.1 hp
        obtain ⟨hqT, hqn⟩ := Finset.mem_filter.1 hq
        have h1 : ¬lt p q := fun h => (hmono p hpT q hqT h).ne (hpn.trans hqn.symm)
        have h2 : ¬lt q p := fun h => (hmono q hqT p hpT h).ne (hqn.trans hpn.symm)
        simp only [lt, not_and, not_forall] at h1 h2
        obtain ⟨x, hxp, hxq⟩ := h1 hpq
        obtain ⟨y, hyq, hyp⟩ := h2 (Ne.symm hpq)
        intro a b
        by_cases ha : a = X.side p v
        · by_cases hb : b = X.side q v
          · exact ⟨v, ha.symm, hb.symm⟩
          · refine ⟨x, hxp.trans ha.symm, ?_⟩
            revert hxq hb
            cases X.side q x <;> cases X.side q v <;> cases b <;> simp
        · by_cases hb : b = X.side q v
          · refine ⟨y, ?_, hyq.trans hb.symm⟩
            revert hyp ha
            cases X.side p y <;> cases X.side p v <;> cases a <;> simp
          · refine ⟨w, ?_, ?_⟩
            · have := hT p hpT
              revert this ha
              cases X.side p w <;> cases X.side p v <;> cases a <;> simp
            · have := hT q hqT
              revert this hb
              cases X.side q w <;> cases X.side q v <;> cases b <;> simp
    _ = (K + 2) * D := by simp

/-- A walk by colours that are, within reach, carried by near hyperplanes only moves a bounded
way. -/
theorem dist_colourWalk_le [Nonempty V] (hC : X.IsConvex C) {col : P → Option κ} {K D : ℕ}
    (hD : ∀ s : Finset P, (s : Set P).Pairwise X.Crosses → s.card ≤ D) {Y : Set (Option κ)}
    (hY : ∀ p q, X.CutsSet C p → X.CutsSet C q → col p ∈ Y → col q ∈ Y →
      X.NearIn C ((K + 2) * D + 1) p q → X.NearIn C K p q)
    {l : List P} (hl : ∀ p ∈ l, col p = none ∨ col p ∈ Y) {x : V} (hx : x ∈ C) :
    X.graph.dist x (X.colourWalk C col l x) ≤ (K + 2) * D := by
  suffices key : ∀ (l : List P), (∀ p ∈ l, col p = none ∨ col p ∈ Y) → ∀ a ∈ C,
      (∀ r, X.side r x ≠ X.side r a → col r ∈ Y) → X.graph.dist x a ≤ (K + 2) * D →
      X.graph.dist x (X.colourWalk C col l a) ≤ (K + 2) * D from
    key l hl x hx (fun r hr => absurd rfl hr) (by simp)
  intro l
  induction l with
  | nil => exact fun _ a _ _ h => h
  | cons p l ih =>
    intro hl a ha hsep hdist
    rw [colourWalk_cons]
    set b := X.colourMove C col p a with hb
    have hsep' : ∀ r, X.side r x ≠ X.side r b → col r ∈ Y := by
      intro r hr
      by_cases hra : X.side r x = X.side r a
      swap
      · exact hsep r hra
      rcases colourMove_cases (X := X) (C := C) (col := col) p a with
        h | ⟨q, -, -, hp, hq, hqp⟩
      · rw [hb, h] at hr
        exact absurd hra hr
      · obtain rfl := (hq r).1 fun e => hr (hra.trans e)
        exact hqp ▸ (hl p List.mem_cons_self).resolve_left hp
    have hstep : X.graph.dist a b ≤ 1 := by
      rcases colourMove_cases (X := X) (C := C) (col := col) p a with
        h | ⟨q, -, -, -, hq, -⟩
      · rw [hb, h]
        simp
      · exact (SimpleGraph.dist_eq_one_iff_adj.2
          (⟨q, hq⟩ : X.graph.Adj a (X.colourMove C col p a))).le
    have hbC : b ∈ C := colourMove_mem ha
    refine ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) b hbC hsep' ?_
    have h1 := (connected_graph (X := X)).dist_triangle (u := x) (v := a) (w := b)
    have hreach : X.graph.dist x b ≤ (K + 2) * D + 1 := by omega
    rw [dist_eq_ncard, Set.ncard_eq_toFinset_card _ (X.finite_separating x b)]
    refine card_le_of_nearIn (C := C) hD (v := x) (w := b) (fun r hr => by simpa using hr) fun r hr s hs => ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hr hs
    exact hY r s ⟨x, hx, b, hbC, hr⟩ ⟨x, hx, b, hbC, hs⟩ (hsep' r hr) (hsep' s hs)
      ((nearIn_of_separates hC hx hbC hr hs).mono hreach)

/-- When points of `C` near a convex set `B` are boundedly apart, the hyperplanes cutting both
sets have edges in `C` boundedly apart. -/
theorem nearIn_of_cuts_both [Nonempty V] {δ L : ℕ}
    (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)
    (hC : X.IsConvex C) (hne : C.Nonempty) {B : Set V} (hB : X.IsConvex B)
    (hL : ∀ u ∈ C, ∀ u' ∈ C, (∃ v ∈ B, X.graph.dist u v ≤ 2 * δ) →
      (∃ v ∈ B, X.graph.dist u' v ≤ 2 * δ) → X.graph.dist u u' ≤ L) {p q : P}
    (hpC : X.CutsSet C p) (hpB : X.CutsSet B p) (hqC : X.CutsSet C q) (hqB : X.CutsSet B q) :
    X.NearIn C (4 * (δ + L)) p q := by
  have hbd : ∀ {v w g g'}, v ∈ B → w ∈ B → X.IsGate C v g → X.IsGate C w g' →
      X.graph.dist g g' ≤ δ + L := by
    intro v w g g' hv hw hg hg'
    by_cases h : δ < X.graph.dist g g'
    · exact (hL g hg.1 g' hg'.1 (hg.exists_dist_le hδ hB hv hw hg' h)
        (hg'.exists_dist_le hδ hB hw hv hg (by rwa [SimpleGraph.dist_comm]))).trans
        (Nat.le_add_left _ _)
    · omega
  obtain ⟨v₀, hv₀, w₀, hw₀, hne₀⟩ := hpB
  obtain ⟨g₀, hg₀⟩ := hC.exists_isGate hne v₀
  have hedge : ∀ {r}, X.CutsSet C r → X.CutsSet B r →
      ∃ x ∈ C, (∃ y ∈ C, X.Step x r y) ∧ X.graph.dist g₀ x ≤ (δ + L) + (δ + L) := by
    rintro r ⟨c, hc, c', hc', hcc⟩ ⟨v, hv, w, hw, hvw⟩
    obtain ⟨g, hg⟩ := hC.exists_isGate hne v
    obtain ⟨g', hg'⟩ := hC.exists_isGate hne w
    have hgr : X.side r g ≠ X.side r g' := by
      intro e
      refine hvw ?_
      have h1 : X.side r v = X.side r g := by_contra fun h => hcc <| by
        rw [hg.2 r h c hc, hg.2 r h c' hc']
      have h2 : X.side r w = X.side r g' := by_contra fun h => hcc <| by
        rw [hg'.2 r h c hc, hg'.2 r h c' hc']
      rw [h1, h2, e]
    obtain ⟨x, hx, hxe, hxb⟩ := exists_edge_between hC hg.1 hg'.1 hgr
    refine ⟨x, hx, hxe, ?_⟩
    have h1 := hbd hv₀ hv hg₀ hg
    have h2 := hbd hv hw hg hg'
    have h3 := hxb.dist_add
    have h4 := (connected_graph (X := X)).dist_triangle (u := g₀) (v := g) (w := x)
    omega
  obtain ⟨x, hx, hxe, hdx⟩ := hedge hpC ⟨v₀, hv₀, w₀, hw₀, hne₀⟩
  obtain ⟨y, hy, hye, hdy⟩ := hedge hqC hqB
  refine ⟨x, hx, y, hy, hxe, hye, ?_⟩
  have hgx : X.graph.dist g₀ x ≤ δ + L + (δ + L) := hdx
  have := (connected_graph (X := X)).dist_triangle (u := x) (v := g₀) (w := y)
  rw [X.graph.dist_comm (u := x) (v := g₀)] at this
  omega

end CubeComplex.HalfspaceSystem

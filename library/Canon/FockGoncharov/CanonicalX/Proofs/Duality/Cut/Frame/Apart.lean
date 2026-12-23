import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Component

/-!
# The edges of the trees and of the fixed components

The edges of a tree of a band chart are those that free turns reach from its root, so two trees
that meet are one. A fixed component has no free turn, and a loop belongs to the fixed component
of its stem.

## Main definitions

* `Reach`: the edges reached from an edge by free turns in either direction.

## Main results

* `mem_edges_iff_reach`, `Reach.below`: the edges of a tree.
* `FixedComponent.not_turn`: a fixed component has no free turn.
* `not_reach_stem`, `FixedComponent.loop_mem`: the stem of a loop.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

/-- The edges that free turns reach from `d` in either direction. -/
def Reach (Γ : TrivalentRibbonGraph E) (B : Set E) (d : E × Bool) (e : E) : Prop :=
  ∃ x : E × Bool, x.1 = e ∧ (Below Γ B d x ∨ Below Γ B (otherEnd d) x)

variable {B : Finset E} {d : E × Bool}

/-- A free turn from a reached edge leads to a reached edge. -/
theorem Reach.step {u v : E × Bool} (h : Reach Γ B d u.1) (hv : IsTreeEdge Γ B v.1)
    (ht : v = Γ.left u ∨ v = Γ.right u) : Reach Γ B d v.1 := by
  obtain ⟨x, hx, hr⟩ := h
  have hs : IsTreeEdge Γ B v.1 ∧ (v = Γ.left u ∨ v = Γ.right u) := ⟨hv, ht⟩
  rcases Reversal.eq_or_eq_otherEnd hx with rfl | rfl
  · exact ⟨v, rfl, hr.imp (fun h => h.tail hs) fun h => h.tail hs⟩
  -- the turn leaves the head of `u`, where the walk came from
  suffices ∀ r : E × Bool, Below Γ B r (otherEnd u) →
      Below Γ B (otherEnd r) v ∨
        ∃ x : E × Bool, x.1 = v.1 ∧ Below Γ B r x by
    rcases hr with h | h <;> rcases this _ h with h' | ⟨x, hx, h'⟩
    · exact ⟨v, rfl, Or.inr h'⟩
    · exact ⟨x, hx, Or.inl h'⟩
    · exact ⟨v, rfl, Or.inl (by rwa [otherEnd_otherEnd_eq] at h')⟩
    · exact ⟨x, hx, Or.inr h'⟩
  intro r hru
  rcases Relation.ReflTransGen.cases_tail hru with e | ⟨q, hq, hqu⟩
  · left
    rw [← e, otherEnd_otherEnd_eq]
    exact Relation.ReflTransGen.single hs
  right
  obtain ⟨s₁, n₁⟩ := sameVertex_of_turn hqu.2
  obtain ⟨s₂, -⟩ := sameVertex_of_turn hs.2
  by_cases hv : v = otherEnd q
  · exact ⟨q, by rw [hv]; rfl, hq⟩
  · exact ⟨v, rfl, hq.tail ⟨hs.1, turn_of_sameVertex (s₁.trans s₂) hv⟩⟩

/-- What free turns reach from a reached edge is reached. -/
theorem Reach.below {a b : E × Bool} (h : Reach Γ B d a.1) (hab : Below Γ B a b) :
    Reach Γ B d b.1 := by
  induction hab with
  | refl => exact h
  | tail _ hs ih => exact Reach.step ih hs.1 hs.2

/-- **The edges of a tree.** -/
theorem mem_edges_iff_reach {c : Tree E} (hl : c.left.Hangs Γ c.root)
    (hr : c.right.Hangs Γ (otherEnd c.root)) (hpl : ∀ e ∈ c.left.stems, IsTreeEdge Γ B e)
    (hpr : ∀ e ∈ c.right.stems, IsTreeEdge Γ B e) (hml : ∀ e ∈ c.left.leafEdges, e ∈ B)
    (hmr : ∀ e ∈ c.right.leafEdges, e ∈ B) (k : E) :
    k ∈ c.edges ↔ Reach Γ B c.root k := by
  obtain ⟨⟨e, i⟩, u, u'⟩ := c
  have nfree : ∀ k ∈ B, ¬ IsTreeEdge Γ B k := fun k hk h => h.2 (Finset.mem_coe.2 hk)
  simp only [Tree.edges, List.mem_cons, List.mem_append]
  constructor
  · rintro (rfl | hk | hk)
    · exact ⟨(k, i), rfl, Or.inl Relation.ReflTransGen.refl⟩
    · obtain ⟨z, x, hz, hzf, h, hx⟩ := hl.exists_below hpl hk
      exact ⟨x, hx, Or.inl (Relation.ReflTransGen.head ⟨hzf, hz⟩ h)⟩
    · obtain ⟨z, x, hz, hzf, h, hx⟩ := hr.exists_below hpr hk
      exact ⟨x, hx, Or.inr (Relation.ReflTransGen.head ⟨hzf, hz⟩ h)⟩
  · rintro ⟨x, rfl, h | h⟩
    · exact (hl.mem_of_below (fun k hk => nfree k (hml k hk)) h).imp
        (fun e => by rw [e]) Or.inl
    · exact (hr.mem_of_below (fun k hk => nfree k (hmr k hk)) h).imp
        (fun e => by rw [e]; rfl) Or.inr

/-- The stems of the two branches at an edge are apart. -/
theorem nodup_edges {c : Tree E} (hc : IsBandChart Γ B) (he : IsTreeEdge Γ B c.root.1)
    (hl : c.left.Hangs Γ c.root) (hr : c.right.Hangs Γ (otherEnd c.root))
    (hpl : ∀ e ∈ c.left.stems, IsTreeEdge Γ B e) (hpr : ∀ e ∈ c.right.stems, IsTreeEdge Γ B e)
    (hsl : Branch.Simple c.root c.left) (hsr : Branch.Simple (otherEnd c.root) c.right) :
    c.edges.Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_append.2
    ⟨(List.nodup_cons.1 hsl.1).2, (List.nodup_cons.1 hsr.1).2, fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.1 h with h | h
    exacts [(List.nodup_cons.1 hsl.1).1 h, (List.nodup_cons.1 hsr.1).1 h]
  · obtain ⟨z₁, x, hz₁, hz₁f, hx', rfl⟩ := hl.exists_below hpl ha
    obtain ⟨z₂, y, hz₂, hz₂f, hy', rfl⟩ := hr.exists_below hpr hb
    have hx : Below Γ B c.root x := Relation.ReflTransGen.head ⟨hz₁f, hz₁⟩ hx'
    have hy : Below Γ B (otherEnd c.root) y := Relation.ReflTransGen.head ⟨hz₂f, hz₂⟩ hy'
    obtain ⟨h, hh⟩ := hc.exists_height
    intro hxy
    rcases Reversal.eq_or_eq_otherEnd hxy with rfl | rfl
    · -- the way back would return along the first edge
      have hback := Below.reverse hy he
      rw [otherEnd_otherEnd_eq] at hback
      refine not_below_otherEnd hh (d := otherEnd x) (Below.free (x := x) hx he) ?_
      rw [otherEnd_otherEnd_eq]
      exact hback.trans hx
    · have hback := Below.reverse hy he
      rw [otherEnd_otherEnd_eq] at hback
      have h1 := hh _ _ he hz₁f hz₁
      have h2 := Below.height_le hh (hx'.trans hback) hz₁f
      omega

variable [DecidableEq E] {Nonneg : (E → ℤ) → Prop} {C : Set E}

omit [DecidableEq E] in
/-- The edges of the bands of the list. -/
theorem mem_of_mem_bands (hoff : ∀ e, IsOffBands L e ↔ e ∉ B) {p : E × E} (hp : p ∈ L) :
    p.1 ∈ B ∧ p.2 ∈ B :=
  ⟨by_contra fun h => ((hoff p.1).2 h p hp).1 rfl, by_contra fun h => ((hoff p.2).2 h p hp).2 rfl⟩

/-- **An edge in a fixed component has no free turn.** -/
theorem FixedComponent.not_turn (hc : IsBandChart Γ B) (hoff : ∀ e, IsOffBands L e ↔ e ∉ B)
    (hC : FixedComponent Γ L Nonneg C) {x z : E × Bool} (hx : x.1 ∈ C)
    (hxf : IsTreeEdge Γ B x.1) (hzf : IsTreeEdge Γ B z.1) :
    ¬ (z = Γ.left x ∨ z = Γ.right x) := by
  intro hxz
  have head : ∀ {d : E × Bool} {t : Branch E}, t.Hangs Γ d → x = d → z.1 ∈ t.stems ∨
      ∃ e ∈ t.leafEdges, IsTreeEdge Γ B e := by
    rintro d t ht rfl
    by_cases hl : ∀ e ∈ t.leafEdges, ¬ IsTreeEdge Γ B e
    · refine Or.inl ((ht.mem_of_below hl
        (Relation.ReflTransGen.single ⟨hzf, hxz⟩)).resolve_left fun e => ?_)
      obtain ⟨h, hh⟩ := hc.exists_height
      exact lt_irrefl (h z) (e.symm ▸ hh x z hxf hzf hxz :)
    · push Not at hl
      exact Or.inr hl
  have ploop : ∀ {d y : E × Bool}, (Branch.loop y).Hangs Γ d → ¬ IsTreeEdge Γ B y.1 :=
    fun ht h => h.1 ((Reversal.isLoop_iff_rot Γ _).2 (Or.inl ht.2.1))
  cases hC with
  | @hole d y a b h _ _ ht hLab ht' _ _ =>
    rcases hx with hx | hx
    · rcases Reversal.eq_or_eq_otherEnd hx with e | e
      · rcases head ht e with h | ⟨e, he, hf⟩
        · simp [Branch.stems] at h
        · have hmem : ∀ k, (b.1 = k ∨ a.1 = k) → k ∈ B := fun k hk => by
            by_contra hk'
            obtain ⟨h1, h2⟩ := (hoff k).2 hk' (b.1, a.1) hLab
            exact hk.elim (fun h => h1 h.symm) fun h => h2 h.symm
          simp only [Branch.leafEdges, List.mem_cons, List.not_mem_nil, or_false] at he
          exact hf.2 (hmem e (he.symm.imp Eq.symm Eq.symm))
      · rcases head ht' e with h | ⟨e, he, hf⟩
        · simp [Branch.stems] at h
        · simp only [Branch.leafEdges, List.mem_singleton] at he
          exact ploop ht' (he ▸ hf)
    · simp only [Set.mem_singleton_iff] at hx
      exact ploop ht' (hx ▸ hxf)
  | @pants d y y' _ _ _ ht ht' _ _ _ =>
    rcases hx with hx | hx | hx
    · rcases Reversal.eq_or_eq_otherEnd hx with e | e
      · rcases head ht e with h | ⟨e, he, hf⟩
        · simp [Branch.stems] at h
        · simp only [Branch.leafEdges, List.mem_singleton] at he
          exact ploop ht (he ▸ hf)
      · rcases head ht' e with h | ⟨e, he, hf⟩
        · simp [Branch.stems] at h
        · simp only [Branch.leafEdges, List.mem_singleton] at he
          exact ploop ht' (he ▸ hf)
    · exact ploop ht (hx ▸ hxf)
    · simp only [Set.mem_singleton_iff] at hx
      exact ploop ht' (hx ▸ hxf)

/-- The stem of a loop is free. -/
theorem IsBandChart.isTreeEdge_stem (hc : IsBandChart Γ B) {y : E × Bool}
    (hy : Γ.rot y = otherEnd y) : IsTreeEdge Γ B (Γ.rot (otherEnd y)).1 := by
  have hl : Γ.IsLoop y.1 := (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy)
  set x := Γ.rot (otherEnd y)
  have hs : SameVertex Γ y x := Or.inr (Or.inr (by rw [hy]))
  have h3 : Γ.rot x = y := by
    show Γ.rot (Γ.rot (otherEnd y)) = y
    rw [← hy, Γ.rot_rot_rot]
  refine ⟨fun hxl => ?_, fun hxB => ?_⟩
  · rcases (Reversal.isLoop_iff_rot Γ x).1 hxl with e | e
    · exact Γ.rot_ne (otherEnd y) <| by
        show x = otherEnd y
        rw [← otherEnd_otherEnd_eq x, ← e, h3]
    · have e' := otherEnd.injective (Γ.rot.injective (e.trans rfl : _ = Γ.rot (otherEnd y)))
      exact Γ.rot_ne x (by rw [h3, e'])
  · obtain ⟨f, hf, hff⟩ := hc.exists_free hxB
    rcases hf with rfl | rfl | rfl
    · exact hff.2 hxB
    · exact hff.1 (by rw [h3]; exact hl)
    · exact hff.1 (by rw [h3, hy]; exact hl)

variable {y : E × Bool} (hy : Γ.rot y = otherEnd y)

include hy

/-- **A tree with band leaves has no loop next to it.** -/
theorem not_reach_stem (hc : IsBandChart Γ B) (hoff : ∀ e, IsOffBands L e ↔ e ∉ B) {c : Tree E}
    (hroot : IsTreeEdge Γ B c.root.1) (hl' : c.left.Hangs Γ c.root)
    (hr' : c.right.Hangs Γ (otherEnd c.root)) (hbl : c.left.OnBands L) (hbr : c.right.OnBands L)
    (hreach : ∀ e, e ∈ c.edges ↔ Reach Γ B c.root e) :
    (Γ.rot (otherEnd y)).1 ∉ c.edges := by
  intro hxc
  have hl : Γ.IsLoop y.1 := (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy)
  have hyB : ∀ {k : E}, k = y.1 → k ∉ B := fun h hk => hc.not_isLoop hk (h ▸ hl)
  have band_mem := fun {p : E × E} (hp : p ∈ L) => mem_of_mem_bands hoff hp
  set x := Γ.rot (otherEnd y)
  have h3 : Γ.rot x = y := by
    show Γ.rot (Γ.rot (otherEnd y)) = y
    rw [← hy, Γ.rot_rot_rot]
  have hfree : ∀ k ∈ c.edges, IsTreeEdge Γ B k := fun k hk => by
    obtain ⟨z, rfl, hz | hz⟩ := (hreach k).1 hk <;>
      rcases Relation.ReflTransGen.cases_tail hz with e | ⟨q, -, hq⟩
    exacts [e ▸ hroot, hq.1, e ▸ hroot, hq.1]
  have sub : ∀ (r : E × Bool) (u : Branch E), u.Hangs Γ r → u.OnBands L →
      (∀ k ∈ u.stems, IsTreeEdge Γ B k) →
      ∀ z, Below Γ B r z →
      ∃ v : Branch E, v.Hangs Γ z ∧ v.OnBands L ∧ ∀ k ∈ v.stems, IsTreeEdge Γ B k := by
    intro r u hu hub hus z hz
    induction hz with
    | refl => exact ⟨u, hu, hub, hus⟩
    | @tail z z' _ hs ih =>
      obtain ⟨v, hv, hvb, hvs⟩ := ih
      match v, hv, hvb, hvs with
      | .loop l, _, hvb, _ => exact hvb.elim
      | .band a b h, ⟨e1, e2, e3, _⟩, hvb, _ =>
        exfalso
        rcases hs.2 with e | e
        · exact hs.1.2 (by
            rw [e, (left_eq_iff Γ z b).2 e3]; exact Finset.mem_coe.2 (band_mem hvb).1)
        · exact hs.1.2 (by
            rw [e, right_apply, e1]; exact Finset.mem_coe.2 (band_mem hvb).2)
      | .node p₁ p₂ v₁ v₂, ⟨⟨e1, e2, e3⟩, g₁, g₂⟩, hvb, hvs =>
        obtain ⟨-, b₁, b₂⟩ := hvb
        simp only [Branch.stems, List.forall_mem_cons, List.mem_append, or_imp,
          forall_and] at hvs
        rcases hs.2 with e | e
        · rw [e, (left_eq_iff Γ z p₂).2 e3]
          exact ⟨v₂, g₂, b₂, hvs.2.2.2⟩
        · rw [e, right_apply, e1]
          exact ⟨v₁, g₁, b₁, hvs.2.2.1⟩
  -- the branch towards the loop is none of these
  have no : ∀ v : Branch E, v.Hangs Γ (otherEnd x) → v.OnBands L →
      (∀ k ∈ v.stems, IsTreeEdge Γ B k) → False := by
    intro v hv hvb hvs
    match v, hv, hvb, hvs with
    | .loop l, _, hvb, _ => exact hvb
    | .band a b h, ⟨e1, _⟩, hvb, _ =>
      rw [otherEnd_otherEnd_eq, h3] at e1
      exact hyB rfl (e1 ▸ (band_mem hvb).2)
    | .node p₁ p₂ v₁ v₂, ⟨⟨e1, _⟩, _⟩, _, hvs =>
      rw [otherEnd_otherEnd_eq, h3] at e1
      exact (hvs p₁.1 (by simp [Branch.stems])).1 (e1 ▸ hl)
  have hsl := fun k (hk : k ∈ c.left.stems) => hfree k (by simp [Tree.edges, hk])
  have hsr := fun k (hk : k ∈ c.right.stems) => hfree k (by simp [Tree.edges, hk])
  have back : ∀ z q, IsTreeEdge Γ B q.1 → (z = Γ.left q ∨ z = Γ.right q) → z ≠ x :=
      fun z q hqf hq e => by
    subst e
    obtain ⟨hs, hne⟩ := sameVertex_of_turn hq
    rcases hs.symm with e | e | e
    · exact hne e.symm
    · exact hqf.1 (show Γ.IsLoop (otherEnd q).1 by rw [e, h3]; exact hl)
    · exact hqf.1 (show Γ.IsLoop (otherEnd q).1 by rw [e, h3, hy]; exact hl)
  obtain ⟨z, hz, hzr⟩ := (hreach x.1).1 hxc
  rcases Reversal.eq_or_eq_otherEnd hz with rfl | rfl
  · rcases hzr with h | h <;> rcases Relation.ReflTransGen.cases_tail h with e | ⟨q, hq', hq⟩
    · exact no c.right (e ▸ hr') hbr hsr
    · exact back _ q (Below.free hq' hroot) hq.2 rfl
    · exact no c.left (by rw [e, otherEnd_otherEnd_eq]; exact hl') hbl hsl
    · exact back _ q (Below.free hq' hroot) hq.2 rfl
  · rcases hzr with h | h
    · obtain ⟨v, h1, h2, h4⟩ := sub _ _ hl' hbl hsl _ h
      exact no v h1 h2 h4
    · obtain ⟨v, h1, h2, h4⟩ := sub _ _ hr' hbr hsr _ h
      exact no v h1 h2 h4

/-- **A loop lies in the fixed component of its stem.** -/
theorem FixedComponent.loop_mem (hc : IsBandChart Γ B) (hoff : ∀ e, IsOffBands L e ↔ e ∉ B)
    (hC : FixedComponent Γ L Nonneg C) (hxC : (Γ.rot (otherEnd y)).1 ∈ C) : y.1 ∈ C := by
  have hx := hc.isTreeEdge_stem hy
  have hl : Γ.IsLoop y.1 := (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy)
  have hyB : ∀ {k : E}, k = y.1 → k ∉ B := fun h hk => hc.not_isLoop hk (h ▸ hl)
  have band_mem := fun {p : E × E} (hp : p ∈ L) => mem_of_mem_bands hoff hp
  set x := Γ.rot (otherEnd y)
  have h3 : Γ.rot x = y := by
    show Γ.rot (Γ.rot (otherEnd y)) = y
    rw [← hy, Γ.rot_rot_rot]
  have same : ∀ {d l : E × Bool}, d.1 = x.1 → (Branch.loop l).Hangs Γ d →
      d = otherEnd x → l.1 = y.1 := fun _ ht e => by
    obtain ⟨e1, -⟩ := ht
    rw [e, otherEnd_otherEnd_eq, h3] at e1
    rw [e1]
  cases hC with
  | @hole d l a b h _ _ ht hLab ht' _ _ =>
    rcases hxC with e | e
    · rcases Reversal.eq_or_eq_otherEnd (show (otherEnd x).1 = d.1 from e) with e' | e'
      · have e1 := ht.1
        rw [← e', otherEnd_otherEnd_eq, h3] at e1
        exact absurd (band_mem hLab).2 (e1 ▸ hyB rfl)
      · exact Or.inr (same (d := otherEnd d) e.symm ht' e'.symm).symm
    · exact absurd ((Reversal.isLoop_iff_rot Γ l).2 (Or.inl ht'.2.1))
        (show ¬ Γ.IsLoop l.1 from (show x.1 = l.1 from e) ▸ hx.1)
  | @pants d l l' _ _ _ ht ht' _ _ _ =>
    rcases hxC with e | e | e
    · rcases Reversal.eq_or_eq_otherEnd (show (otherEnd x).1 = d.1 from e) with e' | e'
      · exact Or.inr (Or.inl (same (d := d) e.symm ht e'.symm).symm)
      · exact Or.inr (Or.inr (same (d := otherEnd d) e.symm ht' e'.symm).symm)
    · exact absurd ((Reversal.isLoop_iff_rot Γ l).2 (Or.inl ht.2.1))
        (show ¬ Γ.IsLoop l.1 from (show x.1 = l.1 from e) ▸ hx.1)
    · exact absurd ((Reversal.isLoop_iff_rot Γ l').2 (Or.inl ht'.2.1))
        (show ¬ Γ.IsLoop l'.1 from (show x.1 = l'.1 from e) ▸ hx.1)

end ConjectureProofs.FGDuality.Cut

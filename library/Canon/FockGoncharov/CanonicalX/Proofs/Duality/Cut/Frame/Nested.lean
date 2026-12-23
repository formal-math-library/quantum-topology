import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Exchange
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.HalfTwist.Leaves

/-!
# Nested parts of a frame

The class of a branch with bands as leaves takes on an edge off the bands twice the number of its
occurrences among the stems. The stems of two parts of a branch are nested or apart, so a part
takes one value on all the edges of another part that it does not lie in.

## Main results

* `Branch.parts_cases`: nested or apart.
* `IsFrame.fixedComponent_apart`: the trees meet no fixed component.
* `IsFrame.exists_tree_of_mem_parts`: any part may be taken on the left of its tree.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

namespace Branch

variable {d : E × Bool} {t : Branch E}

/-- The class off the bands: twice the number of occurrences among the stems. -/
theorem OnBands.vec_apply [DecidableEq E] (ht : t.OnBands L) {e : E} (he : IsOffBands L e) :
    t.vec e = 2 * (t.stems.count e : ℤ) := by
  induction t with
  | loop l => exact ht.elim
  | band a b h =>
    obtain ⟨hb, ha⟩ := he _ ht
    simp [vec, stems, ha, hb]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    simp only [vec, stems, Pi.add_apply, Pi.single_apply, List.count_cons,
      List.count_append, ih₁ ht.2.1, ih₂ ht.2.2, beq_iff_eq, two_nsmul,
      eq_comm (a := e)]
    split_ifs <;> push_cast <;> ring

/-- A part of a branch with different edges has different edges. -/
theorem nodup_of_mem_parts (hn : (d.1 :: t.stems).Nodup) {q : E × Bool} {s : Branch E}
    (hs : (q, s) ∈ t.parts d) : (q.1 :: s.stems).Nodup := by
  induction t generalizing d with
  | loop l => simp [parts] at hs
  | band a b h =>
    obtain ⟨rfl, rfl⟩ : q = d ∧ s = .band a b h := by simpa [parts] using hs
    exact hn
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    rw [parts, List.mem_cons, List.mem_append] at hs
    rcases hs with e | hs | hs
    · obtain ⟨rfl, rfl⟩ : q = d ∧ s = .node p₁ p₂ t₁ t₂ := by simpa using e
      exact hn
    all_goals
      simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
        not_or] at hn
      obtain ⟨-, ⟨-, h11, -⟩, ⟨-, h22⟩, n1, n2, -⟩ := hn
    exacts [ih₁ (List.nodup_cons.2 ⟨h11, n1⟩) hs, ih₂ (List.nodup_cons.2 ⟨h22, n2⟩) hs]

/-- **Nested or apart**: a part is within another one, contains it with the edge above it, or
has none of these edges among its stems. -/
theorem parts_cases (hn : (d.1 :: t.stems).Nodup) (ht : t.Hangs Γ d) (hb : t.OnBands L)
    {q : E × Bool} {s : Branch E}
    (hq : (q, s) ∈ t.parts d) {p : (E × Bool) × Branch E} (hp : p ∈ t.parts d) :
    p ∈ s.parts q ∨ (∀ e ∈ q.1 :: s.stems, e ∈ p.2.stems) ∨
      ∀ e ∈ q.1 :: s.stems, e ∉ p.2.stems := by
  induction t generalizing d with
  | loop l => simp [parts] at hq
  | band a b h =>
    simp only [parts, List.mem_singleton, Prod.mk.injEq] at hq hp
    obtain ⟨rfl, rfl⟩ := hq
    exact Or.inl (by simp [parts, hp])
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    simp only [parts, List.mem_cons, List.mem_append, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩ | hq
    · exact Or.inl hp
    simp only [parts, List.mem_cons, List.mem_append] at hp
    simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
      not_or] at hn
    obtain ⟨-, ⟨h12, h11, h21⟩, ⟨h12', h22⟩, n1, n2, hd⟩ := hn
    obtain ⟨-, g1, g2⟩ := ht
    obtain ⟨-, b1, b2⟩ := hb
    have sub : ∀ {p₀ : E × Bool} {t₀ : Branch E}, t₀.Hangs Γ p₀ → t₀.OnBands L →
        (q, s) ∈ t₀.parts p₀ → ∀ e ∈ q.1 :: s.stems, e = p₀.1 ∨ e ∈ t₀.stems := by
      intro p₀ t₀ g b h e he
      obtain ⟨-, -, h2, h1⟩ := part_spec g b h
      rcases List.mem_cons.1 he with rfl | he
      · exact h1.imp_left (congrArg Prod.fst)
      · exact Or.inr (h2.subset he)
    rcases hp with rfl | hp
    · refine Or.inr (Or.inl fun e he => ?_)
      rcases hq with hq | hq <;> [rcases sub g1 b1 hq e he with rfl | h;
        rcases sub g2 b2 hq e he with rfl | h] <;> simp [stems, *]
    rcases hq with hq | hq <;> rcases hp with hp | hp
    · exact ih₁ (List.nodup_cons.2 ⟨h11, n1⟩) g1 b1 hq hp
    · refine Or.inr (Or.inr fun e he hep => ?_)
      have hep := (part_spec g2 b2 hp).2.2.1.subset hep
      rcases sub g1 b1 hq e he with rfl | h
      exacts [h21 hep, hd e h e hep rfl]
    · refine Or.inr (Or.inr fun e he hep => ?_)
      have hep := (part_spec g1 b1 hp).2.2.1.subset hep
      rcases sub g2 b2 hq e he with rfl | h
      exacts [h12' hep, hd e hep e h rfl]
    · exact ih₂ (List.nodup_cons.2 ⟨h22, n2⟩) g2 b2 hq hp

/-- At the ends of the stems, other than the one the branch hangs at, the next edge is one of
them or on a band, and no stem is a loop. -/
theorem Hangs.rot_stems (ht : t.Hangs Γ d) (hb : t.OnBands L) (hd : IsOffBands L d.1)
    (hn : (d.1 :: t.stems).Nodup) {z : E × Bool} (hz : z.1 ∈ d.1 :: t.stems) (hzd : z ≠ d) :
    ((Γ.rot z).1 ∈ d.1 :: t.stems ∨ ¬ IsOffBands L (Γ.rot z).1) ∧ Γ.rot z ≠ otherEnd z := by
  induction t generalizing d with
  | loop l => exact hb.elim
  | band a b h =>
    obtain ⟨e1, -⟩ := ht
    obtain rfl : z = otherEnd d := by
      have he : z.1 = d.1 := by simpa [stems] using hz
      rcases Reversal.eq_or_eq_otherEnd he with e | e
      exacts [absurd e hzd, e]
    rw [e1]
    refine ⟨Or.inr fun h' => (h' _ hb).2 rfl, fun e => ?_⟩
    exact (hd _ hb).2 (by rw [e]; rfl)
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨e1, e2, e3⟩, g1, g2⟩ := ht
    obtain ⟨⟨o1, o2⟩, b1, b2⟩ := hb
    simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
      not_or] at hn
    obtain ⟨⟨hd1, hd2, -, -⟩, ⟨h12, h11, h21⟩, ⟨h12', h22⟩, n1, n2, -⟩ := hn
    simp only [stems, List.mem_cons, List.mem_append] at hz ⊢
    by_cases za : z = otherEnd d
    · subst za
      rw [e1]
      exact ⟨Or.inl (Or.inr (Or.inl rfl)), fun e => hd1 (congrArg Prod.fst e).symm⟩
    by_cases zb : z = p₁
    · subst zb
      rw [e2]
      exact ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))), fun e => h12 (congrArg Prod.fst e).symm⟩
    by_cases zc : z = p₂
    · subst zc
      rw [e3]
      exact ⟨Or.inl (Or.inl rfl), fun e => hd2 (congrArg (fun x : E × Bool => x.1) e :)⟩
    rcases hz with hz | hz | hz | hz | hz
    · rcases Reversal.eq_or_eq_otherEnd hz with e | e
      exacts [absurd e hzd, absurd e za]
    · obtain ⟨h, h'⟩ := ih₁ g1 b1 o1 (List.nodup_cons.2 ⟨h11, n1⟩) (by simp [hz]) zb
      exact ⟨h.imp_left fun h => by rcases List.mem_cons.1 h with h | h <;> simp [h], h'⟩
    · obtain ⟨h, h'⟩ := ih₂ g2 b2 o2 (List.nodup_cons.2 ⟨h22, n2⟩) (by simp [hz]) zc
      exact ⟨h.imp_left fun h => by rcases List.mem_cons.1 h with h | h <;> simp [h], h'⟩
    · obtain ⟨h, h'⟩ := ih₁ g1 b1 o1 (List.nodup_cons.2 ⟨h11, n1⟩) (by simp [hz]) zb
      exact ⟨h.imp_left fun h => by rcases List.mem_cons.1 h with h | h <;> simp [h], h'⟩
    · obtain ⟨h, h'⟩ := ih₂ g2 b2 o2 (List.nodup_cons.2 ⟨h22, n2⟩) (by simp [hz]) zc
      exact ⟨h.imp_left fun h => by rcases List.mem_cons.1 h with h | h <;> simp [h], h'⟩

end Branch

/-- The edges of a tree in a chart: none is a loop and each is followed by one of them or by an
edge of a band. -/
theorem Tree.rot_edges {c : Tree E} (ho : IsOffBands L c.root.1) (hl : c.left.Hangs Γ c.root)
    (hr : c.right.Hangs Γ (otherEnd c.root)) (bl : c.left.OnBands L) (br : c.right.OnBands L)
    (hn : c.edges.Nodup) {z : E × Bool} (hz : z.1 ∈ c.edges) :
    ((Γ.rot z).1 ∈ c.edges ∨ ¬ IsOffBands L (Γ.rot z).1) ∧ Γ.rot z ≠ otherEnd z := by
  simp only [Tree.edges, List.nodup_cons, List.mem_append, List.nodup_append, not_or] at hn
  obtain ⟨⟨n1, n2⟩, n3, n4, hd⟩ := hn
  simp only [Tree.edges, List.mem_cons, List.mem_append] at hz ⊢
  by_cases h : z.1 ∈ c.root.1 :: c.left.stems ∧ z ≠ c.root
  · obtain ⟨g, g'⟩ := hl.rot_stems bl ho (List.nodup_cons.2 ⟨n1, n3⟩) h.1 h.2
    exact ⟨g.imp_left fun g => by rcases List.mem_cons.1 g with g | g <;> simp [g], g'⟩
  have hzr : z.1 ∈ (otherEnd c.root).1 :: c.right.stems ∧ z ≠ otherEnd c.root := by
    simp only [List.mem_cons, not_and, not_not] at h
    refine ⟨?_, ?_⟩
    · show z.1 ∈ c.root.1 :: _
      rcases hz with hz | hz | hz
      · simp [hz]
      · rw [h (Or.inr hz)] at hz
        exact absurd hz n1
      · simp [hz]
    · intro e
      exact otherEnd_ne c.root (e.symm.trans (h (Or.inl (congrArg (fun x : E × Bool => x.1) e :))))
  obtain ⟨g, g'⟩ := hr.rot_stems br ho (List.nodup_cons.2 ⟨n2, n4⟩) hzr.1 hzr.2
  refine ⟨g.imp_left fun g => ?_, g'⟩
  rcases List.mem_cons.1 g with g | g
  · exact Or.inl g
  · exact Or.inr (Or.inr g)

/-- The parts of a list of trees. -/
theorem mem_parts {T : List (Tree E)} {p : (E × Bool) × Branch E} :
    p ∈ parts T ↔ ∃ c ∈ T, p ∈ c.parts := List.mem_flatMap

/-- The edges of a tree in a frame are different from each other. -/
theorem nodup_edges_of_mem {T : List (Tree E)} (h : (T.flatMap Tree.edges).Nodup) {c : Tree E}
    (hc : c ∈ T) : c.edges.Nodup := (List.nodup_flatMap.1 h).1 c hc

variable [DecidableEq E]

/-- The trees meet no fixed component, by the vertices alone. -/
theorem fixedComponent_apart {N : (E → ℤ) → Prop} {c : Tree E} (ho : IsOffBands L c.root.1)
    (hl : c.left.Hangs Γ c.root) (hr : c.right.Hangs Γ (otherEnd c.root))
    (bl : c.left.OnBands L) (br : c.right.OnBands L) (hn : c.edges.Nodup) {C : Set E}
    (hC : FixedComponent Γ L N C) {e : E} (he : e ∈ c.edges) : e ∉ C := by
  have key : ∀ {d y : E × Bool}, IsOffBands L y.1 → Γ.rot d = y → Γ.rot y = otherEnd y →
      d.1 ∉ c.edges ∧ y.1 ∉ c.edges := fun {d y} hy h1 h2 => by
    have hy' : y.1 ∉ c.edges := fun h => (c.rot_edges ho hl hr bl br hn h).2 h2
    refine ⟨fun h => ?_, hy'⟩
    rcases (c.rot_edges ho hl hr bl br hn h).1 with h' | h'
    exacts [hy' (h1 ▸ h'), h' (h1 ▸ hy)]
  cases hC with
  | @hole d y a b h hd hy ht hL ht' hℓ hD =>
    obtain ⟨e1, e2, -⟩ := ht'
    rw [otherEnd_otherEnd_eq] at e1
    obtain ⟨k1, k2⟩ := key hy e1 e2
    rintro (rfl | rfl)
    exacts [k1 he, k2 he]
  | @pants d y y' hd hy hy' ht ht' hℓ hℓ' hD =>
    obtain ⟨e1, e2, -⟩ := ht
    obtain ⟨e1', e2', -⟩ := ht'
    rw [otherEnd_otherEnd_eq] at e1'
    obtain ⟨k1, k2⟩ := key hy e1 e2
    obtain ⟨-, k3⟩ := key hy' e1' e2'
    rintro (rfl | rfl | rfl)
    exacts [k1 he, k2 he, k3 he]

/-- A frame for a property is one for any weaker property. -/
theorem IsFrame.mono {T : List (Tree E)} {N N' : (E → ℤ) → Prop} (hF : IsFrame Γ L T N)
    (h : ∀ x, N x → N' x) : IsFrame Γ L T N' where
  bands := hF.bands
  tree c hc := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF.tree c hc
    exact ⟨h1, h2, h3, h4, h5, h _ h6⟩
  nodup := hF.nodup
  cover e he := (hF.cover e he).imp_right fun ⟨C, hC, heC⟩ => by
    refine ⟨C, ?_, heC⟩
    cases hC with
    | hole hd hy ht hL ht' hℓ hD => exact .hole hd hy ht hL ht' (h _ hℓ) (h _ hD)
    | pants hd hy hy' ht ht' hℓ hℓ' hD =>
      exact .pants hd hy hy' ht ht' (h _ hℓ) (h _ hℓ') (h _ hD)
  apart C hC c hc e he := by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hF.tree c hc
    exact fixedComponent_apart h1 h2 h3 h4 h5 (nodup_edges_of_mem hF.nodup hc) hC he

/-- A tree with its two sides exchanged. -/
theorem IsFrame.swap {T₁ T₂ : List (Tree E)} {c : Tree E} {N : (E → ℤ) → Prop}
    (hF : IsFrame Γ L (T₁ ++ c :: T₂) N) :
    IsFrame Γ L (T₁ ++ ⟨otherEnd c.root, c.right, c.left⟩ :: T₂) N := by
  set c' : Tree E := ⟨otherEnd c.root, c.right, c.left⟩
  have hedge : List.Perm c'.edges c.edges := List.Perm.cons _ List.perm_append_comm
  have hmem : ∀ e, (∃ x ∈ T₁ ++ c' :: T₂, e ∈ x.edges) ↔ ∃ x ∈ T₁ ++ c :: T₂, e ∈ x.edges :=
    fun e => by simp [hedge.mem_iff, or_and_right, exists_or]
  have hn : List.Perm ((T₁ ++ c' :: T₂).flatMap Tree.edges)
      ((T₁ ++ c :: T₂).flatMap Tree.edges) := by
    simp only [List.flatMap_append, List.flatMap_cons]
    exact (hedge.append_right _).append_left _
  refine ⟨hF.bands, fun x hx => ?_, hn.nodup_iff.2 hF.nodup, fun e he => ?_,
    fun C hC x hx e he => ?_⟩
  · rcases (by simpa using hx : x ∈ T₁ ∨ x = c' ∨ x ∈ T₂) with h | rfl | h
    · exact hF.tree x (by simp [h])
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF.tree c (by simp)
      refine ⟨h1, h3, by simpa [c', otherEnd_otherEnd_eq] using h2, h5, h4, ?_⟩
      rwa [show c'.outer = c.outer from add_right_comm _ _ _]
    · exact hF.tree x (by simp [h])
  · rw [hmem]
    exact hF.cover e he
  · obtain ⟨y, hy, he⟩ := (hmem e).1 ⟨x, hx, he⟩
    exact hF.apart C hC y hy e he

/-- Any part may be taken on the left of its tree. -/
theorem IsFrame.exists_tree_of_mem_parts {T : List (Tree E)} {N : (E → ℤ) → Prop}
    (hF : IsFrame Γ L T N) {p : (E × Bool) × Branch E} (hp : p ∈ parts T) :
    ∃ (T₁ T₂ : List (Tree E)) (c : Tree E), IsFrame Γ L (T₁ ++ c :: T₂) N ∧
      p ∈ c.left.parts c.root ∧ ∀ x, x ∈ parts (T₁ ++ c :: T₂) ↔ x ∈ parts T := by
  obtain ⟨c, hc, hcp⟩ := mem_parts.1 hp
  obtain ⟨T₁, T₂, rfl⟩ := List.append_of_mem hc
  rcases List.mem_append.1 hcp with hcp | hcp
  · exact ⟨T₁, T₂, c, hF, hcp, fun _ => Iff.rfl⟩
  · refine ⟨T₁, T₂, _, hF.swap, hcp, fun x => ?_⟩
    simp only [parts, List.flatMap_append, List.flatMap_cons, List.mem_append, Tree.parts,
      otherEnd_otherEnd_eq]
    tauto

end ConjectureProofs.FGDuality.Cut

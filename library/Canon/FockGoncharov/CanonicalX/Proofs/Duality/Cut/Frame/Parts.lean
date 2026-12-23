import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Defs

/-!
# The parts of a frame

Every part of a frame is a branch of the chart with bands as leaves. An edge below a node is the
child of one part only, so a class has shear at it only when it is the class of that part, and a
frame has at most three times as many classes as the chart has edges.

## Main statements

* `IsFrame.part`: the parts of a frame are in the chart.
* `IsFrame.node_unique`: a child edge determines its part.
* `IsFrame.shear_eq_zero`: the other classes have no shear at a child edge.
* `IsFrame.length_classes_le`: the bound on the number of classes.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} {L : List (E × E)}

/-- A part of a branch in the chart is in the chart, and its edges are edges of the branch. -/
theorem Branch.part_spec {Γ : TrivalentRibbonGraph E} {t : Branch E} {d : E × Bool}
    (ht : t.Hangs Γ d) (hb : t.OnBands L) {q : E × Bool} {s : Branch E}
    (hs : (q, s) ∈ t.parts d) :
    s.Hangs Γ q ∧ s.OnBands L ∧ s.stems.Sublist t.stems ∧ (q = d ∨ q.1 ∈ t.stems) := by
  induction t generalizing d with
  | loop l => simp [Branch.parts] at hs
  | band a b h =>
    obtain ⟨rfl, rfl⟩ : q = d ∧ s = .band a b h := by simpa [Branch.parts] using hs
    exact ⟨ht, hb, List.Sublist.refl _, Or.inl rfl⟩
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    rw [Branch.parts, List.mem_cons, List.mem_append] at hs
    rcases hs with e | hs | hs
    · obtain ⟨rfl, rfl⟩ : q = d ∧ s = .node p₁ p₂ t₁ t₂ := by simpa using e
      exact ⟨ht, hb, List.Sublist.refl _, Or.inl rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih₁ ht.2.1 hb.2.1 hs
      refine ⟨h1, h2, ((h3.trans (List.sublist_append_left _ _)).cons _).cons _, Or.inr ?_⟩
      rcases h4 with rfl | h4 <;> simp [Branch.stems, *]
    · obtain ⟨h1, h2, h3, h4⟩ := ih₂ ht.2.2 hb.2.2 hs
      refine ⟨h1, h2, ((h3.trans (List.sublist_append_right _ _)).cons _).cons _, Or.inr ?_⟩
      rcases h4 with rfl | h4 <;> simp [Branch.stems, *]

/-- The whole branch is one of its parts. -/
theorem Branch.self_mem_parts {t : Branch E} {d : E × Bool} (hb : t.OnBands L) :
    (d, t) ∈ t.parts d := by
  cases t with
  | loop l => exact hb.elim
  | band a b h => simp [Branch.parts]
  | node p₁ p₂ t₁ t₂ => simp [Branch.parts]

/-- A part of a part is a part. -/
theorem Branch.parts_trans {t : Branch E} {d : E × Bool} {q : E × Bool} {s : Branch E}
    (hs : (q, s) ∈ t.parts d) : s.parts q ⊆ t.parts d := by
  induction t generalizing d with
  | loop l => simp [Branch.parts] at hs
  | band a b h =>
    obtain ⟨rfl, rfl⟩ : q = d ∧ s = .band a b h := by simpa [Branch.parts] using hs
    exact List.Subset.refl _
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    rw [Branch.parts, List.mem_cons, List.mem_append] at hs
    rcases hs with e | hs | hs
    · obtain ⟨rfl, rfl⟩ : q = d ∧ s = .node p₁ p₂ t₁ t₂ := by simpa using e
      exact List.Subset.refl _
    · exact fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ hs hx))
    · exact fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ hs hx))

/-- A child edge of a node among the parts determines the node. -/
theorem Branch.node_unique {t : Branch E} {d : E × Bool} (hn : t.stems.Nodup)
    {q q' x y x' y' : E × Bool} {tx ty tx' ty' : Branch E}
    (hs : (q, Branch.node x y tx ty) ∈ t.parts d)
    (hs' : (q', Branch.node x' y' tx' ty') ∈ t.parts d)
    {k : E} (hk : k = x.1 ∨ k = y.1) (hk' : k = x'.1 ∨ k = y'.1) :
    (q, Branch.node x y tx ty) = (q', Branch.node x' y' tx' ty') := by
  induction t generalizing d with
  | loop l => simp [Branch.parts] at hs
  | band a b h => simp [Branch.parts] at hs
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    have hmem : ∀ (t : Branch E) (d : E × Bool) (q x y : E × Bool) (tx ty : Branch E),
        (q, Branch.node x y tx ty) ∈ t.parts d → x.1 ∈ t.stems ∧ y.1 ∈ t.stems := by
      intro t
      induction t with
      | loop l => simp [Branch.parts]
      | band a b h => simp [Branch.parts]
      | node a b u v iu iv =>
        intro d q x y tx ty hq
        rw [Branch.parts, List.mem_cons, List.mem_append] at hq
        rcases hq with e | hq | hq
        · simp only [Prod.mk.injEq, Branch.node.injEq] at e
          obtain ⟨-, rfl, rfl, -, -⟩ := e
          simp [Branch.stems]
        · obtain ⟨h1, h2⟩ := iu _ _ _ _ _ _ hq
          simp [Branch.stems, h1, h2]
        · obtain ⟨h1, h2⟩ := iv _ _ _ _ _ _ hq
          simp [Branch.stems, h1, h2]
    simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
      List.nodup_append] at hn
    obtain ⟨⟨-, n1, n2⟩, ⟨n3, n4⟩, hn1, hn2, hdisj⟩ := hn
    rw [Branch.parts, List.mem_cons, List.mem_append] at hs hs'
    have top : ∀ {q x y : E × Bool} {tx ty : Branch E},
        (q, Branch.node x y tx ty) = (d, Branch.node p₁ p₂ t₁ t₂) → x = p₁ ∧ y = p₂ := by
      intro q x y tx ty e
      simp only [Prod.mk.injEq, Branch.node.injEq] at e
      exact ⟨e.2.1, e.2.2.1⟩
    have low : ∀ {q x y : E × Bool} {tx ty : Branch E},
        (q, Branch.node x y tx ty) ∈ t₁.parts p₁ ∨ (q, Branch.node x y tx ty) ∈ t₂.parts p₂ →
        (k = x.1 ∨ k = y.1) → k ≠ p₁.1 ∧ k ≠ p₂.1 := by
      intro q x y tx ty h hk
      rcases h with h | h <;> obtain ⟨h1, h2⟩ := hmem _ _ _ _ _ _ _ h
      · rcases hk with rfl | rfl
        · exact ⟨fun e => n1 (e ▸ h1), fun e => n3 (e ▸ h1)⟩
        · exact ⟨fun e => n1 (e ▸ h2), fun e => n3 (e ▸ h2)⟩
      · rcases hk with rfl | rfl
        · exact ⟨fun e => n2 (e ▸ h1), fun e => n4 (e ▸ h1)⟩
        · exact ⟨fun e => n2 (e ▸ h2), fun e => n4 (e ▸ h2)⟩
    rcases hs with e | hs
    · rcases hs' with e' | hs'
      · exact e.trans e'.symm
      · obtain ⟨rfl, rfl⟩ := top e
        exact absurd hk (not_or.2 (low hs' hk'))
    · rcases hs' with e' | hs'
      · obtain ⟨rfl, rfl⟩ := top e'
        exact absurd hk' (not_or.2 (low hs hk))
      · rcases hs with hs | hs <;> rcases hs' with hs' | hs'
        · exact ih₁ hn1 hs hs'
        · obtain ⟨h1, h2⟩ := hmem _ _ _ _ _ _ _ hs
          obtain ⟨h3, h4⟩ := hmem _ _ _ _ _ _ _ hs'
          exfalso
          rcases hk with rfl | rfl <;> rcases hk' with e | e <;>
            first | exact hdisj _ h1 _ h3 e | exact hdisj _ h1 _ h4 e | exact hdisj _ h2 _ h3 e |
              exact hdisj _ h2 _ h4 e
        · obtain ⟨h1, h2⟩ := hmem _ _ _ _ _ _ _ hs
          obtain ⟨h3, h4⟩ := hmem _ _ _ _ _ _ _ hs'
          exfalso
          rcases hk with rfl | rfl <;> rcases hk' with e | e <;>
            first | exact hdisj _ h3 _ h1 e.symm | exact hdisj _ h4 _ h1 e.symm |
              exact hdisj _ h3 _ h2 e.symm | exact hdisj _ h4 _ h2 e.symm
        · exact ih₂ hn2 hs hs'

/-- A branch has at most one part more than it has stems. -/
theorem Branch.length_parts_le (t : Branch E) (d : E × Bool) :
    (t.parts d).length ≤ t.stems.length + 1 := by
  induction t generalizing d with
  | loop l => simp [Branch.parts]
  | band a b h => simp [Branch.parts]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    have := ih₁ p₁
    have := ih₂ p₂
    simp [Branch.parts, Branch.stems]
    omega

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E} {T : List (Tree E)}
  {N : (E → ℤ) → Prop}

namespace IsFrame

omit [DecidableEq E] in
/-- The children of a node part are parts. -/
theorem mem_parts_children (hb : ∀ c ∈ T, c.left.OnBands L ∧ c.right.OnBands L)
    {q x y : E × Bool} {tx ty : Branch E} (hq : (q, Branch.node x y tx ty) ∈ parts T)
    (hx : tx.OnBands L) (hy : ty.OnBands L) : (x, tx) ∈ parts T ∧ (y, ty) ∈ parts T := by
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hq
  have key : ∀ {d : E × Bool} {t : Branch E}, (q, Branch.node x y tx ty) ∈ t.parts d →
      (x, tx) ∈ t.parts d ∧ (y, ty) ∈ t.parts d := fun h => by
    refine ⟨Branch.parts_trans h ?_, Branch.parts_trans h ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (Branch.self_mem_parts hx))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (Branch.self_mem_parts hy))
  have := hb c hc
  rcases List.mem_append.1 hp with h | h
  · exact ⟨List.mem_flatMap.2 ⟨c, hc, List.mem_append_left _ (key h).1⟩,
      List.mem_flatMap.2 ⟨c, hc, List.mem_append_left _ (key h).2⟩⟩
  · exact ⟨List.mem_flatMap.2 ⟨c, hc, List.mem_append_right _ (key h).1⟩,
      List.mem_flatMap.2 ⟨c, hc, List.mem_append_right _ (key h).2⟩⟩

/-- The parts of a frame are in the chart, with bands as leaves. -/
theorem part (hF : IsFrame Γ L T N) {q : E × Bool} {s : Branch E} (hs : (q, s) ∈ parts T) :
    s.Hangs Γ q ∧ s.OnBands L ∧ IsOffBands L q.1 := by
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨hroot, hl, hr, hbl, hbr, -⟩ := hF.tree c hc
  have off : ∀ {t : Branch E}, t.OnBands L → ∀ e ∈ t.stems, IsOffBands L e := by
    intro t
    induction t with
    | loop l => exact fun h => h.elim
    | band a b h => simp [Branch.stems]
    | node a b u v iu iv =>
      intro h e he
      simp only [Branch.stems, List.mem_cons, List.mem_append] at he
      rcases he with rfl | rfl | he | he
      exacts [h.1.1, h.1.2, iu h.2.1 e he, iv h.2.2 e he]
  rcases List.mem_append.1 hs with h | h
  · obtain ⟨h1, h2, -, h4⟩ := Branch.part_spec hl hbl h
    exact ⟨h1, h2, h4.elim (fun e => e ▸ hroot) (off hbl _)⟩
  · obtain ⟨h1, h2, -, h4⟩ := Branch.part_spec hr hbr h
    exact ⟨h1, h2, h4.elim (fun e => e ▸ hroot) (off hbr _)⟩

/-- **A child edge determines its part.** -/
theorem node_unique (hF : IsFrame Γ L T N) {q q' x y x' y' : E × Bool}
    {tx ty tx' ty' : Branch E} (hs : (q, Branch.node x y tx ty) ∈ parts T)
    (hs' : (q', Branch.node x' y' tx' ty') ∈ parts T) {k : E} (hk : k = x.1 ∨ k = y.1)
    (hk' : k = x'.1 ∨ k = y'.1) : (q, Branch.node x y tx ty) = (q', Branch.node x' y' tx' ty') := by
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨c', hc', hs'⟩ := List.mem_flatMap.1 hs'
  have hmem : ∀ {c : Tree E}, c ∈ T → ∀ {q x y : E × Bool} {tx ty : Branch E},
      (q, Branch.node x y tx ty) ∈ c.parts → (k = x.1 ∨ k = y.1) → k ∈ c.edges := by
    intro c hc q x y tx ty h hk
    obtain ⟨-, hl, hr, hbl, hbr, -⟩ := hF.tree c hc
    rcases List.mem_append.1 h with h | h
    · have := (Branch.part_spec hl hbl h).2.2.1.subset
      rcases hk with rfl | rfl <;> simp [Tree.edges, Branch.stems] at this ⊢ <;> tauto
    · have := (Branch.part_spec hr hbr h).2.2.1.subset
      rcases hk with rfl | rfl <;> simp [Tree.edges, Branch.stems] at this ⊢ <;> tauto
  have hn := List.nodup_flatMap.1 hF.nodup
  obtain rfl : c = c' := by
    by_contra hne
    have hsymm : Std.Symm (Function.onFun List.Disjoint (Tree.edges (E := E))) :=
      ⟨fun _ _ h => h.symm⟩
    exact (hn.2.forall hc hc' hne) (hmem hc hs hk) (hmem hc' hs' hk')
  obtain ⟨-, hl, hr, hbl, hbr, -⟩ := hF.tree c hc
  have hcn := hn.1 c hc
  simp only [Tree.edges, List.nodup_cons, List.nodup_append] at hcn
  obtain ⟨-, hn1, hn2, hdisj⟩ := hcn
  have sub : ∀ {d : E × Bool} {t : Branch E}, t.Hangs Γ d → t.OnBands L →
      ∀ {q x y : E × Bool} {tx ty : Branch E}, (q, Branch.node x y tx ty) ∈ t.parts d →
      (k = x.1 ∨ k = y.1) → k ∈ t.stems := fun ht hb q x y tx ty h hk => by
    have := (Branch.part_spec ht hb h).2.2.1.subset
    rcases hk with rfl | rfl <;> exact this (by simp [Branch.stems])
  rcases List.mem_append.1 hs with h | h <;> rcases List.mem_append.1 hs' with h' | h'
  · exact Branch.node_unique hn1 h h' hk hk'
  · exact absurd rfl (hdisj _ (sub hl hbl h hk) _ (sub hr hbr h' hk'))
  · exact absurd rfl (hdisj _ (sub hl hbl h' hk') _ (sub hr hbr h hk))
  · exact Branch.node_unique hn2 h h' hk hk'

variable [Fintype E]

/-- The shear of a band class. -/
theorem shear_bandClass_eq (hF : IsFrame Γ L T N) {p : E × E} (hp : p ∈ L) {e : E}
    (n0 : e ≠ p.1) (n1 : e ≠ p.2) : shear Γ (bandClass p.1 p.2) e = 0 := by
  have hb := hF.bands.2 p hp
  obtain ⟨z₀, z₁⟩ := p
  rw [shear_eq_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs with hd
  swap
  · rfl
  have hne := hb.ne
  have hv : ∀ f : E, bandClass z₀ z₁ f = if f = z₀ ∨ f = z₁ then 1 else 0 := fun f => by
    simp only [bandClass, Pi.add_apply, Pi.single_apply]
    by_cases f0 : f = z₀
    · subst f0; simp [hne]
    · simp [f0]
  have next₁ : ∀ y : E × Bool, y.1 = z₁ → (Γ.rot y).1 = z₀ := fun y hy => by
    rw [show y = (z₁, y.2) from Prod.ext hy rfl]
    exact hb.rot_fst _
  have prev₀ : ∀ y : E × Bool, y.1 = z₀ → (Γ.rot (Γ.rot y)).1 = z₁ := by
    rintro ⟨f, i⟩ rfl
    obtain ⟨j, hj⟩ := hb.exists_rot_eq i
    rw [← hj, Γ.rot_rot_rot]
  have h1 : (Γ.rot d).1 = z₁ ↔ (Γ.rot (Γ.rot d)).1 = z₀ := by
    refine ⟨next₁ _, fun h => ?_⟩
    have := prev₀ _ h
    rwa [Γ.rot_rot_rot] at this
  have h0 : (Γ.rot d).1 ≠ z₀ := fun h => by
    have := prev₀ _ h
    rw [Γ.rot_rot_rot] at this
    exact n1 (hd.symm.trans this)
  have h2 : (Γ.rot (Γ.rot d)).1 ≠ z₁ := fun h => by
    have := next₁ _ h
    rw [Γ.rot_rot_rot] at this
    exact n0 (hd.symm.trans this)
  rw [hv, hv]
  by_cases h : (Γ.rot d).1 = z₁
  · simp [h, h1.1 h]
  · simp [h, h0, h2, mt h1.2 h]

/-- **The other classes have no shear at a child edge.** -/
theorem shear_eq_zero (hF : IsFrame Γ L T N) {q x y : E × Bool} {tx ty : Branch E}
    (hs : (q, Branch.node x y tx ty) ∈ parts T) {k : E} (hk : k = x.1 ∨ k = y.1) {v : E → ℤ}
    (hv : v ∈ classes L T) (hne : v ≠ (Branch.node x y tx ty).vec) : shear Γ v k = 0 := by
  obtain ⟨-, ⟨⟨hx, hy⟩, -⟩, -⟩ := hF.part hs
  have hoff : IsOffBands L k := by rcases hk with rfl | rfl <;> assumption
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨⟨q', s⟩, hs', rfl⟩ := List.mem_map.1 hv
    obtain ⟨hh, hb, -⟩ := hF.part hs'
    rw [shear_vec hh]
    cases s with
    | loop l => exact hb.elim
    | band a b h =>
      obtain ⟨n0, n1⟩ := hoff _ hb
      simp [tie, n0, n1]
    | node x' y' tx' ty' =>
      have hk' : k ≠ x'.1 ∧ k ≠ y'.1 := by
        rw [← not_or]
        intro h
        obtain ⟨-, h'⟩ := Prod.mk.injEq _ _ _ _ ▸ hF.node_unique hs hs' hk h
        exact hne (congrArg Branch.vec h').symm
      simp [tie, hk'.1, hk'.2]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    exact hF.shear_bandClass_eq hp (hoff p hp).1 (hoff p hp).2

/-- **The number of classes is bounded by three times the number of edges.** -/
theorem length_classes_le (hF : IsFrame Γ L T N) :
    (classes L T).length ≤ 3 * Fintype.card E := by
  have key : ∀ T : List (Tree E), (parts T).length ≤ 2 * (T.flatMap Tree.edges).length := by
    intro T
    induction T with
    | nil => simp [parts]
    | cons c T ih =>
      have h1 := Branch.length_parts_le c.left c.root
      have h2 := Branch.length_parts_le c.right (otherEnd c.root)
      simp only [parts, List.flatMap_cons, List.length_append, Tree.parts, Tree.edges,
        List.length_cons] at ih ⊢
      omega
  have hT := key T
  have hL : L.length ≤ Fintype.card E := by
    have : (L.map Prod.fst).Nodup :=
      List.pairwise_map.2 (hF.bands.1.imp fun h => h.1)
    simpa using this.length_le_card
  have := hF.nodup.length_le_card
  simp only [classes, List.length_append, List.length_map]
  omega

end IsFrame

end ConjectureProofs.FGDuality.Cut

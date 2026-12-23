import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Compat

/-!
# The terms of a frame

The terms of a frame are its classes with their ties, and every class occurs in one of them.

## Main statements

* `IsFrame.terms_cases`, `IsFrame.exists_term`: the terms are the classes with their ties.
* `IsFrame.nodup_terms`: every class occurs in one term.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*}

/-- A node of a branch is one of its parts. -/
theorem Branch.exists_part_of_mem_nodes {t : Branch E} {d : E × Bool} {q : Branch E}
    (hq : q ∈ t.nodes) :
    ∃ (d' x y : E × Bool) (tx ty : Branch E), q = .node x y tx ty ∧ (d', q) ∈ t.parts d := by
  induction t generalizing d with
  | loop l => simp [Branch.nodes] at hq
  | band a b h => simp [Branch.nodes] at hq
  | node x y t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.nodes, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · exact ⟨d, x, y, t₁, t₂, rfl, List.mem_cons_self⟩
    · obtain ⟨d', a, b, A, B, rfl, h⟩ := ih₁ (d := x) hq
      exact ⟨d', a, b, A, B, rfl, List.mem_cons_of_mem _ (List.mem_append_left _ h)⟩
    · obtain ⟨d', a, b, A, B, rfl, h⟩ := ih₂ (d := y) hq
      exact ⟨d', a, b, A, B, rfl, List.mem_cons_of_mem _ (List.mem_append_right _ h)⟩

/-- A node among the parts of a branch is one of its nodes. -/
theorem Branch.mem_nodes_of_mem_parts {t : Branch E} {d q x y : E × Bool} {tx ty : Branch E}
    (h : (q, Branch.node x y tx ty) ∈ t.parts d) : Branch.node x y tx ty ∈ t.nodes := by
  induction t generalizing d with
  | loop l => simp [Branch.parts] at h
  | band a b c => simp [Branch.parts] at h
  | node a b t₁ t₂ ih₁ ih₂ =>
    rw [Branch.parts, List.mem_cons, List.mem_append] at h
    simp only [Branch.nodes, List.mem_cons, List.mem_append]
    rcases h with e | h | h
    · exact Or.inl (Prod.ext_iff.1 e).2
    · exact Or.inr (Or.inl (ih₁ h))
    · exact Or.inr (Or.inr (ih₂ h))

variable [DecidableEq E]

/-- The tie of a node of a branch without repeated edges lives on the stems and is not zero
there. -/
theorem Branch.tie_of_mem_nodes {t : Branch E} (hn : t.stems.Nodup) {q : Branch E}
    (hq : q ∈ t.nodes) :
    (∀ e ∉ t.stems, tie q e = 0) ∧ ∃ e ∈ t.stems, tie q e ≠ 0 := by
  induction t with
  | loop l => simp [Branch.nodes] at hq
  | band a b h => simp [Branch.nodes] at hq
  | node x y t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
      List.nodup_append] at hn
    obtain ⟨⟨hxy, -⟩, -, hn₁, hn₂, -⟩ := hn
    simp only [Branch.nodes, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · refine ⟨fun e he => ?_, y.1, by simp [Branch.stems], ?_⟩
      · simp only [Branch.stems, List.mem_cons, not_or] at he
        simp [tie, he.1, he.2.1]
      · simp [tie, Ne.symm hxy]
    · obtain ⟨h₀, e, he, h₁⟩ := ih₁ hn₁ hq
      exact ⟨fun e he => h₀ e fun h => he (by simp [Branch.stems, h]), e,
        by simp [Branch.stems, he], h₁⟩
    · obtain ⟨h₀, e, he, h₁⟩ := ih₂ hn₂ hq
      exact ⟨fun e he => h₀ e fun h => he (by simp [Branch.stems, h]), e,
        by simp [Branch.stems, he], h₁⟩

/-- A branch without repeated edges has one node for each tie. -/
theorem Branch.nodup_map_tie_nodes {t : Branch E} (hn : t.stems.Nodup) :
    (t.nodes.map tie).Nodup := by
  induction t with
  | loop l => simp [Branch.nodes]
  | band a b h => simp [Branch.nodes]
  | node x y t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
      List.nodup_append] at hn
    obtain ⟨⟨hxy, -, -⟩, ⟨hy₁, hy₂⟩, hn₁, hn₂, hdisj⟩ := hn
    rw [Branch.nodes, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append,
      List.mem_append]
    refine ⟨?_, ih₁ hn₁, ih₂ hn₂, ?_⟩
    · have key : ∀ {u : Branch E}, u.stems.Nodup → y.1 ∉ u.stems →
          tie (Branch.node x y t₁ t₂) ∉ u.nodes.map tie := fun hu hy h => by
        obtain ⟨q, hq, he⟩ := List.mem_map.1 h
        have := (congrFun he y.1).symm.trans ((Branch.tie_of_mem_nodes hu hq).1 _ hy)
        simp [tie, Ne.symm hxy] at this
      rintro (h | h)
      exacts [key hn₁ hy₁ h, key hn₂ hy₂ h]
    · intro a ha b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      obtain ⟨-, e, he, hne⟩ := Branch.tie_of_mem_nodes hn₁ hq
      exact fun h => hne ((congrFun h e).trans
        ((Branch.tie_of_mem_nodes hn₂ hr).1 e fun h' => hdisj e he e h' rfl))

variable [Fintype E] {Γ : TrivalentRibbonGraph E} {L : List (E × E)} {T : List (Tree E)}
  {N : (E → ℤ) → Prop}

namespace IsFrame

omit [Fintype E] in
/-- A term is a band or a node with its tie. -/
theorem terms_cases {u : (E → ℤ) × (E → ℤ)} (hu : u ∈ terms L T) :
    (∃ p ∈ L, u = (bandClass p.1 p.2, Pi.single p.1 1 - Pi.single p.2 1)) ∨
      ∃ (q x y : E × Bool) (tx ty : Branch E), (q, Branch.node x y tx ty) ∈ parts T ∧
        u = ((Branch.node x y tx ty).vec, tie (Branch.node x y tx ty)) := by
  rcases List.mem_append.1 hu with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨p, hp, rfl⟩
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨d, x, y, tx, ty, rfl, h⟩ := Branch.exists_part_of_mem_nodes (d := c.root) hs
    exact Or.inr ⟨d, x, y, tx, ty, List.mem_flatMap.2 ⟨c, hc, List.mem_append_left _ h⟩, rfl⟩
  · obtain ⟨d, x, y, tx, ty, rfl, h⟩ :=
      Branch.exists_part_of_mem_nodes (d := otherEnd c.root) hs
    exact Or.inr ⟨d, x, y, tx, ty, List.mem_flatMap.2 ⟨c, hc, List.mem_append_right _ h⟩, rfl⟩

omit [Fintype E] in
/-- The class of a term is a class. -/
theorem fst_mem_classes {u : (E → ℤ) × (E → ℤ)} (hu : u ∈ terms L T) : u.1 ∈ classes L T := by
  rcases terms_cases hu with ⟨p, hp, rfl⟩ | ⟨q, x, y, tx, ty, hs, rfl⟩
  · exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  · exact List.mem_append_left _ (List.mem_map.2 ⟨_, hs, rfl⟩)

omit [Fintype E] in
/-- Every class is the class of a term. -/
theorem exists_term (hF : IsFrame Γ L T N) {v : E → ℤ} (hv : v ∈ classes L T) :
    ∃ u ∈ terms L T, u.1 = v := by
  rcases hF.classes_cases hv with ⟨q, x, y, tx, ty, hs, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hs
    refine ⟨((Branch.node x y tx ty).vec, tie (Branch.node x y tx ty)), List.mem_append_right _
      (List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨_, ?_, rfl⟩⟩), rfl⟩
    rcases List.mem_append.1 h with h | h
    exacts [List.mem_append_left _ (Branch.mem_nodes_of_mem_parts h),
      List.mem_append_right _ (Branch.mem_nodes_of_mem_parts h)]
  · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩), rfl⟩

/-- The shear of the class of a term is minus twice its tie. -/
theorem shear_term (hF : IsFrame Γ L T N) {u : (E → ℤ) × (E → ℤ)} (hu : u ∈ terms L T) :
    shear Γ u.1 = (-2 : ℤ) • u.2 := by
  rcases terms_cases hu with ⟨p, hp, rfl⟩ | ⟨q, x, y, tx, ty, hs, rfl⟩
  · rw [(hF.bands.2 p hp).shear_bandClass_eq_sub]
    module
  · exact shear_vec (hF.part hs).1

/-- **Every class occurs in one term.** -/
theorem nodup_terms (hF : IsFrame Γ L T N) : ((terms L T).map Prod.fst).Nodup := by
  have htie : ((terms L T).map Prod.snd).Nodup := by
    have hn := List.nodup_flatMap.1 hF.nodup
    have hcn : ∀ c ∈ T, (c.left.stems ++ c.right.stems).Nodup := fun c hc =>
      (List.nodup_cons.1 (hn.1 c hc)).2
    have hon : ∀ c ∈ T, c.left.OnBands L ∧ c.right.OnBands L := fun c hc =>
      ⟨(hF.tree c hc).2.2.2.1, (hF.tree c hc).2.2.2.2.1⟩
    have supp : ∀ c ∈ T, ∀ q ∈ c.left.nodes ++ c.right.nodes,
        (∀ e ∉ c.left.stems ++ c.right.stems, tie q e = 0) ∧
          ∃ e ∈ c.left.stems ++ c.right.stems, tie q e ≠ 0 := by
      intro c hc q hq
      obtain ⟨h₁, h₂, -⟩ := List.nodup_append.1 (hcn c hc)
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨h, e, he, hne⟩ := Branch.tie_of_mem_nodes h₁ hq
        exact ⟨fun e he => h e fun h' => he (List.mem_append_left _ h'), e,
          List.mem_append_left _ he, hne⟩
      · obtain ⟨h, e, he, hne⟩ := Branch.tie_of_mem_nodes h₂ hq
        exact ⟨fun e he => h e fun h' => he (List.mem_append_right _ h'), e,
          List.mem_append_right _ he, hne⟩
    simp only [terms, List.map_append, List.map_map, List.map_flatMap, Function.comp_def]
    refine List.nodup_append.2 ⟨?_, List.nodup_flatMap.2 ⟨fun c hc => ?_, ?_⟩, ?_⟩
    · refine List.pairwise_map.2 (hF.bands.1.imp_of_mem fun {p q} hp _ h e => ?_)
      have := congrFun e p.1
      simp [h.1, h.2.1, (hF.bands.2 p hp).ne] at this
    · rw [List.nodup_append]
      obtain ⟨h₁, h₂, hdisj⟩ := List.nodup_append.1 (hcn c hc)
      refine ⟨Branch.nodup_map_tie_nodes h₁, Branch.nodup_map_tie_nodes h₂, fun a ha b hb h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      obtain ⟨-, e, he, hne⟩ := Branch.tie_of_mem_nodes h₁ hq
      exact hne ((congrFun h e).trans
        ((Branch.tie_of_mem_nodes h₂ hr).1 e fun h' => hdisj e he e h' rfl))
    · refine hn.2.imp_of_mem fun {c c'} hc hc' hd a ha hb => ?_
      simp only [← List.map_append] at ha hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨r, hr, h⟩ := List.mem_map.1 hb
      obtain ⟨-, e, he, hne⟩ := supp c hc q hq
      exact hne ((congrFun h e).symm.trans ((supp c' hc' r hr).1 e fun h' =>
        hd (List.mem_cons_of_mem _ he) (List.mem_cons_of_mem _ h')))
    · intro a ha b hb h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨c, hc, hb⟩ := List.mem_flatMap.1 hb
      rw [← List.map_append] at hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      have hout : p.1 ∉ c.left.stems ++ c.right.stems := fun h' => by
        rcases List.mem_append.1 h' with h' | h'
        exacts [(Branch.OnBands.isOffBands (hon c hc).1 h' p hp).1 rfl,
          (Branch.OnBands.isOffBands (hon c hc).2 h' p hp).1 rfl]
      have := (congrFun h p.1).trans ((supp c hc q hq).1 _ hout)
      simp [(hF.bands.2 p hp).ne] at this
  refine (List.Nodup.of_map _ htie).map_on fun u hu v hv h => Prod.ext h ?_
  have h2 := (hF.shear_term hu).symm.trans ((congrArg (shear Γ) h).trans (hF.shear_term hv))
  funext e
  have := congrFun h2 e
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

end IsFrame

end ConjectureProofs.FGDuality.Cut

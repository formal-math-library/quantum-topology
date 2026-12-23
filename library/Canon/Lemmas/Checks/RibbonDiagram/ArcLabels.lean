import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.RibbonDiagram.Sweep.Arcs
import Canon.Lemmas.RibbonDiagram.Sweep.Circles
import Canon.Lemmas.RibbonDiagram.Sweep.Merge
import Canon.Diagram.Linking

/-!
# Labels on the arcs of the picture of a ribbon graph

The picture `RibbonDiagramB.draw` of a ribbon graph without coupons numbers the arcs between its
crossings.  A labelling of the arcs by the elements of a set is constant along the strands when
both strands of every crossing keep their labels and arcs joined by caps have the same label.  The
components of the link diagram of a finished picture are such labels, and every other labelling is
a function of the component.  The linking numbers of the diagram are sums over the crossings of the
picture, read off the labels.

## Main definitions

* `Checks.ArcLabels.IsLabelling`: a labelling of the arcs that is constant along the strands.
* `Checks.ArcLabels.crossingSum`: the signed number of the crossings of two labels.
-/

universe u

open RibbonDiagramB LinkPicture SweepEvent

namespace Checks.ArcLabels

variable {C : Type u} {K : Type}

/-- A labelling of the arcs of a picture that is constant along the strands: the two strands of
every crossing keep their labels, and arcs known under one number have the same label. -/
structure IsLabelling (lab : ℕ → K) (s : LinkState C) : Prop where
  /-- The two strands of a crossing keep their labels. -/
  keeps : ∀ k ∈ s.crossings, lab k.2.2.1 = lab k.1.1 ∧ lab k.2.2.2.1 = lab k.2.1.1
  /-- Arcs joined by caps have the same label. -/
  name : ∀ a b, s.name a = s.name b → lab a = lab b

/-- A labelling of a picture labels the parts of the picture that were drawn before. -/
theorem IsLabelling.of_draw {lab : ℕ → K} {e : SweepEvent C}
    {x : List (LinkStrand C) × LinkState C} (h : IsLabelling lab (e.draw x).2) :
    IsLabelling lab x.2 := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.draw] at h
    split at h
    · exact ⟨fun k hk => h.keeps k (List.mem_append_left _ hk), h.name⟩
    · exact h
  | curl p o =>
    simp only [SweepEvent.draw] at h
    split at h
    · exact ⟨fun k hk => h.keeps k (List.mem_append_left _ hk), h.name⟩
    · exact h
  | cup p V => exact ⟨h.keeps, h.name⟩
  | cap p =>
    simp only [SweepEvent.draw] at h
    split at h
    · split at h
      · exact ⟨h.keeps, h.name⟩
      · rename_i a' b' _ _ _
        exact ⟨h.keeps, fun a b hab => h.name a b
          (congrArg (fun z => if z = x.2.name b'.1 then x.2.name a'.1 else z) hab)⟩
    · exact h

/-- The same for a list of events. -/
theorem IsLabelling.of_drawAll {lab : ℕ → K} {es : List (SweepEvent C)}
    {x : List (LinkStrand C) × LinkState C} (h : IsLabelling lab (drawAll es x).2) :
    IsLabelling lab x.2 := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact (ih h).of_draw

/-- A labelling of a picture can be changed on the arcs that have not been numbered yet, and then
labels the new crossings whose strands keep their labels. -/
theorem IsLabelling.extend {lab lab' : ℕ → K} {x : List (LinkStrand C) × LinkState C}
    {r : RegionState} (hr : Reach x r) (h : IsLabelling lab x.2)
    (hl : ∀ z < x.2.fresh, lab' z = lab z) {s' : LinkState C} (hn : s'.name = x.2.name)
    (hc : ∀ k ∈ s'.crossings, k ∈ x.2.crossings ∨
      lab' k.2.2.1 = lab' k.1.1 ∧ lab' k.2.2.2.1 = lab' k.2.1.1) : IsLabelling lab' s' := by
  refine ⟨fun k hk => ?_, fun a b hab => ?_⟩
  · rcases hc k hk with hk | hk
    · have hq := hr.pairing_aux.2.2.2.2 k hk
      have h0 : k.1.1 < x.2.fresh := hq 0
      have h1 : k.2.1.1 < x.2.fresh := hq 1
      have h2 : k.2.2.1 < x.2.fresh := hq 2
      have h3 : k.2.2.2.1 < x.2.fresh := hq 3
      rw [hl _ h0, hl _ h1, hl _ h2, hl _ h3]
      exact h.keeps k hk
    · exact hk
  · rw [hn] at hab
    have hid := hr.paired.1
    by_cases ha : a < x.2.fresh <;> by_cases hb : b < x.2.fresh
    · rw [hl a ha, hl b hb]
      exact h.name a b hab
    · have := hr.name_lt ha
      have := hid b (not_lt.1 hb)
      omega
    · have := hr.name_lt hb
      have := hid a (not_lt.1 ha)
      omega
    · rw [hid a (not_lt.1 ha), hid b (not_lt.1 hb)] at hab
      rw [hab]

/-- A labelling of a picture extends over every event that is not a cap. -/
theorem IsLabelling.exists_draw {lab : ℕ → K} {x : List (LinkStrand C) × LinkState C}
    {r : RegionState} (hr : Reach x r) (h : IsLabelling lab x.2) {e : SweepEvent C}
    (he : ∀ p, e ≠ SweepEvent.cap p) :
    ∃ lab' : ℕ → K, (∀ z < x.2.fresh, lab' z = lab z) ∧ IsLabelling lab' (e.draw x).2 := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.draw]
    split
    · rename_i a b rest heq
      have ha : a.1 < x.2.fresh :=
        hr.strand_lt (List.mem_of_mem_drop (heq ▸ List.mem_cons_self))
      have hb : b.1 < x.2.fresh :=
        hr.strand_lt (List.mem_of_mem_drop (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      have hl : ∀ z < x.2.fresh, (fun z => if z < x.2.fresh then lab z else
          if z = x.2.fresh then lab a.1 else lab b.1) z = lab z := fun z hz => if_pos hz
      refine ⟨_, hl, h.extend hr hl rfl fun k hk => ?_⟩
      rcases List.mem_append.1 hk with hk | hk
      · exact Or.inl hk
      · obtain rfl := List.mem_singleton.1 hk
        exact Or.inr ⟨by simp [ha], by simp [hb]⟩
    · exact ⟨lab, fun _ _ => rfl, h⟩
  | curl p o =>
    simp only [SweepEvent.draw]
    split
    · rename_i a rest heq
      have ha : a.1 < x.2.fresh :=
        hr.strand_lt (List.mem_of_mem_drop (heq ▸ List.mem_cons_self))
      have hl : ∀ z < x.2.fresh, (fun z => if z < x.2.fresh then lab z else lab a.1) z = lab z :=
        fun z hz => if_pos hz
      refine ⟨_, hl, h.extend hr hl rfl fun k hk => ?_⟩
      rcases List.mem_append.1 hk with hk | hk
      · exact Or.inl hk
      · obtain rfl := List.mem_singleton.1 hk
        exact Or.inr ⟨by simp [ha], by simp⟩
    · exact ⟨lab, fun _ _ => rfl, h⟩
  | cup p V => exact ⟨lab, fun _ _ => rfl, h.keeps, h.name⟩
  | cap p => exact absurd rfl (he p)

/-- A labelling of a picture extends over every list of events without caps. -/
theorem IsLabelling.exists_drawAll {lab : ℕ → K} {x : List (LinkStrand C) × LinkState C}
    {r : RegionState} (hr : Reach x r) (h : IsLabelling lab x.2) {es : List (SweepEvent C)}
    (hes : ∀ e ∈ es, ∀ p, e ≠ SweepEvent.cap p) (hfit : AllFit es x) :
    ∃ lab' : ℕ → K, (∀ z < x.2.fresh, lab' z = lab z) ∧ IsLabelling lab' (drawAll es x).2 := by
  induction es generalizing x r lab with
  | nil => exact ⟨lab, fun _ _ => rfl, h⟩
  | cons e es ih =>
    obtain ⟨lab₁, h₁, h₁'⟩ := h.exists_draw hr (hes e List.mem_cons_self)
    obtain ⟨lab₂, h₂, h₂'⟩ := ih (Reach.step e hr hfit.1) h₁'
      (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) hfit.2
    exact ⟨lab₂, fun z hz => (h₂ z (hz.trans_le (fresh_le_draw e x))).trans (h₁ z hz), h₂'⟩

/-- The labels of the arcs numbered by an event that is not a cup are labels of older arcs. -/
theorem IsLabelling.exists_eq_draw {lab : ℕ → K} {x : List (LinkStrand C) × LinkState C}
    {r : RegionState} (hr : Reach x r) {e : SweepEvent C} (he : ∀ p V, e ≠ SweepEvent.cup p V)
    (h : IsLabelling lab (e.draw x).2) {z : ℕ} (hz : z < (e.draw x).2.fresh) :
    ∃ y < x.2.fresh, lab z = lab y := by
  cases e with
  | cross p o =>
    simp only [SweepEvent.draw] at h hz
    split at h
    · rename_i a b rest heq
      have ha : a.1 < x.2.fresh :=
        hr.strand_lt (List.mem_of_mem_drop (heq ▸ List.mem_cons_self))
      have hb : b.1 < x.2.fresh :=
        hr.strand_lt (List.mem_of_mem_drop (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨k0, k1⟩ := h.keeps _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [heq] at hz
      have hz' : z < x.2.fresh + 2 := hz
      rcases (by omega : z < x.2.fresh ∨ z = x.2.fresh ∨ z = x.2.fresh + 1) with hz | rfl | rfl
      exacts [⟨z, hz, rfl⟩, ⟨a.1, ha, k0⟩, ⟨b.1, hb, k1⟩]
    · split at hz
      · exact absurd ‹_› (by simp_all)
      · exact ⟨z, hz, rfl⟩
  | curl p o =>
    simp only [SweepEvent.draw] at h hz
    split at h
    · rename_i a rest heq
      have ha : a.1 < x.2.fresh :=
        hr.strand_lt (List.mem_of_mem_drop (heq ▸ List.mem_cons_self))
      obtain ⟨k0, k1⟩ := h.keeps _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [heq] at hz
      have hz' : z < x.2.fresh + 2 := hz
      rcases (by omega : z < x.2.fresh ∨ z = x.2.fresh ∨ z = x.2.fresh + 1) with hz | rfl | rfl
      exacts [⟨z, hz, rfl⟩, ⟨a.1, ha, k0⟩, ⟨a.1, ha, k1.trans k0⟩]
    · split at hz
      · exact absurd ‹_› (by simp_all)
      · exact ⟨z, hz, rfl⟩
  | cup p V => exact absurd rfl (he p V)
  | cap p =>
    refine ⟨z, ?_, rfl⟩
    simp only [SweepEvent.draw] at hz
    split at hz
    · split at hz <;> exact hz
    · exact hz

/-- The labels of the arcs numbered by events without cups are labels of older arcs. -/
theorem IsLabelling.exists_eq {lab : ℕ → K} {x : List (LinkStrand C) × LinkState C}
    {r : RegionState} (hr : Reach x r) {es : List (SweepEvent C)} (hfit : AllFit es x)
    (hes : ∀ e ∈ es, ∀ p V, e ≠ SweepEvent.cup p V) (h : IsLabelling lab (drawAll es x).2) {z : ℕ}
    (hz : z < (drawAll es x).2.fresh) : ∃ y < x.2.fresh, lab z = lab y := by
  induction es generalizing x r with
  | nil => exact ⟨z, hz, rfl⟩
  | cons e es ih =>
    obtain ⟨y, hy, hzy⟩ := ih (Reach.step e hr hfit.1) hfit.2
      (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) h hz
    have h' : IsLabelling lab (e.draw x).2 := IsLabelling.of_drawAll (x := e.draw x) h
    obtain ⟨y', hy', hyy'⟩ := h'.exists_eq_draw hr (hes e List.mem_cons_self) hy
    exact ⟨y', hy', hzy.trans hyy'⟩

/-- A labelling of a picture labels the picture with a new cap if the two strands joined by the cap
have the same label. -/
theorem IsLabelling.draw_cap {lab : ℕ → K} {pre post : List (LinkStrand C)} {a b : LinkStrand C}
    {s : LinkState C} (h : IsLabelling lab s) (hab : lab a.1 = lab b.1) :
    IsLabelling lab ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: post, s)).2 := by
  rw [draw_cap_append]
  split
  · exact ⟨h.keeps, h.name⟩
  · refine ⟨h.keeps, fun z y hzy => ?_⟩
    change (if s.name z = s.name b.1 then s.name a.1 else s.name z) =
      if s.name y = s.name b.1 then s.name a.1 else s.name y at hzy
    split_ifs at hzy with hz hy hy
    · exact h.name z y (hz.trans hy.symm)
    · rw [h.name z b.1 hz, ← hab, h.name a.1 y hzy]
    · rw [h.name y b.1 hy, ← hab, h.name z a.1 hzy]
    · exact h.name z y hzy

/-- In a labelling of a picture the two strands joined by a cap have the same label. -/
theorem IsLabelling.eq_of_draw_cap {lab : ℕ → K} {pre post : List (LinkStrand C)}
    {a b : LinkStrand C} {s : LinkState C}
    (h : IsLabelling lab ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: post, s)).2) :
    lab a.1 = lab b.1 := by
  rw [draw_cap_append] at h
  split at h
  · rename_i hab
    exact h.name a.1 b.1 hab
  · rename_i hab
    refine h.name a.1 b.1 ?_
    change (if s.name a.1 = s.name b.1 then s.name a.1 else s.name a.1) =
      if s.name b.1 = s.name b.1 then s.name a.1 else s.name b.1
    rw [if_neg hab, if_pos rfl]

/-- The sign of a crossing of a picture. -/
def crossingSign (k : LinkCrossing C) : ℤ :=
  if (k.1.2.2 == k.2.1.2.2) != k.2.2.2.2 then 1 else -1

/-- The signed number of the crossings of a list at which a strand labelled `A` meets a strand
labelled `B`, counted once for each order of the two strands. -/
def crossingSum [DecidableEq K] (lab : ℕ → K) (A B : K) (l : List (LinkCrossing C)) : ℤ :=
  (l.map fun k => (if lab k.1.1 = A ∧ lab k.2.1.1 = B then crossingSign k else 0) +
    if lab k.2.1.1 = A ∧ lab k.1.1 = B then crossingSign k else 0).sum

section Components

variable {s : LinkState C} {r : RegionState} (hr : Reach ([], s) r)
  (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
  (hχ : Diagram.IsPlanarPairing s.edge)

include hr in
/-- In a finished picture the darts at which arcs known under one number end lie on one
component. -/
theorem componentOf_eq_of_arcAt_eq {d e : Fin s.crossings.length × ZMod 4}
    (h : s.arcAt d = s.arcAt e) :
    (s.diagram h₁ h₂ hχ).componentOf d = (s.diagram h₁ h₂ hχ).componentOf e := by
  have hp : Paired s 0 := hr.paired
  by_cases hde : s.out d = s.out e
  · rw [dart_eq_of_paired hp h hde]
  · have he := edge_spec hp e
    have hd : s.edge e = d := dart_eq_of_paired hp (he.2.1.trans h.symm) (by
      rw [he.2.2]
      revert hde
      cases s.out d <;> cases s.out e <;> simp)
    rw [← hd]
    exact (s.diagram h₁ h₂ hχ).componentOf_edge e

include hr in
/-- The components of the link diagram of a finished picture label its arcs. -/
theorem exists_componentLabelling (d₀ : Fin s.crossings.length × ZMod 4) :
    ∃ lab : ℕ → (s.diagram h₁ h₂ hχ).Component, IsLabelling lab s ∧
      ∀ d, lab (s.rawArc d) = (s.diagram h₁ h₂ hχ).componentOf d := by
  classical
  let F : ℕ → (s.diagram h₁ h₂ hχ).Component := fun z =>
    if h : ∃ d, s.arcAt d = z then (s.diagram h₁ h₂ hχ).componentOf h.choose
    else (s.diagram h₁ h₂ hχ).componentOf d₀
  have hF : ∀ d, F (s.arcAt d) = (s.diagram h₁ h₂ hχ).componentOf d := fun d => by
    have h : ∃ e, s.arcAt e = s.arcAt d := ⟨d, rfl⟩
    exact (dif_pos h).trans (componentOf_eq_of_arcAt_eq hr h₁ h₂ hχ h.choose_spec)
  refine ⟨fun a => F (s.name a), ⟨fun k hk => ?_, fun a b hab => congrArg F hab⟩, hF⟩
  obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hk
  exact ⟨(hF (c, 2)).trans (((s.diagram h₁ h₂ hχ).componentOf_opp (c, 0)).trans (hF (c, 0)).symm),
    (hF (c, 3)).trans (((s.diagram h₁ h₂ hχ).componentOf_opp (c, 1)).trans (hF (c, 1)).symm)⟩

include hr in
/-- Every labelling of a finished picture is a function of the component. -/
theorem IsLabelling.eq_of_componentOf_eq {lab : ℕ → K} (h : IsLabelling lab s)
    {d e : Fin s.crossings.length × ZMod 4}
    (hde : (s.diagram h₁ h₂ hχ).componentOf d = (s.diagram h₁ h₂ hχ).componentOf e) :
    lab (s.rawArc d) = lab (s.rawArc e) := by
  have hp : Paired s 0 := hr.paired
  refine (s.diagram h₁ h₂ hχ).eq_of_componentOf_eq (fun d => lab (s.rawArc d))
    (fun d => h.name _ _ (edge_spec hp d).2.1) (fun d => ?_) hde
  have hk := h.keeps _ (List.get_mem s.crossings d.1)
  obtain ⟨c, i⟩ := d
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  exacts [hk.1, hk.2, hk.1.symm, hk.2.symm]

/-- The linking number of two components of the link diagram of a finished picture, counted in
both orders, is read off the crossings of the picture. -/
theorem linking_add_linking (h₃ : ∀ d, s.out (s.edge d) = !s.out d)
    {lab : ℕ → (s.diagram h₁ h₂ hχ).Component}
    (hl : ∀ d, lab (s.rawArc d) = (s.diagram h₁ h₂ hχ).componentOf d)
    (A B : (s.diagram h₁ h₂ hχ).Component) :
    (s.diagram h₁ h₂ hχ).linking (s.orientation h₁ h₂ hχ h₃) A B +
        (s.diagram h₁ h₂ hχ).linking (s.orientation h₁ h₂ hχ h₃) B A =
      crossingSum lab A B s.crossings := by
  unfold Diagram.PD.linking crossingSum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h0 : (s.diagram h₁ h₂ hχ).componentOf (c, 0) = lab s.crossings[c.1].1.1 := (hl (c, 0)).symm
  have h1 : (s.diagram h₁ h₂ hχ).componentOf (c, 1) = lab s.crossings[c.1].2.1.1 :=
    (hl (c, 1)).symm
  have ho : (s.diagram h₁ h₂ hχ).oddOver c = s.crossings[c.1].2.2.2.2 := by
    simp [Diagram.PD.oddOver, LinkState.diagram, Diagram.PD.overOfOdd]
  have hs : (s.diagram h₁ h₂ hχ).sign (s.orientation h₁ h₂ hχ h₃) c =
      crossingSign s.crossings[c.1] := by
    have key : ∀ a b : Bool, ((!a) == (!b)) = (a == b) := by decide
    have k0 : (s.orientation h₁ h₂ hχ h₃).out (c, 0) = !s.crossings[c.1].1.2.2 := rfl
    have k1 : (s.orientation h₁ h₂ hχ h₃).out (c, 1) = !s.crossings[c.1].2.1.2.2 := rfl
    rw [Diagram.PD.sign, ho, k0, k1, key, crossingSign]
  unfold Diagram.PD.overComponent Diagram.PD.underComponent
  rw [hs, ho]
  cases s.crossings[c.1].2.2.2.2
  · simp only [Bool.false_eq_true, if_false, h0, h1]
    congr 1
    exact if_congr and_comm rfl rfl
  · simp only [if_true, h0, h1]
    rw [add_comm]
    congr 1
    exact if_congr and_comm rfl rfl

end Components

end Checks.ArcLabels

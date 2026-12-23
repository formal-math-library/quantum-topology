/-
The colours of the components of the link diagram drawn by a closed sweep.
-/
import Canon.Lemmas.CGP.Sweep.History
import Canon.Lemmas.CGP.Sweep.Rebracket
import Canon.Lemmas.RibbonDiagram.Sweep.Arcs
import Canon.Lemmas.RibbonDiagram.Sweep.Circles
import Canon.Lemmas.RibbonDiagram.Sweep.Count
import Canon.Lemmas.RibbonDiagram.Sweep.EventsFit
import Canon.Lemmas.RibbonDiagram.Sweep.LoopComponent

/-!
# The colours of the components of a closed sweep

In the link diagram drawn by a closed sweep every component passes through a crossing, and the
colours of the components are the colours of the cups of the sweep.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The strands of the picture drawn by the events of a sweep from the empty row carry the
signed colours of its target row. -/
theorem Sweep.map_snd_drawAll_events {r : List (C × Bool)} (S : Sweep C [] r) :
    (SweepEvent.drawAll S.events emptyPicture).1.map Prod.snd = r := by
  obtain ⟨h1, h2⟩ := drawAll_events S.diagram (Sweep.noCoupon_diagram S) [] rfl [] []
    (0, [], fun a => a, [], true)
  rw [List.length_nil, Sweep.events_diagram] at h1
  simp only [List.nil_append, List.append_nil] at h1
  rw [show (emptyPicture : List (LinkStrand C) × LinkState C) =
    ([], (0, [], fun a => a, [], true)) from rfl, h1]
  exact h2.trans (letters_flatRow r)

/-- The colour of a strand of the picture drawn by the first events of a sweep from the empty
row is the colour of a cup of the sweep. -/
theorem Sweep.colour_mem_cups_of_mem_drawAll {r : List (C × Bool)} (S : Sweep C [] r) (n : ℕ)
    {a : LinkStrand C} (ha : a ∈ (SweepEvent.drawAll (S.events.take n) emptyPicture).1) :
    a.2.1 ∈ S.cups := by
  rcases le_total n S.events.length with hn | hn
  · obtain ⟨r', S₁, S₂, rfl, rfl⟩ := Sweep.exists_eq_append S hn
    rw [Sweep.events_append, List.take_left] at ha
    have hmem : a.2 ∈ r' := by
      rw [← Sweep.map_snd_drawAll_events S₁]
      exact List.mem_map_of_mem ha
    rw [Sweep.cups_append]
    exact List.mem_append_left _ (S₁.mem_cups_of_mem hmem)
  · rw [List.take_of_length_le hn] at ha
    have hmem : a.2 ∈ r := by
      rw [← Sweep.map_snd_drawAll_events S]
      exact List.mem_map_of_mem ha
    exact S.mem_cups_of_mem hmem

/-- The picture of a closed sweep that draws a link diagram: the events of the sweep fit and
draw a finished picture, the link diagram is the one of this picture, and the colour of the
component of a dart is the colour of the strand through the dart. -/
theorem Sweep.exists_finished (S : Sweep C [] []) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩) :
    ∃ (s : LinkState C) (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
      (hχ : Diagram.IsPlanarPairing s.edge)
      (h₃ : ∀ d, s.out (s.edge d) = !s.out d),
      SweepEvent.AllFit S.events emptyPicture ∧
        SweepEvent.drawAll S.events emptyPicture = ([], s) ∧
        (⟨D, o, c⟩ : Σ D : Diagram.PD, D.Orientation × (D.Component → C)) =
          ⟨s.diagram h₁ h₂ hχ, s.orientation h₁ h₂ hχ h₃, s.componentColour h₁ h₂ hχ⟩ ∧
        ∀ d, s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf d) = s.colour d := by
  obtain ⟨L, hLdef⟩ : ∃ L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      L = S.diagram := ⟨_, rfl⟩
  have hL : LinkPicture.NoCoupon L := by
    rw [hLdef]
    exact Sweep.noCoupon_diagram _
  have hev : RibbonDiagramB.events L 0 = S.events := by
    rw [hLdef]
    exact Sweep.events_diagram S
  have hcode : L.linkCode = some ⟨D, o, c⟩ := by
    rw [hLdef]
    exact h
  obtain ⟨hfit, hdraw⟩ := allFit_events_closed L hL
  rw [hev] at hfit hdraw
  obtain ⟨s, hs⟩ : ∃ s : LinkState C, s = (draw L [] (0, [], fun x => x, [], true)).2 :=
    ⟨_, rfl⟩
  rw [← hs] at hdraw
  obtain ⟨h₁, h₂, hχ, h₃, hX⟩ := linkCode_eq_some hs hcode
  cases hX
  exact ⟨s, h₁, h₂, hχ, h₃, hfit, hdraw, rfl, fun d =>
    LinkPicture.linkCode_colour_componentOf L s hs h₁ h₂ hχ _ _ hcode d⟩

/-- The link diagram drawn by a closed sweep has no component without crossings. -/
theorem Sweep.loops_eq_zero (S : Sweep C [] []) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩) : D.loops = 0 := by
  obtain ⟨s, h₁, h₂, hχ, h₃, hfit, hdraw, hX, -⟩ := S.exists_finished h
  cases hX
  have hreach := reach_drawAll (C := C) Reach.init S.events hfit
  rw [hdraw] at hreach
  change s.circles.length = 0
  rw [hreach.circles, List.length_nil]

/-- The colour of a component of the link diagram drawn by a closed sweep is the colour of a
cup of the sweep. -/
theorem Sweep.colour_mem_cups (S : Sweep C [] []) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩) (a : D.Component) :
    c a ∈ S.cups := by
  have hloops : D.loops = 0 := S.loops_eq_zero h
  obtain ⟨s, h₁, h₂, hχ, h₃, hfit, hdraw, hX, hcol⟩ := S.exists_finished h
  cases hX
  rcases a with q | k
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    have hes : S.events ≠ [] := by
      intro h0
      rw [h0] at hdraw
      have hs : s = (0, [], fun a => a, [], true) := (congrArg Prod.snd hdraw).symm
      subst hs
      exact d.1.elim0
    obtain ⟨es', hes', -⟩ := RibbonDiagramB.exists_eq_append_cap hfit hdraw hes
    rw [hes'] at hfit hdraw
    -- the colour of a dart on the arc of a strand
    have key : ∀ b : Fin s.crossings.length × ZMod 4,
        (∃ t q, t ≤ es'.length ∧
          ∃ hq : q < (SweepEvent.drawAll (es'.take t) emptyPicture).1.length,
            s.arcAt b = s.name ((SweepEvent.drawAll (es'.take t) emptyPicture).1[q]).1 ∧
              s.colour b = ((SweepEvent.drawAll (es'.take t) emptyPicture).1[q]).2.1) →
        s.colour b ∈ S.cups := by
      rintro b ⟨t, q, ht, hq, -, hc⟩
      rw [hc]
      refine S.colour_mem_cups_of_mem_drawAll t ?_
      rw [hes', List.take_append_of_le_length ht]
      exact List.getElem_mem hq
    have hgoal : ∀ b : Fin s.crossings.length × ZMod 4,
        s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf b) ∈ S.cups := by
      intro b
      rcases exists_strand_or_loop hfit hdraw b with hstr | ⟨hb, hraw⟩
      · rw [hcol b]
        exact key b hstr
      · -- the two darts of the loop of a curl lie on the component of its first dart
        obtain ⟨n, i⟩ := b
        have hraw' : s.rawArc (n, 1) = s.rawArc (n, 2) := hraw
        have hi : i = 1 ∨ i = 2 := hb
        obtain ⟨hc1, hc2⟩ := componentOf_loop hfit hdraw h₁ h₂ hχ n hraw'
        rcases exists_strand_or_loop hfit hdraw (n, 0) with hstr | ⟨h0, -⟩
        · have h0 :
              s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf (n, 0)) ∈ S.cups := by
            rw [hcol]
            exact key (n, 0) hstr
          rcases hi with rfl | rfl
          · exact (congrArg (fun a => s.componentColour h₁ h₂ hχ a ∈ S.cups) hc1).mpr h0
          · exact (congrArg (fun a => s.componentColour h₁ h₂ hχ a ∈ S.cups) hc2).mpr h0
        · have h0' : (0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2 := h0
          rcases h0' with h0' | h0' <;> exact absurd h0' (by decide)
    exact hgoal d
  · exact (Fin.cast hloops k).elim0

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The target row of an event with a cup contains the strand of the cup that is directed
upwards. -/
theorem SweepStep.mem_of_mem_cups : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r') {V : C},
    V ∈ s.cups → (V, true) ∈ r'
  | _, _, SweepStep.cup W _, V, h => by
    obtain rfl : V = W := List.mem_singleton.mp h
    exact List.mem_cons_self
  | _, _, SweepStep.cap _ _, V, h => absurd h List.not_mem_nil
  | _, _, SweepStep.cross _ _ _ _, V, h => absurd h List.not_mem_nil
  | _, _, SweepStep.curl _ _ _, V, h => absurd h List.not_mem_nil
  | _, _, SweepStep.shift _ s, V, h => List.mem_cons_of_mem _ (SweepStep.mem_of_mem_cups s h)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A sweep with a cup coloured `V` can be cut at a row with a strand coloured `V`. -/
theorem Sweep.exists_eq_append_of_mem_cups : ∀ {r r' : List (C × Bool)} (S : Sweep C r r')
    {V : C}, V ∈ S.cups → ∃ (r'' : List (C × Bool)) (S₁ : Sweep C r r'') (S₂ : Sweep C r'' r'),
      S = S₁.append S₂ ∧ (V, true) ∈ r''
  | _, _, Sweep.nil _, V, h => absurd h List.not_mem_nil
  | _, _, Sweep.cons s S, V, h => by
    rcases List.mem_append.mp h with h | h
    · exact ⟨_, Sweep.single s, S, rfl, s.mem_of_mem_cups h⟩
    · obtain ⟨r'', S₁, S₂, rfl, hm⟩ := Sweep.exists_eq_append_of_mem_cups S h
      exact ⟨r'', Sweep.cons s S₁, S₂, rfl, hm⟩

/-- The picture of two sweeps, one after the other: the second is drawn above the first. -/
theorem Sweep.draw_diagram_append : ∀ {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r'') (l : List (LinkStrand C)) (s : LinkState C),
    draw (S.append S').diagram l s = draw S'.diagram (draw S.diagram l s).1 (draw S.diagram l s).2
  | _, _, _, Sweep.nil _, _, _, _ => rfl
  | _, _, _, Sweep.cons t S, S', l, s =>
    Sweep.draw_diagram_append S S' (draw t.diagram l s).1 (draw t.diagram l s).2

/-- The colour of a cup of a closed sweep is the colour of a component of the link diagram
that it draws. -/
theorem Sweep.exists_colour_eq (S : Sweep C [] []) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩) {V : C}
    (hV : V ∈ S.cups) : ∃ a : D.Component, c a = V := by
  obtain ⟨s, h₁, h₂, hχ, h₃, hfit, hdraw, hX, hcol⟩ := S.exists_finished h
  cases hX
  -- the finished picture is the picture of the diagram
  have hs : s = (draw S.diagram [] (0, [], fun x => x, [], true)).2 := by
    have h1 := (drawAll_events S.diagram (Sweep.noCoupon_diagram S) [] rfl [] []
      (0, [], fun a => a, [], true)).1
    rw [List.length_nil, Sweep.events_diagram] at h1
    have h2 : (SweepEvent.drawAll S.events emptyPicture).2 =
        (draw S.diagram [] (0, [], fun x => x, [], true)).2 := by
      have h3 := congrArg Prod.snd h1
      exact h3
    exact (congrArg Prod.snd hdraw).symm.trans h2
  have hok : s.ok = true := by
    by_contra hne
    have hne' : (draw S.diagram [] (0, [], fun x => x, [], true)).2.ok = false := by
      rw [← hs]
      simpa using hne
    have h0 := LinkPicture.toCode_eq_none _ (isPlanarPairing_draw_of_ok S.diagram) hne'
    exact absurd (h0.symm.trans h) (by simp)
  -- a row with a strand of the colour of the cup
  obtain ⟨r', S₁, S₂, rfl, hm⟩ := Sweep.exists_eq_append_of_mem_cups S hV
  rw [Sweep.draw_diagram_append] at hs
  rw [hs] at hok
  obtain ⟨Q₁, -, hI₁, hl₁, hrow₁⟩ := LinkPicture.draw_spec S₁.diagram []
    (0, [], fun x => x, [], true) (fun _ => False) rfl
    ⟨fun x _ => rfl, fun x hx => absurd hx (Nat.not_lt_zero x), fun p hp => hp.elim,
      fun p q hp => hp.elim, fun k hk => absurd hk (List.not_mem_nil)⟩
    (fun a ha => absurd ha (List.not_mem_nil)) (LinkPicture.ok_of_draw_ok S₂.diagram _ _ hok)
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ (draw S₁.diagram [] (0, [], fun x => x, [], true)).1,
      a.2 = (V, true) := by
    rw [letters_flatRow] at hrow₁
    rw [← hrow₁] at hm
    exact List.mem_map.mp hm
  -- the arc of this strand ends at a crossing of the finished picture, with the same colour
  obtain ⟨Q, hQ, hI, -, -⟩ := LinkPicture.draw_spec S₂.diagram _ _ Q₁ hrow₁ hI₁ hl₁ hok
  rw [← hs] at hI
  have hQa : Q (a.1, V) := by
    have h2 := hQ _ (hl₁ a ha)
    rwa [LinkPicture.occ, hax] at h2
  have hreach := reach_drawAll (C := C) Reach.init _ hfit
  rw [hdraw] at hreach
  rcases hreach.exists_end (a := a.1) (hI.2.2.1 _ hQa) with ⟨b, hb, -⟩ | ⟨d, hd⟩
  · exact absurd hb List.not_mem_nil
  · refine ⟨(s.diagram h₁ h₂ hχ).componentOf d, ?_⟩
    rw [hcol d]
    exact hI.2.2.2.1 (_, s.colour d) (a.1, V)
      (hI.2.2.2.2 _ (List.get_mem _ d.1) _ (LinkPicture.quad_mem_occs _ d.2)) hQa hd

end RibbonDiagramB

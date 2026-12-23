/-
The Conway potential function of the link diagram drawn by a closed sweep is the amplitude of
the label model of the sweep.
-/
import Canon.Lemmas.CGP.Sweep.Colour
import Canon.Lemmas.CGP.Sweep.History
import Canon.Lemmas.CGP.Sweep.Index
import Canon.Lemmas.RibbonDiagram.Sweep.Arcs
import Canon.Lemmas.RibbonDiagram.Sweep.EventsFit
import Canon.Lemmas.RibbonDiagram.Sweep.LoopComponent
import Canon.Lemmas.RibbonDiagram.Sweep.Loops
import Canon.Lemmas.RibbonDiagram.Sweep.Split
import Canon.Lemmas.RibbonDiagram.Sweep.SplitReadout
import Canon.Lemmas.RibbonDiagram.Sweep.StateSum
import Canon.LinkPoly.ConwayPotential

/-!
# The potential function as the amplitude of the label model

For the link diagram drawn by a closed sweep, the state sum of the Conway potential function
relative to a base arc is the amplitude of the label model of the sweep cut at a strand of the
base arc; the cut amplitudes are proportional to `t - t⁻¹`, so the potential function is the
amplitude of the sweep divided by `t₀ - t₀⁻¹` for the variable `t₀` of the last cap.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace LinkPoly

open Diagram

/-- The characteristic property of the potential function: if the state sum relative to every
base arc is `v * (t - t⁻¹)`, with `t` the variable of the base arc, and the variable of one base
arc is neither `1` nor `-1`, then the potential function has the value `v`. -/
theorem conwayPotential_eq_of_potentialSum {K : Type*} [Field K] {D : PD} {o : D.Orientation}
    {y : D.Component → Kˣ} {v : K} (b₀ : D.Dart ⊕ Fin D.loops)
    (h₀ : (y (Sum.elim D.componentOf D.loopComponent b₀) : K) -
      ((y (Sum.elim D.componentOf D.loopComponent b₀))⁻¹ : Kˣ) ≠ 0)
    (h : ∀ b : D.Dart ⊕ Fin D.loops, potentialSum D o (fun d => y (D.componentOf d)) b =
      v * ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
        ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ))) :
    conwayPotential D o y = v := by
  have hu : ∃! w : K, ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => y (D.componentOf d)) b =
        w * ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ)) :=
    ⟨v, h, fun w hw => mul_right_cancel₀ h₀ ((hw b₀).symm.trans (h b₀))⟩
  unfold conwayPotential
  rw [dif_pos hu]
  exact (hu.choose_spec.2 v h).symm

end LinkPoly

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- For a closed sweep, given as a sweep `S` to the row `(V₀, -), (V₀, +)` followed by the last
cap, and the link diagram that it draws, with the variable `t V` on the components coloured `V`:
either the sweep can be cut, for every dart `b`, at a strand of the colour of `b` such that the
cut amplitude is the state sum of the potential function relative to `b`; or all the state sums
vanish and so does one cut amplitude.  The second case is that of a cap, before the last one,
that joins a region of the plane to itself. -/
theorem Sweep.potentialSum_eq_cutAmplitude_or {R : Type*} [CommRing R] {V₀ : C}
    (S : Sweep C [] [(V₀, false), (V₀, true)]) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C}
    (h : (S.append (Sweep.single (SweepStep.cap V₀ []))).diagram.linkCode = some ⟨D, o, c⟩)
    (t : C → Rˣ) :
    (∀ b : D.Dart, ∃ (r : List (C × Bool)) (S₁ : Sweep C [] r)
        (S₂ : Sweep C r [(V₀, false), (V₀, true)]) (j : Fin r.length),
        S = S₁.append S₂ ∧ (r.get j).1 = c (D.componentOf b) ∧
          LinkPoly.potentialSum D o (fun d => t (c (D.componentOf d))) (Sum.inl b) =
            Sweep.cutAmplitude t S₁ j S₂) ∨
      ((∀ b : D.Dart,
          LinkPoly.potentialSum D o (fun d => t (c (D.componentOf d))) (Sum.inl b) = 0) ∧
        ∃ (r : List (C × Bool)) (S₁ : Sweep C [] r)
          (S₂ : Sweep C r [(V₀, false), (V₀, true)]) (j : Fin r.length),
          S = S₁.append S₂ ∧ Sweep.cutAmplitude t S₁ j S₂ = 0) := by
  -- the picture of the closed sweep
  obtain ⟨L, hLdef⟩ : ∃ L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      L = (S.append (Sweep.single (SweepStep.cap V₀ []))).diagram := ⟨_, rfl⟩
  have hL : LinkPicture.NoCoupon L := by
    rw [hLdef]
    exact Sweep.noCoupon_diagram _
  have hev : RibbonDiagramB.events L 0 = S.events ++ [SweepEvent.cap 0] := by
    rw [hLdef]
    exact (Sweep.events_diagram (S.append (Sweep.single (SweepStep.cap V₀ [])))).trans
      (Sweep.events_append S (Sweep.single (SweepStep.cap V₀ [])))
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
  -- the weights of the corners
  have hwt : ∀ (n : Fin s.crossings.length) (i : ZMod 4),
      (S.weights t).getD n 0 i = LinkPoly.potentialWeight (s.diagram h₁ h₂ hχ)
        (s.orientation h₁ h₂ hχ h₃)
        (fun d => t (s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf d))) (n, i) := by
    intro n i
    have hw := Sweep.potentialWeight_eq_weights _ h t (n, i)
    rw [Sweep.weights_append] at hw
    rw [hw]
    exact congrArg (fun l : List (ZMod 4 → R) => l.getD n 0 i) (List.append_nil _).symm
  -- a cut of the sweep after `t₁` events, at the strand `q`
  have hcut : ∀ {t₁ q : ℕ}, t₁ ≤ S.events.length →
      q < (SweepEvent.drawAll (S.events.take t₁) emptyPicture).1.length →
      ∃ (r : List (C × Bool)) (S₁ : Sweep C [] r) (S₂ : Sweep C r [(V₀, false), (V₀, true)])
        (hq : q < r.length), S = S₁.append S₂ ∧
          (∀ hq' : q < (SweepEvent.drawAll (S.events.take t₁) emptyPicture).1.length,
            (r.get ⟨q, hq⟩).1 =
              ((SweepEvent.drawAll (S.events.take t₁) emptyPicture).1[q]).2.1) ∧
          Sweep.cutAmplitude t S₁ q S₂ =
            SweepEvent.readout (fun n i => (S.weights t).getD n 0 i) S.events t₁ q := by
    intro t₁ q ht₁ hq
    obtain ⟨r, S₁, S₂, rfl, rfl⟩ := Sweep.exists_eq_append S ht₁
    have htake : (S₁.append S₂).events.take S₁.events.length = S₁.events := by
      rw [Sweep.events_append, List.take_left]
    have hrow : (SweepEvent.drawAll ((S₁.append S₂).events.take S₁.events.length)
        emptyPicture).1.map Prod.snd = r := by
      rw [htake]
      exact Sweep.map_snd_drawAll_events S₁
    have hqr : q < r.length := by
      rw [← hrow, List.length_map]
      exact hq
    refine ⟨r, S₁, S₂, hqr, rfl, fun hq' => ?_, Sweep.cutAmplitude_eq_readout t S₁ S₂ q⟩
    rw [List.get_eq_getElem, List.getElem_of_eq hrow.symm hqr, List.getElem_map]
  rcases Nat.eq_zero_or_pos
    (SweepEvent.regionRun S.events emptyPicture RegionState.init).selfMerges with hself | hself
  · -- no cap before the last one joins a region to itself
    left
    have key : ∀ b : Fin s.crossings.length × ZMod 4,
        (∃ t₁ q, t₁ ≤ S.events.length ∧
          ∃ hq : q < (SweepEvent.drawAll (S.events.take t₁) emptyPicture).1.length,
            s.arcAt b = s.name ((SweepEvent.drawAll (S.events.take t₁) emptyPicture).1[q]).1 ∧
              s.colour b = ((SweepEvent.drawAll (S.events.take t₁) emptyPicture).1[q]).2.1) →
        ∃ (r : List (C × Bool)) (S₁ : Sweep C [] r)
          (S₂ : Sweep C r [(V₀, false), (V₀, true)]) (j : Fin r.length),
          S = S₁.append S₂ ∧
            (r.get j).1 = s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf b) ∧
            LinkPoly.potentialSum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃)
                (fun d => t (s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf d)))
                (Sum.inl b) =
              Sweep.cutAmplitude t S₁ j S₂ := by
      rintro b ⟨t₁, q, ht₁, hq, harc, hcol⟩
      obtain ⟨r, S₁, S₂, hqr, hS, hr, hamp⟩ := hcut ht₁ hq
      refine ⟨r, S₁, S₂, ⟨q, hqr⟩, hS, ?_, ?_⟩
      · rw [hr hq, ← hcol]
        exact (LinkPicture.linkCode_colour_componentOf L s hs h₁ h₂ hχ _ _ hcode b).symm
      · rw [hamp]
        exact potentialSum_eq_readout hfit hdraw h₁ h₂ hχ h₃ hself _ _ hwt ht₁ hq b harc
    intro b
    rcases exists_strand_or_loop hfit hdraw b with hstr | ⟨hb, hraw⟩
    · exact key b hstr
    · -- the two darts of the loop of a curl: the base arc may be moved out of the loop
      obtain ⟨n, i⟩ := b
      have hraw' : s.rawArc (n, 1) = s.rawArc (n, 2) := hraw
      have hi : i = 1 ∨ i = 2 := hb
      obtain ⟨hc1, hc2⟩ := componentOf_loop hfit hdraw h₁ h₂ hχ n hraw'
      obtain ⟨hp1, hp2⟩ := potentialSum_loop hfit hdraw h₁ h₂ hχ h₃
        (fun d => t (s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf d))) n hraw'
        (congrArg (fun a => t (s.componentColour h₁ h₂ hχ a)) hc1.symm)
      rcases exists_strand_or_loop hfit hdraw (n, 0) with hstr | ⟨h0, -⟩
      · obtain ⟨r, S₁, S₂, j, hS, hcol, hsum⟩ := key (n, 0) hstr
        rcases hi with rfl | rfl
        · exact ⟨r, S₁, S₂, j, hS, hcol.trans (congrArg _ hc1.symm), hp1.trans hsum⟩
        · exact ⟨r, S₁, S₂, j, hS, hcol.trans (congrArg _ hc2.symm), hp2.trans hsum⟩
      · have h0' : (0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2 := h0
        rcases h0' with h0' | h0' <;> exact absurd h0' (by decide)
  · -- a cap before the last one joins a region to itself
    right
    refine ⟨fun b => potentialSum_eq_zero_of_selfMerges hfit hdraw h₁ h₂ hχ h₃ hself _ b, ?_⟩
    obtain ⟨t₁, q, ht₁, hq, hzero⟩ := exists_readout_eq_zero (R := R) hfit hself
    obtain ⟨r, S₁, S₂, hqr, hS, -, hamp⟩ := hcut ht₁ hq
    exact ⟨r, S₁, S₂, ⟨q, hqr⟩, hS, hamp.trans (hzero _)⟩

/-- For a closed sweep, given as a sweep `S` to the row `(V₀, -), (V₀, +)` followed by the last
cap, the state sum of the potential function of the link diagram that it draws, relative to a
dart `b`, with the variable `t V` on the components coloured `V`, is the amplitude of `S` divided
by `t V₀ - (t V₀)⁻¹` and multiplied by `t W - (t W)⁻¹` for the colour `W` of the component
of `b`. -/
theorem Sweep.potentialSum_eq_amplitude {K : Type*} [Field K] {V₀ : C}
    (S : Sweep C [] [(V₀, false), (V₀, true)]) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C}
    (h : (S.append (Sweep.single (SweepStep.cap V₀ []))).diagram.linkCode = some ⟨D, o, c⟩)
    (t : C → Kˣ) (ht : ∀ V ∈ S.cups, (t V : K) - ((t V)⁻¹ : Kˣ) ≠ 0) (b : D.Dart) :
    LinkPoly.potentialSum D o (fun d => t (c (D.componentOf d))) (Sum.inl b) =
      S.amplitude t / ((t V₀ : K) - ((t V₀)⁻¹ : Kˣ)) *
        ((t (c (D.componentOf b)) : K) - ((t (c (D.componentOf b)))⁻¹ : Kˣ)) := by
  have h0 : (t V₀ : K) - ((t V₀)⁻¹ : Kˣ) ≠ 0 :=
    ht V₀ (S.mem_cups_of_mem (x := (V₀, false)) List.mem_cons_self)
  rcases Sweep.potentialSum_eq_cutAmplitude_or S h t with hc | ⟨hz, r, S₁, S₂, j, rfl, hcut⟩
  · obtain ⟨r, S₁, S₂, j, rfl, hcol, hsum⟩ := hc b
    have hmul := Sweep.cutAmplitude_mul t S₁ S₂ ht j
    rw [hsum, ← hcol, div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination hmul
  · have hmul := Sweep.cutAmplitude_mul t S₁ S₂ ht j
    rw [hcut, mul_zero] at hmul
    have hj : (r.get j).1 ∈ (S₁.append S₂).cups := by
      rw [Sweep.cups_append]
      exact List.mem_append_left _ (S₁.mem_cups_of_mem (List.get_mem _ _))
    have hamp : Sweep.amplitude t (S₁.append S₂) = 0 := by
      rcases mul_eq_zero.mp hmul.symm with h' | h'
      · exact absurd h' (ht _ hj)
      · exact h'
    rw [hz b, hamp, zero_div, zero_mul]

/-- For a closed sweep, given as a sweep `S` to the row `(V₀, -), (V₀, +)` followed by the last
cap, the potential function of the link diagram that it draws, at the variables `t V` on the
components coloured `V`, none of them `1` or `-1`, is the amplitude of `S` divided by
`t V₀ - (t V₀)⁻¹`. -/
theorem Sweep.conwayPotential_eq_amplitude {K : Type*} [Field K] {V₀ : C}
    (S : Sweep C [] [(V₀, false), (V₀, true)]) {D : Diagram.PD} {o : D.Orientation}
    {c : D.Component → C}
    (h : (S.append (Sweep.single (SweepStep.cap V₀ []))).diagram.linkCode = some ⟨D, o, c⟩)
    (t : C → Kˣ) (ht : ∀ V ∈ S.cups, (t V : K) - ((t V)⁻¹ : Kˣ) ≠ 0) :
    LinkPoly.conwayPotential D o (fun a => t (c a)) =
      S.amplitude t / ((t V₀ : K) - ((t V₀)⁻¹ : Kˣ)) := by
  have hloops : D.loops = 0 := Sweep.loops_eq_zero _ h
  have hcups : (S.append (Sweep.single (SweepStep.cap V₀ []))).cups = S.cups := by
    rw [Sweep.cups_append]
    exact List.append_nil _
  have hV₀ : V₀ ∈ S.cups := S.mem_cups_of_mem (x := (V₀, false)) (by simp)
  obtain ⟨a, ha⟩ := Sweep.exists_colour_eq _ h (hcups ▸ hV₀)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : D.Dart, D.componentOf b₀ = a := by
    rcases a with q | k
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨d, rfl⟩
    · exact (Fin.cast hloops k).elim0
  refine LinkPoly.conwayPotential_eq_of_potentialSum (Sum.inl b₀) ?_ fun b => ?_
  · change (t (c (D.componentOf b₀)) : K) - ((t (c (D.componentOf b₀)))⁻¹ : Kˣ) ≠ 0
    rw [hb₀, ha]
    exact ht V₀ hV₀
  · rcases b with b | k
    · exact Sweep.potentialSum_eq_amplitude S h t ht b
    · exact (Fin.cast hloops k).elim0

end RibbonDiagramB

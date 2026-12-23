/-
The linear label model of a sweep as a sum over histories.
-/
import Canon.Lemmas.CGP.Sweep.Crossings
import Canon.Lemmas.CGP.Sweep.Events
import Canon.Lemmas.CGP.Sweep.Label
import Canon.Lemmas.CGP.Sweep.Support
import Canon.Lemmas.RibbonDiagram.Sweep.Label
import Canon.LinkPoly.ConwayPotential
import Mathlib.Data.List.GetD

/-!
# The label model as a sum over histories

The transfer `Sweep.op` of a sweep is the sum over the histories of the label model of its
events (`SweepEvent.labelRun`) of the weights of the corners used, and the corner weights of the
crossings of a closed sweep are the weights `LinkPoly.potentialWeight` of the link diagram that
it draws.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

section Weights

variable {C : Type u} {R : Type*} [CommRing R]

/-- The corner weights of the crossing drawn by an event of a sweep, if it draws one. -/
def SweepStep.weights (t : C → Rˣ) : {r r' : List (C × Bool)} → SweepStep C r r' →
    List (ZMod 4 → R)
  | _, _, SweepStep.cross o a b _ => [fun i => cornerWeight o a.2 b.2 (t a.1) (t b.1) i]
  | _, _, SweepStep.curl o a _ => [fun i => cornerWeight o a.2 a.2 (t a.1) (t a.1) i]
  | _, _, SweepStep.shift _ s => s.weights t
  | _, _, _ => []

/-- The corner weights of the crossings drawn by a sweep, in the order of the crossings. -/
def Sweep.weights (t : C → Rˣ) : {r r' : List (C × Bool)} → Sweep C r r' → List (ZMod 4 → R)
  | _, _, Sweep.nil _ => []
  | _, _, Sweep.cons s S => s.weights t ++ S.weights t

/-- A sweep can be cut after any number of its events. -/
theorem Sweep.exists_eq_append {r r' : List (C × Bool)} (S : Sweep C r r') {n : ℕ}
    (hn : n ≤ S.events.length) :
    ∃ (r'' : List (C × Bool)) (S₁ : Sweep C r r'') (S₂ : Sweep C r'' r'),
      S = S₁.append S₂ ∧ S₁.events.length = n := by
  induction S generalizing n with
  | nil r =>
    refine ⟨r, Sweep.nil r, Sweep.nil r, rfl, ?_⟩
    simp only [Sweep.events, List.length_nil] at hn ⊢
    omega
  | cons s S ih =>
    cases n with
    | zero => exact ⟨_, Sweep.nil _, Sweep.cons s S, rfl, rfl⟩
    | succ n =>
      obtain ⟨r'', S₁, S₂, h, hl⟩ := ih (n := n) (by
        simp only [Sweep.events, List.length_cons] at hn
        omega)
      exact ⟨r'', Sweep.cons s S₁, S₂, by rw [Sweep.append, ← h], by
        simp only [Sweep.events, List.length_cons, hl]⟩

/-- A cup draws no crossing. -/
theorem SweepStep.weights_cup (t : C → Rˣ) (V : C) (r : List (C × Bool)) :
    (SweepStep.cup V r).weights (R := R) t = [] := rfl

/-- A cap draws no crossing. -/
theorem SweepStep.weights_cap (t : C → Rˣ) (V : C) (r : List (C × Bool)) :
    (SweepStep.cap V r).weights (R := R) t = [] := rfl

/-- The corner weights of the crossing of a crossing event. -/
theorem SweepStep.weights_cross (t : C → Rˣ) (o : Bool) (a b : C × Bool) (r : List (C × Bool)) :
    (SweepStep.cross o a b r).weights (R := R) t =
      [fun i => cornerWeight o a.2 b.2 (t a.1) (t b.1) i] := rfl

/-- The corner weights of the crossing of a curl. -/
theorem SweepStep.weights_curl (t : C → Rˣ) (o : Bool) (a : C × Bool) (r : List (C × Bool)) :
    (SweepStep.curl o a r).weights (R := R) t =
      [fun i => cornerWeight o a.2 a.2 (t a.1) (t a.1) i] := rfl

/-- A shifted event draws the crossing of the event. -/
theorem SweepStep.weights_shift (t : C → Rˣ) (x : C × Bool) {r r' : List (C × Bool)}
    (s : SweepStep C r r') : (SweepStep.shift x s).weights (R := R) t = s.weights t := rfl

/-- The corner weights of the crossings of two sweeps, one after the other. -/
theorem Sweep.weights_append (t : C → Rˣ) : ∀ {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r''), (S.append S').weights (R := R) t = S.weights t ++ S'.weights t
  | _, _, _, Sweep.nil _, _ => rfl
  | _, _, _, Sweep.cons s S, S' => by
    rw [Sweep.append, Sweep.weights, Sweep.weights, Sweep.weights_append t S S',
      List.append_assoc]

/-! ### The events of the label model and the moves of the linear model -/

/-- The label model of the event of the picture drawn by an event of a sweep, on a labelling
`pre ++ u` whose first marks `pre` belong to the strands on the left of the row of the event,
makes the moves of the event on `u`: the same labellings, and the weight of a move is the
weight of the corner that the label model records (`1` when it records none).  The label model
records a corner exactly when the event draws a crossing. -/
theorem SweepStep.map_labelSucc_event (t : C → Rˣ) : ∀ {r r' : List (C × Bool)}
    (s : SweepStep C r r') (pre u : List Bool), u.length = r.length + 1 →
      (SweepEvent.labelSucc (s.event pre.length) (pre ++ u)).map
          (fun y => (y.1, y.2.elim (1 : R) fun i => (s.weights t).getD 0 0 i)) =
        (s.moves t u).map (fun q => (pre ++ q.1, q.2)) ∧
      ∀ y ∈ SweepEvent.labelSucc (s.event pre.length) (pre ++ u),
        y.2.toList.length = (s.weights (R := R) t).length
  | _, _, SweepStep.cup V r, pre, u, hu => by
    match u, hu with
    | x :: l, _ =>
      rw [SweepStep.moves_cup, SweepStep.weights_cup]
      show (SweepEvent.labelSucc (SweepEvent.cup pre.length V) (pre ++ x :: l)).map _ = _ ∧
        ∀ y ∈ SweepEvent.labelSucc (SweepEvent.cup pre.length V) (pre ++ x :: l), _
      simp only [SweepEvent.labelSucc, List.drop_left, List.take_left]
      cases x <;> simp
  | _, _, SweepStep.cap V r, pre, u, hu => by
    match u, hu with
    | x :: m :: y :: l, _ =>
      rw [SweepStep.moves_cap, SweepStep.weights_cap]
      show (SweepEvent.labelSucc (SweepEvent.cap pre.length) (pre ++ x :: m :: y :: l)).map _ = _ ∧
        ∀ z ∈ SweepEvent.labelSucc (SweepEvent.cap pre.length) (pre ++ x :: m :: y :: l), _
      simp only [SweepEvent.labelSucc, List.drop_left, List.take_left]
      cases x <;> cases m <;> cases y <;> simp
  | _, _, SweepStep.cross o a b r, pre, u, hu => by
    match u, hu with
    | x :: m :: y :: l, _ =>
      rw [SweepStep.moves_cross, SweepStep.weights_cross]
      show (SweepEvent.labelSucc (SweepEvent.cross pre.length o)
          (pre ++ x :: m :: y :: l)).map _ = _ ∧
        ∀ z ∈ SweepEvent.labelSucc (SweepEvent.cross pre.length o) (pre ++ x :: m :: y :: l), _
      simp only [SweepEvent.labelSucc, List.drop_left, List.take_left]
      cases x <;> cases m <;> cases y <;> simp
  | _, _, SweepStep.curl o a r, pre, u, _ => by
    rw [SweepStep.moves_curl, SweepStep.weights_curl]
    show (SweepEvent.labelSucc (SweepEvent.curl pre.length o) (pre ++ u)).map _ = _ ∧
      ∀ z ∈ SweepEvent.labelSucc (SweepEvent.curl pre.length o) (pre ++ u), _
    simp only [SweepEvent.labelSucc]
    simp
  | _, _, SweepStep.shift x (r := r) (r' := r') s, pre, u, hu => by
    match u, hu with
    | x₀ :: u', hu =>
      have hu' : u'.length = r.length + 1 := by simpa using hu
      have ih := SweepStep.map_labelSucc_event t s (pre ++ [x₀]) u' hu'
      rw [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at ih
      rw [SweepStep.moves_shift, SweepStep.weights_shift]
      refine ⟨?_, ih.2⟩
      show (SweepEvent.labelSucc (s.event (pre.length + 1)) (pre ++ x₀ :: u')).map _ = _
      rw [ih.1, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp

/-! ### Histories and combinations of labellings -/

/-- The weight of the empty history. -/
theorem SweepEvent.histWeight_nil (wt : ℕ → ZMod 4 → R) : SweepEvent.histWeight wt [] = 1 := by
  simp [SweepEvent.histWeight]

/-- The weight of a history with one more corner. -/
theorem SweepEvent.histWeight_append_singleton (wt : ℕ → ZMod 4 → R) (s : List (ZMod 4))
    (i : ZMod 4) :
    SweepEvent.histWeight wt (s ++ [i]) = SweepEvent.histWeight wt s * wt s.length i := by
  simp [SweepEvent.histWeight, List.zipIdx_append]

/-- The combination of labellings of a list of histories: the sum of the labellings of the
histories, each with the weight of the corners used. -/
noncomputable def SweepEvent.histVec (wt : ℕ → ZMod 4 → R) (st : List SweepEvent.LabelHist) :
    List Bool →₀ R :=
  (st.map fun h => Finsupp.single h.1 (SweepEvent.histWeight wt h.2)).sum

/-- The combination of labellings of the empty list of histories. -/
theorem SweepEvent.histVec_nil (wt : ℕ → ZMod 4 → R) : SweepEvent.histVec wt [] = 0 := rfl

/-- The combination of labellings of a list of histories with one more history. -/
theorem SweepEvent.histVec_cons (wt : ℕ → ZMod 4 → R) (h : SweepEvent.LabelHist)
    (st : List SweepEvent.LabelHist) :
    SweepEvent.histVec wt (h :: st) =
      Finsupp.single h.1 (SweepEvent.histWeight wt h.2) + SweepEvent.histVec wt st := by
  simp [SweepEvent.histVec]

/-- The combination of labellings of two lists of histories. -/
theorem SweepEvent.histVec_append (wt : ℕ → ZMod 4 → R) (st st' : List SweepEvent.LabelHist) :
    SweepEvent.histVec wt (st ++ st') =
      SweepEvent.histVec wt st + SweepEvent.histVec wt st' := by
  simp [SweepEvent.histVec]

/-- The coefficient of a labelling in the combination of a list of histories: the sum of the
weights of the histories that end with this labelling. -/
theorem SweepEvent.histVec_apply (wt : ℕ → ZMod 4 → R) (st : List SweepEvent.LabelHist)
    (u : List Bool) :
    SweepEvent.histVec wt st u =
      ((st.filter fun x => x.1 = u).map fun x => SweepEvent.histWeight wt x.2).sum := by
  induction st with
  | nil => simp [SweepEvent.histVec_nil]
  | cons h st ih =>
    rw [SweepEvent.histVec_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.filter_cons]
    by_cases hu : h.1 = u <;> simp [hu]

/-- One event of the label model on a list of histories with one more history. -/
theorem SweepEvent.labelStep_cons (e : SweepEvent C) (x : SweepEvent.LabelHist)
    (st : List SweepEvent.LabelHist) :
    e.labelStep (x :: st) =
      ((e.labelSucc x.1).map fun y =>
        (y.1, match y.2 with
          | some i => x.2 ++ [i]
          | none => x.2)) ++ e.labelStep st := by
  rw [SweepEvent.labelStep, List.flatMap_cons]
  rfl

/-- The transfer of an event of a sweep on the combination of a history is the combination of
the histories that the label model of its event makes of it, when the weights `wt` of the
corners give the crossing of the event, the one after the crossings of the history, the corner
weights of the event. -/
theorem SweepStep.op_histVec_singleton (t : C → Rˣ) {r r' : List (C × Bool)}
    (s : SweepStep C r r') (wt : ℕ → ZMod 4 → R) (x : SweepEvent.LabelHist)
    (hx : x.1.length = r.length + 1)
    (hwt : 0 < (s.weights (R := R) t).length → wt x.2.length = (s.weights t).getD 0 0) :
    s.op t (Finsupp.single x.1 (SweepEvent.histWeight wt x.2)) =
      SweepEvent.histVec wt ((SweepEvent.labelSucc (s.event 0) x.1).map fun y =>
        (y.1, match y.2 with
          | some i => x.2 ++ [i]
          | none => x.2)) := by
  obtain ⟨h1, h2⟩ := SweepStep.map_labelSucc_event (R := R) t s [] x.1 hx
  simp only [List.length_nil, List.nil_append, Prod.mk.eta, List.map_id'] at h1 h2
  rw [SweepStep.op, Finsupp.linearCombination_single, ← h1, List.map_map, List.smul_sum,
    List.map_map, SweepEvent.histVec, List.map_map]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  have hy2 := h2 y hy
  simp only [Function.comp_apply, Finsupp.smul_single, smul_eq_mul]
  congr 1
  match hy' : y.2 with
  | none => simp
  | some i =>
    rw [hy'] at hy2
    simp only [Option.elim_some, SweepEvent.histWeight_append_singleton]
    rw [hwt (by rw [← hy2]; simp)]

/-- The transfer of an event of a sweep on the combination of a list of histories is the
combination of the histories that the label model of its event makes of them, when the weights
`wt` give the crossing of the event, the one after the `n₀` crossings of the histories, the
corner weights of the event.  The new histories label the target row and have one more corner
if the event draws a crossing. -/
theorem SweepStep.op_histVec (t : C → Rˣ) {r r' : List (C × Bool)} (s : SweepStep C r r')
    (wt : ℕ → ZMod 4 → R) (n₀ : ℕ) (st : List SweepEvent.LabelHist)
    (hst : ∀ h ∈ st, h.1.length = r.length + 1 ∧ h.2.length = n₀)
    (hwt : 0 < (s.weights (R := R) t).length → wt n₀ = (s.weights t).getD 0 0) :
    s.op t (SweepEvent.histVec wt st) =
        SweepEvent.histVec wt (SweepEvent.labelStep (s.event 0) st) ∧
      ∀ h ∈ SweepEvent.labelStep (s.event 0) st,
        h.1.length = r'.length + 1 ∧ h.2.length = n₀ + (s.weights (R := R) t).length := by
  induction st with
  | nil => exact ⟨by simp [SweepEvent.histVec_nil, SweepEvent.labelStep], by
      simp [SweepEvent.labelStep]⟩
  | cons x st ih =>
    obtain ⟨ih1, ih2⟩ := ih fun h hh => hst h (List.mem_cons_of_mem _ hh)
    obtain ⟨hx1, hx2⟩ := hst x List.mem_cons_self
    refine ⟨?_, fun h hh => ?_⟩
    · rw [SweepEvent.histVec_cons, map_add, ih1, SweepEvent.labelStep_cons,
        SweepEvent.histVec_append,
        SweepStep.op_histVec_singleton t s wt x hx1 (by rw [hx2]; exact hwt)]
    · rw [SweepEvent.labelStep_cons, List.mem_append] at hh
      rcases hh with hh | hh
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hh
        obtain ⟨h1, h2⟩ := SweepStep.map_labelSucc_event (R := R) t s [] x.1 hx1
        simp only [List.length_nil, List.nil_append, Prod.mk.eta, List.map_id'] at h1 h2
        have hy2 := h2 y hy
        have hmem : (y.1, y.2.elim (1 : R) fun i => (s.weights t).getD 0 0 i) ∈ s.moves t x.1 := by
          rw [← h1]
          exact List.mem_map_of_mem hy
        refine ⟨(SweepStep.moves_spec t s x.1 hx1 _ hmem).1, ?_⟩
        match hy' : y.2 with
        | none =>
          rw [hy'] at hy2
          simp only
          rw [hx2, ← hy2]
          simp
        | some i =>
          rw [hy'] at hy2
          simp only [List.length_append, List.length_singleton]
          rw [hx2, ← hy2]
          simp
      · exact ih2 h hh

/-- The transfer of a sweep on the combination of a list of histories is the combination of the
histories that the label model of its events makes of them, when the weights `wt` give the
crossings of the sweep, which come after the `n₀` crossings of the histories, their corner
weights. -/
theorem Sweep.op_histVec (t : C → Rˣ) : ∀ {r r' : List (C × Bool)} (S : Sweep C r r')
    (wt : ℕ → ZMod 4 → R) (n₀ : ℕ) (st : List SweepEvent.LabelHist),
    (∀ h ∈ st, h.1.length = r.length + 1 ∧ h.2.length = n₀) →
    (∀ c < (S.weights (R := R) t).length, wt (n₀ + c) = (S.weights t).getD c 0) →
    S.op t (SweepEvent.histVec wt st) = SweepEvent.histVec wt (SweepEvent.labelRun S.events st) ∧
      ∀ h ∈ SweepEvent.labelRun S.events st,
        h.1.length = r'.length + 1 ∧ h.2.length = n₀ + (S.weights (R := R) t).length
  | _, _, Sweep.nil _, _, _, _, hst, _ => ⟨rfl, fun h hh => by simpa [Sweep.weights] using hst h hh⟩
  | _, _, Sweep.cons s S, wt, n₀, st, hst, hwt => by
    have hw : (Sweep.cons s S).weights (R := R) t = s.weights t ++ S.weights t := rfl
    obtain ⟨h1, h2⟩ := SweepStep.op_histVec t s wt n₀ st hst (fun h0 => by
      have := hwt 0 (by rw [hw, List.length_append]; omega)
      rw [Nat.add_zero] at this
      rw [this, hw, List.getD_append _ _ _ _ h0])
    obtain ⟨h3, h4⟩ := Sweep.op_histVec t S wt (n₀ + (s.weights (R := R) t).length)
      (SweepEvent.labelStep (s.event 0) st) h2 (fun c hc => by
        have := hwt ((s.weights (R := R) t).length + c) (by rw [hw, List.length_append]; omega)
        rw [Nat.add_assoc, this, hw, List.getD_append_right _ _ _ _ (by omega)]
        congr 1
        omega)
    refine ⟨?_, fun h hh => ?_⟩
    · show S.op t (s.op t (SweepEvent.histVec wt st)) = _
      rw [h1, h3]
      rfl
    · have := h4 h hh
      rw [hw, List.length_append, ← Nat.add_assoc]
      exact this

/-! ### The cut -/

/-- The cut of a strand on a labelling, by its marks next to the strand: either the labelling
has `true` on both intervals next to the strand, or the cut kills it. -/
theorem drop_eq_true_true_or (j : ℕ) : ∀ l : List Bool,
    (∃ post, l.drop j = true :: true :: post ∧ l.getD j false = true ∧
      l.getD (j + 1) false = true ∧
      (l.set j false).set (j + 1) false = l.take j ++ false :: false :: post) ∨
    ((∀ post, l.drop j ≠ true :: true :: post) ∧
      (l.getD j false && l.getD (j + 1) false) = false) := by
  induction j with
  | zero =>
    intro l
    match l with
    | [] => exact Or.inr ⟨by simp, by simp⟩
    | [a] => exact Or.inr ⟨by simp, by simp⟩
    | a :: b :: post =>
      cases a <;> cases b
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inl ⟨post, by simp, by simp, by simp, by simp⟩
  | succ j ih =>
    intro l
    match l with
    | [] => exact Or.inr ⟨by simp, by simp⟩
    | a :: l' =>
      rcases ih l' with ⟨post, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨post, by simpa using h1, by simpa using h2, by simpa using h3, by
          simp [h4]⟩
      · exact Or.inr ⟨by simpa using h1, by simpa using h2⟩

/-- The cut of a strand on the combination of a list of histories is the combination of the cut
histories. -/
theorem cutOp_histVec (wt : ℕ → ZMod 4 → R) (j : ℕ) (st : List SweepEvent.LabelHist) :
    cutOp j (SweepEvent.histVec wt st) = SweepEvent.histVec wt (SweepEvent.labelCut j st) := by
  induction st with
  | nil => simp [SweepEvent.histVec_nil, SweepEvent.labelCut]
  | cons x st ih =>
    have hcons : SweepEvent.labelCut j (x :: st) =
        SweepEvent.labelCut j [x] ++ SweepEvent.labelCut j st := by
      simp [SweepEvent.labelCut]
    rw [SweepEvent.histVec_cons, map_add, ih, hcons, SweepEvent.histVec_append]
    congr 1
    rw [cutOp, Finsupp.linearCombination_single]
    rcases drop_eq_true_true_or j x.1 with ⟨post, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · rw [h2, h3, h4]
      simp [SweepEvent.labelCut, h1, SweepEvent.histVec]
    · rw [h2]
      have : SweepEvent.labelCut j [x] = [] := by
        rw [SweepEvent.labelCut, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        split
        · rename_i post heq
          exact absurd heq (h1 post)
        · rfl
      rw [this, SweepEvent.histVec_nil]
      simp

/-- The cut histories have the corners and the number of marks of the histories cut. -/
theorem SweepEvent.mem_labelCut {j : ℕ} {st : List SweepEvent.LabelHist}
    {h : SweepEvent.LabelHist} (hh : h ∈ SweepEvent.labelCut j st) :
    ∃ x ∈ st, h.1.length = x.1.length ∧ h.2 = x.2 := by
  simp only [SweepEvent.labelCut, List.mem_flatMap] at hh
  obtain ⟨x, hx, hh⟩ := hh
  refine ⟨x, hx, ?_⟩
  split at hh
  · rename_i post heq
    simp only [List.mem_singleton] at hh
    subst hh
    refine ⟨?_, rfl⟩
    have := congrArg List.length (List.take_append_drop j x.1)
    rw [heq] at this
    simp only [List.length_append, List.length_cons] at this ⊢
    omega
  · simp at hh

/-- The amplitude of a sweep cut at a strand is the read-out of the label model of its events,
with the corner weights of its crossings. -/
theorem Sweep.cutAmplitude_eq_readout (t : C → Rˣ) {r : List (C × Bool)} {x y : C × Bool}
    (S₁ : Sweep C [] r) (S₂ : Sweep C r [x, y]) (j : ℕ) :
    Sweep.cutAmplitude t S₁ j S₂ =
      SweepEvent.readout (fun c i => ((S₁.append S₂).weights t).getD c 0 i)
        (S₁.append S₂).events S₁.events.length j := by
  set wt : ℕ → ZMod 4 → R := fun c i => ((S₁.append S₂).weights t).getD c 0 i with hwt
  have hw : ∀ c, wt c = ((S₁.append S₂).weights t).getD c 0 := fun c => rfl
  have h0 : (Finsupp.single [true] 1 : List Bool →₀ R) =
      SweepEvent.histVec wt [([true], [])] := by
    simp [SweepEvent.histVec, SweepEvent.histWeight_nil]
  obtain ⟨h1, h1'⟩ := Sweep.op_histVec t S₁ wt 0 [([true], [])] (by simp) (fun c hc => by
    rw [Nat.zero_add, hw, Sweep.weights_append, List.getD_append _ _ _ _ hc])
  obtain ⟨h2, -⟩ := Sweep.op_histVec t S₂ wt (0 + (S₁.weights (R := R) t).length)
    (SweepEvent.labelCut j (SweepEvent.labelRun S₁.events [([true], [])])) (fun h hh => by
      obtain ⟨x', hx', hl, hc⟩ := SweepEvent.mem_labelCut hh
      obtain ⟨ha, hb⟩ := h1' x' hx'
      exact ⟨by rw [hl, ha], by rw [hc, hb]⟩) (fun c hc => by
      rw [hw, Sweep.weights_append, Nat.zero_add, List.getD_append_right _ _ _ _ (by omega)]
      congr 1
      omega)
  rw [Sweep.cutAmplitude, h0, h1, cutOp_histVec, h2, SweepEvent.histVec_apply,
    SweepEvent.readout, Sweep.events_append, List.take_left, List.drop_left]

/-- The corner weights of the crossing drawn by an event are the corner weights of its two
strands and its over bit. -/
theorem SweepStep.weights_eq_map (t : C → Rˣ) :
    ∀ {r r' : List (C × Bool)} (s : SweepStep C r r'),
      s.weights t = s.crossingData.map fun q (i : ZMod 4) =>
        cornerWeight q.2.2 q.1.2 q.2.1.2 (t q.1.1) (t q.2.1.1) i
  | _, _, SweepStep.cup _ _ => rfl
  | _, _, SweepStep.cap _ _ => rfl
  | _, _, SweepStep.cross _ _ _ _ => rfl
  | _, _, SweepStep.curl _ _ _ => rfl
  | _, _, SweepStep.shift _ s => SweepStep.weights_eq_map t s

/-- The corner weights of the crossings drawn by a sweep are the corner weights of their two
strands and their over bits. -/
theorem Sweep.weights_eq_map (t : C → Rˣ) :
    ∀ {r r' : List (C × Bool)} (S : Sweep C r r'),
      S.weights t = S.crossingData.map fun q (i : ZMod 4) =>
        cornerWeight q.2.2 q.1.2 q.2.1.2 (t q.1.1) (t q.2.1.1) i
  | _, _, Sweep.nil _ => rfl
  | _, _, Sweep.cons s S => by
    show s.weights t ++ S.weights t = _
    rw [SweepStep.weights_eq_map, Sweep.weights_eq_map t S, ← List.map_append]
    rfl

/-- The weight of a corner of a crossing of an oriented link diagram is the corner weight of the
label model, when the crossing is drawn by a strand from the bottom left and a strand from the
bottom right with the over bit `ob`, the directions `sa`, `sb` and the variables `ta`, `tb`. -/
theorem potentialWeight_eq_cornerWeight (D : Diagram.PD) (o : D.Orientation) (x : D.Dart → Rˣ)
    (e : D.Crossing) (i : ZMod 4) (ob sa sb : Bool) (ta tb : Rˣ) (hodd : D.oddOver e = ob)
    (hout : ∀ j : ZMod 4, o.out (e, j) = quad (!sa, !sb, sa, sb) j) (h0 : x (e, 0) = ta)
    (h1 : x (e, 1) = tb) :
    LinkPoly.potentialWeight D o x (e, i) = cornerWeight ob sa sb ta tb i := by
  have hs : D.sign o e = if ((!sa) == (!sb)) != ob then 1 else -1 := by
    rw [Diagram.PD.sign, hout 0, hout 1, hodd]
    rfl
  unfold LinkPoly.potentialWeight cornerWeight
  simp only [hs, hout, hodd]
  generalize quad (!sa, !sb, sa, sb) (i - 1) = b₁
  generalize quad (!sa, !sb, sa, sb) i = b₂
  cases ob <;> cases sa <;> cases sb <;> cases b₁ <;> cases b₂ <;> simp [h0, h1]

end Weights

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : Type*} [CommRing R]

/-- The corner weights of the crossings of a closed sweep are the weights of the corners of the
link diagram that it draws, with the variable `t V` on the components coloured `V`. -/
theorem Sweep.potentialWeight_eq_weights (S : Sweep C [] []) {D : Diagram.PD}
    {o : D.Orientation} {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩)
    (t : C → Rˣ) (d : D.Dart) :
    LinkPoly.potentialWeight D o (fun d => t (c (D.componentOf d))) d =
      (S.weights t).getD d.1 0 d.2 := by
  obtain ⟨q, hq, hspec⟩ := S.exists_crossings h
  obtain ⟨e, i⟩ := d
  obtain ⟨hodd, hout, hcol⟩ := hspec e
  have hget : (S.weights t).getD e 0 = fun i : ZMod 4 =>
      cornerWeight (q e).2.2 (q e).1.2 (q e).2.1.2 (t (q e).1.1) (t (q e).2.1.1) i := by
    rw [S.weights_eq_map, ← hq, List.map_ofFn, List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
    rfl
  rw [hget]
  exact potentialWeight_eq_cornerWeight D o _ e i _ _ _ _ _ hodd hout (congrArg t (hcol 0))
    (congrArg t (hcol 1))

end RibbonDiagramB

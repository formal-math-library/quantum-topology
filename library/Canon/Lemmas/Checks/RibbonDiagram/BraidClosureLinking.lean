import Canon.Lemmas.Checks.RibbonDiagram.BraidPicture
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.RibbonDiagram.LinkCode
import Canon.Lemmas.RibbonDiagram.Sweep.EventsFit
import Canon.RibbonDiagram.BraidClosure

/-!
# The framed link of the closure of a braid

The closure `RibbonDiagramB.braidClosure` of a braid word is a ribbon graph without coupons, that
is, a framed oriented link with the framing of the plane.  This file compares the link diagram that
it draws with the word: the components are the cycles of the permutation of the braid, and the
linking matrix of the diagram is the linking matrix `ReshetikhinTuraev.linkingMatrix` of the word.
So a component has its writhe in the braid as framing.

## Main results

* `Checks.BraidPicture.events_braidClosure`: the events of the picture of a closed braid.
* `Checks.BraidPicture.labelling_closure`: the labellings of the arcs of this picture.
* `Checks.BraidPicture.exists_linkingMatrix_eq`: the linking matrix of the closure of a braid.
-/

universe v u

open CategoryTheory RibbonDiagramB LinkPicture SweepEvent

namespace Checks.BraidPicture

open Checks.ArcLabels

/-- The events of the nested cups from which the closure of a braid starts. -/
def cupEvents {C : Type u} (V : C) (k : ℕ) : List (SweepEvent C) :=
  (List.range k).map fun j => SweepEvent.cup j V

/-- The strands directed upwards of nested cups. -/
def upStrands {C : Type u} (V : C) (k : ℕ) : List (LinkStrand C) :=
  (List.range k).map fun j => (j, V, true)

/-- The strands directed downwards of nested cups. -/
def downStrands {C : Type u} (V : C) (k : ℕ) : List (LinkStrand C) :=
  ((List.range k).map fun j => (j, V, false)).reverse

/-- The picture of nested cups. -/
theorem drawAll_cupEvents {C : Type u} (V : C) (k : ℕ) : drawAll (cupEvents V k) emptyPicture =
    (upStrands V k ++ downStrands V k, (k, [], fun a => a, [], true)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := draw_cup_append V (upStrands V k) (downStrands V k) (k, [], fun a => a, [], true)
    have hk : (upStrands V k).length = k := by simp [upStrands]
    rw [hk] at h
    rw [cupEvents, List.range_succ, List.map_append, drawAll_append]
    refine (congrArg (fun x => drawAll [SweepEvent.cup k V] x) ih).trans (h.trans ?_)
    simp [upStrands, downStrands, List.range_succ, LinkState.fresh, LinkState.crossings,
      LinkState.name, LinkState.circles, LinkState.ok]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (V : C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The row of `k` ends has `k` strands. -/
theorem width_strands (k : ℕ) : width (strands V k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

/-- The event of a letter. -/
theorem events_braidLetter (s : Bool) : ∀ (k i p : ℕ), i + 1 < k →
    events (braidLetter V s k i) p = [SweepEvent.cross (p + i) (!s)]
  | 0, _, _, h => absurd h (by omega)
  | 1, _, _, h => absurd h (by omega)
  | k + 2, i, p, h => by
    by_cases hik : i = k
    · have e : braidLetter V s (k + 2) i =
          (RibbonDiagramB.struct (MonoidalCategory.associator (strands V k)
              (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))).hom).comp
            (((RibbonDiagramB.id (strands V k)).tensor
                (bif s then RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
                    (FreeMonoidalCategory.of (V, true))
                  else RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
                    (FreeMonoidalCategory.of (V, true)))).comp
              (RibbonDiagramB.struct (MonoidalCategory.associator (strands V k)
                (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))).inv)) := by
        show (if i = k then _ else _) = _
        exact if_pos hik
      rw [e, hik]
      cases s <;>
        simp [events, width_strands, width, SweepEvent.crossRows, SweepEvent.crossOne]
    · have e : braidLetter V s (k + 2) i = (braidLetter V s (k + 1) i).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))) := by
        show (if i = k then _ else _) = _
        exact if_neg hik
      rw [e]
      exact (List.append_nil _).trans (events_braidLetter s (k + 1) i p (by omega))

/-- The events of a braid word. -/
theorem events_braidWord {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    events (braidWord V n (w.map fun x => (x.1.val, x.2))) 0 = letterEvents w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, braidWord, events, ih, letterEvents, events_braidLetter V _ _ _ _
      (by have := l.1.isLt; omega), zero_add]

/-- The events of the closure of the last strand. -/
theorem events_closeLast {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (V, true)))
      (Y.tensor (FreeMonoidalCategory.of (V, true)))) (p : ℕ) :
    events (closeLast V f) p = SweepEvent.cup (p + width X) V :: (events f p ++
      [SweepEvent.curl (p + width Y) false, SweepEvent.cross (p + width Y) false,
        SweepEvent.cap (p + width Y)]) := by
  simp [closeLast, events, width, SweepEvent.fullTwist, SweepEvent.crossRows,
    SweepEvent.crossOne]

/-- The events of the closure of all strands. -/
theorem events_closeStrands : ∀ (k : ℕ)
    (f : RibbonDiagramB C (strands V (k + 1)) (strands V (k + 1))),
    SweepEvent.cup 0 V :: (events (closeStrands V k f) 0 ++
        [SweepEvent.curl 0 false, SweepEvent.cross 0 false, SweepEvent.cap 0]) =
      cupEvents V (k + 1) ++ (events f 0 ++ closingEvents (k + 1))
  | 0, f => rfl
  | k + 1, f => by
    refine (events_closeStrands k (closeLast V f)).trans ?_
    refine (congrArg (fun l => cupEvents V (k + 1) ++ (l ++ closingEvents (k + 1)))
      (events_closeLast V (X := strands V (k + 1)) (Y := strands V (k + 1)) f 0)).trans ?_
    rw [width_strands, zero_add, closingEvents.eq_def (k + 1 + 1), cupEvents, cupEvents,
      List.range_succ (n := k + 1)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    rfl

/-- The events of the closure of a braid on at least one strand. -/
theorem events_braidClosure_succ {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    events (braidClosure V w) 0 =
      cupEvents V (m + 1) ++ (letterEvents w ++ closingEvents (m + 1)) := by
  rw [← events_braidWord V w, ← events_closeStrands V m]
  simp [braidClosure, braidTangle, RibbonDiagramB.closure, nestedCup, nestedCap, dualRow, events,
    width, SweepEvent.fullTwist, SweepEvent.crossRows, SweepEvent.crossOne]
  rfl

section Picture

variable {C : Type u}

/-- The arcs of the strands of nested cups are numbered from the left. -/
theorem arc_upStrands (V : C) {k : ℕ} (q : Fin k) : arc (upStrands V k) q = q := by
  simp [arc, upStrands]

/-- The strands directed downwards carry the labels of the strands directed upwards in the reverse
order. -/
theorem map_downStrands {K : Type} (lab : ℕ → K) (V : C) (k : ℕ) :
    ((downStrands V k).map fun a => lab a.1) = ((List.range k).map lab).reverse := by
  simp [downStrands, List.map_reverse, Function.comp_def]

/-- The labels of a row, by the positions. -/
theorem map_eq_map_range_iff {K : Type} (lab : ℕ → K) (U : List (LinkStrand C)) {k : ℕ}
    (hU : U.length = k) (x : ℕ → K) : ((List.range k).map x = U.map fun a => lab a.1) ↔
      ∀ q : Fin k, lab (arc U q) = x q := by
  subst hU
  constructor
  · intro h q
    have := congrArg (fun l => l[q.val]?) h
    simp only [List.getElem?_map, List.getElem?_range q.isLt, List.getElem?_eq_getElem q.isLt,
      Option.map_some, Option.some.injEq] at this
    rw [arc_of_lt q.isLt, this]
  · intro h
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < U.length := by simpa using h1
    have := h ⟨i, hi⟩
    rw [arc_of_lt hi] at this
    simp [this]

/-- No letter of a braid word is a cap or a cup. -/
theorem eq_cross_of_mem_letterEvents {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : SweepEvent C}
    (h : e ∈ letterEvents w) : ∃ p o, e = SweepEvent.cross p o := by
  induction w with
  | nil => exact absurd h List.not_mem_nil
  | cons l w ih =>
    rcases List.mem_append.1 h with h | h
    · exact ih h
    · exact ⟨_, _, List.mem_singleton.1 h⟩

/-- No event of the closing arcs is a cup. -/
theorem ne_cup_of_mem_closingEvents {k : ℕ} {e : SweepEvent C} (h : e ∈ closingEvents k) (p : ℕ)
    (V : C) : e ≠ SweepEvent.cup p V := by
  induction k with
  | zero => exact absurd h List.not_mem_nil
  | succ k ih =>
    simp only [closingEvents, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · nofun
    · nofun
    · nofun
    · exact ih h

/-- **The labellings of the picture of a closed braid.**  They are the functions of the strand that
are constant on the cycles of the permutation of the braid, and the signed numbers of crossings of
two labels are those of the word. -/
theorem labelling_closure (V : C) {n : ℕ} (w : List (Fin (n - 1) × Bool)) {s : LinkState C}
    (hfit : AllFit (cupEvents V n ++ (letterEvents w ++ closingEvents n)) emptyPicture)
    (hdraw : drawAll (cupEvents V n ++ (letterEvents w ++ closingEvents n)) emptyPicture =
      ([], s)) : n ≤ s.fresh ∧
    (∀ (K : Type) [DecidableEq K] (lab : ℕ → K), IsLabelling lab s →
      (∀ q : Fin n, lab (Braid.strandPerm w q) = lab q) ∧
      (∀ A B, crossingSum lab A B s.crossings = ∑ a : Fin n, ∑ b : Fin n,
        if lab a = A ∧ lab b = B then ReshetikhinTuraev.crossing w a b else 0) ∧
      ∀ z < s.fresh, ∃ q : Fin n, lab z = lab q) ∧
    ∀ (K : Type) (x : ℕ → K), (∀ q : Fin n, x (Braid.strandPerm w q) = x q) →
      ∃ lab : ℕ → K, IsLabelling lab s ∧ ∀ q : Fin n, lab q = x q := by
  classical
  obtain ⟨hf₀, hf⟩ := allFit_append.1 hfit
  have hr₀ := reach_drawAll (C := C) Reach.init _ hf₀
  rw [drawAll_cupEvents] at hf hr₀
  rw [drawAll_append, drawAll_cupEvents] at hdraw
  have hdown : ∀ a ∈ downStrands V n, a.2.2 = false := by simp [downStrands]
  obtain ⟨U, s₁, e₁, hU, hup, hlet⟩ := exists_letters w (upStrands V n) (downStrands V n)
    (n, [], fun a => a, [], true) (by simp [upStrands]) (by simp [upStrands])
  obtain ⟨hf₁, hf₂⟩ := allFit_append.1 hf
  have hr₁ := reach_drawAll hr₀ _ hf₁
  rw [e₁] at hf₂ hr₁
  obtain ⟨s₂, e₂, hclo⟩ := exists_closing U (downStrands V n) s₁ (by simp [downStrands, hU]) hup
    hdown
  rw [hU] at e₂
  have hs : s₂ = s := by
    rw [drawAll_append, e₁, e₂] at hdraw
    exact congrArg Prod.snd hdraw
  subst hs
  have hn : n ≤ s₁.fresh := by
    have := fresh_le_drawAll (letterEvents w)
      (upStrands V n ++ downStrands V n, (n, [], fun a => a, [], true))
    rw [e₁] at this
    exact this
  have hn₂ : s₁.fresh ≤ s₂.fresh := by
    have := fresh_le_drawAll (closingEvents n) (U ++ downStrands V n, s₁)
    rw [e₂] at this
    exact this
  refine ⟨hn.trans hn₂, fun K _ lab h => ?_, fun K x hx => ?_⟩
  · have h₁ : IsLabelling lab s₁ := IsLabelling.of_drawAll (es := closingEvents n)
      (x := (U ++ downStrands V n, s₁)) (by rw [e₂]; exact h)
    obtain ⟨hperm, hsum⟩ := hlet K lab h₁
    obtain ⟨hmap, hsum'⟩ := hclo K lab h
    rw [map_downStrands, List.reverse_inj, map_eq_map_range_iff lab U hU] at hmap
    refine ⟨fun q => ?_, fun A B => ?_, fun z hz => ?_⟩
    · rw [← hmap q, hperm q, arc_upStrands]
    · rw [hsum', hsum A B (fun q => lab q) 1 hmap]
      exact zero_add _
    · obtain ⟨y, hy, hzy⟩ := IsLabelling.exists_eq (lab := lab) hr₀ hf
        (fun e he p V' => by
          rcases List.mem_append.1 he with he | he
          · obtain ⟨_, _, rfl⟩ := eq_cross_of_mem_letterEvents he
            nofun
          · exact ne_cup_of_mem_closingEvents he p V')
        (by rw [drawAll_append, e₁, e₂]; exact h) (z := z)
        (by rw [drawAll_append, e₁, e₂]; exact hz)
      exact ⟨⟨y, hy⟩, hzy⟩
  · have h₀ : IsLabelling x ((n, [], fun a => a, [], true) : LinkState C) :=
      ⟨fun k hk => absurd hk List.not_mem_nil, fun a b hab => congrArg x hab⟩
    obtain ⟨lab₁, a₁, h₁⟩ := IsLabelling.exists_drawAll hr₀ h₀ (es := letterEvents w)
      (fun e he p => by
        obtain ⟨_, _, rfl⟩ := eq_cross_of_mem_letterEvents he
        nofun) hf₁
    rw [e₁] at h₁
    have hx₁ : ∀ q : Fin n, lab₁ q = x q := fun q => a₁ q q.isLt
    have hperm : ∀ q : Fin n, lab₁ (arc U q) = lab₁ q := fun q => by
      rw [(hlet K lab₁ h₁).1 q, arc_upStrands, hx₁, hx₁, hx]
    obtain ⟨lab₂, a₂, h₂⟩ := exists_labelling_closing U (downStrands V n) s₁ hr₁
      (by simp [downStrands, hU]) hup hdown h₁ (by
        rw [map_downStrands, List.reverse_inj, map_eq_map_range_iff lab₁ U hU]
        exact hperm)
    rw [hU, e₂] at h₂
    exact ⟨lab₂, h₂, fun q => (a₂ q (q.isLt.trans_le hn)).trans (hx₁ q)⟩

end Picture

/-- The events of the closure of a braid: the nested cups, the letters of the word from the last to
the first, and the closing arcs. -/
theorem events_braidClosure {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    events (braidClosure V w) 0 = cupEvents V n ++ (letterEvents w ++ closingEvents n) := by
  cases n with
  | zero =>
    cases w with
    | nil => rfl
    | cons l w => exact l.1.elim0
  | succ m => exact events_braidClosure_succ V w

/-- **The closure of a braid has the linking matrix of the braid.**  The components of the link
diagram drawn by the closure of a braid word, as a ribbon graph with the framing of the plane, are
the cycles of the permutation of the braid.  The linking number of two components is half the
signed number of the crossings of the braid between them, and the framing of a component is its
writhe, the signed number of the crossings of the braid between its strands: the curls and the
crossings of the closing arcs cancel. -/
theorem exists_linkingMatrix_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) {D : Diagram.PD}
    {o : D.Orientation} {c : D.Component → C}
    (h : linkCode (braidClosure V w) = some ⟨D, o, c⟩) :
    ∃ e : ReshetikhinTuraev.Component w ≃ D.Component,
      ∀ a b, D.linkingMatrix o (e a) (e b) = ReshetikhinTuraev.linkingMatrix w a b := by
  have hL : NoCoupon (braidClosure V w) := noCoupon_of_linkCode_isSome _ (by rw [h]; rfl)
  obtain ⟨hfit, hdraw⟩ := allFit_events_closed _ hL
  obtain ⟨s, hs⟩ : ∃ s, s = (draw (braidClosure V w) [] (0, [], fun x => x, [], true)).2 :=
    ⟨_, rfl⟩
  rw [← hs] at hdraw
  obtain ⟨h₁, h₂, hχ, h₃, hX⟩ := linkCode_eq_some hs h
  cases hX
  have hr := reach_drawAll (C := C) Reach.init _ hfit
  rw [hdraw] at hr
  rw [events_braidClosure] at hfit hdraw
  obtain ⟨hn, hlab, hex⟩ := labelling_closure V w hfit hdraw
  -- every component passes through a crossing
  have hdart : ∀ A : (s.diagram h₁ h₂ hχ).Component,
      ∃ d, (s.diagram h₁ h₂ hχ).componentOf d = A := by
    rintro (A | i)
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep A
      exact ⟨d, rfl⟩
    · have h0 : s.circles.length = 0 := by rw [hr.circles, List.length_nil]
      exact (Fin.cast h0 i).elim0
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have : IsEmpty (ReshetikhinTuraev.Component w) :=
      ⟨fun a => (Quotient.exists_rep a).elim fun i _ => i.elim0⟩
    have : IsEmpty (s.diagram h₁ h₂ hχ).Component := ⟨fun A => by
      obtain ⟨d, -⟩ := hdart A
      obtain ⟨lab, hl, -⟩ := exists_componentLabelling hr h₁ h₂ hχ d
      exact ((hlab _ lab hl).2.2 _ (hr.rawArc_lt d)).elim fun q _ => q.elim0⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, fun a => isEmptyElim a⟩
  -- every strand passes through a crossing
  have hend : ∀ q : Fin n, ∃ d, s.name (s.rawArc d) = s.name q := fun q =>
    (hr.exists_end (q.isLt.trans_le hn)).resolve_left fun ⟨_, hb, _⟩ => List.not_mem_nil hb
  obtain ⟨d₀, -⟩ := hend ⟨0, hpos⟩
  obtain ⟨lab, hl, hd⟩ := exists_componentLabelling hr h₁ h₂ hχ d₀
  obtain ⟨hperm, hsum, hran⟩ := hlab _ lab hl
  let e₀ : ReshetikhinTuraev.Component w → (s.diagram h₁ h₂ hχ).Component :=
    Quotient.lift (fun q : Fin n => lab q) fun a b hab =>
      CombinatorialMapB.eq_of_sameCycle (o := fun q : Fin n => lab q) hperm hab
  have hinj : Function.Injective e₀ := by
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ReshetikhinTuraev.Component w,
        ∀ q : Fin n, x q = ReshetikhinTuraev.Component.mk w q :=
      ⟨fun z => if h : z < n then ReshetikhinTuraev.Component.mk w ⟨z, h⟩
        else ReshetikhinTuraev.Component.mk w ⟨0, hpos⟩, fun q => dif_pos q.isLt⟩
    obtain ⟨lab', hl', hx'⟩ := hex _ x fun q => (hx _).trans
      ((ReshetikhinTuraev.Component.mk_strandPerm w q).trans (hx q).symm)
    have hmk : ∀ q : Fin n, lab' q = ReshetikhinTuraev.Component.mk w q := fun q =>
      (hx' q).trans (hx q)
    intro a b hab
    obtain ⟨p, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w a
    obtain ⟨q, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w b
    obtain ⟨d, hdp⟩ := hend p
    obtain ⟨d', hdq⟩ := hend q
    have h : (s.diagram h₁ h₂ hχ).componentOf d = (s.diagram h₁ h₂ hχ).componentOf d' := by
      rw [← hd, ← hd, hl.name _ _ hdp, hl.name _ _ hdq]
      exact hab
    rw [← hmk p, ← hmk q, ← hl'.name _ _ hdp, ← hl'.name _ _ hdq]
    exact hl'.eq_of_componentOf_eq hr h₁ h₂ hχ h
  have hsurj : Function.Surjective e₀ := fun A => by
    obtain ⟨d, rfl⟩ := hdart A
    obtain ⟨q, hq⟩ := hran _ (hr.rawArc_lt d)
    exact ⟨ReshetikhinTuraev.Component.mk w q, hq.symm.trans (hd d)⟩
  refine ⟨Equiv.ofBijective e₀ ⟨hinj, hsurj⟩, fun a b => ?_⟩
  have hsymm : (s.diagram h₁ h₂ hχ).linking (s.orientation h₁ h₂ hχ h₃) (e₀ a) (e₀ b) =
      (s.diagram h₁ h₂ hχ).linking (s.orientation h₁ h₂ hχ h₃) (e₀ b) (e₀ a) := by
    unfold Diagram.PD.linking Diagram.PD.overComponent Diagram.PD.underComponent
    exact (s.diagram h₁ h₂ hχ).isPlanar.sum_sign_comm (s.orientation h₁ h₂ hχ h₃)
      (fun x => (s.diagram h₁ h₂ hχ).componentOf x = e₀ a)
      (fun x => (s.diagram h₁ h₂ hχ).componentOf x = e₀ b)
      (fun x => by rw [Diagram.PD.componentOf_edge])
      (fun x => by rw [Diagram.PD.componentOf_opp])
      (fun x => by rw [Diagram.PD.componentOf_edge])
      (fun x => by rw [Diagram.PD.componentOf_opp])
  have h2 := ReshetikhinTuraev.two_mul_linkingMatrix w a b
  have h3 := (linking_add_linking h₁ h₂ hχ h₃ hd (e₀ a) (e₀ b)).trans (hsum (e₀ a) (e₀ b))
  have h4 : ∀ (p : Fin n) (c : ReshetikhinTuraev.Component w),
      lab p = e₀ c ↔ ReshetikhinTuraev.Component.mk w p = c := fun p c =>
    hinj.eq_iff (a := ReshetikhinTuraev.Component.mk w p)
  simp only [h4] at h3
  change (s.diagram h₁ h₂ hχ).linking (s.orientation h₁ h₂ hχ h₃) (e₀ b) (e₀ a) = _
  omega

end Checks.BraidPicture

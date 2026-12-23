import Canon.Bridge.Proofs.KhovanovRozansky.DressedMatching
import Canon.Bridge.Proofs.KhovanovRozansky.OfMatching
import Mathlib.SetTheory.Cardinal.Finite

/-!
# What a dressed and translated matching has inside and on the boundary

A dressed matching has inside what the matching has, and its boundary marks are as distinct.  A
matching of translated diagrams with distinct boundary gives a matching of the marked diagrams
that is made by a step as soon as the matched crossings and the places of matched marks follow
the step and the inside has its shape.

## Main results

* `DiagramMatching.HasDistinctBoundary.dress`, `HasDistinctBoundary.dress_symm`;
* `DiagramMatching.dress_crossings_eq_none`, `dress_marks_eq_none`, `dress_arcs_eq_none`;
* `Canon.Bridge.KhovanovRozansky.isMadeBy_discMatching`;
* `Canon.Bridge.KhovanovRozansky.hasInside_discMatching_iff`.
-/

noncomputable section

open MvPolynomial

namespace Canon

open LinkHomology.KhovanovRozansky

variable {D D' S T : LinkDiagram}

namespace LinkHomology.KhovanovRozansky.DiagramMatching

/-- Under bijections that keep membership nothing is matched where nothing was. -/
theorem eq_none_iff_of_mem_iff {α β α' β' : Type*} {f : α ≃. β} {g : α' ≃. β'} {u : α ≃ α'}
    {w : β ≃ β'} (h : ∀ a b, w b ∈ g (u a) ↔ b ∈ f a) (a : α) :
    g (u a) = none ↔ f a = none := by
  simp only [Option.eq_none_iff_forall_not_mem]
  exact ⟨fun hg b hb => hg _ ((h a b).2 hb), fun hf b' hb' =>
    hf (w.symm b') ((h a _).1 ((w.apply_symm_apply b').symm ▸ hb'))⟩

/-- The same, read backwards. -/
theorem symm_eq_none_iff_of_mem_iff {α β α' β' : Type*} {f : α ≃. β} {g : α' ≃. β'} {u : α ≃ α'}
    {w : β ≃ β'} (h : ∀ a b, w b ∈ g (u a) ↔ b ∈ f a) (b : β) :
    g.symm (w b) = none ↔ f.symm b = none :=
  eq_none_iff_of_mem_iff (f := f.symm) (g := g.symm) (u := w) (w := u)
    (fun b a => by rw [PEquiv.mem_iff_mem, PEquiv.mem_iff_mem]; exact h a b) b

/-- Distinct boundary marks go along a relabelling of the marks of the first diagram that keeps
what is inside. -/
theorem HasDistinctBoundary.of_relabelling {A A' B B' : LinkDiagram} {L : DiagramMatching A B}
    {L' : DiagramMatching A' B'} (hL : L.HasDistinctBoundary)
    (R : Marking.Relabelling L.marking L'.marking)
    (hc : ∀ c, L'.crossings (LinkMarking.crossingEquiv R c) = none ↔ L.crossings c = none)
    (hm : ∀ m, L'.marks (R.mark m) = none ↔ L.marks m = none)
    (ha : ∀ j, L'.arcs (R.arc j) = none ↔ L.arcs j = none) : L'.HasDistinctBoundary := by
  have hslot : ∀ c k, L'.marking.slotVariable (LinkMarking.crossingEquiv R c, k) =
      rename R.mark (L.marking.slotVariable (c, k)) := fun c k => by
    obtain ⟨m, m', hm, e, e'⟩ := (LinkMarking.replacementOf L.circleMarks_pos L'.circleMarks_pos
      R).slot_eq c _ rfl k
    obtain rfl : R.mark m = m' := Option.some.inj hm
    rw [show L.marking.slotVariable (c, k) = X m from e, rename_X]
    exact e'
  intro e e' m m' hm' he he'
  obtain ⟨x, rfl⟩ := R.mark.surjective m
  obtain ⟨x', hx'⟩ : ∃ x', x' ∈ L.marks x := Option.ne_none_iff_exists'.1 fun h => by
    rw [(hm x).2 h] at hm'
    exact Option.some_ne_none _ hm'.symm
  have back : ∀ e, L'.innerEnd e = X (R.mark x) → ∃ e₀, L.innerEnd e₀ = X x ∧
      Sum.map (fun y => (y.1 : Fin A'.numCrossings × Fin 4))
        (fun j => ((j.1.1 : Fin L'.marking.arcs.length), j.2)) e =
      Sum.map (fun y => (LinkMarking.crossingEquiv R y.1.1, y.1.2))
        (fun j => (R.arc j.1.1, j.2)) e₀ := by
    rintro (⟨⟨c, k⟩, hck⟩ | ⟨⟨j, hj⟩, b⟩) hend
    · obtain ⟨c₀, rfl⟩ := (LinkMarking.crossingEquiv R).surjective c
      refine ⟨.inl ⟨(c₀, k), (hc c₀).1 hck⟩, rename_injective _ R.mark.injective ?_, rfl⟩
      rw [rename_X, ← hend]
      exact (hslot c₀ k).symm
    · obtain ⟨j₀, rfl⟩ := R.arc.surjective j
      refine ⟨.inr (⟨j₀, (ha j₀).1 hj⟩, b), rename_injective _ R.mark.injective ?_, rfl⟩
      rw [rename_X, ← hend]
      show rename R.mark (if b then _ else _) = if b then _ else _
      rw [R.get_arc]
      cases b <;> rfl
  obtain ⟨e₀, h₀, r⟩ := back e he
  obtain ⟨e₀', h₀', r'⟩ := back e' he'
  obtain rfl := hL e₀ e₀' x x' hx' h₀ h₀'
  have h := r.trans r'.symm
  rcases e with y | ⟨j, b⟩ <;> rcases e' with y' | ⟨j', b'⟩
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h' := Prod.ext_iff.1 (Sum.inr_injective h)
    exact congrArg Sum.inr (Prod.ext (Subtype.ext h'.1) h'.2)

variable (pre : D.Relabelling S) (post : T.Relabelling D') (L : DiagramMatching S T)

theorem mem_crossings_dress' (c : Fin S.numCrossings) (c' : Fin T.numCrossings) :
    post.crossing c' ∈ (dress pre post L).crossings (pre.crossing.symm c) ↔
      c' ∈ L.crossings c := by
  rw [mem_crossings_dress]
  constructor
  · rintro ⟨d, hd, e⟩
    obtain rfl := post.crossing.injective e
    rwa [Equiv.apply_symm_apply] at hd
  · exact fun h => ⟨c', by rwa [Equiv.apply_symm_apply], rfl⟩

theorem dress_crossings_eq_none (c : Fin D.numCrossings) :
    (dress pre post L).crossings c = none ↔ L.crossings (pre.crossing c) = none := by
  have h := eq_none_iff_of_mem_iff (mem_crossings_dress' pre post L) (pre.crossing c)
  rwa [Equiv.symm_apply_apply] at h

theorem dress_marks_eq_none (m : L.marking.InternalMark) :
    (dress pre post L).marks ((preRelabelling pre L).mark m) = none ↔ L.marks m = none :=
  eq_none_iff_of_mem_iff (mem_marks_dress pre post L) m

theorem dress_marks_symm_eq_none (m : L.marking'.InternalMark) :
    (dress pre post L).marks.symm ((postRelabelling post L).mark m) = none ↔
      L.marks.symm m = none :=
  symm_eq_none_iff_of_mem_iff (mem_marks_dress pre post L) m

theorem dress_arcs_eq_none (j : Fin L.marking.arcs.length) :
    (dress pre post L).arcs ((preRelabelling pre L).arc j) = none ↔ L.arcs j = none :=
  eq_none_iff_of_mem_iff (mem_arcs_dress pre post L) j

theorem dress_arcs_symm_eq_none (j : Fin L.marking'.arcs.length) :
    (dress pre post L).arcs.symm ((postRelabelling post L).arc j) = none ↔
      L.arcs.symm j = none :=
  symm_eq_none_iff_of_mem_iff (mem_arcs_dress pre post L) j

/-- Dressing keeps the boundary marks of the first diagram distinct. -/
theorem HasDistinctBoundary.dress (hL : L.HasDistinctBoundary) :
    (DiagramMatching.dress pre post L).HasDistinctBoundary :=
  hL.of_relabelling (preRelabelling pre L)
    (fun c => eq_none_iff_of_mem_iff (mem_crossings_dress' pre post L) c)
    (dress_marks_eq_none pre post L) (dress_arcs_eq_none pre post L)

/-- Dressing keeps the boundary marks of the second diagram distinct. -/
theorem HasDistinctBoundary.dress_symm (hL : L.symm.HasDistinctBoundary) :
    (DiagramMatching.dress pre post L).symm.HasDistinctBoundary :=
  hL.of_relabelling (L' := (DiagramMatching.dress pre post L).symm) (postRelabelling post L)
    (fun c => symm_eq_none_iff_of_mem_iff (mem_crossings_dress' pre post L) c)
    (dress_marks_symm_eq_none pre post L) (dress_arcs_symm_eq_none pre post L)

/-- Dressing keeps the numbers of crossings, arcs and marks inside the first diagram. -/
theorem card_dress :
    Nat.card {c // (dress pre post L).crossings c = none} =
        Nat.card {c // L.crossings c = none} ∧
      Nat.card {j // (dress pre post L).arcs j = none} = Nat.card {j // L.arcs j = none} ∧
      Nat.card {m // (dress pre post L).marks m = none} = Nat.card {m // L.marks m = none} :=
  ⟨Nat.card_congr (pre.crossing.subtypeEquiv (dress_crossings_eq_none pre post L)),
    (Nat.card_congr ((preRelabelling pre L).arc.subtypeEquiv
      fun j => (dress_arcs_eq_none pre post L j).symm)).symm,
    (Nat.card_congr ((preRelabelling pre L).mark.subtypeEquiv
      fun m => (dress_marks_eq_none pre post L m).symm)).symm⟩

/-- Dressing keeps the numbers of crossings, arcs and marks inside the second diagram. -/
theorem card_dress_symm :
    Nat.card {c // (dress pre post L).crossings.symm c = none} =
        Nat.card {c // L.crossings.symm c = none} ∧
      Nat.card {j // (dress pre post L).arcs.symm j = none} =
        Nat.card {j // L.arcs.symm j = none} ∧
      Nat.card {m // (dress pre post L).marks.symm m = none} =
        Nat.card {m // L.marks.symm m = none} :=
  ⟨(Nat.card_congr (post.crossing.subtypeEquiv fun c =>
      (symm_eq_none_iff_of_mem_iff (mem_crossings_dress' pre post L) c).symm)).symm,
    (Nat.card_congr ((postRelabelling post L).arc.subtypeEquiv
      fun j => (dress_arcs_symm_eq_none pre post L j).symm)).symm,
    (Nat.card_congr ((postRelabelling post L).mark.subtypeEquiv
      fun m => (dress_marks_symm_eq_none pre post L m).symm)).symm⟩

end LinkHomology.KhovanovRozansky.DiagramMatching

namespace Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (LinkMarking DiagramMatching cornerSlot)
open _root_.KhovanovRozansky (linkOrientation outIndex DiscMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation}

theorem markAt_slotDart (m : _root_.KhovanovRozansky.LinkMarking X)
    (y : Fin X.1.numCrossings × Fin 4) :
    (toLinkMarking X.2 m).slotVariable y =
      MvPolynomial.X ((internalMarkEquiv X.2 m).symm (m.markAt (X.1.slotDart X.2 y))) :=
  slotVariable_toLinkMarking X.2 m y

theorem markLocation_internalMarkEquiv (m : _root_.KhovanovRozansky.LinkMarking X)
    (u : (toLinkMarking X.2 m).InternalMark) :
    m.markLocation (internalMarkEquiv X.2 m u) =
      Sum.map (fun y => X.1.slotDart X.2 y.1) id
        (LinkMarking.toMark (toLinkMarking X.2 m) u) := by
  rcases u with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
  · rfl
  · exact i.elim0
  · rfl

/-- The marks at the ends of a crossing are those at its corners. -/
theorem crossing_ends_getElem (m : _root_.KhovanovRozansky.LinkMarking X) (c : X.1.Crossing)
    (k : Fin 4) :
    (m.ends (.inl c))[(k : ℕ)]? =
      some (m.markAt (X.1.slotDart X.2 (c, cornerSlot (X.1.toLinkDiagram X.2) c k))) := by
  rw [slotDart_cornerSlot]
  fin_cases k <;>
    simp [_root_.KhovanovRozansky.LinkMarking.ends, _root_.KhovanovRozansky.LinkMarking.markAt,
      _root_.KhovanovRozansky.complex.crossingMarks]

theorem length_ends_crossing (m : _root_.KhovanovRozansky.LinkMarking X) (c : X.1.Crossing) :
    (m.ends (.inl c)).length = 4 :=
  rfl

variable {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}

theorem symm_discMatching :
    (discMatching m m' σ τ α).symm = discMatching m' m σ.symm τ.symm α.symm := by
  unfold discMatching DiscMatching.symm
  rw [← symm_markMatching]
  rfl

/-- Translated distinct boundary marks are distinct. -/
theorem hasDistinctBoundary_discMatching
    {h₁ h₂ h₃ h₄ h₅}
    (hL : DiagramMatching.HasDistinctBoundary (D := X.1.toLinkDiagram X.2)
      (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩) :
    (discMatching m m' σ τ α).HasDistinctBoundary := by
  let L : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  intro x hx r r' hr hr' i i' hi hi'
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hx
  have hu' := mem_markMatching.1 hu
  have back : ∀ (r : m.Position) (i : ℕ), positionMatching m m' σ α r = none →
      (m.ends r)[i]? = some x →
      ∃ e, L.innerEnd e = MvPolynomial.X ((internalMarkEquiv X.2 m).symm x) ∧
        ((∃ (c : Fin X.1.numCrossings) (hc : σ c = none), ∃ k : Fin 4, r = .inl c ∧ i = k.1 ∧
            e = .inl ⟨(c, cornerSlot (X.1.toLinkDiagram X.2) c k), hc⟩) ∨
          ∃ (a : Fin m.linkArcs.length) (ha : α (arcEquiv m a) = none), ∃ b : Bool,
            r = .inr (.inl a) ∧ i = cond b 1 0 ∧
            e = .inr (⟨arcEquiv m a, ha⟩, b)) := by
    rintro (c | a | k) i hr hi
    · have hi4 : i < 4 := by
        obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hi
        exact h
      rw [show i = ((⟨i, hi4⟩ : Fin 4) : ℕ) from rfl, crossing_ends_getElem] at hi
      refine ⟨_, ?_, .inl ⟨c, positionMatching_crossing_eq_none.1 hr, ⟨i, hi4⟩, rfl, rfl, rfl⟩⟩
      rw [← Option.some.inj hi]
      exact markAt_slotDart m _
    · have hj := get_arcEquiv m a
      have hi2 : i < 2 := by
        obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hi
        exact h
      interval_cases i
      · refine ⟨_, ?_, .inr ⟨a, positionMatching_arc_eq_none.1 hr, false, rfl, rfl, rfl⟩⟩
        obtain rfl : (m.linkArcs.get a).1 = x :=
          Option.some.inj (show some (m.linkArcs.get a).1 = some x from hi)
        show ((toLinkMarking X.2 m).arcs.get _).2 = _
        rw [hj]
        rfl
      · refine ⟨_, ?_, .inr ⟨a, positionMatching_arc_eq_none.1 hr, true, rfl, rfl, rfl⟩⟩
        obtain rfl : (m.linkArcs.get a).2 = x :=
          Option.some.inj (show some (m.linkArcs.get a).2 = some x from hi)
        show ((toLinkMarking X.2 m).arcs.get _).1 = _
        rw [hj]
        rfl
    · simp [_root_.KhovanovRozansky.LinkMarking.ends] at hi
  obtain ⟨e, he, h⟩ := back r i hr hi
  obtain ⟨e', he', h'⟩ := back r' i' hr' hi'
  obtain rfl := hL e e' _ _ hu' he he'
  rcases h with ⟨c, hc, k, rfl, rfl, rfl⟩ | ⟨a, ha, b, rfl, rfl, rfl⟩
  · rcases h' with ⟨c', hc', k', rfl, rfl, h⟩ | ⟨a', ha', b', rfl, rfl, h⟩
    · have hinj : ∀ p : Bool, Function.Injective
          (if p then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) := by decide
      obtain ⟨rfl, hk⟩ := Prod.ext_iff.1 (congrArg Subtype.val (Sum.inl_injective h))
      exact ⟨rfl, congrArg Fin.val (hinj _ hk)⟩
    · exact absurd h Sum.inl_ne_inr
  · rcases h' with ⟨c', hc', k', rfl, rfl, h⟩ | ⟨a', ha', b', rfl, rfl, h⟩
    · exact absurd h Sum.inr_ne_inl
    · obtain ⟨ha, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective h)
      obtain rfl : a = a' :=
        (arcEquiv m).injective (congrArg Subtype.val
          (ha : (⟨arcEquiv m a, _⟩ : {j // L.arcs j = none}) = ⟨arcEquiv m a', ha'⟩))
      exact ⟨rfl, rfl⟩

/-- Matched tensor factors are equal under the matching of marks, and matched crossings follow
the step. -/
theorem forall_mem_positionMatching
    {s : Knot.MovieStep X Y}
    (h₃ : ∀ c c', c' ∈ σ c →
      (Y.1.toLinkDiagram Y.2).isPositive c' = (X.1.toLinkDiagram X.2).isPositive c)
    (h₄ : ∀ c c', c' ∈ σ c → ∀ k : Fin 4, ∃ u u', u' ∈ τ u ∧
      (toLinkMarking X.2 m).slotVariable (c, k) = MvPolynomial.X u ∧
      (toLinkMarking Y.2 m').slotVariable (c', k) = MvPolynomial.X u')
    (h₅ : ∀ j j', j' ∈ α j → ∃ u u' v v', u' ∈ τ u ∧ v' ∈ τ v ∧
      (toLinkMarking X.2 m).arcs.get j = (MvPolynomial.X u, MvPolynomial.X v) ∧
      (toLinkMarking Y.2 m').arcs.get j' = (MvPolynomial.X u', MvPolynomial.X v'))
    (hdart : ∀ c c', c' ∈ σ c → ∀ k : Fin 4,
      s.dart (X.1.slotDart X.2 (c, k)) (Y.1.slotDart Y.2 (c', k)))
    (r : m.Position) (r' : m'.Position) (h : r' ∈ positionMatching m m' σ α r) :
    m.kind r = m'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ markMatching m m' τ x) (m.ends r) (m'.ends r') ∧
      ∀ c c', r = .inl c → r' = .inl c' →
        s.dart (c, outIndex (linkOrientation X.1 X.2) c)
          (c', outIndex (linkOrientation Y.1 Y.2) c') := by
  have hτ : ∀ {x : m.MarkVar} {x' : m'.MarkVar} {u u'}, u' ∈ τ u →
      (MvPolynomial.X ((internalMarkEquiv X.2 m).symm x) : (toLinkMarking X.2 m).Ring) =
        MvPolynomial.X u →
      (MvPolynomial.X ((internalMarkEquiv Y.2 m').symm x') : (toLinkMarking Y.2 m').Ring) =
        MvPolynomial.X u' → x' ∈ markMatching m m' τ x := fun hu e e' => by
    rw [mem_markMatching, MvPolynomial.X_injective e, MvPolynomial.X_injective e']
    exact hu
  rcases r with c | a | k
  · obtain ⟨c', hc', rfl⟩ := mem_positionMatching_crossing.1 h
    have hsign : (Y.1.toLinkDiagram Y.2).isPositive c' = (X.1.toLinkDiagram X.2).isPositive c :=
      h₃ c c' hc'
    refine ⟨congrArg Sum.inl ?_, ?_, ?_⟩
    · rw [isPositive_eq, isPositive_eq]
      exact congrArg (!·) hsign.symm
    · refine List.forall₂_iff_get.2 ⟨by rw [length_ends_crossing, length_ends_crossing],
        fun i hi hi' => ?_⟩
      have e : cornerSlot (Y.1.toLinkDiagram Y.2) c' = cornerSlot (X.1.toLinkDiagram X.2) c :=
        congrArg (fun p : Bool => if p then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0])
          hsign
      obtain ⟨u, u', hu, he, he'⟩ := h₄ c c' hc' (cornerSlot (X.1.toLinkDiagram X.2) c ⟨i, hi⟩)
      have g := crossing_ends_getElem m c ⟨i, hi⟩
      have g' := crossing_ends_getElem m' c' ⟨i, hi'⟩
      simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.some.injEq]
        at g g'
      rw [List.get_eq_getElem, List.get_eq_getElem, g, g', e]
      exact hτ hu ((markAt_slotDart m _).symm.trans he) ((markAt_slotDart m' _).symm.trans he')
    · rintro _ _ ⟨⟩ ⟨⟩
      have h1 := hdart c c' hc' (cornerSlot (X.1.toLinkDiagram X.2) c 1)
      have e : cornerSlot (X.1.toLinkDiagram X.2) c = cornerSlot (Y.1.toLinkDiagram Y.2) c' :=
        congrArg (fun p : Bool => if p then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0])
          hsign.symm
      rw [slotDart_cornerSlot, e, slotDart_cornerSlot] at h1
      simpa using h1
  · obtain ⟨b, hb, rfl⟩ := mem_positionMatching_arc.1 h
    refine ⟨rfl, ?_, fun _ _ h => nomatch h⟩
    obtain ⟨u, u', v, v', hu, hv, he, he'⟩ := h₅ _ b hb
    have g := get_arcEquiv m a
    have g' := get_arcEquiv m' ((arcEquiv m').symm b)
    rw [Equiv.apply_symm_apply] at g'
    have k₁ := g.symm.trans he
    have k₂ := g'.symm.trans he'
    refine List.Forall₂.cons (hτ hv ?_ ?_) (List.Forall₂.cons (hτ hu ?_ ?_) List.Forall₂.nil)
    · exact congrArg Prod.snd k₁
    · exact congrArg Prod.snd k₂
    · exact congrArg Prod.fst k₁
    · exact congrArg Prod.fst k₂
  · exact absurd h (by simp [positionMatching])

/-- A matching of translated diagrams gives one made by a step when matched crossings and marks
follow the step and the inside has its shape. -/
theorem isMadeBy_discMatching
    {s : Knot.MovieStep X Y} {h₁ h₂ h₃ h₄ h₅}
    {L : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
    (hL : L = ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩)
    (hbd : L.HasDistinctBoundary) (hbd' : L.symm.HasDistinctBoundary)
    (hdart : ∀ c c', c' ∈ σ c → ∀ k : Fin 4,
      s.dart (X.1.slotDart X.2 (c, k)) (Y.1.slotDart Y.2 (c', k)))
    (hplace : ∀ u u', u' ∈ τ u → DiscMatching.LocationFollows s
      (Sum.map (fun y => X.1.slotDart X.2 y.1) id (LinkMarking.toMark (toLinkMarking X.2 m) u))
      (Sum.map (fun y => Y.1.slotDart Y.2 y.1) id (LinkMarking.toMark (toLinkMarking Y.2 m') u')))
    (htriangle : ∀ d : X.1.Dart, σ d.1 = none →
      markMatching m m' τ (m.markAt d) ≠ none → σ (X.1.edge (X.1.opp d)).1 = none →
      markMatching m m' τ (m.markAt (X.1.opp d)) = none →
      ∀ a', s.dart (X.1.edge (X.1.opp d)) a' →
        m'.markAt a' ∈ markMatching m m' τ (m.markAt d))
    (hshape : (discMatching m m' σ τ α).HasShape s.kind) :
    (discMatching m m' σ τ α).IsMadeBy s := by
  refine ⟨h₁, h₂, forall_mem_positionMatching h₃ h₄ h₅ hdart,
    hasDistinctBoundary_discMatching (hL ▸ hbd), ?_, fun x x' hx => ?_,
    fun d hd hx hd' hx' => htriangle d (positionMatching_crossing_eq_none.1 hd) hx
      (positionMatching_crossing_eq_none.1 hd') hx', hshape⟩
  · rw [symm_discMatching]
    subst hL
    exact hasDistinctBoundary_discMatching hbd'
  · have h := hplace _ _ (mem_markMatching.1 hx)
    have k := (congrArg m.markLocation ((internalMarkEquiv X.2 m).apply_symm_apply x)).symm.trans
      (markLocation_internalMarkEquiv m _)
    have k' := (congrArg m'.markLocation
      ((internalMarkEquiv Y.2 m').apply_symm_apply x')).symm.trans
        (markLocation_internalMarkEquiv m' _)
    exact k.symm ▸ k'.symm ▸ h

/-- What the translated matching has inside the first diagram. -/
theorem hasInside_discMatching_iff {c a k : ℕ} :
    (discMatching m m' σ τ α).HasInside c a k ↔
      Nat.card {x // σ x = none} = c ∧ Nat.card {j // α j = none} = a ∧
        Nat.card {u // τ u = none} = k := by
  have e₁ : Nat.card {x : X.1.Crossing // (discMatching m m' σ τ α).positions (.inl x) = none} =
      Nat.card {x // σ x = none} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => positionMatching_crossing_eq_none)
  have e₂ : Nat.card {x : Fin (discMatching m m' σ τ α).marking.linkArcs.length //
      (discMatching m m' σ τ α).positions (.inr (.inl x)) = none} =
        Nat.card {j // α j = none} :=
    Nat.card_congr (Equiv.subtypeEquiv (q := fun j => α j = none) (arcEquiv m)
      fun _ => positionMatching_arc_eq_none)
  have e₃ : Nat.card {x // (discMatching m m' σ τ α).marks x = none} =
      Nat.card {u // τ u = none} :=
    Nat.card_congr (Equiv.subtypeEquiv (q := fun u => τ u = none) (internalMarkEquiv X.2 m).symm
      fun _ => markMatching_eq_none)
  unfold DiscMatching.HasInside
  rw [e₁, e₂, e₃]

end Bridge.KhovanovRozansky

end Canon

end

/-
The closures of a tangle diagram with four ends, described by the arcs that are drawn.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.CutPairs

/-!
# The two closures of a tangle diagram, arc by arc

Purcell forms the numerator closure of a tangle (Definition 10.5) by drawing two new arcs without
crossings, from the top left end to the top right end and from the bottom left end to the bottom
right end; the denominator closure joins the ends the other way.  Here the new arcs are drawn
literally.  The arcs of the closure are the connected unions of old and new arcs.  Those that meet
a crossing end at two darts, and these are the pairs of darts of the diagram in the library; the
others are circles, and the diagram in the library has exactly these circles besides the old ones.

## Main results

* `Checks.TangleClosure.edge_numerator_eq_iff`, `Checks.TangleClosure.loops_numerator`: the arcs
  and the circles of the numerator closure.
* `Checks.TangleClosure.edge_denominator_eq_iff`, `Checks.TangleClosure.loops_denominator`: those
  of the denominator closure.
-/

namespace Checks.TangleClosure

open Diagram Relation

section Joined

variable {α : Type*}

/-- The points `x` and `y` are connected by arcs of the pairing `e` and by the new arcs `s`. -/
def Joined (e : α → α) (s : α → α → Prop) : α → α → Prop :=
  EqvGen fun x y => y = e x ∨ s x y

/-- A property that is constant along every arc is constant on connected points. -/
theorem Joined.iff {e : α → α} {s : α → α → Prop} {p : α → Prop} (he : ∀ x, p (e x) ↔ p x)
    (hs : ∀ x y, s x y → (p x ↔ p y)) {x y : α} (h : Joined e s x y) : p x ↔ p y := by
  induction h with
  | rel x y h =>
    rcases h with rfl | h
    · exact (he x).symm
    · exact hs x y h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- Without new arcs only the two ends of an arc are connected. -/
theorem joined_false_iff {e : α → α} (h2 : ∀ x, e (e x) = x) {x y : α} :
    Joined e (fun _ _ => False) x y ↔ x = y ∨ e x = y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact .inr (h.elim Eq.symm False.elim)
    | refl x => exact .inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | rfl
      · exact .inl rfl
      · exact .inr (h2 x)
    | trans x y z _ _ h₁ h₂ =>
      rcases h₁ with rfl | rfl
      · exact h₂
      · rcases h₂ with rfl | rfl
        · exact .inr rfl
        · exact .inl (h2 x).symm
  · rintro (rfl | rfl)
    · exact .refl _
    · exact .rel _ _ (.inl rfl)

variable [DecidableEq α] {e : α → α} {s : α → α → Prop} {a b : α}

/-- Points connected after the pair `a`, `b` is cut out are connected when `a` is joined to `b`. -/
theorem Joined.of_detach (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) (hab : a ≠ b) {x y : α}
    (hxy : Joined (detach e a b) s x y) :
    Joined e (fun x y => (x = a ∧ y = b) ∨ s x y) x y := by
  have he : ∀ x, Joined e (fun x y => (x = a ∧ y = b) ∨ s x y) x (e x) := fun x =>
    .rel _ _ (.inl rfl)
  have hj : Joined e (fun x y => (x = a ∧ y = b) ∨ s x y) a b := .rel _ _ (.inr (.inl ⟨rfl, rfl⟩))
  refine EqvGen.is_equivalence _ |>.eqvGen_iff.1 (hxy.mono fun x y hxy => ?_)
  rcases hxy with rfl | hxy
  · rw [detach_eq_ite h2 h hab]
    split_ifs with h1 h3 h4 h5
    · exact h1 ▸ hj
    · exact h3 ▸ hj.symm _ _
    · exact h4 ▸ ((he a).symm _ _).trans _ _ _ (hj.trans _ _ _ (he b))
    · exact h5 ▸ ((he b).symm _ _).trans _ _ _ ((hj.symm _ _).trans _ _ _ (he a))
    · exact he x
  · exact .rel _ _ (.inr (.inr hxy))

/-- Off the points `a` and `b`, joining `a` to `b` connects the same points as cutting this pair
out does. -/
theorem joined_iff_detach (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) (hab : a ≠ b)
    (hs : ∀ x y, s x y → (x ≠ a ∧ x ≠ b) ∧ y ≠ a ∧ y ≠ b) {x y : α} (hx : x ≠ a ∧ x ≠ b)
    (hy : y ≠ a ∧ y ≠ b) :
    Joined e (fun x y => (x = a ∧ y = b) ∨ s x y) x y ↔ Joined (detach e a b) s x y := by
  refine ⟨fun hxy => ?_, Joined.of_detach h2 h hab⟩
  let f : α → α := fun z => if z = a ∨ z = b then (if e a = b then a else e a) else z
  have key : ∀ {x y}, Joined e (fun x y => (x = a ∧ y = b) ∨ s x y) x y →
      Joined (detach e a b) s (f x) (f y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | ⟨rfl, rfl⟩ | hxy
      · have hd := detach_eq_ite h2 h hab
        have : f (e x) = f x ∨ f (e x) = detach e a b (f x) := by
          simp only [f, hd]
          grind
        rcases this with h | h
        · exact h ▸ .refl _
        · exact .rel _ _ (.inl h)
      · simp only [f, true_or, or_true, if_true]; exact .refl _
      · obtain ⟨hx, hy⟩ := hs x y hxy
        simp only [f, hx, hy, or_self, if_false]
        exact .rel _ _ (.inr hxy)
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h₁ h₂ => exact h₁.trans _ _ _ h₂
  simpa [f, hx, hy] using key hxy

end Joined

/-- The ends `e₁`, `e₁'` and the ends `e₂`, `e₂'` of a tangle diagram are joined by new arcs. -/
def NewArc (T : TangleB.PD 2 2) (e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2) (x y : T.Dart) : Prop :=
  (x = .inr e₁ ∧ y = .inr e₁') ∨ (x = .inr e₂ ∧ y = .inr e₂')

section CloseUp

variable (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} (h : [e₁, e₁', e₂, e₂'].Nodup)

include h in
/-- Away from the first two ends, points are connected by old and new arcs when they are connected
after these two ends have been cut out. -/
theorem joined_newArc_iff {x y : T.Dart} (hx : x ≠ .inr e₁ ∧ x ≠ .inr e₁')
    (hy : y ≠ .inr e₁ ∧ y ≠ .inr e₁') :
    Joined T.edge (NewArc T e₁ e₁' e₂ e₂') x y ↔
      Joined (detach T.edge (.inr e₁) (.inr e₁')) (fun x y => x = .inr e₂ ∧ y = .inr e₂') x y := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  refine joined_iff_detach T.edge_edge T.edge_ne (by simp [h]) ?_ hx hy
  rintro x y ⟨rfl, rfl⟩
  simp only [ne_eq, Sum.inr.injEq]
  tauto

/-- Two different darts at crossings are joined by an arc of the closed diagram exactly when old and
new arcs connect them. -/
theorem edge_closeUp_eq_iff
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    (d d' : T.Crossing × ZMod 4) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).edge d = d' ↔
      d ≠ d' ∧ Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inl d) (.inl d') := by
  have h' := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h'
  have key := joined_iff_detach (s := fun _ _ => False) (detach_detach T.edge_edge (.inr e₁)
    (.inr e₁')) (detach_ne T.edge_ne _ _) (a := .inr e₂) (b := .inr e₂') (by simp [h']) (by simp)
    (x := .inl d) (y := .inl d') (by simp) (by simp)
  simp only [or_false] at key
  rw [joined_newArc_iff T h (by simp) (by simp), key, joined_false_iff
    (detach_detach (detach_detach T.edge_edge _ _) _ _), detach_detach_inl T h d]
  have hne := (closeUp T e₁ e₁' e₂ e₂' h hadj).edge_ne d
  refine ⟨fun he => ⟨fun hd => hne (he.trans hd.symm), .inr (congrArg Sum.inl he)⟩,
    fun ⟨hd, hj⟩ => hj.elim (fun hj => (hd (Sum.inl.inj hj)).elim) fun hj => Sum.inl.inj hj⟩

/-- The arcs of the closure: classes of points connected by old and new arcs. -/
def Arc (T : TangleB.PD 2 2) (e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2) : Type :=
  Quotient (EqvGen.setoid fun x y => y = T.edge x ∨ NewArc T e₁ e₁' e₂ e₂' x y)

/-- The arc of the closure through a point. -/
def Arc.mk (T : TangleB.PD 2 2) (e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2) (x : T.Dart) :
    Arc T e₁ e₁' e₂ e₂' := Quotient.mk _ x

/-- Two points lie on the same arc of the closure when they are connected. -/
theorem Arc.mk_eq_iff {T : TangleB.PD 2 2} {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} {x y : T.Dart} :
    Arc.mk T e₁ e₁' e₂ e₂' x = Arc.mk T e₁ e₁' e₂ e₂' y ↔
      Joined T.edge (NewArc T e₁ e₁' e₂ e₂') x y :=
  Quotient.eq

/-- The closed diagram has the old circles and one circle for each arc of the closure that meets no
crossing. -/
theorem loops_closeUp
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).loops = T.loops +
      {c : Arc T e₁ e₁' e₂ e₂' | ∀ d, c ≠ .mk T e₁ e₁' e₂ e₂' (.inl d)}.ncard := by
  have h' := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h'
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := h'
  have i1 := detach_detach T.edge_edge (.inr e₁) (.inr e₁')
  have f1 := detach_ne T.edge_ne (.inr e₁) (.inr e₁')
  have l1 := detach_left T.edge_edge T.edge_ne (a := .inr e₁) (b := .inr e₁') (by simpa using h1)
  have l2 := detach_right T.edge_ne (a := .inr e₁) (b := .inr e₁') (by simpa using h1)
  have hc := end_mem_of_nodup e₁ e₁' e₂ e₂' h
  have hJ : ∀ x, Joined T.edge (NewArc T e₁ e₁' e₂ e₂') x (T.edge x) := fun x =>
    .rel _ _ (.inl rfl)
  have hj₁ : Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inr e₁) (.inr e₁') :=
    .rel _ _ (.inr (.inl ⟨rfl, rfl⟩))
  have hj₂ : Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inr e₂) (.inr e₂') :=
    .rel _ _ (.inr (.inr ⟨rfl, rfl⟩))
  have c1 : T.edge (.inr e₁) = .inr e₁' → ∀ x, Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inr e₁) x →
      x = .inr e₁ ∨ x = .inr e₁' := by
    intro hA x hx
    have hA' : T.edge (.inr e₁') = .inr e₁ := by rw [← hA, T.edge_edge]
    refine (hx.iff (p := fun x => x = .inr e₁ ∨ x = .inr e₁') (fun x => ?_) ?_).1 (.inl rfl)
    · have := T.edge_edge x
      constructor
      · rintro (h | h) <;> rw [h] at this
        · exact .inr (this.symm.trans hA)
        · exact .inl (this.symm.trans hA')
      · rintro (rfl | rfl)
        · exact .inr hA
        · exact .inl hA'
    · rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]
  have c2 : detach T.edge (.inr e₁) (.inr e₁') (.inr e₂) = .inr e₂' →
      ∀ d, ¬ Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inr e₂) (.inl d) := by
    intro hB d hx
    have hB' : detach T.edge (.inr e₁) (.inr e₁') (.inr e₂') = .inr e₂ := by rw [← hB, i1]
    rw [joined_newArc_iff T h (by simp [Ne.symm h2, Ne.symm h4]) (by simp)] at hx
    have := (hx.iff (p := fun x => x = .inr e₂ ∨ x = .inr e₂') (fun x => ?_) ?_).1 (.inl rfl)
    · simp at this
    · have := i1 x
      constructor
      · rintro (h | h) <;> rw [h] at this
        · exact .inr (this.symm.trans hB)
        · exact .inl (this.symm.trans hB')
      · rintro (rfl | rfl)
        · exact .inr hB
        · exact .inl hB'
    · rintro x y ⟨rfl, rfl⟩; simp
  have c3 : detach T.edge (.inr e₁) (.inr e₁') (.inr e₂) ≠ .inr e₂' →
      ∃ d, Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inr e₂) (.inl d) := by
    intro hB
    rcases hd : detach T.edge (.inr e₁) (.inr e₁') (.inr e₂) with d | c
    · refine ⟨d, (joined_newArc_iff T h (by simp [Ne.symm h2, Ne.symm h4]) (by simp)).2 ?_⟩
      exact .rel _ _ (.inl hd.symm)
    · exfalso
      rcases hc c with rfl | rfl | rfl | rfl
      · have := i1 (.inr e₂); rw [hd, l1] at this; exact h4 (Sum.inr.inj this)
      · have := i1 (.inr e₂); rw [hd, l2] at this; exact h2 (Sum.inr.inj this)
      · exact f1 _ hd
      · exact hB hd
  have c4 : T.edge (.inr e₁) ≠ .inr e₁' →
      (∃ d, Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inr e₁) (.inl d)) ∨
      Joined T.edge (NewArc T e₁ e₁' e₂ e₂') (.inr e₁) (.inr e₂) := by
    intro hA
    rcases hd : T.edge (.inr e₁) with d | c
    · exact .inl ⟨d, hd ▸ hJ _⟩
    · rcases hc c with rfl | rfl | rfl | rfl
      · exact (T.edge_ne _ hd).elim
      · exact (hA hd).elim
      · exact .inr (hd ▸ hJ _)
      · exact .inr ((hd ▸ hJ (.inr e₁) : Joined _ _ _ _).trans _ _ _ (hj₂.symm _ _))
  have key : {c : Arc T e₁ e₁' e₂ e₂' | ∀ d, c ≠ .mk T e₁ e₁' e₂ e₂' (.inl d)} =
      {c | T.edge (.inr e₁) = .inr e₁' ∧ c = .mk T e₁ e₁' e₂ e₂' (.inr e₁)} ∪
      {c | detach T.edge (.inr e₁) (.inr e₁') (.inr e₂) = .inr e₂' ∧
        c = .mk T e₁ e₁' e₂ e₂' (.inr e₂)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hcd
      have hends : c = .mk T e₁ e₁' e₂ e₂' (.inr e₁) ∨ c = .mk T e₁ e₁' e₂ e₂' (.inr e₂) := by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c
        rcases x with d | x
        · exact (hcd d rfl).elim
        · rcases hc x with rfl | rfl | rfl | rfl
          · exact .inl rfl
          · exact .inl (Arc.mk_eq_iff.2 (hj₁.symm _ _))
          · exact .inr rfl
          · exact .inr (Arc.mk_eq_iff.2 (hj₂.symm _ _))
      have h₂ : c = .mk T e₁ e₁' e₂ e₂' (.inr e₂) →
          detach T.edge (.inr e₁) (.inr e₁') (.inr e₂) = .inr e₂' := by
        rintro rfl
        by_contra hB
        obtain ⟨d, hd⟩ := c3 hB
        exact hcd d (Arc.mk_eq_iff.2 hd)
      rcases hends with hc₁ | hc₂
      · by_cases hA : T.edge (.inr e₁) = .inr e₁'
        · exact .inl ⟨hA, hc₁⟩
        · rcases c4 hA with ⟨d, hd⟩ | hd
          · exact (hcd d (hc₁.trans (Arc.mk_eq_iff.2 hd))).elim
          · have := hc₁.trans (Arc.mk_eq_iff.2 hd)
            exact .inr ⟨h₂ this, this⟩
      · exact .inr ⟨h₂ hc₂, hc₂⟩
    · rintro (⟨hA, rfl⟩ | ⟨hB, rfl⟩) d hd
      · simpa using c1 hA _ (Arc.mk_eq_iff.1 hd)
      · exact c2 hB d (Arc.mk_eq_iff.1 hd)
  have hne : T.edge (.inr e₁) = .inr e₁' →
      Arc.mk T e₁ e₁' e₂ e₂' (.inr e₁) ≠ .mk T e₁ e₁' e₂ e₂' (.inr e₂) := fun hA hd => by
    have := c1 hA _ (Arc.mk_eq_iff.1 hd)
    simp only [Sum.inr.injEq] at this
    exact this.elim (fun h => h2 h.symm) fun h => h4 h.symm
  rw [key]
  simp only [closeUp, add_assoc]
  congr 1
  split_ifs with hA hB hB
  · simp [hA, hB, Set.ncard_pair (hne hA).symm]
  · simp [hA, hB, Set.ofPred_eq_eq_singleton]
  · simp [hA, hB, Set.ofPred_eq_eq_singleton]
  · simp [hA, hB]

end CloseUp

/-- The numerator closure: an arc runs from the dart `d` to the dart `d'` exactly when the arcs of
the tangle, a new arc from the top left to the top right end and one from the bottom left to the
bottom right end connect them. -/
theorem edge_numerator_eq_iff (T : TangleB.PD 2 2) (d d' : T.Crossing × ZMod 4) :
    (numerator T).edge d = d' ↔
      d ≠ d' ∧ Joined T.edge (NewArc T endNW endNE endSW endSE) (.inl d) (.inl d') :=
  edge_closeUp_eq_iff T _ _ d d'

/-- The circles of the numerator closure: those of the tangle, and the closed curves without
crossings that its arcs form with the two new arcs. -/
theorem loops_numerator (T : TangleB.PD 2 2) : (numerator T).loops = T.loops +
    {c : Arc T endNW endNE endSW endSE | ∀ d, c ≠ .mk T _ _ _ _ (.inl d)}.ncard :=
  loops_closeUp T _ _

/-- The denominator closure: an arc runs from the dart `d` to the dart `d'` exactly when the arcs
of the tangle, a new arc from the top left to the bottom left end and one from the top right to the
bottom right end connect them. -/
theorem edge_denominator_eq_iff (T : TangleB.PD 2 2) (d d' : T.Crossing × ZMod 4) :
    (denominator T).edge d = d' ↔
      d ≠ d' ∧ Joined T.edge (NewArc T endNW endSW endNE endSE) (.inl d) (.inl d') :=
  edge_closeUp_eq_iff T _ _ d d'

/-- The circles of the denominator closure: those of the tangle, and the closed curves without
crossings that its arcs form with the two new arcs. -/
theorem loops_denominator (T : TangleB.PD 2 2) : (denominator T).loops = T.loops +
    {c : Arc T endNW endSW endNE endSE | ∀ d, c ≠ .mk T _ _ _ _ (.inl d)}.ncard :=
  loops_closeUp T _ _

end Checks.TangleClosure

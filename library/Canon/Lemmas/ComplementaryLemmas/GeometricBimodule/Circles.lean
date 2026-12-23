import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Surface
import Canon.Lemmas.FlatTangle.CatalanCount

/-!
# The circles of a closed flat tangle and of its code

A flat tangle is described by a code without crossings: the pairing of its marked points, and the
number of its circles.  The circles of the closures of the code are the circles through the marked
points of the closed tangle, together with the circles of the tangle.
-/

open TangleB KhovanovArc
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ}

/-- The code `D` describes the flat tangle `T`: it has no crossings, it joins the end points by the
diagram `κ` that `T` draws, and it has as many closed components as `T` has circles. -/
structure IsCode (D : PD (2 * n) (2 * m)) (κ : TemperleyLiebB.Diagram (2 * n) (2 * m))
    (T : FlatTangle m n) : Prop where
  isEmpty : IsEmpty D.Crossing
  edge_inr : ∀ w, D.edge (Sum.inr w) = Sum.inr (κ.1 w)
  draws : T.Draws κ
  loops : D.loops = T.numCircles

variable {D : PD (2 * n) (2 * m)} {κ : TemperleyLiebB.Diagram (2 * n) (2 * m)} {T : FlatTangle m n}

/-- The marked points in the two numberings. -/
theorem endpoint_swap (w : Fin (2 * n) ⊕ Fin (2 * m)) :
    FlatTangle.endpoint w.swap = FlatTangle.boundaryPoint w := by
  rcases w with i | i <;> simp [FlatTangle.endpoint, FlatTangle.boundaryPoint]

/-- The place of a point of the code among the marked points and the circles. -/
def place (h : IsCode D κ T) : Point D → (Fin (2 * m) ⊕ Fin (2 * n)) ⊕ Fin T.numCircles
  | Sum.inl (Sum.inl x) => (h.isEmpty.false x.1).elim
  | Sum.inl (Sum.inr w) => Sum.inl w.swap
  | Sum.inr l => Sum.inr (l.cast h.loops)

/-- The point of the code at a place. -/
def pointAt (h : IsCode D κ T) : (Fin (2 * m) ⊕ Fin (2 * n)) ⊕ Fin T.numCircles → Point D
  | Sum.inl w => Sum.inl (Sum.inr w.swap)
  | Sum.inr l => Sum.inr (l.cast h.loops.symm)

/-- A point is the point at its place. -/
theorem pointAt_place (h : IsCode D κ T) (p : Point D) : pointAt h (place h p) = p := by
  rcases p with (x | w) | l
  · exact (h.isEmpty.false x.1).elim
  · simp [place, pointAt]
  · simp [place, pointAt]

/-- A place is the place of its point. -/
theorem place_pointAt (h : IsCode D κ T) (x) : place h (pointAt h x) = x := by
  rcases x with w | l
  · simp [place, pointAt]
  · simp [place, pointAt]

variable (b b' : Matching n) (c c' : Matching m) (s : D.State)

/-- The components of the surface between two closures of the flat tangle. -/
abbrev TanglePiece (T : FlatTangle m n) : Type :=
  Quotient (Khovanov.closureSetoid c'.toCrossingless c.toCrossingless T b.toCrossingless
    b'.toCrossingless) ⊕ Fin T.numCircles

/-- The component of a place. -/
def placeClass (x : (Fin (2 * m) ⊕ Fin (2 * n)) ⊕ Fin T.numCircles) : TanglePiece b b' c c' T :=
  Sum.map (Quotient.mk _) id x

/-- Linked points of the code lie on one component. -/
theorem placeClass_of_linked (h : IsCode D κ T) {p q : Point D}
    (hpq : Linked D (closing D s b c) p q ∨ Linked D (closing D s b' c') p q) :
    placeClass b b' c c' (place h p) = placeClass b b' c c' (place h q) := by
  rcases p with (x | w) | l <;> rcases q with (y | v) | l' <;>
    first
      | exact (h.isEmpty.false x.1).elim | exact (h.isEmpty.false y.1).elim | skip
  · refine congrArg Sum.inl (Quotient.sound ?_)
    have hc : Sum.inr v = D.edge (Sum.inr w) ∨ Sum.inr v = closing D s b c (Sum.inr w) ∨
        Sum.inr v = closing D s b' c' (Sum.inr w) := by
      rcases hpq with (h | h) | (h | h)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    rcases hc with hc | hc | hc
    · rw [h.edge_inr] at hc
      obtain rfl := Sum.inr_injective hc
      refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ?_))
      rw [endpoint_swap, endpoint_swap]
      exact h.draws w
    · rcases w with i | i
      · obtain rfl : v = Sum.inl (b.partner i) := Sum.inr_injective hc
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨i, rfl, Or.inl rfl⟩))
      · obtain rfl : v = Sum.inr (c.partner i) := Sum.inr_injective hc
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, Or.inr rfl⟩)
    · rcases w with i | i
      · obtain rfl : v = Sum.inl (b'.partner i) := Sum.inr_injective hc
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨i, rfl, Or.inr rfl⟩))
      · obtain rfl : v = Sum.inr (c'.partner i) := Sum.inr_injective hc
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, Or.inl rfl⟩)
  all_goals rcases hpq with hpq | hpq <;> exact hpq.elim

/-- Marked points on one component are joined in the code. -/
theorem pieceSetoid_of_closureSetoid (h : IsCode D κ T) {x y : Fin (2 * m) ⊕ Fin (2 * n)}
    (hxy : Khovanov.closureSetoid c'.toCrossingless c.toCrossingless T b.toCrossingless
      b'.toCrossingless x y) :
    pieceSetoid D (closing D s b c) (closing D s b' c') (pointAt h (Sum.inl x))
      (pointAt h (Sum.inl y)) := by
  induction hxy with
  | rel x y hxy =>
    rcases hxy with ⟨i, rfl, rfl | rfl⟩ | ⟨i, rfl, rfl | rfl⟩ | hxy
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
    · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    · by_cases hne : x = y
      · exact hne ▸ Relation.EqvGen.refl _
      · rw [← Sum.swap_swap x, ← Sum.swap_swap y, endpoint_swap, endpoint_swap,
          h.draws.mem_iff fun h => hne (Sum.swap_leftInverse.injective h)] at hxy
        refine Relation.EqvGen.rel _ _ (Or.inl (Or.inl ?_))
        show Sum.inr y.swap = D.edge (Sum.inr x.swap)
        rw [h.edge_inr, hxy]
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The components of the surface between two closures of the code are those of the tangle. -/
def pieceEquiv (h : IsCode D κ T) :
    Piece D (closing D s b c) (closing D s b' c') ≃ TanglePiece b b' c c' T where
  toFun := Quotient.lift (fun p => placeClass b b' c c' (place h p)) fun p q hpq => by
    induction (hpq : pieceSetoid D _ _ p q) with
    | rel p q hpq => exact placeClass_of_linked b b' c c' s h hpq
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  invFun := Sum.elim (Quotient.lift (fun x => Quotient.mk _ (pointAt h (Sum.inl x))) fun _ _ hxy =>
      Quotient.sound (pieceSetoid_of_closureSetoid b b' c c' s h hxy))
    fun l => Quotient.mk _ (pointAt h (Sum.inr l))
  left_inv := Quotient.ind fun p => by
    refine Eq.trans ?_ (congrArg (Quotient.mk _) (pointAt_place h p))
    show Sum.elim _ _ (Sum.map _ _ (place h p)) = _
    rcases place h p with x | l <;> rfl
  right_inv := by
    rintro (x | l)
    · induction x using Quotient.ind with
      | _ x => exact congrArg (placeClass b b' c c') (place_pointAt h (Sum.inl x))
    · exact congrArg (placeClass b b' c c') (place_pointAt h (Sum.inr l))

/-- The circles of a closure of the code are those of the closed tangle. -/
def tangleCircleEquiv (h : IsCode D κ T) : Circle D s b c ≃
    Quotient (Khovanov.closureSetoid c.toCrossingless c.toCrossingless T b.toCrossingless
      b.toCrossingless) ⊕ Fin T.numCircles :=
  (Quotient.congrRight fun p q => by
    show Relation.EqvGen _ p q ↔ Relation.EqvGen _ p q
    simp only [or_self]).trans (pieceEquiv b b c c s h)

/-! ### Components of circles -/

/-- The class of a class of a finer relation. -/
theorem mk_out {X : Type*} {r r' : Setoid X} (hr : ∀ x y, r x y → r' x y) (x : X) :
    Quotient.mk r' (Quotient.mk r x).out = Quotient.mk r' x :=
  Quotient.sound (hr _ _ (Quotient.mk_out x))

/-- The closures by the matchings of one side refine the surface. -/
theorem closureSetoid_mono_first {x y : Fin (2 * m) ⊕ Fin (2 * n)}
    (h : Khovanov.closureSetoid c.toCrossingless c.toCrossingless T b.toCrossingless
      b.toCrossingless x y) :
    Khovanov.closureSetoid c'.toCrossingless c.toCrossingless T b.toCrossingless
      b'.toCrossingless x y :=
  Relation.EqvGen.mono (fun _ _ => Or.imp (fun ⟨i, hx, hy⟩ => ⟨i, hx, Or.inr (hy.elim id id)⟩)
    (Or.imp (fun ⟨i, hx, hy⟩ => ⟨i, hx, Or.inl (hy.elim id id)⟩) id)) _ _ h

/-- The closures by the matchings of the other side refine the surface. -/
theorem closureSetoid_mono_second {x y : Fin (2 * m) ⊕ Fin (2 * n)}
    (h : Khovanov.closureSetoid c'.toCrossingless c'.toCrossingless T b'.toCrossingless
      b'.toCrossingless x y) :
    Khovanov.closureSetoid c'.toCrossingless c.toCrossingless T b.toCrossingless
      b'.toCrossingless x y :=
  Relation.EqvGen.mono (fun _ _ => Or.imp (fun ⟨i, hx, hy⟩ => ⟨i, hx, Or.inl (hy.elim id id)⟩)
    (Or.imp (fun ⟨i, hx, hy⟩ => ⟨i, hx, Or.inr (hy.elim id id)⟩) id)) _ _ h

/-- The component of a circle of the first closure. -/
theorem pieceEquiv_pieceOfFirst (h : IsCode D κ T) (q : Circle D s b c) :
    pieceEquiv b b' c c' s h (pieceOfFirst D _ _ q) =
      Sum.map (fun q => Quotient.mk _ q.out) id (tangleCircleEquiv b c s h q) := by
  induction q using Quotient.ind with | _ p
  show Sum.map _ _ (place h p) = Sum.map _ _ (Sum.map _ _ (place h p))
  rcases place h p with x | l
  · exact congrArg Sum.inl (mk_out (fun _ _ => closureSetoid_mono_first b b' c c') x).symm
  · rfl

/-- The component of a circle of the second closure. -/
theorem pieceEquiv_pieceOfSecond (h : IsCode D κ T) (q : Circle D s b' c') :
    pieceEquiv b b' c c' s h (pieceOfSecond D _ _ q) =
      Sum.map (fun q => Quotient.mk _ q.out) id (tangleCircleEquiv b' c' s h q) := by
  induction q using Quotient.ind with | _ p
  show Sum.map _ _ (place h p) = Sum.map _ _ (Sum.map _ _ (place h p))
  rcases place h p with x | l
  · exact congrArg Sum.inl (mk_out (fun _ _ => closureSetoid_mono_second b b' c c') x).symm
  · rfl

/-- The component of a circle of two matchings on the upper line. -/
theorem pieceEquiv_toTop (h : IsCode D κ T) (q : Circle (vertical m) (verticalState m) c c') :
    pieceEquiv b b c c' s h (Quotient.map (toTop D) (fun _ _ h => toTop_piece D s b c c' h) q) =
      Sum.inl (Quotient.mk _ (Sum.inl (circleEquiv c c' q).out)) := by
  induction q using Quotient.ind with | _ p
  have h1 : pieceEquiv b b c c' s h (Quotient.mk _ (toTop D p)) =
      Sum.inl (Quotient.mk _ (Sum.inl (index p))) := by
    rcases p with (x | i | i) | l
    · exact x.1.elim0
    · rfl
    · rfl
    · exact l.elim0
  refine h1.trans (congrArg Sum.inl (Quotient.sound ?_))
  have key : ∀ {i j}, (c.toCrossingless.circles c'.toCrossingless) i j →
      Khovanov.closureSetoid c'.toCrossingless c.toCrossingless T b.toCrossingless
        b.toCrossingless (Sum.inl i) (Sum.inl j) := fun {i j} hij => by
    induction hij with
    | rel i j hij =>
      rcases hij with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, Or.inr rfl⟩)
      · exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, Or.inl rfl⟩)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  exact key (Setoid.symm' _ (Quotient.mk_out (index p)))

/-- The component of a circle of two matchings on the lower line. -/
theorem pieceEquiv_toBottom (h : IsCode D κ T)
    (q : Circle (vertical n) (verticalState n) b' b) :
    pieceEquiv b b' c c s h
        (Quotient.map (toBottom D) (fun _ _ h => toBottom_piece D s b' b c h) q) =
      Sum.inl (Quotient.mk _ (Sum.inr (circleEquiv b' b q).out)) := by
  induction q using Quotient.ind with | _ p
  have h1 : pieceEquiv b b' c c s h (Quotient.mk _ (toBottom D p)) =
      Sum.inl (Quotient.mk _ (Sum.inr (index p))) := by
    rcases p with (x | i | i) | l
    · exact x.1.elim0
    · rfl
    · rfl
    · exact l.elim0
  refine h1.trans (congrArg Sum.inl (Quotient.sound ?_))
  have key : ∀ {i j}, (b'.toCrossingless.circles b.toCrossingless) i j →
      Khovanov.closureSetoid c.toCrossingless c.toCrossingless T b.toCrossingless
        b'.toCrossingless (Sum.inr i) (Sum.inr j) := fun {i j} hij => by
    induction hij with
    | rel i j hij =>
      rcases hij with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨i, rfl, Or.inr rfl⟩))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨i, rfl, Or.inl rfl⟩))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  exact key (Setoid.symm' _ (Quotient.mk_out (index p)))

/-- The saddles on a component, at the upper line. -/
theorem topSaddles_eq (h : IsCode D κ T) (k : Piece D (closing D s b c) (closing D s b' c')) :
    Sum.elim (fun K => Nat.card {i // Quotient.mk _ (Sum.inl i) = K} / 2) (fun _ => 0)
      (pieceEquiv b b' c c' s h k) = topSaddles D _ _ k := by
  have hk : ∀ i : Fin (2 * m), pieceEquiv b b' c c' s h
      (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i)))) = Sum.inl (Quotient.mk _ (Sum.inl i)) :=
    fun _ => rfl
  unfold topSaddles
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have h1 : ∀ i : Fin (2 * m), Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i))) = k ↔
      Sum.inl (Quotient.mk _ (Sum.inl i)) = pieceEquiv b b' c c' s h k := fun i => by
    rw [← hk, (pieceEquiv b b' c c' s h).apply_eq_iff_eq]
  simp only [h1]
  rcases pieceEquiv b b' c c' s h k with K | l
  · simp only [Sum.elim_inl, Sum.inl.injEq]
  · simp

/-- The saddles on a component, at the lower line. -/
theorem bottomSaddles_eq (h : IsCode D κ T) (k : Piece D (closing D s b c) (closing D s b' c')) :
    Sum.elim (fun K => Nat.card {i // Quotient.mk _ (Sum.inr i) = K} / 2) (fun _ => 0)
      (pieceEquiv b b' c c' s h k) = bottomSaddles D _ _ k := by
  have hk : ∀ i : Fin (2 * n), pieceEquiv b b' c c' s h
      (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i)))) = Sum.inl (Quotient.mk _ (Sum.inr i)) :=
    fun _ => rfl
  unfold bottomSaddles
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have h1 : ∀ i : Fin (2 * n), Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i))) = k ↔
      Sum.inl (Quotient.mk _ (Sum.inr i)) = pieceEquiv b b' c c' s h k := fun i => by
    rw [← hk, (pieceEquiv b b' c c' s h).apply_eq_iff_eq]
  simp only [h1]
  rcases pieceEquiv b b' c c' s h k with K | l
  · simp only [Sum.elim_inl, Sum.inl.injEq]
  · simp

end ComplementaryLemmas.GeometricBimodule

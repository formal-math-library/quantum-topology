/-
The bimodule of a resolution of a tangle diagram is that of the flat tangle which is left.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Bimodule
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionLocality
import Canon.Lemmas.Tangle.MatchingPlanar

/-!
# The bimodule of a resolution is that of a flat tangle

Khovanov attaches the bimodule `F(T) = ⊕ F(W(c) T a){n}` to a flat tangle `T`, a one-manifold in the
strip. `KhovanovArc.resolutionBimodule D s` is written for the resolution `s` of a diagram code `D`.
Resolving all crossings leaves a flat tangle, and the two bimodules are isomorphic: the circles of a
closure only depend on the curves of the resolution and on their end points.

## Main results

* `Checks.ResolutionBimodule.curveAt_end_iff`: two end points lie on one curve of a resolution
  exactly when they are equal or partners.
* `Checks.ResolutionBimodule.card_closedCurve`: the curves without end points are as many as
  `TangleB.PD.numCircles` says.
* `Checks.ResolutionBimodule.exists_addEquiv_diagramBimodule`: the bimodule of a resolution is
  `F(T)` for every flat tangle `T` with the same pairing of the end points and as many circles.
-/

open TangleB KhovanovArc Relation Equiv

namespace Checks.ResolutionBimodule

variable {m n : ℕ}

/-- Two points of a resolution are equivalent if they lie on one of its curves. -/
def curveSetoid (D : PD (2 * n) (2 * m)) (s : D.State) : Setoid (Point D) :=
  EqvGen.setoid (OpenLinked D s)

/-- The curves of a resolution: its arcs and its closed curves. -/
abbrev Curve (D : PD (2 * n) (2 * m)) (s : D.State) : Type := Quotient (curveSetoid D s)

/-- The curve through a point. -/
def curveAt (D : PD (2 * n) (2 * m)) (s : D.State) (x : Point D) : Curve D s :=
  Quotient.mk _ x

/-- Points that are joined by an arc lie on one curve. -/
theorem curveAt_eq_of_openLinked {D : PD (2 * n) (2 * m)} {s : D.State} {x y : Point D}
    (h : OpenLinked D s x y) : curveAt D s x = curveAt D s y :=
  Quotient.sound (EqvGen.rel _ _ h)

/-! ### Closures of two resolutions with the same curves -/

section Transport

variable {C D : PD (2 * n) (2 * m)} {t : C.State} {s : D.State} (E : Curve C t ≃ Curve D s)

/-- A point on the curve that corresponds to the curve of a point. -/
noncomputable def move (x : Point C) : Point D :=
  (E (curveAt C t x)).out

/-- The curve of the corresponding point. -/
theorem curveAt_move (x : Point C) : curveAt D s (move E x) = E (curveAt C t x) :=
  Quotient.out_eq _

/-- Points on one curve lie on one circle of every closure. -/
theorem circleAt_eq_of_curveAt_eq {x y : Point D} (h : curveAt D s x = curveAt D s y)
    (a : Matching n) (c : Matching m) : circleAt D s a c x = circleAt D s a c y :=
  circleAt_eq_of_open (Quotient.exact h) a c

/-- Going there and back leads to the same circle. -/
theorem circleAt_move_move (x : Point C) (a : Matching n) (c : Matching m) :
    circleAt C t a c (move E.symm (move E x)) = circleAt C t a c x :=
  circleAt_eq_of_curveAt_eq (by rw [curveAt_move, curveAt_move, E.symm_apply_apply]) a c

variable {E} (hE : ∀ e, E (curveAt C t (endPoint C e)) = curveAt D s (endPoint D e))
include hE

/-- The point that corresponds to an end point lies on the circle of that end point. -/
theorem circleAt_move_endPoint (e : Fin (2 * n) ⊕ Fin (2 * m)) (a : Matching n) (c : Matching m) :
    circleAt D s a c (move E (endPoint C e)) = circleAt D s a c (endPoint D e) :=
  circleAt_eq_of_curveAt_eq ((curveAt_move E _).trans (hE e)) a c

/-- Points on one circle correspond to points on one circle. -/
theorem circleAt_move_eq {a : Matching n} {c : Matching m} {x y : Point C}
    (h : circleAt C t a c x = circleAt C t a c y) :
    circleAt D s a c (move E x) = circleAt D s a c (move E y) := by
  have key : ∀ x y, EqvGen (Linked C (closing C t a c)) x y →
      circleAt D s a c (move E x) = circleAt D s a c (move E y) := by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel x y h =>
      have hopen : OpenLinked C t x y →
          circleAt D s a c (move E x) = circleAt D s a c (move E y) := fun h' =>
        circleAt_eq_of_curveAt_eq (by
          rw [curveAt_move, curveAt_move, curveAt_eq_of_openLinked h']) a c
      rcases x with x | x <;> rcases y with y | y <;> try exact h.elim
      rcases h with h | h
      · exact hopen (Or.inl h)
      · rcases x with k | (i | j)
        · exact hopen (Or.inr ⟨k, rfl, h⟩)
        · subst h
          refine (circleAt_move_endPoint hE (Sum.inl i) a c).trans
            (Eq.trans ?_ (circleAt_move_endPoint hE (Sum.inl (a.partner i)) a c).symm)
          exact Quotient.sound (EqvGen.rel _ _ (Or.inr rfl))
        · subst h
          refine (circleAt_move_endPoint hE (Sum.inr j) a c).trans
            (Eq.trans ?_ (circleAt_move_endPoint hE (Sum.inr (c.partner j)) a c).symm)
          exact Quotient.sound (EqvGen.rel _ _ (Or.inr rfl))
  exact key x y (Quotient.exact h)

/-- The end points correspond to each other in the other direction as well. -/
theorem symm_curveAt_endPoint (e : Fin (2 * n) ⊕ Fin (2 * m)) :
    E.symm (curveAt D s (endPoint D e)) = curveAt C t (endPoint C e) :=
  E.symm_apply_eq.2 (hE e).symm

/-- The circles of the closures by two matchings correspond to each other. -/
noncomputable def circlesEquiv (a : Matching n) (c : Matching m) :
    Circle C t a c ≃ Circle D s a c where
  toFun := Quotient.lift (fun x => circleAt D s a c (move E x)) fun _ _ h =>
    circleAt_move_eq hE (Quotient.sound h)
  invFun := Quotient.lift (fun x => circleAt C t a c (move E.symm x)) fun _ _ h =>
    circleAt_move_eq (symm_curveAt_endPoint hE) (Quotient.sound h)
  left_inv := Quotient.ind fun x => circleAt_move_move E x a c
  right_inv := Quotient.ind fun x => circleAt_move_move E.symm x a c

/-- The points of the two resolutions correspond for every closure. -/
theorem pointsMatch (a : Matching n) (c : Matching m) :
    PointsMatch t s id (move E) ∅ ∅ a c where
  cover x _ := ⟨x, rfl⟩
  cover' x _ := ⟨move E.symm x, (circleAt_move_move E.symm x a c).symm⟩
  iff _ _ := ((circlesEquiv hE a c).apply_eq_iff_eq).symm
  ends e := ⟨endPoint C e, rfl, (circleAt_move_endPoint hE e a c).symm⟩

/-- The basis vectors of the two bimodules correspond to each other. -/
noncomputable def genEquiv : Generator C t ≃ Generator D s :=
  Equiv.sigmaCongrRight fun p => (circlesEquiv hE p.1 p.2).arrowCongr (Equiv.refl Bool)

/-- The label of a circle is that of the corresponding one. -/
theorem genEquiv_label {a : Matching n} {c : Matching m} (ℓ : Circle C t a c → Bool) (x : Point C) :
    ((circlesEquiv hE a c).arrowCongr (Equiv.refl Bool) ℓ) (circleAt D s a c (move E x)) =
      ℓ (circleAt C t a c x) :=
  congrArg ℓ ((circlesEquiv hE a c).symm_apply_apply (circleAt C t a c x))

/-- The matrices of the two left actions agree. -/
theorem leftCoeff_genEquiv (h : Generator (vertical m) (verticalState m)) (v w : Generator C t) :
    leftCoeff D s h (genEquiv hE v) (genEquiv hE w) = leftCoeff C t h v w := by
  obtain ⟨⟨c, d⟩, ℓ₁⟩ := h
  obtain ⟨⟨a, c'⟩, ℓ₂⟩ := v
  obtain ⟨⟨a', d'⟩, ℓ'⟩ := w
  by_cases e : c' = c ∧ a' = a ∧ d' = d
  · obtain ⟨rfl, rfl, rfl⟩ := e
    rw [leftCoeff_self]
    refine (leftCoeff_self D s _ _ _ _ _ _).trans (leftSurfaceCoeff_transfer (pointsMatch hE _ _)
      (pointsMatch hE _ _) (genEquiv_label hE _) (genEquiv_label hE _)
      (fun _ h => h.elim) fun _ h => h.elim).symm
  · have h0 : leftCoeff C t ⟨(c, d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩ ⟨(a', d'), ℓ'⟩ = 0 := dif_neg e
    exact (dif_neg e).trans h0.symm

/-- The matrices of the two right actions agree. -/
theorem rightCoeff_genEquiv (v : Generator C t) (h : Generator (vertical n) (verticalState n))
    (w : Generator C t) :
    rightCoeff D s (genEquiv hE v) h (genEquiv hE w) = rightCoeff C t v h w := by
  obtain ⟨⟨a', c⟩, ℓ₁⟩ := v
  obtain ⟨⟨a, b⟩, ℓ₂⟩ := h
  obtain ⟨⟨a'', c'⟩, ℓ'⟩ := w
  by_cases e : b = a' ∧ a'' = a ∧ c' = c
  · obtain ⟨rfl, rfl, rfl⟩ := e
    rw [rightCoeff_self]
    refine (rightCoeff_self D s _ _ _ _ _ _).trans (rightSurfaceCoeff_transfer (pointsMatch hE _ _)
      (pointsMatch hE _ _) (genEquiv_label hE _) (genEquiv_label hE _)
      (fun _ h => h.elim) fun _ h => h.elim).symm
  · have h0 : rightCoeff C t ⟨(a', c), ℓ₁⟩ ⟨(a, b), ℓ₂⟩ ⟨(a'', c'), ℓ'⟩ = 0 := dif_neg e
    exact (dif_neg e).trans h0.symm

/-- Corresponding basis vectors have the same degree. -/
theorem degree_genEquiv (v : Generator C t) : (genEquiv hE v).degree = v.degree := by
  have h := ComplementaryLemmas.GeometricBimodule.sum_sign_eq (genEquiv hE v)
  have h' := ComplementaryLemmas.GeometricBimodule.sum_sign_eq v
  have : ∑ K, (if (genEquiv hE v).2 K = true then -1 else 1 : ℤ) =
      ∑ K, (if v.2 K = true then -1 else 1 : ℤ) :=
    (circlesEquiv hE v.1.1 v.1.2).symm.sum_comp fun K => (if v.2 K = true then -1 else 1 : ℤ)
  omega

/-- The groups of the two bimodules correspond to each other. -/
noncomputable def carrierEquiv : (Generator D s → ℤ) ≃ₗ[ℤ] (Generator C t → ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ (genEquiv hE)

/-- The left actions agree. -/
theorem carrierEquiv_leftMul (x : Generator (vertical m) (verticalState m) → ℤ)
    (v : Generator D s → ℤ) :
    carrierEquiv hE (leftMul D s x v) = leftMul C t x (carrierEquiv hE v) := by
  funext w
  refine Finset.sum_congr rfl fun p _ => ((genEquiv hE).sum_comp _).symm.trans
    (Finset.sum_congr rfl fun q _ => ?_)
  rw [leftCoeff_genEquiv]
  rfl

/-- The right actions agree. -/
theorem carrierEquiv_rightMul (v : Generator D s → ℤ)
    (y : Generator (vertical n) (verticalState n) → ℤ) :
    carrierEquiv hE (rightMul D s v y) = rightMul C t (carrierEquiv hE v) y := by
  funext w
  refine ((genEquiv hE).sum_comp _).symm.trans (Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_)
  rw [rightCoeff_genEquiv]
  rfl

/-- The gradings agree. -/
theorem carrierEquiv_mem_iff (v : Generator D s → ℤ) (j : ℤ) :
    carrierEquiv hE v ∈ supportedIn Generator.degree j ↔ v ∈ supportedIn Generator.degree j := by
  constructor
  · intro h w hw
    obtain ⟨w, rfl⟩ := (genEquiv hE).surjective w
    rw [degree_genEquiv]
    exact h w hw
  · intro h w hw
    rw [← degree_genEquiv hE]
    exact h _ hw

end Transport

/-! ### The curves of a resolution -/

section Curves

variable (D : PD (2 * n) (2 * m)) (s : D.State)

/-- The ends of an arc of the diagram lie on one curve. -/
theorem curveAt_edge (d : D.Dart) :
    curveAt D s (Sum.inl (D.edge d)) = curveAt D s (Sum.inl d) :=
  (curveAt_eq_of_openLinked (x := Sum.inl d) (y := Sum.inl (D.edge d)) (Or.inl rfl)).symm

/-- The ends of an arc that replaces a crossing lie on one curve. -/
theorem curveAt_smooth (k : D.Crossing × ZMod 4) :
    curveAt D s (Sum.inl (Sum.inl (D.smooth s k))) = curveAt D s (Sum.inl (Sum.inl k)) :=
  (curveAt_eq_of_openLinked (x := Sum.inl (Sum.inl k)) (y := Sum.inl (Sum.inl (D.smooth s k)))
    (Or.inr ⟨k, rfl, rfl⟩)).symm

/-- A step along a curve stays on the curve. -/
theorem curveAt_walkPerm (d : D.Dart) :
    curveAt D s (Sum.inl (D.toRaw.walkPerm s d)) = curveAt D s (Sum.inl d) := by
  refine Eq.trans ?_ (curveAt_edge D s d)
  rcases h : D.edge d with x | p
  · rw [D.toRaw.walkPerm_of_edge_inl s h]
    exact curveAt_smooth D s x
  · rw [D.toRaw.walkPerm_of_edge_inr s h]
    rfl

/-- **The ends of a curve.** Two end points lie on one curve of a resolution exactly when they are
equal or partners. -/
theorem curveAt_end_iff (p q : Fin (2 * n) ⊕ Fin (2 * m)) :
    curveAt D s (endPoint D p) = curveAt D s (endPoint D q) ↔ q = p ∨ q = D.partner s p := by
  rw [show (q = p ∨ q = D.partner s p) ↔ (D.toRaw.walkPerm s).SameCycle (Sum.inr p) (Sum.inr q) from
    (D.toRaw.sameCycle_walkPerm_inr_iff' s p q).symm]
  constructor
  · intro h
    let P : Point D → Prop := Sum.elim (fun d => (D.toRaw.walkPerm s).SameCycle (Sum.inr p) d)
      fun _ => False
    have key : ∀ x y, EqvGen (OpenLinked D s) x y → (P x ↔ P y) := by
      intro x y h
      induction h with
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      | rel x y h =>
        rcases x with x | x <;> rcases y with y | y <;> try exact h.elim
        rcases h with rfl | ⟨k, rfl, rfl⟩
        · exact (D.toRaw.sameCycle_walkPerm_inr_edge_iff s p x).symm
        · exact (D.toRaw.sameCycle_walkPerm_smooth_iff s (Sum.inr p) (Sum.inl k)).symm
    exact (key _ _ (Quotient.exact h)).1 (Perm.SameCycle.refl _ _)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have : ∀ k : ℕ, curveAt D s (Sum.inl ((D.toRaw.walkPerm s ^ k) (Sum.inr p))) =
        curveAt D s (endPoint D p) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        exact (curveAt_walkPerm D s _).trans ih
    rw [← this k, hk]
    rfl

/-- The partners lie on one curve. -/
theorem curveAt_partner (p : Fin (2 * n) ⊕ Fin (2 * m)) :
    curveAt D s (endPoint D (D.partner s p)) = curveAt D s (endPoint D p) :=
  ((curveAt_end_iff D s p _).2 (Or.inr rfl)).symm

/-- The curves of a resolution without end points. -/
abbrev ClosedCurve : Type :=
  {K : Curve D s // ∀ e, K ≠ curveAt D s (endPoint D e)}

/-- The pairs of end points, as the classes of the end points under the pairing. -/
abbrev EndPair : Type := Quotient (StateCircles.circleSetoid (D.partner s) (D.partner s))

/-- The curve of a pair of end points. -/
def curveOfPair : EndPair D s → Curve D s :=
  Quotient.lift (fun p => curveAt D s (endPoint D p)) fun p q h => by
    induction (h : EqvGen _ p q) with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel p q h =>
      obtain rfl : q = D.partner s p := h.elim id id
      exact (curveAt_partner D s p).symm

/-- A curve of a resolution either joins two end points or is closed. -/
noncomputable def splitEquiv : EndPair D s ⊕ ClosedCurve D s ≃ Curve D s :=
  Equiv.ofBijective (Sum.elim (curveOfPair D s) Subtype.val) <| by
    constructor
    · rintro (P | K) (Q | L) h
      · induction P using Quotient.ind with
        | _ p =>
          induction Q using Quotient.ind with
          | _ q =>
            rcases (curveAt_end_iff D s p q).1 h with rfl | rfl
            · rfl
            · exact congrArg Sum.inl (Quotient.sound (EqvGen.rel _ _ (Or.inl rfl)))
      · induction P using Quotient.ind with
        | _ p => exact (L.2 p h.symm).elim
      · induction Q using Quotient.ind with
        | _ q => exact (K.2 q h).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro K
      by_cases h : ∃ e, K = curveAt D s (endPoint D e)
      · obtain ⟨e, rfl⟩ := h
        exact ⟨Sum.inl (Quotient.mk _ e), rfl⟩
      · exact ⟨Sum.inr ⟨K, not_exists.1 h⟩, rfl⟩

/-- A curve of a resolution is a class of darts or a closed component without crossings. -/
def curveEquiv : Curve D s ≃
    Quotient (StateCircles.circleSetoid D.edge (Sum.map (D.smooth s) (D.partner s))) ⊕
      Fin D.loops where
  toFun := Quotient.lift (Sum.map (Quotient.mk _) id) fun x y h => by
    induction (h : EqvGen _ x y) with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel x y h =>
      rcases x with x | x <;> rcases y with y | y <;> try exact h.elim
      refine congrArg Sum.inl (Quotient.sound (EqvGen.rel _ _ ?_))
      rcases h with h | ⟨k, rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr rfl
  invFun := Sum.elim (Quotient.lift (fun d => curveAt D s (Sum.inl d)) fun x y h => by
      induction (h : EqvGen _ x y) with
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      | rel x y h =>
        rcases h with rfl | rfl
        · exact (curveAt_edge D s x).symm
        · rcases x with k | p
          · exact (curveAt_smooth D s k).symm
          · exact (curveAt_partner D s p).symm)
    fun l => curveAt D s (Sum.inr l)
  left_inv := Quotient.ind fun x => by rcases x with x | x <;> rfl
  right_inv x := by
    rcases x with x | x
    · induction x using Quotient.ind with
      | _ x => rfl
    · rfl

/-- **The closed curves of a resolution** are as many as the bracket counts. -/
theorem card_closedCurve : Nat.card (ClosedCurve D s) = D.numCircles s := by
  have : Finite (Curve D s) := Quotient.finite _
  have h : D.numCircles s + StateCircles.numCircles (D.partner s) (D.partner s) =
      D.loops + StateCircles.numCircles D.edge (Sum.map (D.smooth s) (D.partner s)) :=
    D.toRaw.numCircles_add_numCircles s (D.toRaw.partnerPerm s) (D.partner_partner s)
      (D.partner_ne s)
  have h1 : Nat.card (EndPair D s ⊕ ClosedCurve D s) =
      Nat.card (Quotient (StateCircles.circleSetoid D.edge (Sum.map (D.smooth s) (D.partner s))) ⊕
        Fin D.loops) := Nat.card_congr ((splitEquiv D s).trans (curveEquiv D s))
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin] at h1
  change D.numCircles s + Nat.card (EndPair D s) = D.loops + Nat.card (Quotient _) at h
  omega

variable {D s}

/-- Two resolutions that pair the end points alike and have as many closed curves have the same
curves. -/
theorem exists_curve_equiv {C : PD (2 * n) (2 * m)} {t : C.State} (hp : C.partner t = D.partner s)
    (hc : C.numCircles t = D.numCircles s) :
    ∃ E : Curve C t ≃ Curve D s, ∀ e,
      E (curveAt C t (endPoint C e)) = curveAt D s (endPoint D e) := by
  have : Finite (Curve C t) := Quotient.finite _
  have : Finite (Curve D s) := Quotient.finite _
  obtain ⟨g⟩ : Nonempty (ClosedCurve C t ≃ ClosedCurve D s) :=
    Finite.card_eq.1 (by rw [card_closedCurve, card_closedCurve, hc])
  let u : EndPair C t ≃ EndPair D s := Quotient.congr (Equiv.refl _) fun p q => by rw [hp]; rfl
  refine ⟨(splitEquiv C t).symm.trans ((Equiv.sumCongr u g).trans (splitEquiv D s)), fun e => ?_⟩
  rw [Equiv.trans_apply, show (splitEquiv C t).symm (curveAt C t (endPoint C e)) =
    Sum.inl (Quotient.mk _ e) from (splitEquiv C t).symm_apply_eq.2 rfl]
  rfl

end Curves

/-! ### The comparison -/

open ComplementaryLemmas.GeometricBimodule Published.Links.ArcAlgebra in
/-- **The bimodule of a resolution is that of the flat tangle which is left.** Let the flat tangle
`T` join the end points as the curves of the resolution `s` of `D` do, and let it have as many
circles. Then the bimodule of the resolution is `F(T) = ⊕ F(W(c) T a){n}`, with both actions and
the grading. -/
theorem exists_addEquiv_diagramBimodule (D : PD (2 * n) (2 * m)) (s : D.State) {T : FlatTangle m n}
    (hT : T.Draws (D.pairing s (D.partner_isDiagram s))) (hc : T.numCircles = D.numCircles s) :
    ∃ e : (resolutionBimodule D s).carrier ≃+ Khovanov.DiagramBimodule T,
      (∀ (x : ArcAlgebra m) v,
        e (x • v) = Khovanov.DiagramBimodule.actLeft T (arcEquiv m x) (e v)) ∧
      (∀ v (y : ArcAlgebra n),
        e (MulOpposite.op y • v) = Khovanov.DiagramBimodule.actRight T (e v) (arcEquiv n y)) ∧
      ∀ j v, e v ∈ Khovanov.DiagramBimodule.grading T j ↔ v ∈ (resolutionBimodule D s).deg j := by
  let C := crossinglessCode (D.pairing s (D.partner_isDiagram s)) (D.numCircles s)
  let t : C.State := fun k => k.elim0
  have h : IsCode C _ T := ⟨Fin.isEmpty', fun _ => rfl, hT, hc.symm⟩
  obtain ⟨E, hE⟩ := exists_curve_equiv (C := C) (t := t) (D := D) (s := s) rfl rfl
  refine ⟨((carrierEquiv hE).trans (toTangle h)).toAddEquiv, fun x v => ?_, fun v y => ?_,
    fun j v => ?_⟩
  · exact (congrArg (toTangle h) (carrierEquiv_leftMul hE x v)).trans (toTangle_leftMul h x _)
  · exact (congrArg (toTangle h) (carrierEquiv_rightMul hE v y)).trans (toTangle_rightMul h _ y)
  · exact (toTangle_mem_grading_iff h _ j).trans (carrierEquiv_mem_iff hE v j)

end Checks.ResolutionBimodule

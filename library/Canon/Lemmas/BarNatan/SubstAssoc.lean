/-
Curves through two seams, and the associativity of placing diagrams into holes.
-/
import Canon.Lemmas.BarNatan.PlanarMapComp
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Lemmas.BarNatan.WireAct

/-!
# Curves through two seams and the associativity of substitution

A system of curves is given by two involutions of a finite type: `a` joins the two ends of each
arc and `b` joins the two sides of each seam point (`BarNatan.through`, `BarNatan.curveSetoid`,
`BarNatan.ClosedCurve`).  This file compares systems of curves and deduces that placing arc
diagrams into the holes of arc diagrams is associative.

* Subsystems: `BarNatan.curveSetoid_map`, `BarNatan.exists_of_curveSetoid_map`,
  `BarNatan.through_map` (the curves of a subsystem are curves of the whole system) and
  `BarNatan.card_closedCurve_eq_sum` (if every seam point lies in one of a family of disjoint
  subsystems, the closed curves of the system are the closed curves of the subsystems).
* Two seams: let the seam be made of two parts `b₁` and `b₂` with disjoint supports.  Cutting
  the curves along `b₂` leaves the curves of the system `(a, b₁)`; their free ends, joined in
  pairs by `through a b₁`, with the seam `b₂` form the contracted system
  (`BarNatan.IsSeamContraction`).  Then the curves of the whole system between free ends are the
  curves of the contracted system (`BarNatan.IsSeamContraction.through_eq`), and its closed
  curves are the closed curves of `(a, b₁)` together with the closed curves of the contracted
  system (`BarNatan.IsSeamContraction.bijective_closedCurveSum`,
  `BarNatan.IsSeamContraction.card_closedCurve`).
* Substitution: the marked points of a diagram `D`, of diagrams `E i` placed into its holes and
  of diagrams `F i j` placed into the holes of these carry two seams.  Contracting the outer seam
  first gives `(D.subst E).subst F`, contracting the inner seam first gives
  `D.subst fun i => (E i).subst (F i)`; hence the two diagrams are equal
  (`BarNatan.ArcDiagram.subst_assoc`).
* Renaming of holes: `BarNatan.ArcDiagram.reindex_reindex`, `BarNatan.ArcDiagram.reindex_subst`
  and `BarNatan.ArcDiagram.subst_reindex`.
* Tangle diagrams: placing tangle diagrams into holes in two stages gives the same tangle
  diagram up to a relabelling, without and with directions
  (`BarNatan.ArcDiagram.act_subst_iso`, `BarNatan.ArcDiagram.wireActOriented_subst_iso`).
-/

namespace BarNatan

section Basic

variable {Z : Type*} {a b : Z → Z}

/-- The two ends of an arc lie on the same curve. -/
theorem curveSetoid_apply_arc (ha : Function.Involutive a) (hb : Function.Involutive b) (z : Z) :
    (curveSetoid ha hb).r z (a z) :=
  Or.inr ⟨1, by rw [zpow_one, throughPerm_apply, hb z]⟩

/-- The two sides of a seam point lie on the same curve. -/
theorem curveSetoid_apply_seam (ha : Function.Involutive a) (hb : Function.Involutive b) (z : Z) :
    (curveSetoid ha hb).r z (b z) :=
  Or.inr (Equiv.Perm.SameCycle.refl _ _)

/-- An arc between two free ends is a whole curve. -/
theorem through_eq_of_apply_eq [Fintype Z] [DecidableEq Z] {z : Z} (h : b (a z) = a z) :
    through a b z = a z :=
  iterate_throughStep_fixed h _

/-- The closed curve through a point whose curve has no free end. -/
def ClosedCurve.ofPoint (ha : Function.Involutive a) (hb : Function.Involutive b) (z : Z)
    (h : ∀ x, (curveSetoid ha hb).r z x → b x ≠ x) : ClosedCurve ha hb :=
  ⟨Quotient.mk (curveSetoid ha hb) z, fun x hx =>
    h x ((curveSetoid ha hb).symm (Quotient.exact hx))⟩

/-- Every closed curve is the closed curve through some point. -/
theorem ClosedCurve.exists_ofPoint (ha : Function.Involutive a) (hb : Function.Involutive b)
    (c : ClosedCurve ha hb) : ∃ z h, c = ClosedCurve.ofPoint ha hb z h := by
  obtain ⟨q, hq⟩ := c
  induction q using Quotient.inductionOn with
  | _ z =>
    exact ⟨z, fun x hx => hq x (Quotient.sound ((curveSetoid ha hb).symm hx)), rfl⟩

/-- Two closed curves through points are equal exactly when the points lie on one curve. -/
theorem ClosedCurve.ofPoint_eq_iff (ha : Function.Involutive a) (hb : Function.Involutive b)
    {z w : Z} (h : ∀ x, (curveSetoid ha hb).r z x → b x ≠ x)
    (h' : ∀ x, (curveSetoid ha hb).r w x → b x ≠ x) :
    ClosedCurve.ofPoint ha hb z h = ClosedCurve.ofPoint ha hb w h' ↔
      (curveSetoid ha hb).r z w := by
  constructor
  · intro he
    exact Quotient.exact (congrArg Subtype.val he)
  · intro hr
    exact Subtype.ext (Quotient.sound hr)

end Basic

section Map

variable {Y Z : Type*} {c d : Y → Y} {a b : Z → Z} {j : Y → Z}

/-- A map of systems of curves carries curves into curves. -/
theorem curveSetoid_map [Finite Y] (hc : Function.Involutive c) (hd : Function.Involutive d)
    (ha : Function.Involutive a) (hb : Function.Involutive b) (hjc : ∀ y, j (c y) = a (j y))
    (hjd : ∀ y, j (d y) = b (j y)) {y y' : Y} (h : (curveSetoid hc hd).r y y') :
    (curveSetoid ha hb).r (j y) (j y') := by
  have key := curveSetoid_eq_of_forall hc hd
    (fun y => Quotient.mk (curveSetoid ha hb) (j y)) (fun y => ?_) (fun y => ?_) h
  · exact Quotient.exact key
  · show Quotient.mk (curveSetoid ha hb) (j (c y)) = Quotient.mk (curveSetoid ha hb) (j y)
    rw [hjc]
    exact Quotient.sound ((curveSetoid ha hb).symm (curveSetoid_apply_arc ha hb _))
  · show Quotient.mk (curveSetoid ha hb) (j (d y)) = Quotient.mk (curveSetoid ha hb) (j y)
    rw [hjd]
    exact Quotient.sound ((curveSetoid ha hb).symm (curveSetoid_apply_seam ha hb _))

/-- A curve of a system that meets a subsystem lies in it: every point on the curve of `j y` is
the image of a point on the curve of `y`. -/
theorem exists_of_curveSetoid_map [Finite Z] (hc : Function.Involutive c)
    (hd : Function.Involutive d) (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hjc : ∀ y, j (c y) = a (j y)) (hjd : ∀ y, j (d y) = b (j y)) {y : Y} {w : Z}
    (h : (curveSetoid ha hb).r (j y) w) : ∃ y', j y' = w ∧ (curveSetoid hc hd).r y y' := by
  have key := curveSetoid_eq_of_forall ha hb
    (fun w => ∃ y', j y' = w ∧ (curveSetoid hc hd).r y y') (fun w => ?_) (fun w => ?_) h
  · exact key.mp ⟨y, rfl, (curveSetoid hc hd).refl y⟩
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨y', h1, h2⟩
      exact ⟨c y', by rw [hjc, h1, ha w],
        (curveSetoid hc hd).trans h2 (curveSetoid_apply_arc hc hd y')⟩
    · rintro ⟨y', h1, h2⟩
      exact ⟨c y', by rw [hjc, h1], (curveSetoid hc hd).trans h2 (curveSetoid_apply_arc hc hd y')⟩
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨y', h1, h2⟩
      exact ⟨d y', by rw [hjd, h1, hb w],
        (curveSetoid hc hd).trans h2 (curveSetoid_apply_seam hc hd y')⟩
    · rintro ⟨y', h1, h2⟩
      exact ⟨d y', by rw [hjd, h1], (curveSetoid hc hd).trans h2 (curveSetoid_apply_seam hc hd y')⟩

/-- An injective map of systems of curves carries the curve that starts at a free end to the
curve that starts at its image. -/
theorem through_map [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (hc : Function.Involutive c) (hd : Function.Involutive d) (ha : Function.Involutive a)
    (hb : Function.Involutive b) (hcne : ∀ y, c y ≠ y) (hj : Function.Injective j)
    (hjc : ∀ y, j (c y) = a (j y)) (hjd : ∀ y, j (d y) = b (j y)) {y : Y} (hy : d y = y) :
    j (through c d y) = through a b (j y) := by
  have h1 := curveSetoid_map hc hd ha hb hjc hjd (curveSetoid_through hc hd hy)
  have hz : b (j y) = j y := by rw [← hjd, hy]
  have hw : b (j (through c d y)) = j (through c d y) := by rw [← hjd, b_through hc hd hy]
  rcases eq_or_eq_through_of_curveSetoid ha hb hz hw h1 with h | h
  · exact absurd (hj h) (through_ne hc hd hcne hy)
  · exact h

end Map

section Family

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {a b : Z → Z} {ι : Type*} [Fintype ι]
  {Y : ι → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {c d : ∀ i, Y i → Y i}
  {j : ∀ i, Y i → Z}

/-- **Closed curves of a union of subsystems.**  If a system of curves contains a family of
disjoint subsystems, and every point outside them is a free end, then the closed curves of the
system are the closed curves of the subsystems. -/
theorem card_closedCurve_eq_sum (hc : ∀ i, Function.Involutive (c i))
    (hd : ∀ i, Function.Involutive (d i)) (ha : Function.Involutive a)
    (hb : Function.Involutive b) (hj : Function.Injective fun p : Σ i, Y i => j p.1 p.2)
    (hjc : ∀ i y, j i (c i y) = a (j i y)) (hjd : ∀ i y, j i (d i y) = b (j i y))
    (hout : ∀ z, (∀ i y, j i y ≠ z) → b z = z) :
    Fintype.card (ClosedCurve ha hb) = ∑ i, Fintype.card (ClosedCurve (hc i) (hd i)) := by
  classical
  have hji : ∀ i, Function.Injective (j i) := fun i y y' h => by
    have := hj (a₁ := ⟨i, y⟩) (a₂ := ⟨i, y'⟩) h
    exact eq_of_heq (Sigma.mk.inj this).2
  -- closedness is inherited
  have hcl : ∀ i (y : Y i), (∀ y', (curveSetoid (hc i) (hd i)).r y y' → d i y' ≠ y') →
      ∀ x, (curveSetoid ha hb).r (j i y) x → b x ≠ x := by
    intro i y h x hx
    obtain ⟨y', rfl, hy'⟩ := exists_of_curveSetoid_map (hc i) (hd i) ha hb (hjc i) (hjd i) hx
    rw [← hjd]
    exact fun he => h y' hy' (hji i he)
  have hcl' : ∀ i (y : Y i), (∀ x, (curveSetoid ha hb).r (j i y) x → b x ≠ x) →
      ∀ y', (curveSetoid (hc i) (hd i)).r y y' → d i y' ≠ y' := by
    intro i y h y' hy' he
    refine h (j i y') (curveSetoid_map (hc i) (hd i) ha hb (hjc i) (hjd i) hy') ?_
    rw [← hjd, he]
  let Ψ : (Σ i, ClosedCurve (hc i) (hd i)) → ClosedCurve ha hb := fun p =>
    ⟨Quotient.map (sa := curveSetoid (hc p.1) (hd p.1)) (sb := curveSetoid ha hb) (j p.1)
      (fun _ _ h => curveSetoid_map (hc p.1) (hd p.1) ha hb (hjc p.1) (hjd p.1) h) p.2.1, by
      obtain ⟨i, q, hq⟩ := p
      induction q using Quotient.inductionOn with
      | _ y =>
        intro x hx
        refine hcl i y (fun y' hy' => hq y' (Quotient.sound ((curveSetoid _ _).symm hy'))) x ?_
        exact (curveSetoid ha hb).symm (Quotient.exact hx)⟩
  have hΨ : ∀ i (y : Y i) h, ∃ h', Ψ ⟨i, ClosedCurve.ofPoint (hc i) (hd i) y h⟩ =
      ClosedCurve.ofPoint ha hb (j i y) h' := fun i y h => ⟨hcl i y h, rfl⟩
  have hbij : Function.Bijective Ψ := by
    constructor
    · rintro ⟨i, q⟩ ⟨i', q'⟩ he
      obtain ⟨y, h, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q
      obtain ⟨y', h', rfl⟩ := ClosedCurve.exists_ofPoint _ _ q'
      obtain ⟨h1, e1⟩ := hΨ i y h
      obtain ⟨h2, e2⟩ := hΨ i' y' h'
      rw [e1, e2, ClosedCurve.ofPoint_eq_iff] at he
      obtain ⟨y'', hy'', hr⟩ :=
        exists_of_curveSetoid_map (hc i) (hd i) ha hb (hjc i) (hjd i) he
      have hp := hj (a₁ := ⟨i, y''⟩) (a₂ := ⟨i', y'⟩) hy''
      obtain rfl : i = i' := (Sigma.mk.inj hp).1
      obtain rfl : y'' = y' := eq_of_heq (Sigma.mk.inj hp).2
      exact congrArg (Sigma.mk i) ((ClosedCurve.ofPoint_eq_iff _ _ h h').2 hr)
    · intro q
      obtain ⟨z, h, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q
      have hz : b z ≠ z := h z ((curveSetoid ha hb).refl z)
      have hex : ∃ i y, j i y = z := by
        by_contra hne
        push Not at hne
        exact hz (hout z hne)
      obtain ⟨i, y, rfl⟩ := hex
      obtain ⟨h1, e1⟩ := hΨ i y (hcl' i y h)
      exact ⟨⟨i, ClosedCurve.ofPoint (hc i) (hd i) y (hcl' i y h)⟩, e1⟩
  rw [← Fintype.card_congr (Equiv.ofBijective Ψ hbij), Fintype.card_sigma]

end Family

section TwoSeams

variable {Z Z' : Type*} [Fintype Z] [DecidableEq Z]

/-- A system of curves `(a, b)` whose seam `b` is made of two seams `b₁` and `b₂` with disjoint
supports, together with its contraction along `b₁`: the system `(a', b')` on a type `Z'` which
`incl` identifies with the free ends of the system `(a, b₁)`, with the curves of `(a, b₁)` as
arcs and `b₂` as seam.  Arcs have two different ends. -/
structure IsSeamContraction (a b₁ b₂ b : Z → Z) (a' b' : Z' → Z') (incl : Z' → Z) : Prop where
  /-- The arcs are given by an involution. -/
  arc_involutive : Function.Involutive a
  /-- The two ends of an arc are different. -/
  arc_ne : ∀ z, a z ≠ z
  /-- The first seam is given by an involution. -/
  seamOne_involutive : Function.Involutive b₁
  /-- The second seam is given by an involution. -/
  seamTwo_involutive : Function.Involutive b₂
  /-- A point of the first seam is not a point of the second seam. -/
  seamTwo_of_seamOne_ne : ∀ z, b₁ z ≠ z → b₂ z = z
  /-- The whole seam is made of the two seams. -/
  seam_eq : ∀ z, b z = b₁ (b₂ z)
  /-- The points of the contracted system are points of the system. -/
  incl_injective : Function.Injective incl
  /-- The points of the contracted system are the free ends of the first seam. -/
  seamOne_eq_iff : ∀ z, b₁ z = z ↔ ∃ x, incl x = z
  /-- The arcs of the contracted system are the curves through the first seam. -/
  incl_arc : ∀ x, incl (a' x) = through a b₁ (incl x)
  /-- The seam of the contracted system is the second seam. -/
  incl_seam : ∀ x, incl (b' x) = b₂ (incl x)

namespace IsSeamContraction

variable {a b₁ b₂ b : Z → Z} {a' b' : Z' → Z'} {incl : Z' → Z}

/-- The points of the contracted system are free ends of the first seam. -/
theorem seamOne_incl (h : IsSeamContraction a b₁ b₂ b a' b' incl) (x : Z') :
    b₁ (incl x) = incl x :=
  (h.seamOne_eq_iff _).2 ⟨x, rfl⟩

/-- On the points of the first seam, the whole seam is the first seam. -/
theorem seam_of_seamOne_ne (h : IsSeamContraction a b₁ b₂ b a' b' incl) {z : Z}
    (hz : b₁ z ≠ z) : b z = b₁ z := by
  rw [h.seam_eq, h.seamTwo_of_seamOne_ne z hz]

/-- The second seam maps free ends of the first seam to free ends of the first seam. -/
theorem seamOne_seamTwo (h : IsSeamContraction a b₁ b₂ b a' b' incl) {z : Z} (hz : b₁ z = z) :
    b₁ (b₂ z) = b₂ z := by
  by_cases h2 : b₂ z = z
  · rw [h2, hz]
  · by_contra h3
    have h4 := h.seamTwo_of_seamOne_ne _ h3
    rw [h.seamTwo_involutive z] at h4
    exact h2 h4.symm

/-- On the free ends of the first seam, the whole seam is the second seam. -/
theorem seam_of_seamOne_eq (h : IsSeamContraction a b₁ b₂ b a' b' incl) {z : Z}
    (hz : b₁ z = z) : b z = b₂ z := by
  rw [h.seam_eq, h.seamOne_seamTwo hz]

/-- The whole seam is given by an involution. -/
theorem seam_involutive (h : IsSeamContraction a b₁ b₂ b a' b' incl) :
    Function.Involutive b := by
  intro z
  by_cases h1 : b₁ z = z
  · rw [h.seam_of_seamOne_eq h1, h.seam_of_seamOne_eq (h.seamOne_seamTwo h1),
      h.seamTwo_involutive z]
  · have h2 : b₁ (b₁ z) ≠ b₁ z := by
      rw [h.seamOne_involutive z]
      exact fun h3 => h1 h3.symm
    rw [h.seam_of_seamOne_ne h1, h.seam_of_seamOne_ne h2, h.seamOne_involutive z]

/-- The free ends of the whole seam are the common free ends of the two seams. -/
theorem seam_eq_iff (h : IsSeamContraction a b₁ b₂ b a' b' incl) (z : Z) :
    b z = z ↔ b₁ z = z ∧ b₂ z = z := by
  constructor
  · intro hz
    have h1 : b₁ z = z := by
      by_contra h1
      rw [h.seam_of_seamOne_ne h1] at hz
      exact h1 hz
    rw [h.seam_of_seamOne_eq h1] at hz
    exact ⟨h1, hz⟩
  · rintro ⟨h1, h2⟩
    rw [h.seam_of_seamOne_eq h1, h2]

/-- The arcs of the contracted system are given by an involution. -/
theorem contracted_arc_involutive (h : IsSeamContraction a b₁ b₂ b a' b' incl) :
    Function.Involutive a' := fun x => h.incl_injective (by
  rw [h.incl_arc, h.incl_arc,
    through_through h.arc_involutive h.seamOne_involutive (h.seamOne_incl x)])

/-- The two ends of an arc of the contracted system are different. -/
theorem contracted_arc_ne (h : IsSeamContraction a b₁ b₂ b a' b' incl) (x : Z') : a' x ≠ x :=
  fun hx => through_ne h.arc_involutive h.seamOne_involutive h.arc_ne (h.seamOne_incl x) (by
    rw [← h.incl_arc, hx])

/-- The seam of the contracted system is given by an involution. -/
theorem contracted_seam_involutive (h : IsSeamContraction a b₁ b₂ b a' b' incl) :
    Function.Involutive b' := fun x => h.incl_injective (by
  rw [h.incl_seam, h.incl_seam, h.seamTwo_involutive])

/-- The free ends of the contracted system are free ends of the system. -/
theorem seam_incl (h : IsSeamContraction a b₁ b₂ b a' b' incl) {x : Z'} (hx : b' x = x) :
    b (incl x) = incl x := by
  rw [h.seam_of_seamOne_eq (h.seamOne_incl x), ← h.incl_seam, hx]

/-- The seam of the system on the points of the contracted system. -/
theorem seam_incl_eq (h : IsSeamContraction a b₁ b₂ b a' b' incl) (x : Z') :
    b (incl x) = incl (b' x) := by
  rw [h.seam_of_seamOne_eq (h.seamOne_incl x), ← h.incl_seam]

/-- A curve through the first seam is a piece of a curve of the system. -/
theorem curveSetoid_of_seamOne (h : IsSeamContraction a b₁ b₂ b a' b' incl) {z w : Z}
    (hzw : (curveSetoid h.arc_involutive h.seamOne_involutive).r z w) :
    (curveSetoid h.arc_involutive h.seam_involutive).r z w := by
  have key := curveSetoid_eq_of_forall h.arc_involutive h.seamOne_involutive
    (fun z => Quotient.mk (curveSetoid h.arc_involutive h.seam_involutive) z) (fun z => ?_)
    (fun z => ?_) hzw
  · exact Quotient.exact key
  · exact Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_arc _ _ z))
  · by_cases h1 : b₁ z = z
    · show Quotient.mk _ (b₁ z) = Quotient.mk _ z
      rw [h1]
    · show Quotient.mk _ (b₁ z) = Quotient.mk _ z
      rw [← h.seam_of_seamOne_ne h1]
      exact Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_seam _ _ z))

/-- A closed curve through the first seam is a whole curve of the system. -/
theorem curveSetoid_of_closed (h : IsSeamContraction a b₁ b₂ b a' b' incl) {z w : Z}
    (hz : ∀ x, (curveSetoid h.arc_involutive h.seamOne_involutive).r z x → b₁ x ≠ x)
    (hzw : (curveSetoid h.arc_involutive h.seam_involutive).r z w) :
    (curveSetoid h.arc_involutive h.seamOne_involutive).r z w := by
  set r₁ := curveSetoid h.arc_involutive h.seamOne_involutive with hr₁
  have key := curveSetoid_eq_of_forall h.arc_involutive h.seam_involutive
    (fun w => r₁.r z w) (fun w => ?_) (fun w => ?_) hzw
  · exact key.mp (r₁.refl z)
  · exact propext ⟨fun h' => r₁.trans h' (r₁.symm (curveSetoid_apply_arc _ _ w)),
      fun h' => r₁.trans h' (curveSetoid_apply_arc _ _ w)⟩
  · by_cases h1 : b₁ w = w
    · have hw : ¬ r₁.r z w := fun h' => hz w h' h1
      have hw' : ¬ r₁.r z (b w) := fun h' => hz _ h' (by
        rw [h.seam_of_seamOne_eq h1]
        exact h.seamOne_seamTwo h1)
      exact propext ⟨fun h' => absurd h' hw', fun h' => absurd h' hw⟩
    · show r₁.r z (b w) = r₁.r z w
      rw [h.seam_of_seamOne_ne h1]
      exact propext ⟨fun h' => r₁.trans h' (r₁.symm (curveSetoid_apply_seam _ _ w)),
        fun h' => r₁.trans h' (curveSetoid_apply_seam _ _ w)⟩

/-- A closed curve through the first seam is a closed curve of the system. -/
theorem seam_ne_of_closed (h : IsSeamContraction a b₁ b₂ b a' b' incl) {z : Z}
    (hz : ∀ x, (curveSetoid h.arc_involutive h.seamOne_involutive).r z x → b₁ x ≠ x) (x : Z)
    (hx : (curveSetoid h.arc_involutive h.seam_involutive).r z x) : b x ≠ x := by
  have h1 := hz x (h.curveSetoid_of_closed hz hx)
  rw [h.seam_of_seamOne_ne h1]
  exact h1

variable [Fintype Z']

/-- A curve of the contracted system is a curve of the system. -/
theorem curveSetoid_incl (h : IsSeamContraction a b₁ b₂ b a' b' incl) {x y : Z'}
    (hxy : (curveSetoid h.contracted_arc_involutive h.contracted_seam_involutive).r x y) :
    (curveSetoid h.arc_involutive h.seam_involutive).r (incl x) (incl y) := by
  have key := curveSetoid_eq_of_forall h.contracted_arc_involutive h.contracted_seam_involutive
    (fun x => Quotient.mk (curveSetoid h.arc_involutive h.seam_involutive) (incl x))
    (fun x => ?_) (fun x => ?_) hxy
  · exact Quotient.exact key
  · show Quotient.mk _ (incl (a' x)) = Quotient.mk _ (incl x)
    rw [h.incl_arc]
    exact Quotient.sound ((curveSetoid _ _).symm (h.curveSetoid_of_seamOne
      (curveSetoid_through h.arc_involutive h.seamOne_involutive (h.seamOne_incl x))))
  · show Quotient.mk _ (incl (b' x)) = Quotient.mk _ (incl x)
    rw [← h.seam_incl_eq]
    exact Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_seam _ _ _))

/-- Two points of the contracted system lie on one curve of the system exactly when they lie on
one curve of the contracted system. -/
theorem curveSetoid_incl_iff (h : IsSeamContraction a b₁ b₂ b a' b' incl) {x y : Z'} :
    (curveSetoid h.arc_involutive h.seam_involutive).r (incl x) (incl y) ↔
      (curveSetoid h.contracted_arc_involutive h.contracted_seam_involutive).r x y := by
  classical
  refine ⟨fun hxy => ?_, h.curveSetoid_incl⟩
  set r₁ := curveSetoid h.arc_involutive h.seamOne_involutive with hr₁
  set r' := curveSetoid h.contracted_arc_involutive h.contracted_seam_involutive with hr'
  -- the curve of the contracted system on which the free ends of a curve through the first
  -- seam lie
  let L : Z → Option (Quotient r') := fun z =>
    if hz : ∃ x, r₁.r (incl x) z then some (Quotient.mk r' hz.choose) else none
  have hL : ∀ x z, r₁.r (incl x) z → L z = some (Quotient.mk r' x) := by
    intro x z hxz
    have hz : ∃ x, r₁.r (incl x) z := ⟨x, hxz⟩
    have h1 : r₁.r (incl x) (incl hz.choose) := r₁.trans hxz (r₁.symm hz.choose_spec)
    have h3 : r'.r hz.choose x := by
      rcases eq_or_eq_through_of_curveSetoid h.arc_involutive h.seamOne_involutive
        (h.seamOne_incl x) (h.seamOne_incl hz.choose) h1 with h2 | h2
      · rw [h.incl_injective h2]
      · rw [← h.incl_arc] at h2
        rw [h.incl_injective h2]
        exact r'.symm (curveSetoid_apply_arc _ _ x)
    show (if hz : ∃ x, r₁.r (incl x) z then some (Quotient.mk r' hz.choose) else none) = _
    rw [dif_pos hz]
    exact congrArg some (Quotient.sound h3)
  have hL' : ∀ z w, r₁.r z w → L z = L w := by
    intro z w hzw
    by_cases hz : ∃ x, r₁.r (incl x) z
    · obtain ⟨x, hx⟩ := hz
      rw [hL x z hx, hL x w (r₁.trans hx hzw)]
    · have hw : ¬ ∃ x, r₁.r (incl x) w := fun ⟨x, hx⟩ => hz ⟨x, r₁.trans hx (r₁.symm hzw)⟩
      show (if hz : ∃ x, r₁.r (incl x) z then some (Quotient.mk r' hz.choose) else none) =
        if hw : ∃ x, r₁.r (incl x) w then some (Quotient.mk r' hw.choose) else none
      rw [dif_neg hz, dif_neg hw]
  have key := curveSetoid_eq_of_forall h.arc_involutive h.seam_involutive L
    (fun z => hL' _ _ (r₁.symm (curveSetoid_apply_arc _ _ z))) (fun z => ?_) hxy
  · rw [hL x (incl x) (r₁.refl _), hL y (incl y) (r₁.refl _)] at key
    exact Quotient.exact (Option.some.inj key)
  · by_cases h1 : b₁ z = z
    · obtain ⟨x, rfl⟩ := (h.seamOne_eq_iff z).1 h1
      rw [h.seam_incl_eq, hL (b' x) _ (r₁.refl _), hL x _ (r₁.refl _)]
      exact congrArg some (Quotient.sound (r'.symm (curveSetoid_apply_seam _ _ x)))
    · rw [h.seam_of_seamOne_ne h1]
      exact hL' _ _ (r₁.symm (curveSetoid_apply_seam _ _ z))

/-- A closed curve of the contracted system is a closed curve of the system. -/
theorem seam_ne_of_contracted_closed (h : IsSeamContraction a b₁ b₂ b a' b' incl) {y : Z'}
    (hy : ∀ x, (curveSetoid h.contracted_arc_involutive h.contracted_seam_involutive).r y x →
      b' x ≠ x) (z : Z)
    (hz : (curveSetoid h.arc_involutive h.seam_involutive).r (incl y) z) : b z ≠ z := by
  intro hbz
  obtain ⟨h1, h2⟩ := (h.seam_eq_iff z).1 hbz
  obtain ⟨x, rfl⟩ := (h.seamOne_eq_iff z).1 h1
  refine hy x (h.curveSetoid_incl_iff.1 hz) (h.incl_injective ?_)
  rw [h.incl_seam, h2]

/-- The closed curves through the first seam and the closed curves of the contracted system, as
closed curves of the system: the curve through `z` goes to the curve through `z`, and the curve
through `x` to the curve through `incl x`. -/
def closedCurveSum (h : IsSeamContraction a b₁ b₂ b a' b' incl) :
    ClosedCurve h.arc_involutive h.seamOne_involutive ⊕
      ClosedCurve h.contracted_arc_involutive h.contracted_seam_involutive →
      ClosedCurve h.arc_involutive h.seam_involutive
  | Sum.inl q => ⟨Quotient.map (sa := curveSetoid h.arc_involutive h.seamOne_involutive)
      (sb := curveSetoid h.arc_involutive h.seam_involutive) id
      (fun _ _ hzw => h.curveSetoid_of_seamOne hzw) q.1, by
      obtain ⟨q, hq⟩ := q
      induction q using Quotient.inductionOn with
      | _ z =>
        intro x hx
        exact h.seam_ne_of_closed
          (fun x hx => hq x (Quotient.sound ((curveSetoid _ _).symm hx))) x
          ((curveSetoid _ _).symm (Quotient.exact hx))⟩
  | Sum.inr q => ⟨Quotient.map
      (sa := curveSetoid h.contracted_arc_involutive h.contracted_seam_involutive)
      (sb := curveSetoid h.arc_involutive h.seam_involutive) incl
      (fun _ _ hxy => h.curveSetoid_incl hxy) q.1, by
      obtain ⟨q, hq⟩ := q
      induction q using Quotient.inductionOn with
      | _ y =>
        intro x hx
        exact h.seam_ne_of_contracted_closed
          (fun x hx => hq x (Quotient.sound ((curveSetoid _ _).symm hx))) x
          ((curveSetoid _ _).symm (Quotient.exact hx))⟩

/-- The closed curve through the first seam at `z`, as a closed curve of the system, is the
closed curve through `z`. -/
theorem closedCurveSum_inl (h : IsSeamContraction a b₁ b₂ b a' b' incl) (z : Z)
    (hz : ∀ x, (curveSetoid h.arc_involutive h.seamOne_involutive).r z x → b₁ x ≠ x) :
    h.closedCurveSum (Sum.inl (ClosedCurve.ofPoint _ _ z hz)) =
      ClosedCurve.ofPoint _ _ z (h.seam_ne_of_closed hz) :=
  rfl

/-- The closed curve of the contracted system through `y`, as a closed curve of the system, is
the closed curve through `incl y`. -/
theorem closedCurveSum_inr (h : IsSeamContraction a b₁ b₂ b a' b' incl) (y : Z')
    (hy : ∀ x, (curveSetoid h.contracted_arc_involutive h.contracted_seam_involutive).r y x →
      b' x ≠ x) :
    h.closedCurveSum (Sum.inr (ClosedCurve.ofPoint _ _ y hy)) =
      ClosedCurve.ofPoint _ _ (incl y) (h.seam_ne_of_contracted_closed hy) :=
  rfl

/-- **Closed curves through two seams.**  Every closed curve of the system is a closed curve
through the first seam or a closed curve of the contracted system, in exactly one way. -/
theorem bijective_closedCurveSum (h : IsSeamContraction a b₁ b₂ b a' b' incl) :
    Function.Bijective h.closedCurveSum := by
  constructor
  · rintro (q | q) (q' | q') he
    · obtain ⟨z, hz, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q
      obtain ⟨w, hw, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q'
      rw [closedCurveSum_inl, closedCurveSum_inl, ClosedCurve.ofPoint_eq_iff] at he
      exact congrArg Sum.inl ((ClosedCurve.ofPoint_eq_iff _ _ hz hw).2
        (h.curveSetoid_of_closed hz he))
    · obtain ⟨z, hz, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q
      obtain ⟨y, hy, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q'
      rw [closedCurveSum_inl, closedCurveSum_inr, ClosedCurve.ofPoint_eq_iff] at he
      exact absurd (h.seamOne_incl y) (hz _ (h.curveSetoid_of_closed hz he))
    · obtain ⟨y, hy, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q
      obtain ⟨z, hz, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q'
      rw [closedCurveSum_inl, closedCurveSum_inr, ClosedCurve.ofPoint_eq_iff] at he
      exact absurd (h.seamOne_incl y)
        (hz _ (h.curveSetoid_of_closed hz ((curveSetoid _ _).symm he)))
    · obtain ⟨x, hx, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q
      obtain ⟨y, hy, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q'
      rw [closedCurveSum_inr, closedCurveSum_inr, ClosedCurve.ofPoint_eq_iff] at he
      exact congrArg Sum.inr ((ClosedCurve.ofPoint_eq_iff _ _ hx hy).2
        (h.curveSetoid_incl_iff.1 he))
  · intro q
    obtain ⟨z, hz, rfl⟩ := ClosedCurve.exists_ofPoint _ _ q
    by_cases hex : ∃ y, (curveSetoid h.arc_involutive h.seam_involutive).r z (incl y)
    · obtain ⟨y, hy⟩ := hex
      have hcl : ∀ x, (curveSetoid h.contracted_arc_involutive
          h.contracted_seam_involutive).r y x → b' x ≠ x := by
        intro x hx hbx
        exact hz (incl x) ((curveSetoid _ _).trans hy (h.curveSetoid_incl hx)) (h.seam_incl hbx)
      refine ⟨Sum.inr (ClosedCurve.ofPoint _ _ y hcl), ?_⟩
      rw [closedCurveSum_inr, ClosedCurve.ofPoint_eq_iff]
      exact (curveSetoid _ _).symm hy
    · have hcl : ∀ x, (curveSetoid h.arc_involutive h.seamOne_involutive).r z x → b₁ x ≠ x := by
        intro x hx hbx
        obtain ⟨y, rfl⟩ := (h.seamOne_eq_iff x).1 hbx
        exact hex ⟨y, h.curveSetoid_of_seamOne hx⟩
      refine ⟨Sum.inl (ClosedCurve.ofPoint _ _ z hcl), ?_⟩
      rw [closedCurveSum_inl]

variable [DecidableEq Z']

/-- **The number of closed curves through two seams.**  The closed curves of the system are as
many as the closed curves through the first seam and the closed curves of the contracted system
together. -/
theorem card_closedCurve (h : IsSeamContraction a b₁ b₂ b a' b' incl) :
    Fintype.card (ClosedCurve h.arc_involutive h.seam_involutive) =
      Fintype.card (ClosedCurve h.arc_involutive h.seamOne_involutive) +
        Fintype.card (ClosedCurve h.contracted_arc_involutive h.contracted_seam_involutive) := by
  rw [← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.ofBijective _ h.bijective_closedCurveSum)).symm

/-- **Curves through two seams.**  The curve of the contracted system that starts at a free end
is the curve of the whole system that starts there. -/
theorem through_eq (h : IsSeamContraction a b₁ b₂ b a' b' incl) {x : Z'} (hx : b' x = x) :
    incl (through a' b' x) = through a b (incl x) := by
  have h1 := h.curveSetoid_incl
    (curveSetoid_through h.contracted_arc_involutive h.contracted_seam_involutive hx)
  have hw : b (incl (through a' b' x)) = incl (through a' b' x) :=
    h.seam_incl (b_through h.contracted_arc_involutive h.contracted_seam_involutive hx)
  rcases eq_or_eq_through_of_curveSetoid h.arc_involutive h.seam_involutive (h.seam_incl hx) hw
    h1 with h2 | h2
  · exact absurd (h.incl_injective h2) (through_ne h.contracted_arc_involutive
      h.contracted_seam_involutive h.contracted_arc_ne hx)
  · exact h2

end IsSeamContraction

end TwoSeams

namespace ArcDiagram

section Assoc

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}
  {μ : ∀ i, κ i → Type*} {ms : ∀ i j, μ i j → ℕ}

/-- Two codes of arc diagrams with the same arcs and the same number of closed arcs are equal. -/
theorem eq_of_pair_eq {D D' : ArcDiagram ι ks k} (hp : ∀ x, D.pair x = D'.pair x)
    (hl : D.loops = D'.loops) : D = D' := by
  obtain ⟨p, _, _, l⟩ := D
  obtain ⟨p', _, _, l'⟩ := D'
  obtain rfl : p = p' := funext hp
  obtain rfl : l = l' := hl
  rfl

/-- The marked points of a diagram, of the diagrams placed into its holes, and of the diagrams
placed into the holes of these. -/
abbrev AssocEnd (ι : Type*) (ks : ι → ℕ) (k : ℕ) (κ : ι → Type*) (ls : ∀ i, κ i → ℕ)
    (μ : ∀ i, κ i → Type*) (ms : ∀ i j, μ i j → ℕ) : Type _ :=
  SubstEnd ι ks k κ ls ⊕ Σ p : Σ i, κ i, ArcEnd (μ p.1 p.2) (ms p.1 p.2) (ls p.1 p.2)

/-- The arcs of a diagram, of the diagrams placed into its holes, and of the diagrams placed into
the holes of these. -/
def assocArc (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) :
    AssocEnd ι ks k κ ls μ ms → AssocEnd ι ks k κ ls μ ms :=
  Sum.map (substArc D E) (Sigma.map id fun p => (F p.1 p.2).pair)

/-- Following an arc of the three levels from its second end returns to its first end. -/
theorem assocArc_involutive (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) :
    Function.Involutive (assocArc D E F) := by
  rintro (x | ⟨p, x⟩)
  · exact congrArg Sum.inl (substArc_involutive D E x)
  · exact congrArg (fun y => (Sum.inr ⟨p, y⟩ : AssocEnd ι ks k κ ls μ ms))
      ((F p.1 p.2).pair_pair x)

/-- The two ends of an arc of the three levels are different. -/
theorem assocArc_ne (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) (z : AssocEnd ι ks k κ ls μ ms) :
    assocArc D E F z ≠ z := by
  rcases z with x | ⟨p, x⟩
  · exact fun h => substArc_ne D E x (Sum.inl_injective h)
  · intro h
    have h' : (⟨p, (F p.1 p.2).pair x⟩ :
        Σ p : Σ i, κ i, ArcEnd (μ p.1 p.2) (ms p.1 p.2) (ls p.1 p.2)) = ⟨p, x⟩ :=
      Sum.inr_injective h
    exact (F p.1 p.2).pair_ne x (eq_of_heq (Sigma.mk.inj h').2)

/-- The outer seam: the marked points of the holes of the diagram are identified with the marked
points of the outer circles of the diagrams placed there. -/
def assocOuterSeam : AssocEnd ι ks k κ ls μ ms → AssocEnd ι ks k κ ls μ ms :=
  Sum.map substSeam id

/-- The inner seam: the marked points of the holes of the diagrams placed into the holes are
identified with the marked points of the outer circles of the diagrams placed there. -/
def assocInnerSeam : AssocEnd ι ks k κ ls μ ms → AssocEnd ι ks k κ ls μ ms
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
  | Sum.inl (Sum.inr ⟨i, Sum.inl p⟩) => Sum.inl (Sum.inr ⟨i, Sum.inl p⟩)
  | Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩) => Sum.inr ⟨⟨i, j⟩, Sum.inl p⟩
  | Sum.inr ⟨⟨i, j⟩, Sum.inl p⟩ => Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)
  | Sum.inr ⟨⟨i, j⟩, Sum.inr y⟩ => Sum.inr ⟨⟨i, j⟩, Sum.inr y⟩

/-- The two seams together. -/
def assocSeam (z : AssocEnd ι ks k κ ls μ ms) : AssocEnd ι ks k κ ls μ ms :=
  assocOuterSeam (assocInnerSeam z)

/-- The outer seam exchanges the two sides of each of its points. -/
theorem assocOuterSeam_involutive :
    Function.Involutive (assocOuterSeam (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)
      (μ := μ) (ms := ms)) := by
  rintro (((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) | v) <;> rfl

/-- The inner seam exchanges the two sides of each of its points. -/
theorem assocInnerSeam_involutive :
    Function.Involutive (assocInnerSeam (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)
      (μ := μ) (ms := ms)) := by
  rintro ((x | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, (p | y)⟩) <;> rfl

/-- The marked points of the diagram `D.subst E` and of the diagrams placed into its holes, among
all marked points. -/
def assocOuterIncl :
    SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun p => μ p.1 p.2) (fun p => ms p.1 p.2) →
      AssocEnd ι ks k κ ls μ ms :=
  Sum.map substIncl id

/-- The marked points of the diagram placed into the hole `i` and of the diagrams placed into its
holes, among all marked points. -/
def assocPiece (i : ι) : SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i) → AssocEnd ι ks k κ ls μ ms
  | Sum.inl x => Sum.inl (Sum.inr ⟨i, x⟩)
  | Sum.inr ⟨j, y⟩ => Sum.inr ⟨⟨i, j⟩, y⟩

/-- The marked points of a diagram and of the diagrams `(E i).subst (F i)` placed into its holes,
among all marked points. -/
def assocInnerIncl : SubstEnd ι ks k (fun i => Σ j, μ i j) (fun i x => ms i x.1 x.2) →
    AssocEnd ι ks k κ ls μ ms
  | Sum.inl x => Sum.inl (Sum.inl x)
  | Sum.inr ⟨i, u⟩ => assocPiece i (substIncl u)

/-- Marked points of different pieces, or different marked points of one piece, are different
among all marked points. -/
theorem assocPiece_injective :
    Function.Injective fun p : Σ i, SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i) =>
      assocPiece (ks := ks) (k := k) p.1 p.2 := by
  rintro ⟨i, (x | ⟨j, y⟩)⟩ ⟨i', (x' | ⟨j', y'⟩)⟩ h
  · cases h
    rfl
  · cases h
  · cases h
  · have h1 : (⟨⟨i, j⟩, y⟩ : Σ p : Σ i, κ i, ArcEnd (μ p.1 p.2) (ms p.1 p.2) (ls p.1 p.2)) =
        ⟨⟨i', j'⟩, y'⟩ := Sum.inr_injective h
    obtain ⟨h2, h3⟩ := Sigma.mk.inj h1
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h2
    obtain rfl := eq_of_heq h4
    obtain rfl := eq_of_heq h3
    rfl

/-- The arcs of a piece are arcs of the three levels. -/
theorem assocPiece_substArc (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) (i : ι)
    (y : SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i)) :
    assocPiece i (substArc (E i) (F i) y) = assocArc D E F (assocPiece i y) := by
  rcases y with x | ⟨j, y⟩ <;> rfl

/-- The seam of a piece is the inner seam. -/
theorem assocPiece_substSeam (i : ι) (y : SubstEnd (κ i) (ls i) (ks i) (μ i) (ms i)) :
    assocPiece (ks := ks) (k := k) i (substSeam y) = assocInnerSeam (assocPiece i y) := by
  rcases y with (q | ⟨j, p⟩) | ⟨j, (p | y)⟩ <;> rfl

/-- Different marked points of `D.subst E` and of the diagrams placed into its holes are
different among all marked points. -/
theorem assocOuterIncl_injective :
    Function.Injective (assocOuterIncl (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)
      (μ := μ) (ms := ms)) :=
  Sum.map_injective.2 ⟨fun x y h => by
    rw [← substProj_substIncl (ks := ks) x x, h, substProj_substIncl], Function.injective_id⟩

/-- Different marked points of `D` and of the diagrams `(E i).subst (F i)` are different among
all marked points. -/
theorem assocInnerIncl_injective :
    Function.Injective (assocInnerIncl (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)
      (μ := μ) (ms := ms)) := by
  have key : ∀ x, assocInnerIncl (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls) (μ := μ)
      (ms := ms) x = Sum.elim (fun d => Sum.inl (Sum.inl d))
        (fun p => assocPiece p.1 (substIncl p.2)) x := by
    rintro (d | ⟨i, u⟩) <;> rfl
  rintro (d | ⟨i, u⟩) (d' | ⟨i', u'⟩) h
  · cases h
    rfl
  · rcases u' with p' | ⟨⟨j', m'⟩, p'⟩ <;> cases h
  · rcases u with p | ⟨⟨j, m⟩, p⟩ <;> cases h
  · have h1 := assocPiece_injective (ks := ks) (k := k) (a₁ := ⟨i, substIncl u⟩)
      (a₂ := ⟨i', substIncl u'⟩) h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
    have h3 := eq_of_heq h2
    rw [← substProj_substIncl (ks := ls i) u u, h3, substProj_substIncl]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]

set_option synthInstance.maxSize 1024 in
/-- Placing diagrams into the holes of `D.subst E` contracts the outer seam of the three levels
of marked points. -/
theorem isSeamContraction_assocOuterIncl (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) :
    IsSeamContraction (assocArc D E F) assocOuterSeam assocInnerSeam assocSeam
      (substArc (D.subst E) fun p => F p.1 p.2) substSeam assocOuterIncl where
  arc_involutive := assocArc_involutive D E F
  arc_ne := assocArc_ne D E F
  seamOne_involutive := assocOuterSeam_involutive
  seamTwo_involutive := assocInnerSeam_involutive
  seamTwo_of_seamOne_ne := by
    rintro (((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, (p | y)⟩) hz <;>
      first | rfl | exact absurd rfl hz
  seam_eq := fun _ => rfl
  incl_injective := assocOuterIncl_injective
  seamOne_eq_iff := fun z => ⟨fun h => by
    rcases z with ((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | v
    · exact ⟨Sum.inl (Sum.inl q), rfl⟩
    · cases h
    · cases h
    · exact ⟨Sum.inl (Sum.inr ⟨⟨i, j⟩, p⟩), rfl⟩
    · exact ⟨Sum.inr v, rfl⟩, by
    rintro ⟨x, rfl⟩
    rcases x with (q | ⟨⟨i, j⟩, p⟩) | v <;> rfl⟩
  incl_arc := by
    rintro (u | v)
    · have h1 : assocOuterIncl (substArc (D.subst E) (fun p => F p.1 p.2) (Sum.inl u)) =
          (Sum.inl (substIncl ((D.subst E).pair u)) : AssocEnd ι ks k κ ls μ ms) := rfl
      rw [h1, substIncl_subst_pair]
      exact through_map (substArc_involutive D E) substSeam_involutive
        (assocArc_involutive D E F) assocOuterSeam_involutive (substArc_ne D E)
        Sum.inl_injective (fun _ => rfl) (fun _ => rfl) (substSeam_substIncl u)
    · exact (through_eq_of_apply_eq (a := assocArc D E F) (b := assocOuterSeam)
        (z := assocOuterIncl (Sum.inr v)) rfl).symm
  incl_seam := by
    rintro ((q | ⟨⟨i, j⟩, p⟩) | ⟨⟨i, j⟩, (p | y)⟩) <;> rfl

set_option synthInstance.maxSize 1024 in
/-- Placing the diagrams `(E i).subst (F i)` into the holes of `D` contracts the inner seam of
the three levels of marked points. -/
theorem isSeamContraction_assocInnerIncl (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) :
    IsSeamContraction (assocArc D E F) assocInnerSeam assocOuterSeam assocSeam
      (substArc D fun i => (E i).subst (F i)) substSeam assocInnerIncl where
  arc_involutive := assocArc_involutive D E F
  arc_ne := assocArc_ne D E F
  seamOne_involutive := assocInnerSeam_involutive
  seamTwo_involutive := assocOuterSeam_involutive
  seamTwo_of_seamOne_ne := by
    rintro (((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, (p | y)⟩) hz <;>
      first | rfl | exact absurd rfl hz
  seam_eq := by
    rintro (((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, (p | y)⟩) <;> rfl
  incl_injective := assocInnerIncl_injective
  seamOne_eq_iff := fun z => ⟨fun h => by
    rcases z with (d | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, (p | ⟨m, p⟩)⟩
    · exact ⟨Sum.inl d, rfl⟩
    · exact ⟨Sum.inr ⟨i, Sum.inl p⟩, rfl⟩
    · cases h
    · cases h
    · exact ⟨Sum.inr ⟨i, Sum.inr ⟨⟨j, m⟩, p⟩⟩, rfl⟩, by
    rintro ⟨x, rfl⟩
    rcases x with d | ⟨i, (p | ⟨⟨j, m⟩, p⟩)⟩ <;> rfl⟩
  incl_arc := by
    rintro (d | ⟨i, u⟩)
    · exact (through_eq_of_apply_eq (a := assocArc D E F) (b := assocInnerSeam)
        (z := assocInnerIncl (Sum.inl d)) rfl).symm
    · have h1 : assocInnerIncl (substArc D (fun i => (E i).subst (F i)) (Sum.inr ⟨i, u⟩)) =
          (assocPiece i (substIncl (((E i).subst (F i)).pair u)) :
            AssocEnd ι ks k κ ls μ ms) := rfl
      rw [h1, substIncl_subst_pair]
      exact through_map (substArc_involutive (E i) (F i)) substSeam_involutive
        (assocArc_involutive D E F) assocInnerSeam_involutive (substArc_ne (E i) (F i))
        (fun y y' h => by
          have h2 := assocPiece_injective (ks := ks) (k := k) (a₁ := ⟨i, y⟩) (a₂ := ⟨i, y'⟩) h
          exact eq_of_heq (Sigma.mk.inj h2).2)
        (assocPiece_substArc D E F i) (assocPiece_substSeam i) (substSeam_substIncl u)
  incl_seam := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | ⟨⟨j, m⟩, p⟩)⟩) <;> rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)] in
/-- A marked point that remains after placing diagrams into holes in two stages is the same
marked point of the three levels, whichever stage comes first. -/
theorem assocInnerIncl_substIncl
    (x : ArcEnd (Σ i, Σ j, μ i j) (fun x => ms x.1 x.2.1 x.2.2) k) :
    (assocInnerIncl (substIncl x) : AssocEnd ι ks k κ ls μ ms) =
      assocOuterIncl (substIncl (reindexEndSymm (ks := fun x => ms x.1.1 x.1.2 x.2)
        (Equiv.sigmaAssoc fun i j => μ i j) x)) := by
  rcases x with q | ⟨⟨i, ⟨j, m⟩⟩, p⟩ <;> rfl

set_option synthInstance.maxSize 1024 in
/-- The arc of `(D.subst E).subst F` at a marked point is the curve through the two seams that
starts there. -/
theorem assocOuterIncl_subst_pair (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j))
    (y : ArcEnd (Σ p : Σ i, κ i, μ p.1 p.2) (fun x => ms x.1.1 x.1.2 x.2) k) :
    assocOuterIncl (substIncl (((D.subst E).subst fun p => F p.1 p.2).pair y)) =
      through (assocArc D E F) assocSeam (assocOuterIncl (substIncl y)) := by
  rw [substIncl_subst_pair]
  exact (isSeamContraction_assocOuterIncl D E F).through_eq
    (substSeam_substIncl (κ := fun p : Σ i, κ i => μ p.1 p.2) (ls := fun p => ms p.1 p.2) y)

set_option synthInstance.maxSize 1024 in
/-- The arc of `D.subst fun i => (E i).subst (F i)` at a marked point is the curve through the
two seams that starts there. -/
theorem assocInnerIncl_subst_pair (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j))
    (x : ArcEnd (Σ i, Σ j, μ i j) (fun x => ms x.1 x.2.1 x.2.2) k) :
    assocInnerIncl (substIncl ((D.subst fun i => (E i).subst (F i)).pair x)) =
      through (assocArc D E F) assocSeam (assocInnerIncl (substIncl x)) := by
  rw [substIncl_subst_pair]
  exact (isSeamContraction_assocInnerIncl D E F).through_eq
    (substSeam_substIncl (κ := fun i => Σ j, μ i j) (ls := fun i x => ms i x.1 x.2) x)

set_option synthInstance.maxSize 1024 in
/-- The two ways of placing diagrams into holes in two stages give the same arcs. -/
theorem subst_assoc_pair (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j))
    (x : ArcEnd (Σ i, Σ j, μ i j) (fun x => ms x.1 x.2.1 x.2.2) k) :
    reindexEnd (ks := fun x => ms x.1.1 x.1.2 x.2) (Equiv.sigmaAssoc fun i j => μ i j)
        (((D.subst E).subst fun p => F p.1 p.2).pair
          (reindexEndSymm (Equiv.sigmaAssoc fun i j => μ i j) x)) =
      (D.subst fun i => (E i).subst (F i)).pair x := by
  have hinj : Function.Injective fun x : ArcEnd (Σ i, Σ j, μ i j)
      (fun x => ms x.1 x.2.1 x.2.2) k =>
      (assocInnerIncl (substIncl x) : AssocEnd ι ks k κ ls μ ms) := fun x y h => by
    have h1 := assocInnerIncl_injective h
    rw [← substProj_substIncl (κ := fun i => Σ j, μ i j) (ls := fun i x => ms i x.1 x.2)
      (ks := ks) x x, h1, substProj_substIncl]
  refine hinj ?_
  exact (assocInnerIncl_substIncl _).trans <|
    (congrArg (fun y => assocOuterIncl (substIncl y)) (reindexEndSymm_reindexEnd _ _)).trans <|
    (assocOuterIncl_subst_pair D E F _).trans <|
    (congrArg (through (assocArc D E F) assocSeam) (assocInnerIncl_substIncl x).symm).trans
      (assocInnerIncl_subst_pair D E F x).symm

set_option synthInstance.maxSize 1024 in
/-- **Placing diagrams into holes is associative.**  Placing the diagrams `F i j` into the holes
of the diagrams `E i` and the results into the holes of `D` gives the same diagram as placing
the `E i` into the holes of `D` and then the `F i j` into the holes of the result, once the holes
have been renamed. -/
theorem subst_assoc (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (F : ∀ i j, ArcDiagram (μ i j) (ms i j) (ls i j)) :
    ((D.subst E).subst fun p => F p.1 p.2).reindex (Equiv.sigmaAssoc fun i j => μ i j) =
      D.subst fun i => (E i).subst (F i) := by
  have hO := isSeamContraction_assocOuterIncl D E F
  have hI := isSeamContraction_assocInnerIncl D E F
  refine eq_of_pair_eq (fun x => subst_assoc_pair D E F x) ?_
  · -- the closed curves on both sides are the closed curves through the two seams
    have c1 := hO.card_closedCurve
    have c2 := hI.card_closedCurve
    have c3 : Fintype.card (ClosedCurve (assocArc_involutive D E F)
        (assocOuterSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls) (μ := μ)
          (ms := ms))) = ∑ _ : Unit, Fintype.card (SubstLoop D E) :=
      card_closedCurve_eq_sum (Y := fun _ : Unit => SubstEnd ι ks k κ ls)
        (c := fun _ => substArc D E) (d := fun _ => substSeam) (j := fun _ => Sum.inl)
        (fun _ => substArc_involutive D E) (fun _ => substSeam_involutive)
        (assocArc_involutive D E F) assocOuterSeam_involutive
        (by
          rintro ⟨⟨⟩, y⟩ ⟨⟨⟩, y'⟩ h
          cases h
          rfl)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (by
          rintro (u | v) h
          · exact absurd rfl (h () u)
          · rfl)
    have c4 : Fintype.card (ClosedCurve (assocArc_involutive D E F)
        (assocInnerSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls) (μ := μ)
          (ms := ms))) = ∑ i, Fintype.card (SubstLoop (E i) (F i)) :=
      card_closedCurve_eq_sum (c := fun i => substArc (E i) (F i)) (d := fun _ => substSeam)
        (j := assocPiece)
        (fun i => substArc_involutive (E i) (F i)) (fun _ => substSeam_involutive)
        (assocArc_involutive D E F) assocInnerSeam_involutive assocPiece_injective
        (assocPiece_substArc D E F) assocPiece_substSeam
        (by
          rintro ((d | ⟨i, x⟩) | ⟨⟨i, j⟩, y⟩) h
          · rfl
          · exact absurd rfl (h i (Sum.inl x))
          · exact absurd rfl (h i (Sum.inr ⟨j, y⟩)))
    rw [Fintype.sum_unique] at c3
    have c5 : Fintype.card (SubstLoop D E) +
        Fintype.card (SubstLoop (D.subst E) fun p => F p.1 p.2) =
          ∑ i, Fintype.card (SubstLoop (E i) (F i)) +
            Fintype.card (SubstLoop D fun i => (E i).subst (F i)) := by
      rw [← c3, ← c4]
      exact c1.symm.trans c2
    show D.loops + ∑ i, (E i).loops + Fintype.card (SubstLoop D E) +
        ∑ p : Σ i, κ i, (F p.1 p.2).loops +
          Fintype.card (SubstLoop (D.subst E) fun p => F p.1 p.2) =
        D.loops + ∑ i, ((E i).loops + ∑ j, (F i j).loops + Fintype.card (SubstLoop (E i) (F i))) +
          Fintype.card (SubstLoop D fun i => (E i).subst (F i))
    have hs : ∑ p : Σ i, κ i, (F p.1 p.2).loops = ∑ i, ∑ j, (F i j).loops :=
      Fintype.sum_sigma _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs]
    omega

end Assoc

end ArcDiagram

namespace ArcDiagram

section Reindex

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {ι' : Type*}

/-- Renaming the holes twice is renaming them once. -/
theorem reindex_reindex {ι'' : Type*} (f : ι ≃ ι') (g : ι' ≃ ι'') (D : ArcDiagram ι ks k) :
    (D.reindex f).reindex g = D.reindex (f.trans g) := by
  refine eq_of_pair_eq (fun x => ?_) rfl
  have h1 : ∀ y : ArcEnd ι ks k,
      reindexEnd g (reindexEnd f y) = reindexEnd (ks := ks) (f.trans g) y := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have h2 : reindexEndSymm f (reindexEndSymm g x) =
      reindexEndSymm (ks := ks) (f.trans g) x := by
    rcases x with q | ⟨c, p⟩ <;> rfl
  exact (h1 _).trans (congrArg (fun w => reindexEnd (f.trans g) (D.pair w)) h2)

variable {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}

/-- The marked points of a diagram whose holes have been renamed and of the diagrams placed into
its holes, as marked points before the renaming. -/
def reindexSubstEndSymm (f : ι ≃ ι') :
    SubstEnd ι' (fun c => ks (f.symm c)) k (fun c => κ (f.symm c)) (fun c => ls (f.symm c)) →
      SubstEnd ι ks k κ ls
  | Sum.inl x => Sum.inl (reindexEndSymm f x)
  | Sum.inr ⟨c, u⟩ => Sum.inr ⟨f.symm c, u⟩

/-- Different marked points are different before the renaming of the holes. -/
theorem reindexSubstEndSymm_injective (f : ι ≃ ι') :
    Function.Injective (reindexSubstEndSymm (ks := ks) (k := k) (κ := κ) (ls := ls) f) := by
  rintro (x | ⟨c, u⟩) (x' | ⟨c', u'⟩) h
  · have h1 : reindexEndSymm f x = reindexEndSymm f x' := Sum.inl_injective h
    rw [← reindexEnd_reindexEndSymm f x, h1, reindexEnd_reindexEndSymm]
  · cases h
  · cases h
  · have h1 : (⟨f.symm c, u⟩ : Σ i, ArcEnd (κ i) (ls i) (ks i)) = ⟨f.symm c', u'⟩ :=
      Sum.inr_injective h
    obtain rfl : c = c' := f.symm.injective (Sigma.mk.inj h1).1
    obtain rfl : u = u' := eq_of_heq (Sigma.mk.inj h1).2
    rfl

/-- Every marked point comes from a marked point after the renaming of the holes. -/
theorem reindexSubstEndSymm_surjective (f : ι ≃ ι') :
    Function.Surjective (reindexSubstEndSymm (ks := ks) (k := k) (κ := κ) (ls := ls) f) := by
  rintro (x | ⟨i, u⟩)
  · exact ⟨Sum.inl (reindexEnd f x), congrArg Sum.inl (reindexEndSymm_reindexEnd f x)⟩
  · obtain ⟨c, rfl⟩ := f.symm.surjective i
    exact ⟨Sum.inr ⟨c, u⟩, rfl⟩

/-- Renaming the holes carries arcs to arcs. -/
theorem reindexSubstEndSymm_substArc (f : ι ≃ ι') (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (z : SubstEnd ι' (fun c => ks (f.symm c)) k (fun c => κ (f.symm c))
      (fun c => ls (f.symm c))) :
    reindexSubstEndSymm f (substArc (D.reindex f) (fun c => E (f.symm c)) z) =
      substArc D E (reindexSubstEndSymm f z) := by
  rcases z with x | ⟨c, u⟩
  · exact congrArg Sum.inl (reindexEndSymm_reindexEnd f _)
  · rfl

/-- Renaming the holes carries the seam to the seam. -/
theorem reindexSubstEndSymm_substSeam (f : ι ≃ ι')
    (z : SubstEnd ι' (fun c => ks (f.symm c)) k (fun c => κ (f.symm c))
      (fun c => ls (f.symm c))) :
    reindexSubstEndSymm (ks := ks) (k := k) (κ := κ) (ls := ls) f (substSeam z) =
      substSeam (reindexSubstEndSymm f z) := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩ <;> rfl

/-- The marked points of a diagram and of diagrams with renamed holes placed into its holes, as
marked points before the renaming. -/
def substReindexEndSymm {κ' : ι → Type*} (f : ∀ i, κ i ≃ κ' i) :
    SubstEnd ι ks k κ' (fun i j => ls i ((f i).symm j)) → SubstEnd ι ks k κ ls :=
  Sum.map id (Sigma.map id fun i => reindexEndSymm (f i))

/-- Different marked points are different before the renaming of the holes of the pieces. -/
theorem substReindexEndSymm_injective {κ' : ι → Type*} (f : ∀ i, κ i ≃ κ' i) :
    Function.Injective (substReindexEndSymm (ks := ks) (k := k) (ls := ls) f) :=
  Sum.map_injective.2 ⟨Function.injective_id, Function.injective_id.sigma_map fun i x y h => by
    rw [← reindexEnd_reindexEndSymm (f i) x, h, reindexEnd_reindexEndSymm]⟩

/-- Every marked point comes from a marked point after the renaming of the holes of the
pieces. -/
theorem substReindexEndSymm_surjective {κ' : ι → Type*} (f : ∀ i, κ i ≃ κ' i) :
    Function.Surjective (substReindexEndSymm (ks := ks) (k := k) (ls := ls) f) :=
  Sum.map_surjective.2 ⟨Function.surjective_id, Function.surjective_id.sigma_map fun i x =>
    ⟨reindexEnd (f i) x, reindexEndSymm_reindexEnd (f i) x⟩⟩

/-- Renaming the holes of the pieces carries arcs to arcs. -/
theorem substReindexEndSymm_substArc {κ' : ι → Type*} (f : ∀ i, κ i ≃ κ' i)
    (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (z : SubstEnd ι ks k κ' (fun i j => ls i ((f i).symm j))) :
    substReindexEndSymm f (substArc D (fun i => (E i).reindex (f i)) z) =
      substArc D E (substReindexEndSymm f z) := by
  rcases z with x | ⟨i, u⟩
  · rfl
  · exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : SubstEnd ι ks k κ ls))
      (reindexEndSymm_reindexEnd (f i) _)

/-- Renaming the holes of the pieces carries the seam to the seam. -/
theorem substReindexEndSymm_substSeam {κ' : ι → Type*} (f : ∀ i, κ i ≃ κ' i)
    (z : SubstEnd ι ks k κ' (fun i j => ls i ((f i).symm j))) :
    substReindexEndSymm (ks := ks) (k := k) (ls := ls) f (substSeam z) =
      substSeam (substReindexEndSymm f z) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩ <;> rfl

section Transport

variable {ks' : ι' → ℕ} {κ' : ι' → Type*} {ls' : ∀ i, κ' i → ℕ}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  [Fintype ι'] [DecidableEq ι'] [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
  {D' : ArcDiagram ι' ks' k} {E' : ∀ i, ArcDiagram (κ' i) (ls' i) (ks' i)}
  {J : SubstEnd ι' ks' k κ' ls' → SubstEnd ι ks k κ ls}

/-- A bijection between the marked points of two families of diagrams to be placed into holes
that carries arcs to arcs and the seam to the seam matches the closed curves. -/
theorem card_substLoop_eq_of_map (hJ : Function.Injective J) (hJ' : Function.Surjective J)
    (hJa : ∀ z, J (substArc D' E' z) = substArc D E (J z))
    (hJb : ∀ z, J (substSeam z) = substSeam (J z)) :
    Fintype.card (SubstLoop D' E') = Fintype.card (SubstLoop D E) := by
  have h := card_closedCurve_eq_sum (Y := fun _ : Unit => SubstEnd ι' ks' k κ' ls')
    (c := fun _ => substArc D' E') (d := fun _ => substSeam) (j := fun _ => J)
    (fun _ => substArc_involutive D' E') (fun _ => substSeam_involutive)
    (substArc_involutive D E) substSeam_involutive
    (by
      rintro ⟨⟨⟩, y⟩ ⟨⟨⟩, y'⟩ h
      obtain rfl : y = y' := hJ h
      rfl)
    (fun _ => hJa) (fun _ => hJb)
    (by
      intro z h
      obtain ⟨y, rfl⟩ := hJ' z
      exact absurd rfl (h () y))
  rw [Fintype.sum_unique] at h
  exact h.symm

/-- An injective map between the marked points of two families of diagrams to be placed into
holes that carries arcs to arcs and the seam to the seam carries the arcs of the one substituted
diagram to the curves through the seam of the other. -/
theorem map_substIncl_subst_pair (hJ : Function.Injective J)
    (hJa : ∀ z, J (substArc D' E' z) = substArc D E (J z))
    (hJb : ∀ z, J (substSeam z) = substSeam (J z))
    (x : ArcEnd (Σ i, κ' i) (fun x => ls' x.1 x.2) k) :
    J (substIncl ((D'.subst E').pair x)) = through (substArc D E) substSeam (J (substIncl x)) := by
  rw [substIncl_subst_pair]
  exact through_map (substArc_involutive D' E') substSeam_involutive (substArc_involutive D E)
    substSeam_involutive (substArc_ne D' E') hJ hJa hJb (substSeam_substIncl x)

end Transport

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Placing diagrams into the holes of a diagram whose holes have been renamed gives the diagram
obtained before the renaming, with its holes renamed. -/
theorem reindex_subst [Fintype ι'] [DecidableEq ι'] (f : ι ≃ ι') (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    (D.reindex f).subst (fun c => E (f.symm c)) =
      (D.subst E).reindex (Equiv.sigmaCongrLeft' f) := by
  have hJ := reindexSubstEndSymm_injective (ks := ks) (k := k) (κ := κ) (ls := ls) f
  have hν : ∀ x : ArcEnd (Σ c, κ (f.symm c)) (fun x => ls (f.symm x.1) x.2) k,
      (reindexSubstEndSymm f (substIncl x) : SubstEnd ι ks k κ ls) =
        substIncl (reindexEndSymm (ks := fun x : Σ i, κ i => ls x.1 x.2)
          (Equiv.sigmaCongrLeft' f) x) := by
    rintro (q | ⟨⟨c, j⟩, p⟩) <;> rfl
  refine eq_of_pair_eq (fun x => ?_) ?_
  · have hinj : Function.Injective fun x : ArcEnd (Σ c, κ (f.symm c))
        (fun x => ls (f.symm x.1) x.2) k =>
        (reindexSubstEndSymm f (substIncl x) : SubstEnd ι ks k κ ls) :=
      fun x y h => by
        have h1 := hJ h
        rw [← substProj_substIncl (κ := fun c => κ (f.symm c)) (ls := fun c => ls (f.symm c))
          (ks := fun c => ks (f.symm c)) x x, h1, substProj_substIncl]
    refine hinj ?_
    exact (map_substIncl_subst_pair hJ (reindexSubstEndSymm_substArc f D E)
        (reindexSubstEndSymm_substSeam f) x).trans <|
      (congrArg (through (substArc D E) substSeam) (hν x)).trans <|
      (substIncl_subst_pair D E _).symm.trans <|
      (congrArg substIncl (reindexEndSymm_reindexEnd (Equiv.sigmaCongrLeft' f) _).symm).trans
        (hν _).symm
  · show D.loops + ∑ c, (E (f.symm c)).loops +
        Fintype.card (SubstLoop (D.reindex f) fun c => E (f.symm c)) =
      D.loops + ∑ i, (E i).loops + Fintype.card (SubstLoop D E)
    rw [card_substLoop_eq_of_map hJ (reindexSubstEndSymm_surjective f)
      (reindexSubstEndSymm_substArc f D E) (reindexSubstEndSymm_substSeam f),
      Equiv.sum_comp f.symm fun i => (E i).loops]

/-- Placing diagrams with renamed holes into the holes of a diagram gives the diagram obtained
before the renaming, with its holes renamed. -/
theorem subst_reindex {κ' : ι → Type*} [∀ i, Fintype (κ' i)] [∀ i, DecidableEq (κ' i)]
    (f : ∀ i, κ i ≃ κ' i) (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    D.subst (fun i => (E i).reindex (f i)) = (D.subst E).reindex (Equiv.sigmaCongrRight f) := by
  have hJ := substReindexEndSymm_injective (ks := ks) (k := k) (ls := ls) f
  have hν : ∀ x : ArcEnd (Σ i, κ' i) (fun x => ls x.1 ((f x.1).symm x.2)) k,
      (substReindexEndSymm f (substIncl x) : SubstEnd ι ks k κ ls) =
        substIncl (reindexEndSymm (ks := fun x : Σ i, κ i => ls x.1 x.2)
          (Equiv.sigmaCongrRight f) x) := by
    rintro (q | ⟨⟨i, j⟩, p⟩) <;> rfl
  refine eq_of_pair_eq (fun x => ?_) ?_
  · have hinj : Function.Injective fun x : ArcEnd (Σ i, κ' i)
        (fun x => ls x.1 ((f x.1).symm x.2)) k =>
        (substReindexEndSymm f (substIncl x) : SubstEnd ι ks k κ ls) :=
      fun x y h => by
        have h1 := hJ h
        rw [← substProj_substIncl (κ := κ') (ls := fun i j => ls i ((f i).symm j))
          (ks := ks) x x, h1, substProj_substIncl]
    refine hinj ?_
    exact (map_substIncl_subst_pair hJ (substReindexEndSymm_substArc f D E)
        (substReindexEndSymm_substSeam f) x).trans <|
      (congrArg (through (substArc D E) substSeam) (hν x)).trans <|
      (substIncl_subst_pair D E _).symm.trans <|
      (congrArg substIncl (reindexEndSymm_reindexEnd (Equiv.sigmaCongrRight f) _).symm).trans
        (hν _).symm
  · show D.loops + ∑ i, (E i).loops +
        Fintype.card (SubstLoop D fun i => (E i).reindex (f i)) =
      D.loops + ∑ i, (E i).loops + Fintype.card (SubstLoop D E)
    rw [card_substLoop_eq_of_map hJ (substReindexEndSymm_surjective f)
      (substReindexEndSymm_substArc f D E) (substReindexEndSymm_substSeam f)]

end Reindex

end ArcDiagram

namespace TangleDiagram

variable {k : ℕ}

/-- If the arcs of two tangle diagrams are the same arc diagram with its holes numbered in two
ways, then the renumbering of the crossings carries arcs to arcs. -/
theorem relabel_pair_of_arcs_eq_reindex {ι : Type*} {T T' : TangleDiagram k}
    (P : ArcDiagram ι (fun _ => 4) k) (α : ι ≃ Fin T.numCrossings)
    (β : ι ≃ Fin T'.numCrossings) (hT : T.arcs = P.reindex α) (hT' : T'.arcs = P.reindex β)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k) :
    T'.arcs.pair (relabel (α.symm.trans β) (fun _ => 0) x) =
      relabel (α.symm.trans β) (fun _ => 0) (T.arcs.pair x) := by
  have hrel : ∀ x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k,
      relabel (α.symm.trans β) (fun _ => 0) x =
        ArcDiagram.reindexEnd (ks := fun _ => 4) β
          (ArcDiagram.reindexEndSymm (ks := fun _ => 4) α x) := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun p' => (Sum.inr ⟨β (α.symm c), p'⟩ :
        ArcEnd (Fin T'.numCrossings) (fun _ => 4) k)) (add_zero p)
  rw [hT, hT', hrel, hrel]
  exact (congrArg (fun w => ArcDiagram.reindexEnd (ks := fun _ => 4) β (P.pair w))
      (ArcDiagram.reindexEndSymm_reindexEnd β _)).trans
    (congrArg (ArcDiagram.reindexEnd (ks := fun _ => 4) β)
      (ArcDiagram.reindexEndSymm_reindexEnd α _).symm)

/-- Two tangle diagrams whose arcs are the same arc diagram with its holes numbered in two ways,
and whose over strands correspond, differ by a relabelling. -/
theorem iso_of_arcs_eq_reindex {ι : Type*} {T T' : TangleDiagram k}
    (P : ArcDiagram ι (fun _ => 4) k) (α : ι ≃ Fin T.numCrossings)
    (β : ι ≃ Fin T'.numCrossings) (hT : T.arcs = P.reindex α) (hT' : T'.arcs = P.reindex β)
    (hodd : ∀ c, T'.oddOver (β (α.symm c)) = T.oddOver c) : T.CodeIso T' := by
  refine ⟨?_, α.symm.trans β, fun _ => 0,
    relabel_pair_of_arcs_eq_reindex P α β hT hT', fun c => ?_⟩
  · rw [hT, hT']
    rfl
  · rw [Equiv.trans_apply, hodd]
    simp

end TangleDiagram

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- Two oriented tangle diagrams whose arcs are the same arc diagram with its holes numbered in
two ways, and whose over strands and directions correspond, differ by a relabelling. -/
theorem iso_of_arcs_eq_reindex {ι : Type*} {T T' : OrientedTangleDiagram s}
    (P : ArcDiagram ι (fun _ => 4) s.length) (α : ι ≃ Fin T.numCrossings)
    (β : ι ≃ Fin T'.numCrossings) (hT : T.arcs = P.reindex α) (hT' : T'.arcs = P.reindex β)
    (hodd : ∀ c, T'.oddOver (β (α.symm c)) = T.oddOver c)
    (hstart : ∀ c p, T'.start (Sum.inr ⟨β (α.symm c), p⟩) = T.start (Sum.inr ⟨c, p⟩)) :
    T.CodeIso T' := by
  refine ⟨?_, α.symm.trans β, fun _ => 0,
    TangleDiagram.relabel_pair_of_arcs_eq_reindex P α β hT hT', fun c => ?_, ?_⟩
  · rw [hT, hT']
    rfl
  · rw [Equiv.trans_apply, hodd]
    simp
  · rintro (q | ⟨c, p⟩)
    · exact (T'.start_outer q).trans (T.start_outer q).symm
    · have h := hstart c p
      rw [← h]
      exact congrArg (fun p' => T'.start (Sum.inr ⟨β (α.symm c), p'⟩)) (add_zero p)

end OrientedTangleDiagram

namespace ArcDiagram

section ActSubst

variable {d : ℕ} {e : Fin d → ℕ}

/-- The crossings of tangle diagrams `T i j` placed into the holes of diagrams placed into the
holes of a diagram, numbered in one list as the holes `(i, j)` are: first the crossings of the
first piece, and so on. -/
def crossingEquivLeft (n : ∀ i, Fin (e i) → ℕ) :
    (Σ p : Σ i : Fin d, Fin (e i), Fin (n p.1 p.2)) ≃
      Fin (∑ c : Fin (∑ i, e i), n (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) :=
  (Equiv.sigmaCongrLeft' (β := fun p : Σ i : Fin d, Fin (e i) => Fin (n p.1 p.2))
    finSigmaFinEquiv).trans finSigmaFinEquiv

/-- The crossings of tangle diagrams `T i j` placed into the holes of diagrams placed into the
holes of a diagram, numbered in one list in two stages: the crossings of the `T i j` for each
`i` first, and the lists obtained one after the other. -/
def crossingEquivRight (n : ∀ i, Fin (e i) → ℕ) :
    (Σ p : Σ i : Fin d, Fin (e i), Fin (n p.1 p.2)) ≃ Fin (∑ i, ∑ j, n i j) :=
  ((Equiv.sigmaAssoc fun i j => Fin (n i j)).trans
    (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)).trans finSigmaFinEquiv

variable {ks : Fin d → ℕ} {k : ℕ} {ls : ∀ i, Fin (e i) → ℕ}

/-- The arcs of the tangle diagram obtained by placing tangle diagrams into the holes of a
substituted diagram. -/
theorem act_reindex_subst_arcs (D : ArcDiagram (Fin d) ks k)
    (E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i))
    (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable) (T : ∀ i j, TangleDiagram (ls i j)) :
    (((D.subst E).reindex finSigmaFinEquiv).wireAct h fun c =>
        T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2).arcs =
      ((D.subst E).subst fun p => (T p.1 p.2).arcs).reindex
        (crossingEquivLeft fun i j => (T i j).numCrossings) :=
  (congrArg (fun X => X.reindex finSigmaFinEquiv)
    (reindex_subst finSigmaFinEquiv (D.subst E) fun p => (T p.1 p.2).arcs)).trans
    (reindex_reindex _ _ _)

/-- The arcs of the tangle diagram obtained by placing tangle diagrams into the holes of
diagrams and the results into the holes of a diagram. -/
theorem act_act_arcs (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (T : ∀ i j, TangleDiagram (ls i j)) :
    (D.wireAct hD fun i => (E i).wireAct (hE i) (T i)).arcs =
      ((D.subst E).subst fun p => (T p.1 p.2).arcs).reindex
        (crossingEquivRight fun i j => (T i j).numCrossings) :=
  (congrArg (fun X => X.reindex finSigmaFinEquiv)
    ((subst_reindex (fun _ => finSigmaFinEquiv) D
      fun i => (E i).subst fun j => (T i j).arcs).trans
      ((congrArg (fun X => X.reindex (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv))
        (subst_assoc D E fun i j => (T i j).arcs).symm).trans (reindex_reindex _ _ _)))).trans
    (reindex_reindex _ _ _)

/-- **Placing tangle diagrams into holes is associative.**  Placing tangle diagrams into the
holes of diagrams `E i` and the results into the holes of `D` gives, up to a relabelling, the
tangle diagram obtained by placing them into the holes of the substituted diagram. -/
theorem act_subst_iso (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable) (T : ∀ i j, TangleDiagram (ls i j)) :
    (((D.subst E).reindex finSigmaFinEquiv).wireAct h fun c =>
      T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2).CodeIso
        (D.wireAct hD fun i => (E i).wireAct (hE i) (T i)) := by
  refine TangleDiagram.iso_of_arcs_eq_reindex _ _ _ (act_reindex_subst_arcs D E h T)
    (act_act_arcs D hD E hE T) (fun c => ?_)
  have h1 : ∀ c', (D.wireAct hD fun i => (E i).wireAct (hE i) (T i)).oddOver c' =
      (fun x : Σ p : Σ i : Fin d, Fin (e i), Fin (T p.1 p.2).numCrossings =>
        (T x.1.1 x.1.2).oddOver x.2)
        ((crossingEquivRight fun i j => (T i j).numCrossings).symm c') := fun _ => rfl
  exact (h1 _).trans
    (congrArg (fun x : Σ p : Σ i : Fin d, Fin (e i), Fin (T p.1 p.2).numCrossings =>
      (T x.1.1 x.1.2).oddOver x.2) (Equiv.symm_apply_apply _ _))

/-- **Placing oriented tangle diagrams into holes is associative.**  Placing oriented tangle
diagrams into the holes of oriented diagrams `E i` and the results into the holes of `D` gives,
up to a relabelling, the oriented tangle diagram obtained by placing them into the holes of the
substituted diagram. -/
theorem wireActOriented_subst_iso {ss : Fin d → List Bool} {s : List Bool}
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hD' : D.IsOrientedBy ss s) {ts : ∀ i, Fin (e i) → List Bool}
    (E : ∀ i, ArcDiagram (Fin (e i)) (fun j => (ts i j).length) (ss i).length)
    (hE : ∀ i, (E i).IsDrawable) (hE' : ∀ i, (E i).IsOrientedBy (ts i) (ss i))
    (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (h' : ArcDiagram.IsOrientedBy
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s
      ((D.subst E).reindex finSigmaFinEquiv))
    (T : ∀ i j, OrientedTangleDiagram (ts i j)) :
    (((D.subst E).reindex finSigmaFinEquiv).wireActOriented h h' fun c =>
      T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2).CodeIso
        (D.wireActOriented hD hD' fun i => (E i).wireActOriented (hE i) (hE' i) (T i)) := by
  refine OrientedTangleDiagram.iso_of_arcs_eq_reindex _ _ _
    (act_reindex_subst_arcs D E h fun i j => (T i j).toTangleDiagram)
    (act_act_arcs D hD E hE fun i j => (T i j).toTangleDiagram) (fun c => ?_) (fun c p => ?_)
  · have h1 : ∀ c', (D.wireActOriented hD hD' fun i =>
        (E i).wireActOriented (hE i) (hE' i) (T i)).oddOver c' =
        (fun x : Σ p : Σ i : Fin d, Fin (e i), Fin (T p.1 p.2).numCrossings =>
          (T x.1.1 x.1.2).oddOver x.2)
          ((crossingEquivRight fun i j => (T i j).numCrossings).symm c') := fun _ => rfl
    exact (h1 _).trans
      (congrArg (fun x : Σ p : Σ i : Fin d, Fin (e i), Fin (T p.1 p.2).numCrossings =>
        (T x.1.1 x.1.2).oddOver x.2) (Equiv.symm_apply_apply _ _))
  · have h1 : ∀ c', (D.wireActOriented hD hD' fun i =>
        (E i).wireActOriented (hE i) (hE' i) (T i)).start (Sum.inr ⟨c', p⟩) =
        (fun x : Σ p : Σ i : Fin d, Fin (e i), Fin (T p.1 p.2).numCrossings =>
          (T x.1.1 x.1.2).start (Sum.inr ⟨x.2, p⟩))
          ((crossingEquivRight fun i j => (T i j).numCrossings).symm c') := fun _ => rfl
    exact (h1 _).trans
      (congrArg (fun x : Σ p : Σ i : Fin d, Fin (e i), Fin (T p.1 p.2).numCrossings =>
        (T x.1.1 x.1.2).start (Sum.inr ⟨x.2, p⟩)) (Equiv.symm_apply_apply _ _))

end ActSubst

end ArcDiagram

end BarNatan

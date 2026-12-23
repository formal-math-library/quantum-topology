/-
Tests for the label that an enhanced state gives to the circle through a point.
-/
import Canon.Khovanov.LabelAt
import Canon.Khovanov.SplitOff
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.AddLoop

/-!
# Tests for `KhovanovB.EnhancedState.labelAt`

The examples are the round circle `Diagram.Example.unknot`, the diagram `Diagram.Example.kink` of
the unknot with one crossing, the diagram `Diagram.Example.hopf` of the Hopf link and the
diagrams `Diagram.Example.unlink k` without crossings.  The 0-smoothing of the kink has two
circles, one through the darts `0` and `1` of the crossing and one through the darts `2` and `3`;
its 1-smoothing has one circle.

The tests give the labels read at the four darts of the kink for both smoothings and at the
eight darts of the Hopf link and of a diagram of the unknot with two crossings, count the
readings over every state of the trefoil and follow its circles of twelve darts, read the
multiplication and the comultiplication off the labels
at the crossing of the two kinks, recover the degree of an enhanced state from its labels at one
point of each circle (the label `x` counts `-1`, the label `1` counts `+1`), show that the
labels at the points of different circles are independent, and prove the properties that make
`labelAt` the reading of the labels at the points of the diagram: it does not change along an
arc of the diagram nor along an arc of the smoothing, two darts carry the same label in all
enhanced states over a state exactly when they lie on one circle, that is, when they are joined
by arcs of the diagram and arcs of the smoothing, or when the walk along the circle leads from
one to the other, every circle is read at some
point, every labelling of the circles occurs exactly once, an enhanced state is determined by
its state and by the labels at all points, a component added to the diagram is read at the new
index while the other points keep their labels, the Khovanov differential changes no label at
the points away from the crossing whose smoothing it changes, and the map that labels a circle
split off by a crossing has its image over the enhanced states with that label at the circle.
-/

namespace KhovanovB

namespace LabelAtSanity

open Diagram Diagram.Example

variable {D : PD}

/-- Value.  Over the 0-smoothing of the kink the darts `0` and `1` lie on one circle and the
darts `2` and `3` on the other one: the labels read at the two darts of a circle agree. -/
theorem labelAt_kink_zero :
    ∀ S : EnhancedState kink, S.state (0 : Fin 1) = false →
      S.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) =
          S.labelAt (Sum.inl ((0 : Fin 1), (1 : ZMod 4))) ∧
        S.labelAt (Sum.inl ((0 : Fin 1), (2 : ZMod 4))) =
          S.labelAt (Sum.inl ((0 : Fin 1), (3 : ZMod 4))) := by
  decide

/-- Value.  The two circles of the 0-smoothing of the kink carry independent labels: for every
pair of labels there is exactly one enhanced state over the 0-smoothing with the first label at
the dart `0` and the second at the dart `2`. -/
theorem existsUnique_labelAt_kink_zero :
    ∀ b₁ b₂ : Bool, ∃! S : EnhancedState kink, S.state (0 : Fin 1) = false ∧
      S.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) = b₁ ∧
        S.labelAt (Sum.inl ((0 : Fin 1), (2 : ZMod 4))) = b₂ := by
  unfold ExistsUnique
  decide

/-- Non-example.  The labels read at two points of different circles need not agree: some
enhanced state over the 0-smoothing of the kink has different labels at the darts `1` and
`2`. -/
theorem exists_labelAt_kink_ne :
    ∃ S : EnhancedState kink, S.state (0 : Fin 1) = false ∧
      S.labelAt (Sum.inl ((0 : Fin 1), (1 : ZMod 4))) ≠
        S.labelAt (Sum.inl ((0 : Fin 1), (2 : ZMod 4))) := by
  decide

/-- Value.  The 1-smoothing of the kink has one circle: the labels read at the four darts
agree, and there are exactly two enhanced states over it, one for each label. -/
theorem labelAt_kink_one :
    (∀ S : EnhancedState kink, S.state (0 : Fin 1) = true → ∀ i j : ZMod 4,
      S.labelAt (Sum.inl ((0 : Fin 1), i)) = S.labelAt (Sum.inl ((0 : Fin 1), j))) ∧
      ∀ b : Bool, ∃! S : EnhancedState kink, S.state (0 : Fin 1) = true ∧
        S.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) = b := by
  unfold ExistsUnique
  decide

/-- Value.  The unlink diagram with two components: for every pair of labels there is exactly
one enhanced state with the first label at the component `0` and the second at the component
`1`. -/
theorem existsUnique_labelAt_unlink_two :
    ∀ b₀ b₁ : Bool, ∃! S : EnhancedState (unlink 2),
      S.labelAt (Sum.inr (0 : Fin 2)) = b₀ ∧ S.labelAt (Sum.inr (1 : Fin 2)) = b₁ := by
  unfold ExistsUnique
  decide

/-- Value.  The convention of the labels: an enhanced state of the round circle has degree `-1`
when its label at the circle is `true` (the mark `x`) and degree `1` when it is `false` (the
mark `1`). -/
theorem qDegree_unknot :
    ∀ S : EnhancedState unknot,
      S.qDegree = if S.labelAt (Sum.inr (0 : Fin 1)) = true then -1 else 1 := by
  decide

/-- Value.  The degree of an enhanced state of the kink from its labels at one point of each
circle: over the 0-smoothing the sum of the degrees of the marks of the circles through the darts
`0` and `2`, over the 1-smoothing the degree of the mark of the circle plus the height `1`. -/
theorem qDegree_kink :
    ∀ S : EnhancedState kink, S.qDegree =
      if S.state (0 : Fin 1) = false then
        (if S.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) = true then -1 else 1) +
          (if S.labelAt (Sum.inl ((0 : Fin 1), (2 : ZMod 4))) = true then -1 else 1)
      else (if S.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) = true then -1 else 1) + 1 := by
  decide

/-- Value.  The Hopf link diagram with the 0-smoothing at both crossings has two circles, one
through the darts `0`, `1` of the first crossing and `2`, `3` of the second, and one through the
other four darts: the label read at a dart is the label at the dart `0` or at the dart `2` of the
first crossing, according to the circle of the dart. -/
theorem labelAt_hopf_zero :
    ∀ S : EnhancedState hopf, S.state (0 : Fin 2) = false → S.state (1 : Fin 2) = false →
      ∀ (c : Fin 2) (i : ZMod 4), S.labelAt (Sum.inl (c, i)) =
        if c = 0 ∧ (i = 0 ∨ i = 1) ∨ c = 1 ∧ (i = 2 ∨ i = 3) then
          S.labelAt (Sum.inl ((0 : Fin 2), (0 : ZMod 4)))
        else S.labelAt (Sum.inl ((0 : Fin 2), (2 : ZMod 4))) := by
  decide

/-- Value.  The edge of the cube of the kink merges the two circles of the 0-smoothing: the
coefficient of `T` in the differential of `S` is the structure constant of the multiplication at
the labels of `S` at the darts `0` and `2`, on the two circles, and the label of `T` at the dart
`0`, on the merged circle. -/
theorem incidence_kink_eq_mulCoeff_labelAt :
    ∀ S T : EnhancedState kink, S.state (0 : Fin 1) = false → T.state (0 : Fin 1) = true →
      incidence kink S T = mulCoeff (S.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))))
        (S.labelAt (Sum.inl ((0 : Fin 1), (2 : ZMod 4))))
        (T.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4)))) := by
  decide

/-- Value.  The edge of the cube of the negative kink splits the circle of the 0-smoothing: the
coefficient of `T` in the differential of `S` is the structure constant of the comultiplication
at the label of `S` at the dart `0` and the labels of `T` at the darts `0` and `2`, on the two
circles. -/
theorem incidence_kinkNeg_eq_comulCoeff_labelAt :
    ∀ S T : EnhancedState kinkNeg, S.state (0 : Fin 1) = false → T.state (0 : Fin 1) = true →
      incidence kinkNeg S T = comulCoeff (S.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))))
        (T.labelAt (Sum.inl ((0 : Fin 1), (0 : ZMod 4))))
        (T.labelAt (Sum.inl ((0 : Fin 1), (2 : ZMod 4)))) := by
  decide

/-- Value.  The diagram of the unknot with two crossings, with the 0-smoothing at the first
crossing and the 1-smoothing at the second, has three circles of different lengths: one through
the two darts `2`, `3` of the first crossing, one through the darts `0`, `3` of the second, and
one through the four others.  The labels read along each circle agree. -/
theorem labelAt_twoCrossingUnknot :
    ∀ S : EnhancedState twoCrossingUnknot, S.state (0 : Fin 2) = false →
      S.state (1 : Fin 2) = true →
        S.labelAt (Sum.inl ((0 : Fin 2), (2 : ZMod 4))) =
            S.labelAt (Sum.inl ((0 : Fin 2), (3 : ZMod 4))) ∧
          S.labelAt (Sum.inl ((1 : Fin 2), (0 : ZMod 4))) =
            S.labelAt (Sum.inl ((1 : Fin 2), (3 : ZMod 4))) ∧
          S.labelAt (Sum.inl ((0 : Fin 2), (0 : ZMod 4))) =
            S.labelAt (Sum.inl ((0 : Fin 2), (1 : ZMod 4))) ∧
          S.labelAt (Sum.inl ((0 : Fin 2), (1 : ZMod 4))) =
            S.labelAt (Sum.inl ((1 : Fin 2), (1 : ZMod 4))) ∧
          S.labelAt (Sum.inl ((1 : Fin 2), (1 : ZMod 4))) =
            S.labelAt (Sum.inl ((1 : Fin 2), (2 : ZMod 4))) := by
  decide

/-- Value.  The three circles of that smoothing carry independent labels: every three labels
occur at one dart of each circle in exactly one enhanced state over it. -/
theorem existsUnique_labelAt_twoCrossingUnknot :
    ∀ b₁ b₂ b₃ : Bool, ∃! S : EnhancedState twoCrossingUnknot,
      S.state (0 : Fin 2) = false ∧ S.state (1 : Fin 2) = true ∧
        S.labelAt (Sum.inl ((0 : Fin 2), (2 : ZMod 4))) = b₁ ∧
          S.labelAt (Sum.inl ((1 : Fin 2), (0 : ZMod 4))) = b₂ ∧
            S.labelAt (Sum.inl ((0 : Fin 2), (0 : ZMod 4))) = b₃ := by
  unfold ExistsUnique
  decide

/-- Value.  The cube of smoothings of the right-handed trefoil: the complete smoothing of height
`0` has two cycles, those of height `1` one, those of height `2` two and that of height `3` three.
The labels read at all darts take accordingly `2 ^ k` values over a smoothing with `k` cycles. -/
theorem card_labelAt_trefoilRight :
    ∀ s : trefoilRight.State,
      (((Finset.univ : Finset (EnhancedState trefoilRight)).filter fun S => S.state = s).image
          fun S => fun d : trefoilRight.Dart => S.labelAt (Sum.inl d)).card =
        if (Finset.univ.filter fun c => s c = true).card = 0 then 2 ^ 2
        else if (Finset.univ.filter fun c => s c = true).card = 1 then 2
        else if (Finset.univ.filter fun c => s c = true).card = 2 then 2 ^ 2
        else 2 ^ 3 := by
  decide +kernel

/-- Property.  The label does not change along an arc of the diagram: it is the same at the two
ends of an arc. -/
theorem labelAt_edge (S : EnhancedState D) (u : D.Dart) :
    S.labelAt (Sum.inl (D.edge u)) = S.labelAt (Sum.inl u) :=
  congrArg S.label (D.dartCircle_edge S.state u)

/-- Property.  The label does not change along an arc of the smoothing: it is the same at the
two darts that the smoothing of the state joins at a crossing. -/
theorem labelAt_smooth (S : EnhancedState D) (u : D.Dart) :
    S.labelAt (Sum.inl (D.smooth S.state u)) = S.labelAt (Sum.inl u) :=
  congrArg S.label (D.dartCircle_smooth S.state u)

/-- Property.  Two darts carry the same label in every enhanced state over the state `s`
exactly when they lie on one circle of `s`. -/
theorem forall_labelAt_eq_iff (s : D.State) (u v : D.Dart) :
    (∀ S : EnhancedState D, S.state = s → S.labelAt (Sum.inl u) = S.labelAt (Sum.inl v)) ↔
      D.dartCircle s u = D.dartCircle s v := by
  constructor
  · intro h
    by_contra hne
    have h1 := h ⟨s, fun C => decide (C = D.dartCircle s u)⟩ rfl
    simp only [EnhancedState.labelAt, decide_true] at h1
    exact hne (of_decide_eq_true h1.symm).symm
  · rintro h S rfl
    exact congrArg S.label h

/-- Property.  Two darts carry the same label in every enhanced state over the state `s`
exactly when one is reached from the other by passing along arcs of the diagram and along the
arcs of the smoothing at the crossings: the circle that is read at a dart is the closed curve of
the smoothing through that dart. -/
theorem forall_labelAt_eq_iff_eqvGen (s : D.State) (u v : D.Dart) :
    (∀ S : EnhancedState D, S.state = s → S.labelAt (Sum.inl u) = S.labelAt (Sum.inl v)) ↔
      Relation.EqvGen (fun x y => y = D.edge x ∨ y = D.smooth s x) u v :=
  (forall_labelAt_eq_iff s u v).trans (D.dartCircle_eq_iff_circleSetoid s u v)

/-- Value.  Each of the three smoothings of height `1` of the right-handed trefoil has one circle,
through all twelve darts: the labels read at the twelve darts agree. -/
theorem labelAt_trefoilRight_long :
    ∀ k : trefoilRight.Crossing, ∀ b : Bool, ∀ S : EnhancedState trefoilRight,
      S.state = (fun c => decide (c = k)) →
        S.labelAt (Sum.inl ((0 : Fin 3), (0 : ZMod 4))) = b →
          ∀ (c : trefoilRight.Crossing) (i : ZMod 4), S.labelAt (Sum.inl (c, i)) = b := by
  decide +kernel

/-- Property.  Two darts carry the same label in every enhanced state over `s` exactly when
walking from the first, an arc of the diagram and then an arc of the smoothing each time, leads to
the second or to the other end of its arc after some number of steps. -/
theorem forall_labelAt_eq_iff_exists_iterate (s : D.State) (u v : D.Dart) :
    (∀ S : EnhancedState D, S.state = s → S.labelAt (Sum.inl u) = S.labelAt (Sum.inl v)) ↔
      ∃ n : ℕ, (fun x => D.smooth s (D.edge x))^[n] u = v ∨
        (fun x => D.smooth s (D.edge x))^[n] u = D.edge v := by
  have hf : ∀ (n : ℕ) (x : D.Dart), ((D.smoothPerm s * D.edgePerm) ^ n) x =
      (fun y => D.smooth s (D.edge y))^[n] x := fun n x => by
    rw [Equiv.Perm.coe_pow]
    rfl
  rw [forall_labelAt_eq_iff, D.dartCircle_eq_iff, InvolutionPair.CircleRel]
  constructor
  · rintro (h | h) <;> obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq''
    · exact ⟨n, Or.inl ((hf n u).symm.trans hn)⟩
    · exact ⟨n, Or.inr ((hf n u).symm.trans hn)⟩
  · rintro ⟨n, h | h⟩
    · exact Or.inl ⟨n, by rw [zpow_natCast, hf]; exact h⟩
    · exact Or.inr ⟨n, by rw [zpow_natCast, hf]; exact h⟩

/-- Property.  A dart and a component without crossings never lie on one circle: over every
state some enhanced state has different labels at them. -/
theorem exists_labelAt_inl_ne_inr (s : D.State) (u : D.Dart) (l : Fin D.loops) :
    ∃ S : EnhancedState D, S.state = s ∧ S.labelAt (Sum.inl u) ≠ S.labelAt (Sum.inr l) := by
  refine ⟨⟨s, fun C => decide (C = D.dartCircle s u)⟩, rfl, ?_⟩
  simp only [EnhancedState.labelAt, decide_true, ne_eq, Bool.true_eq, decide_eq_true_eq]
  exact fun h => D.dartCircle_ne_loopCircle s u l h.symm

/-- Property.  Every circle is read at some point: for every circle `C` of a state `s` there is
a point at which every enhanced state over `s` has the label that it gives to `C`. -/
theorem exists_labelAt_eq_label (s : D.State) (C : D.Circle s) :
    ∃ p : D.Dart ⊕ Fin D.loops, ∀ f : D.Circle s → Bool,
      (⟨s, f⟩ : EnhancedState D).labelAt p = f C := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨Sum.inl d, fun _ => rfl⟩
  · exact ⟨Sum.inr l, fun _ => rfl⟩

/-- Property.  An enhanced state is determined by its state and by the labels at all points. -/
theorem eq_iff_labelAt (S T : EnhancedState D) :
    S = T ↔ S.state = T.state ∧ ∀ p, S.labelAt p = T.labelAt p := by
  rw [EnhancedState.eq_iff_label]
  constructor
  · rintro ⟨h, hd, hl⟩
    exact ⟨h, fun p => Sum.casesOn p hd hl⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, fun d => hp (Sum.inl d), fun l => hp (Sum.inr l)⟩

/-- Property.  Every labelling of the circles of a state is the labelling of exactly one
enhanced state: the labels at the points are those of the circles through them. -/
theorem existsUnique_labelAt (s : D.State) (f : D.Circle s → Bool) :
    ∃! S : EnhancedState D, S.state = s ∧
      (∀ u, S.labelAt (Sum.inl u) = f (D.dartCircle s u)) ∧
      ∀ l, S.labelAt (Sum.inr l) = f (D.loopCircle s l) := by
  refine ⟨⟨s, f⟩, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro T ⟨rfl, hd, hl⟩
  exact (eq_iff_labelAt _ _).2 ⟨rfl, fun p => Sum.casesOn p hd hl⟩

/-- Property.  In the diagram with one more component without crossings, the enhanced state
obtained from `y` by labelling the new component with `ℓ` has the label `ℓ` at the new component,
whose index is the last one. -/
theorem labelAt_addLoop_last (y : EnhancedState D) (ℓ : Bool) :
    (y.addLoop ℓ).labelAt (Sum.inr (Fin.last D.loops)) = ℓ :=
  EnhancedState.loopLabel_addLoop y ℓ

/-- Property.  Labelling a new component does not change the labels at the old components. -/
theorem labelAt_addLoop_castSucc (y : EnhancedState D) (ℓ : Bool) (l : Fin D.loops) :
    (y.addLoop ℓ).labelAt (Sum.inr l.castSucc) = y.labelAt (Sum.inr l) :=
  Fin.lastCases_castSucc (motive := fun _ => Bool) l

/-- Property.  Labelling a new component does not change the labels at the darts. -/
theorem labelAt_addLoop_inl (y : EnhancedState D) (ℓ : Bool) (u : D.Dart) :
    (y.addLoop ℓ).labelAt (Sum.inl u) = y.labelAt (Sum.inl u) :=
  (EnhancedState.removeLoop_label_dartCircle (y.addLoop ℓ) u).symm.trans
    (((EnhancedState.eq_iff_label _ _).1 (EnhancedState.removeLoop_addLoop y ℓ)).2.1 u)

/-- Property.  The Khovanov differential changes the smoothing of one crossing and keeps the
labels away from it: if the coefficient of `T` in the differential of `S` is not zero, then for
some crossing `c` the state of `T` is the state of `S` with `c` changed from the 0-smoothing to
the 1-smoothing, the labels at the components without crossings are those of `S`, and so are the
labels at the darts that do not lie on the circles of `S` through `c`. -/
theorem labelAt_of_incidence_ne_zero {S T : EnhancedState D} (h : incidence D S T ≠ 0) :
    ∃ c : D.Crossing, S.state c = false ∧ T.state = Function.update S.state c true ∧
      (∀ l : Fin D.loops, T.labelAt (Sum.inr l) = S.labelAt (Sum.inr l)) ∧
      ∀ d : D.Dart, D.dartCircle S.state d ≠ D.dartCircle S.state (c, 0) →
        D.dartCircle S.state d ≠ D.dartCircle S.state (c, 2) →
        T.labelAt (Sum.inl d) = S.labelAt (Sum.inl d) := by
  unfold incidence cubeIncidence at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc' : edgeIncidence mulCoeff comulCoeff D c S T ≠ 0 := right_ne_zero_of_mul hc
  unfold edgeIncidence at hc'
  by_cases hcond : S.state c = false ∧ T.state = Function.update S.state c true ∧
      (∀ d : D.Dart, D.dartCircle S.state d ≠ D.dartCircle S.state (c, 0) →
        D.dartCircle S.state d ≠ D.dartCircle S.state (c, 2) →
        T.label (D.dartCircle T.state d) = S.label (D.dartCircle S.state d)) ∧
      ∀ l : Fin D.loops,
        T.label (D.loopCircle T.state l) = S.label (D.loopCircle S.state l)
  · exact ⟨c, hcond.1, hcond.2.1, hcond.2.2.2, hcond.2.2.1⟩
  · rw [if_neg hcond] at hc'
    exact absurd rfl hc'

/-- Property.  The map that labels by `ℓ` the circle through the dart `w` that a crossing splits
off has its image in the chains over the enhanced states with the label `ℓ` at `w`: the subspace
in which the special circle is always marked by the same element. -/
theorem labelAt_of_splitOff_ne_zero {R : Type*} [CommRing R] (c : D.Crossing) (w : D.Dart)
    (ℓ : Bool) (f : EnhancedState D → R) (S : EnhancedState D)
    (h : splitOff R D c w ℓ f S ≠ 0) : S.labelAt (Sum.inl w) = ℓ := by
  have h' : ∑ T, f T * (if IsSplitOff D c w ℓ T S then (1 : R) else 0) ≠ 0 := h
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  by_cases hTS : IsSplitOff D c w ℓ T S
  · exact hTS.2.2.2.1
  · rw [if_neg hTS, mul_zero] at hT
    exact absurd rfl hT

end LabelAtSanity

end KhovanovB

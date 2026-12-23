/-
Enhanced states of a code as generators of the Khovanov bracket of an unoriented diagram.
-/
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Khovanov.Basic
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Khovanov.BurnsideBridge
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology

/-!
# Enhanced states and generators of the bracket

The circles of a state of the code `Diagram.PD.ofUnoriented E h` are those of the diagram `E` in
the set of crossings of the state, and so the enhanced states are the generators of the bracket of
`E`. The label `1` is `false` and the label `x` is `true`.

* `Diagram.PD.circleEquivOfUnoriented`: the circles.
* `KhovanovB.generatorEquiv`: the generators.
* `KhovanovB.bracketDegree_generatorEquiv`: the degrees agree.
* `KhovanovB.edgeCoeff_generatorEquiv`: the entries of the edge maps agree.
* `KhovanovB.bracketDifferential_generatorEquiv_ne_zero_iff`: along an edge of the cube the two
  differentials join the same generators.
-/

open Canon.LinkHomology

namespace Diagram.PD

variable (E : Canon.UnorientedDiagram) (h : E.IsPlanar)

/-- Two darts of the code are on one circle of a state exactly when the slots are. -/
theorem dartCircle_ofUnoriented_eq_iff (s : (ofUnoriented E h).State)
    (x y : (ofUnoriented E h).Dart) :
    (ofUnoriented E h).dartCircle s x = (ofUnoriented E h).dartCircle s y ↔
      E.circleThrough (trueSet s) x = E.circleThrough (trueSet s) y :=
  ((ofUnoriented E h).dartCircle_eq_iff_circleSetoid s x y).trans <|
    (mem_closureUnder_smoothPartner_iff E h s x y).symm.trans <|
      (Canon.mem_closureUnder_iff E.edge.injective
        (E.smoothPartner_involutive (trueSet s)).injective).trans
          (E.circleThrough_eq_iff (trueSet s)).symm

/-- The circle of the diagram that a circle of the code is. -/
def circleToUnoriented (s : (ofUnoriented E h).State) :
    (ofUnoriented E h).Circle s → E.Circle (trueSet s) :=
  Sum.elim (fun d => E.circleThrough (trueSet s) d.1) Sum.inr

/-- The circle through a dart goes to the circle through the slot. -/
theorem circleToUnoriented_dartCircle (s : (ofUnoriented E h).State)
    (x : (ofUnoriented E h).Dart) :
    circleToUnoriented E h s ((ofUnoriented E h).dartCircle s x) =
      E.circleThrough (trueSet s) x :=
  (dartCircle_ofUnoriented_eq_iff E h s _ x).1
    (((ofUnoriented E h).dartCircle_eq_iff_circleSetoid s _ x).2
      (Setoid.symm' _ ((ofUnoriented E h).circleSetoid_circleRoot s x)))

/-- The circles of the code and of the diagram correspond. -/
theorem bijective_circleToUnoriented (s : (ofUnoriented E h).State) :
    Function.Bijective (circleToUnoriented E h s) := by
  constructor
  · intro C C' hC
    rcases (ofUnoriented E h).exists_eq_dartCircle_or_eq_loopCircle s C with
      ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases (ofUnoriented E h).exists_eq_dartCircle_or_eq_loopCircle s C' with
        ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [circleToUnoriented_dartCircle, circleToUnoriented_dartCircle] at hC
      exact (dartCircle_ofUnoriented_eq_iff E h s x y).2 hC
    · rw [circleToUnoriented_dartCircle] at hC
      exact absurd hC Sum.inl_ne_inr
    · rw [circleToUnoriented_dartCircle] at hC
      exact absurd hC Sum.inr_ne_inl
    · exact congrArg _ (Sum.inr.inj hC)
  · intro C
    obtain ⟨x | i, rfl⟩ := E.circleOf_surjective (trueSet s) C
    · exact ⟨_, circleToUnoriented_dartCircle E h s x⟩
    · exact ⟨(ofUnoriented E h).loopCircle s i, rfl⟩

/-- **The circles of a state**, on the code and on the diagram. -/
noncomputable def circleEquivOfUnoriented (s : (ofUnoriented E h).State) :
    (ofUnoriented E h).Circle s ≃ E.Circle (trueSet s) :=
  Equiv.ofBijective _ (bijective_circleToUnoriented E h s)

/-- The circle through a slot is that through the dart. -/
theorem circleEquivOfUnoriented_symm_circleThrough (s : (ofUnoriented E h).State)
    (x : Fin E.numCrossings × Fin 4) :
    (circleEquivOfUnoriented E h s).symm (E.circleThrough (trueSet s) x) =
      (ofUnoriented E h).dartCircle s x :=
  (Equiv.symm_apply_eq _).2 (circleToUnoriented_dartCircle E h s x).symm

/-- A free circle is the loop of the same number. -/
theorem circleEquivOfUnoriented_symm_inr (s : (ofUnoriented E h).State)
    (i : Fin E.numFreeCircles) :
    (circleEquivOfUnoriented E h s).symm (.inr i) = (ofUnoriented E h).loopCircle s i :=
  (Equiv.symm_apply_eq _).2 rfl

/-- The set of second smoothings determines the state. -/
theorem trueSet_injective {n : ℕ} : Function.Injective (trueSet (n := n)) := fun s t hst =>
  funext fun c => Bool.eq_iff_iff.2 (by simpa [trueSet] using Finset.ext_iff.1 hst c)

/-- A second smoothing more is one crossing more in the set. -/
theorem trueSet_update {n : ℕ} (s : Fin n → Bool) (c : Fin n) :
    trueSet (Function.update s c true) = insert c (trueSet s) := by
  ext d
  rcases eq_or_ne d c with rfl | hd <;> simp [trueSet, *]

end Diagram.PD

namespace KhovanovB

open Diagram Diagram.PD

/-- A label of the library as a label of the other one. -/
def labelEquiv : Bool ≃ KhovanovLabel where
  toFun b := bif b then .x else .one
  invFun l := decide (l = .x)
  left_inv b := by cases b <;> rfl
  right_inv l := by cases l <;> rfl

/-- The multiplications agree. -/
theorem frobeniusMul_labelEquiv (a b c : Bool) :
    frobeniusMul (0 : ℤ) 0 (labelEquiv a) (labelEquiv b) (labelEquiv c) = mulCoeff a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The comultiplications agree. -/
theorem frobeniusComul_labelEquiv (a b c : Bool) :
    frobeniusComul (0 : ℤ) 0 (labelEquiv a) (labelEquiv b) (labelEquiv c) = comulCoeff a b c := by
  cases a <;> cases b <;> cases c <;> rfl

variable (E : Canon.UnorientedDiagram) (h : E.IsPlanar)

/-- The generator of the bracket that an enhanced state of the code is. -/
noncomputable def toGenerator (x : EnhancedState (ofUnoriented E h)) : KhovanovGenerator E :=
  ⟨trueSet x.state,
    fun C => labelEquiv (x.label ((circleEquivOfUnoriented E h x.state).symm C))⟩

/-- Generators and enhanced states correspond. -/
theorem bijective_toGenerator : Function.Bijective (toGenerator E h) := by
  constructor
  · rintro ⟨s, l⟩ ⟨t, m⟩ hst
    obtain rfl : s = t := trueSet_injective (congrArg KhovanovGenerator.state hst)
    simp only [toGenerator, KhovanovGenerator.mk.injEq, heq_eq_eq, true_and] at hst
    refine congrArg (EnhancedState.mk s) (funext fun C => labelEquiv.injective ?_)
    simpa using congrFun hst (circleEquivOfUnoriented E h s C)
  · rintro ⟨B, l⟩
    obtain ⟨s, rfl⟩ : ∃ s : (ofUnoriented E h).State, trueSet s = B :=
      ⟨_, trueSet_decide_mem B⟩
    refine ⟨⟨s, fun C => labelEquiv.symm (l (circleEquivOfUnoriented E h s C))⟩, ?_⟩
    exact congrArg (KhovanovGenerator.mk (trueSet s)) (funext fun C =>
      (labelEquiv.apply_symm_apply _).trans
        (congrArg l ((circleEquivOfUnoriented E h s).apply_symm_apply C)))

/-- **The enhanced states of the code are the generators of the bracket.** -/
noncomputable def generatorEquiv : EnhancedState (ofUnoriented E h) ≃ KhovanovGenerator E :=
  Equiv.ofBijective _ (bijective_toGenerator E h)

/-- The state of the generator of an enhanced state. -/
theorem state_generatorEquiv (x : EnhancedState (ofUnoriented E h)) :
    (generatorEquiv E h x).state = trueSet x.state :=
  rfl

/-- The label at a slot. -/
theorem label_generatorEquiv (x : EnhancedState (ofUnoriented E h))
    (d : Fin E.numCrossings × Fin 4) :
    (generatorEquiv E h x).label (E.circleThrough (generatorEquiv E h x).state d) =
      labelEquiv (x.label ((ofUnoriented E h).dartCircle x.state d)) :=
  congrArg (fun C => labelEquiv (x.label C))
    (circleEquivOfUnoriented_symm_circleThrough E h x.state d)

/-- The label at a free circle. -/
theorem label_generatorEquiv_inr (x : EnhancedState (ofUnoriented E h))
    (i : Fin E.numFreeCircles) :
    (generatorEquiv E h x).label (.inr i) =
      labelEquiv (x.label ((ofUnoriented E h).loopCircle x.state i)) :=
  congrArg (fun C => labelEquiv (x.label C)) (circleEquivOfUnoriented_symm_inr E h x.state i)

/-- **The degrees agree.** -/
theorem bracketDegree_generatorEquiv (x : EnhancedState (ofUnoriented E h)) :
    (generatorEquiv E h x).bracketDegree = x.qDegree := by
  have hdeg : ∀ b : Bool, (labelEquiv b).degree =
      (if b = false then (1 : ℤ) else 0) - if b = true then (1 : ℤ) else 0 := by
    intro b
    cases b <;> rfl
  have hsum : (∑ C, ((generatorEquiv E h x).label C).degree) =
      ((Finset.univ.filter fun C => x.label C = false).card : ℤ) -
        (Finset.univ.filter fun C => x.label C = true).card := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_sub_distrib, ← hdeg]
    exact (Equiv.sum_comp (circleEquivOfUnoriented E h x.state).symm
      fun C => (labelEquiv (x.label C)).degree)
  rw [KhovanovGenerator.bracketDegree, hsum]
  rfl

/-- **The entries of the edge maps agree.** -/
theorem edgeCoeff_generatorEquiv {c : Fin E.numCrossings}
    {x y : EnhancedState (ofUnoriented E h)} (hc : x.state c = false)
    (hy : y.state = Function.update x.state c true) :
    KhovanovGenerator.edgeCoeff (0 : ℤ) 0 c (generatorEquiv E h x) (generatorEquiv E h y) =
      edgeIncidence mulCoeff comulCoeff (ofUnoriented E h) c x y := by
  have hag : KhovanovGenerator.AgreeAwayFrom c (generatorEquiv E h x) (generatorEquiv E h y) ↔
      (∀ d,
        (ofUnoriented E h).dartCircle x.state d ≠ (ofUnoriented E h).dartCircle x.state (c, 0) →
        (ofUnoriented E h).dartCircle x.state d ≠ (ofUnoriented E h).dartCircle x.state (c, 2) →
        y.label ((ofUnoriented E h).dartCircle y.state d) =
          x.label ((ofUnoriented E h).dartCircle x.state d)) ∧
      ∀ l, y.label ((ofUnoriented E h).loopCircle y.state l) =
        x.label ((ofUnoriented E h).loopCircle x.state l) := by
    refine and_congr (forall_congr' fun d => ?_) (forall_congr' fun i => ?_)
    · rw [label_generatorEquiv, label_generatorEquiv, labelEquiv.injective.eq_iff,
        state_generatorEquiv]
      exact imp_congr (not_congr (dartCircle_ofUnoriented_eq_iff E h x.state d (c, 0)).symm)
        (imp_congr (not_congr (dartCircle_ofUnoriented_eq_iff E h x.state d (c, 2)).symm) eq_comm)
    · rw [label_generatorEquiv_inr, label_generatorEquiv_inr, labelEquiv.injective.eq_iff]
      exact eq_comm
  have hms : (ofUnoriented E h).dartCircle x.state (c, 0) ≠
        (ofUnoriented E h).dartCircle x.state (c, 2) →
      (ofUnoriented E h).dartCircle y.state (c, 0) =
        (ofUnoriented E h).dartCircle y.state (c, 2) := fun hne => by
    rcases (ofUnoriented E h).isPlanar.circleOf_merge_or_split x.state c hc with hm | hm
    · rw [hy]; exact hm.2.1
    · exact absurd hm.1 hne
  have hx02 : E.circleThrough (generatorEquiv E h x).state (c, 0) =
      E.circleThrough (generatorEquiv E h x).state (c, 2) ↔
      (ofUnoriented E h).dartCircle x.state (c, 0) =
        (ofUnoriented E h).dartCircle x.state (c, 2) :=
    (dartCircle_ofUnoriented_eq_iff E h x.state (c, 0) (c, 2)).symm
  have hy02 : E.circleThrough (generatorEquiv E h y).state (c, 0) =
      E.circleThrough (generatorEquiv E h y).state (c, 2) ↔
      (ofUnoriented E h).dartCircle y.state (c, 0) =
        (ofUnoriented E h).dartCircle y.state (c, 2) :=
    (dartCircle_ofUnoriented_eq_iff E h y.state (c, 0) (c, 2)).symm
  unfold KhovanovGenerator.edgeCoeff edgeIncidence
  dsimp only
  by_cases hA : KhovanovGenerator.AgreeAwayFrom c (generatorEquiv E h x) (generatorEquiv E h y)
  · rw [if_pos hA, label_generatorEquiv, label_generatorEquiv, label_generatorEquiv,
      label_generatorEquiv]
    refine Eq.trans ?_ (if_pos ⟨hc, hy, hag.1 hA⟩).symm
    by_cases h0 : E.circleThrough (generatorEquiv E h x).state (c, 0) =
        E.circleThrough (generatorEquiv E h x).state (c, 2)
    · refine (if_neg (not_not.2 h0)).trans (Eq.trans ?_ (if_neg fun H => H.1 (hx02.1 h0)).symm)
      by_cases h1 : E.circleThrough (generatorEquiv E h y).state (c, 0) =
          E.circleThrough (generatorEquiv E h y).state (c, 2)
      · exact (if_neg (not_not.2 h1)).trans (if_neg fun H => H.2 (hy02.1 h1)).symm
      · exact (if_pos h1).trans ((frobeniusComul_labelEquiv _ _ _).trans
          (if_pos ⟨hx02.1 h0, mt hy02.2 h1⟩).symm)
    · exact (if_pos h0).trans ((frobeniusMul_labelEquiv _ _ _).trans
        (if_pos ⟨mt hx02.2 h0, hms (mt hx02.2 h0)⟩).symm)
  · exact (if_neg hA).trans (if_neg fun H => hA (hag.2 H.2.2)).symm

/-- **Along an edge of the cube the two differentials join the same generators.** -/
theorem bracketDifferential_generatorEquiv_ne_zero_iff {c : Fin E.numCrossings}
    {x y : EnhancedState (ofUnoriented E h)} (hc : x.state c = false)
    (hy : y.state = Function.update x.state c true) :
    bracketDifferential ℤ E 0 0 (Pi.single (generatorEquiv E h x) 1) (generatorEquiv E h y) ≠ 0
      ↔
      differentialCoeff (ofUnoriented E h) y x ≠ 0 := by
  have mem : ∀ {n : ℕ} (s : Fin n → Bool) (d : Fin n), d ∈ trueSet s ↔ s d = true :=
    fun s d => by
    simp [trueSet]
  have ha : c ∉ (generatorEquiv E h x).state := fun hm =>
    Bool.false_ne_true (hc.symm.trans ((mem _ c).1 hm))
  have hk : (generatorEquiv E h y).state = insert c (generatorEquiv E h x).state := by
    rw [state_generatorEquiv, state_generatorEquiv, hy]
    exact trueSet_update _ _
  rw [bracketDifferential_single, differentialCoeff_of_insert ha hk,
    edgeCoeff_generatorEquiv E h hc hy]
  obtain ⟨s, l⟩ := x
  obtain ⟨t, m⟩ := y
  obtain rfl : t = Function.update s c true := hy
  rw [differentialCoeff, BurnsideBridge.incidence_update s c hc l m, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (by decide)), mul_ne_zero_iff]
  exact (and_iff_right (BurnsideBridge.edgeSign_ne_zero _ _)).symm

end KhovanovB

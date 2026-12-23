/-
The closed strands of a cable are the copies of the components.
-/
import Canon.Lemmas.Diagram.CableFamilyDarts
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.StateCircles.CurvesAvoiding

/-!
# The closed strands of a cable with any numbers of copies

In the cable of an oriented code with any numbers of copies of the components, two darts lie on
one closed strand exactly when they run beside one component on the copy with the same number
(`Diagram.PD.circleSetoid_cable_iff`).  Hence every component with a kept crossing gives as many
closed strands as it has copies (`Diagram.PD.curvesAvoiding_cable`), and together with the
components without crossings there are as many as copies in all
(`Diagram.PD.numCircles_cable_add_loops`).

Along a strand the darts are visited in the order of `Diagram.PD.PassesTo`: within a grid the
number of crossings to the side grows by one at every step (`Diagram.PD.passesTo_of_le`).
-/

namespace Diagram

namespace PD

open StateCircles

/-! ### Following a strand outside a set of darts -/

/-- Following the strand that arrives at the dart `y` across crossings and along arcs, one comes
to the dart `w` and meets no dart of `S` before it. -/
def PassesTo (E : PD) (S : Set E.Dart) (y w : E.Dart) : Prop :=
  ∃ n : ℕ, w = (fun z => E.edge (E.opp z))^[n] y ∧
    ∀ i < n, (fun z => E.edge (E.opp z))^[i] y ∉ S

namespace PassesTo

variable {E : PD} {S : Set E.Dart} {y z w : E.Dart}

/-- Every dart passes to itself. -/
theorem refl (E : PD) (S : Set E.Dart) (y : E.Dart) : E.PassesTo S y y :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Passing is transitive. -/
theorem trans (h : E.PassesTo S y z) (h' : E.PassesTo S z w) : E.PassesTo S y w := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  refine ⟨b + a, (Function.iterate_add_apply _ b a y).symm, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i a with hia | hia
  · exact ha i hia
  · have := hb (i - a) (by omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hia] at this

/-- A passage may start with one more step through a dart outside the stop set. -/
theorem cons (hy : y ∉ S) (h : E.PassesTo S (E.edge (E.opp y)) w) : E.PassesTo S y w :=
  trans ⟨1, rfl, fun i hi => by obtain rfl : i = 0 := by omega
                                exact hy⟩ h

/-- Darts joined by following a strand lie on one closed strand. -/
theorem rel (h : E.PassesTo S y w) : StateCircles.circleSetoid E.edge E.opp y w := by
  obtain ⟨n, rfl, -⟩ := h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_apply_right E.edge E.opp _)
      (circleSetoid_apply_left E.edge E.opp _))

/-- Following a strand from the far end of an arc, written with the steps of the strands. -/
theorem exists_iterate (h : E.PassesTo S (E.edge z) w) :
    ∃ n : ℕ, w = E.edge ((fun y => E.opp (E.edge y))^[n] z) ∧
      ∀ i < n, E.edge ((fun y => E.opp (E.edge y))^[i] z) ∉ S := by
  have key : ∀ i, E.edge ((fun y => E.opp (E.edge y))^[i] z) =
      (fun y => E.edge (E.opp y))^[i] (E.edge z) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  obtain ⟨n, hn, hlt⟩ := h
  exact ⟨n, hn.trans (key n).symm, fun i hi => (key i).symm ▸ hlt i hi⟩

end PassesTo

/-! ### The darts of the cable along a strand -/

variable (P : PD) (j : P.Component → ℕ) (o : P.Orientation)

/-- A dart of the cable runs beside a crossing kept in the cable. -/
theorem inCable_cableCoord (x : (P.cable j).Dart) : P.InCable j (P.cableCoord j x).1.1 :=
  (P.cableTriple_valid j x.1).inCable

/-- The component of a dart beside which the far end of an arc of the cable runs. -/
theorem componentOf_cableCoord_edge (x : (P.cable j).Dart) :
    P.componentOf (P.cableCoord j ((P.cable j).edge x)).1 =
      P.componentOf (P.cableCoord j x).1 := by
  by_cases hs : (P.cableCoord j x).2.2 = 0
  · rw [P.cableCoord_edge_of_eq_zero j x hs]
    obtain ⟨t, -, -, -, hn⟩ := P.nextInCable_spec j _ (P.inCable_cableCoord j x)
    rw [hn, componentOf_edge]
    have hit : ∀ k d, P.componentOf (P.strandStep^[k] d) = P.componentOf d := fun k d => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', strandStep, componentOf_opp, componentOf_edge, ih]
    exact hit t _
  · rw [P.cableCoord_edge_of_ne_zero j x hs, componentOf_opp]

/-- The step along a strand inside a grid. -/
theorem cableCoord_edge_opp_of_lt {y : (P.cable j).Dart}
    (h : (P.cableCoord j y).2.2 + 1 < P.strandMult j (P.rot (P.cableCoord j y).1)) :
    (P.cableCoord j ((P.cable j).edge ((P.cable j).opp y))).1 = (P.cableCoord j y).1 ∧
      (P.cableCoord j ((P.cable j).edge ((P.cable j).opp y))).2.2 =
        (P.cableCoord j y).2.2 + 1 := by
  have h2 : P.strandMult j (P.rot (P.opp (P.cableCoord j y).1)) =
      P.strandMult j (P.rot (P.cableCoord j y).1) := by
    rw [show P.rot (P.opp (P.cableCoord j y).1) = P.opp (P.rot (P.cableCoord j y).1) from
      Prod.ext rfl (add_right_comm (P.cableCoord j y).1.2 2 1), P.strandMult_opp]
  have e := P.cableCoord_opp j y
  have hne : (P.cableCoord j ((P.cable j).opp y)).2.2 ≠ 0 := by
    rw [e]
    dsimp only
    omega
  rw [P.cableCoord_edge_of_ne_zero j _ hne, strandMult_smooth, e, P.opp_opp]
  refine ⟨rfl, ?_⟩
  dsimp only
  omega

/-- The step along a strand out of a grid. -/
theorem cableCoord_edge_opp_of_eq {y : (P.cable j).Dart}
    (h : (P.cableCoord j y).2.2 + 1 = P.strandMult j (P.rot (P.cableCoord j y).1)) :
    (P.cableCoord j ((P.cable j).edge ((P.cable j).opp y))).1 =
        P.nextInCable j (P.opp (P.cableCoord j y).1) ∧
      (P.cableCoord j ((P.cable j).edge ((P.cable j).opp y))).2.2 = 0 := by
  have e := P.cableCoord_opp j y
  have hne : (P.cableCoord j ((P.cable j).opp y)).2.2 = 0 := by
    rw [e]
    dsimp only
    omega
  rw [P.cableCoord_edge_of_eq_zero j _ hne, e]
  exact ⟨rfl, rfl⟩

variable {P j}

/-- The number of the copy stays the same along a strand. -/
theorem cableIdx_edge_opp (y : (P.cable j).Dart) :
    P.cableIdx j o ((P.cable j).edge ((P.cable j).opp y)) = P.cableIdx j o y := by
  rw [cableIdx_edge, cableIdx_opp]

/-- A dart of the cable is determined by the dart beside which it runs, the number of its copy
and the number of crossings between it and the side of its grid. -/
theorem cableIdx_ext_depth {x y : (P.cable j).Dart}
    (h1 : (P.cableCoord j x).1 = (P.cableCoord j y).1)
    (h2 : P.cableIdx j o x = P.cableIdx j o y)
    (h3 : (P.cableCoord j x).2.2 = (P.cableCoord j y).2.2) : x = y :=
  cableIdx_ext o h1 h2 (by rw [cableIdx_rot, cableIdx_rot, h1, h3])

variable (P j) in
/-- All numbers of copies and of crossings to the side occur. -/
theorem exists_cableIdx_depth_eq (d : P.Dart) {i s : ℕ} (hi : i < P.strandMult j d)
    (hs : s < P.strandMult j (P.rot d)) :
    ∃ x : (P.cable j).Dart,
      (P.cableCoord j x).1 = d ∧ P.cableIdx j o x = i ∧ (P.cableCoord j x).2.2 = s := by
  obtain ⟨x, hx1, hx2, hx3⟩ := P.exists_cableIdx_eq j o d hi
    (j := if o.out (P.rot d) then s else P.strandMult j (P.rot d) - 1 - s)
    (by split_ifs <;> omega)
  refine ⟨x, hx1, hx2, ?_⟩
  have hlt := (P.cableCoord_lt j x).2
  rw [cableIdx_rot, hx1] at hx3
  rw [hx1] at hlt
  revert hx3
  split_ifs <;> omega

/-- **Along a strand inside a grid.**  From a dart one passes to every dart on the same copy
beside the same dart and farther from the side. -/
theorem passesTo_of_le {S : Set (P.cable j).Dart} {y w : (P.cable j).Dart}
    (h1 : (P.cableCoord j y).1 = (P.cableCoord j w).1)
    (h2 : P.cableIdx j o y = P.cableIdx j o w)
    (h3 : (P.cableCoord j y).2.2 ≤ (P.cableCoord j w).2.2)
    (hS : ∀ z, (P.cableCoord j z).1 = (P.cableCoord j y).1 →
      P.cableIdx j o z = P.cableIdx j o y → (P.cableCoord j z).2.2 < (P.cableCoord j w).2.2 →
      (P.cableCoord j y).2.2 ≤ (P.cableCoord j z).2.2 → z ∉ S) :
    (P.cable j).PassesTo S y w := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
  induction k generalizing y with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [cableIdx_ext_depth o h1 h2 hk.symm]
    exact PassesTo.refl _ _ _
  | succ k ih =>
    have hlt : (P.cableCoord j y).2.2 < (P.cableCoord j w).2.2 := by omega
    obtain ⟨e1, e2⟩ := P.cableCoord_edge_opp_of_lt j (y := y) (by
      have := (P.cableCoord_lt j w).2
      rw [← h1] at this
      omega)
    refine PassesTo.cons (hS y rfl rfl hlt le_rfl) (ih (e1.trans h1)
      ((cableIdx_edge_opp o y).trans h2) (e2 ▸ hlt) (fun z hz1 hz2 hz3 hz4 => ?_) (by omega))
    exact hS z (hz1.trans e1) (hz2.trans (cableIdx_edge_opp o y)) hz3 (by omega)

/-- Two darts on one copy beside one dart lie on one closed strand. -/
theorem circleSetoid_cable_of_eq {x y : (P.cable j).Dart}
    (h1 : (P.cableCoord j x).1 = (P.cableCoord j y).1)
    (h2 : P.cableIdx j o x = P.cableIdx j o y) :
    StateCircles.circleSetoid (P.cable j).edge (P.cable j).opp x y := by
  rcases le_total (P.cableCoord j x).2.2 (P.cableCoord j y).2.2 with h | h
  · exact (passesTo_of_le o (S := ∅) h1 h2 h fun _ _ _ _ _ => Set.notMem_empty _).rel
  · exact Setoid.symm' _
      (passesTo_of_le o (S := ∅) h1.symm h2.symm h fun _ _ _ _ _ => Set.notMem_empty _).rel

/-- **The closed strands of a cable.**  Two darts of the cable lie on one closed strand exactly
when they run beside one component on the copy with the same number. -/
theorem circleSetoid_cable_iff (x y : (P.cable j).Dart) :
    StateCircles.circleSetoid (P.cable j).edge (P.cable j).opp x y ↔
      P.componentOf (P.cableCoord j x).1 = P.componentOf (P.cableCoord j y).1 ∧
        P.cableIdx j o x = P.cableIdx j o y := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨(P.componentOf_cableCoord_edge j u).symm, (cableIdx_edge P j o u).symm⟩
      · exact ⟨by rw [cableCoord_opp, componentOf_opp], (cableIdx_opp P j o u).symm⟩
    | refl u => exact ⟨rfl, rfl⟩
    | symm u v _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans u v w _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  rintro ⟨hcomp, hidx⟩
  -- along the strand of the diagram from one kept crossing to another
  have key : ∀ (n : ℕ) (u v : (P.cable j).Dart),
      (P.cableCoord j v).1 = P.edge (P.strandStep^[n] (P.cableCoord j u).1) →
      P.cableIdx j o u = P.cableIdx j o v →
      StateCircles.circleSetoid (P.cable j).edge (P.cable j).opp u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro u v hv huv
    set d := (P.cableCoord j u).1 with hd
    obtain ⟨u0, hu1, hu2, hu3⟩ := P.exists_cableIdx_depth_eq j o d (P.cableIdx_lt j o u)
      (Nat.zero_lt_of_lt (P.cableCoord_lt j u).2)
    have h0 := circleSetoid_cable_of_eq o hu1.symm hu2.symm
    set u1 := (P.cable j).edge u0 with hu1def
    have hu11 : (P.cableCoord j u1).1 = P.nextInCable j d := by
      rw [hu1def, P.cableCoord_edge_of_eq_zero j u0 hu3, hu1]
    have hu12 : P.cableIdx j o u1 = P.cableIdx j o u := by
      rw [hu1def, cableIdx_edge, hu2]
    have h01 : StateCircles.circleSetoid (P.cable j).edge (P.cable j).opp u u1 :=
      Setoid.trans' _ h0 (circleSetoid_apply_left _ _ u0)
    obtain ⟨t, -, hmin, -, ht⟩ := P.nextInCable_spec j d (P.inCable_cableCoord j u)
    have hkept : P.InCable j (P.edge (P.strandStep^[n] d)).1 := hv ▸ P.inCable_cableCoord j v
    rcases lt_trichotomy n t with hnt | rfl | hnt
    · exact absurd hkept (hmin n hnt)
    · exact Setoid.trans' _ h01
        (circleSetoid_cable_of_eq o (hu11.trans (ht.trans hv.symm)) (hu12.trans huv))
    · refine Setoid.trans' _ h01 (Setoid.trans' _
        (circleSetoid_apply_right (P.cable j).edge (P.cable j).opp u1)
        (ih (n - (t + 1)) (by omega) _ v ?_ (by rw [cableIdx_opp, hu12, huv])))
      rw [cableCoord_opp, hu11, ht, hv]
      show _ = P.edge (P.strandStep^[n - (t + 1)] (P.strandStep (P.strandStep^[t] d)))
      rw [← Function.iterate_succ_apply' P.strandStep t d, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hnt]
  have hcyc : ∀ d e : P.Dart, (P.oppPerm * P.edgePerm).SameCycle d e →
      ∃ n, e = P.strandStep^[n] d := by
    intro d e h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n, ?_⟩
    rw [← hn, Equiv.Perm.coe_pow]
    rfl
  rcases (P.componentOf_eq_iff_sameCycle _ _).1 hcomp with h | h
  · obtain ⟨n, hn⟩ := hcyc _ _ h
    rcases n with _ | n
    · exact circleSetoid_cable_of_eq o hn.symm hidx
    · refine Setoid.trans' _ (key n x ((P.cable j).opp y) ?_ (by rw [cableIdx_opp, hidx]))
        (Setoid.symm' _ (circleSetoid_apply_right (P.cable j).edge (P.cable j).opp y))
      rw [cableCoord_opp, hn, Function.iterate_succ_apply']
      exact P.opp_opp _
  · obtain ⟨n, hn⟩ := hcyc _ _ h
    exact key n x y (by rw [← hn, P.edge_edge]) hidx

/-! ### Counting the closed strands -/

variable (P j) in
open Classical in
/-- **The copies that avoid chosen copies.**  For chosen copies `T i` of every component the
closed strands of the cable that avoid them are the copies that are not chosen, of the components
with a crossing kept in the cable. -/
theorem curvesAvoiding_cable (T : P.Component → Finset ℕ)
    (hT : ∀ i, T i ⊆ Finset.range (j i)) :
    curvesAvoiding (P.cable j).edge (P.cable j).opp
        {x | P.cableIdx j o x ∈ T (P.componentOf (P.cableCoord j x).1)} =
      ∑ i, if ∀ d : P.Dart, P.componentOf d = i → ¬ P.InCable j d.1 then 0
        else j i - (T i).card := by
  set K : Finset (Σ _ : P.Component, ℕ) := (Finset.univ.filter fun i =>
    ¬ ∀ d : P.Dart, P.componentOf d = i → ¬ P.InCable j d.1).sigma
      fun i => Finset.range (j i) \ T i with hK
  have hcard : K.card = ∑ i, if ∀ d : P.Dart, P.componentOf d = i → ¬ P.InCable j d.1 then 0
      else j i - (T i).card := by
    rw [hK, Finset.card_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_not, Finset.card_sdiff_of_subset (hT i), Finset.card_range]
  rw [← hcard, curvesAvoiding_eq_card_comap, ← Nat.card_eq_finsetCard]
  set S : Set (P.cable j).Dart :=
    {x | P.cableIdx j o x ∈ T (P.componentOf (P.cableCoord j x).1)} with hS
  set X := {x // ∀ y : S, ¬ StateCircles.circleSetoid (P.cable j).edge (P.cable j).opp x y} with hX
  have hmem : ∀ x : X, (⟨P.componentOf (P.cableCoord j x.1).1, P.cableIdx j o x.1⟩ :
      Σ _ : P.Component, ℕ) ∈ K := fun x => by
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h =>
      h _ rfl (P.inCable_cableCoord j x.1)⟩, Finset.mem_sdiff.2
      ⟨Finset.mem_range.2 (P.cableIdx_lt j o x.1), fun h => ?_⟩⟩
    exact x.2 ⟨x.1, h⟩ (Setoid.refl' _ _)
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun x : X => (⟨_, hmem x⟩ : K))
    fun x y hxy => ?_) ⟨?_, ?_⟩)
  · have h := (circleSetoid_cable_iff o x.1 y.1).1 hxy
    exact Subtype.ext (Sigma.ext h.1 (heq_of_eq h.2))
  · intro p q
    refine Quotient.inductionOn₂ p q fun x y hxy => ?_
    have h := Sigma.mk.inj_iff.1 (congrArg Subtype.val hxy)
    exact Quotient.sound ((circleSetoid_cable_iff o x.1 y.1).2 ⟨h.1, eq_of_heq h.2⟩)
  · rintro ⟨⟨i, k⟩, hik⟩
    obtain ⟨hi, hk⟩ := Finset.mem_sigma.1 hik
    obtain ⟨hk, hkT⟩ := Finset.mem_sdiff.1 hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hi
    obtain ⟨d, rfl, hd⟩ := hi
    have hpos : 0 < P.strandMult j (P.rot d) := by
      have hall : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
      obtain ⟨c, a⟩ := d
      rcases hall (a + 1) with e | e | e | e <;> unfold rot <;> rw [e]
      · exact hd.1
      · exact hd.2
      · rw [P.strandMult_two]; exact hd.1
      · rw [P.strandMult_three]; exact hd.2
    obtain ⟨x, hx1, hx2, -⟩ := P.exists_cableIdx_depth_eq j o d (Finset.mem_range.1 hk) hpos
    refine ⟨Quotient.mk _ ⟨x, fun y hy => ?_⟩, Subtype.ext (Sigma.ext ?_ ?_)⟩
    · obtain ⟨h1, h2⟩ := (circleSetoid_cable_iff o x y.1).1 hy
      have : P.cableIdx j o y.1 ∈ T (P.componentOf (P.cableCoord j y.1).1) := y.2
      rw [← h1, ← h2, hx1, hx2] at this
      exact hkT this
    · exact congrArg P.componentOf hx1
    · exact heq_of_eq hx2

variable (P j) in
/-- The closed strands and the circles without crossings of a cable are as many as the copies. -/
theorem numCircles_cable_add_loops :
    StateCircles.numCircles (P.cable j).edge (P.cable j).opp + (P.cable j).loops = ∑ i, j i := by
  classical
  obtain ⟨o⟩ := P.nonempty_orientation
  have h := P.curvesAvoiding_cable j o (fun _ => ∅) fun _ => Finset.empty_subset _
  simp only [Finset.notMem_empty, Set.ofPred_false, Finset.card_empty, Nat.sub_zero] at h
  rw [curvesAvoiding_empty] at h
  rw [h, show (P.cable j).loops = ∑ i : P.Component,
    if ∀ d : P.Dart, P.componentOf d = i → ¬ P.InCable j d.1 then j i else 0 from ?_,
    ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  · exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl

end PD

end Diagram

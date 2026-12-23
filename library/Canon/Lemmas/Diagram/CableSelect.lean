/-
Cables with fewer copies inside cables with more copies.
-/
import Canon.Lemmas.Diagram.CableCopies

/-!
# Selecting copies in a cable

Let increasing maps send the numbers of the copies of every component in the cable with `m i`
copies to numbers of copies in the cable with `j i` copies.  Then the first cable sits inside the
second one: its darts are sent to the darts beside the same darts on the selected copies, keeping
the rotation about crossings and over strands, and every arc of the first cable is followed in the
second one straight across the crossings that are not selected
(`Diagram.PD.exists_cable_select`).
-/

namespace Diagram

namespace PD

variable {P : PD} {j m : P.Component → ℕ} (o : P.Orientation)

/-- From the first dart beside the next crossing kept in the larger cable one passes to the first
chosen dart, when the darts before it lie outside the set. -/
theorem passesTo_of_nextInCable {S : Set (P.cable j).Dart}
    (hS : ∀ z ∈ S, P.InCable m (P.cableCoord j z).1.1) {w : (P.cable j).Dart}
    (hw : ∀ z, (P.cableCoord j z).1 = (P.cableCoord j w).1 →
      (P.cableCoord j z).2.2 < (P.cableCoord j w).2.2 → z ∉ S) :
    ∀ (t : ℕ) (d : P.Dart) (u : (P.cable j).Dart), P.InCable j d.1 →
      (∀ s < t, ¬ P.InCable m (P.edge (P.strandStep^[s] d)).1) →
      (P.cableCoord j w).1 = P.edge (P.strandStep^[t] d) →
      (P.cableCoord j u).1 = P.nextInCable j d → (P.cableCoord j u).2.2 = 0 →
      P.cableIdx j o u = P.cableIdx j o w → (P.cable j).PassesTo S u w := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro d u hd hmin hwd hu hu0 huw
  obtain ⟨t', -, hmin', -, ht'⟩ := P.nextInCable_spec j d hd
  rcases lt_trichotomy t t' with htt | rfl | htt
  · exact absurd (hwd ▸ P.inCable_cableCoord j w) (hmin' t htt)
  · refine passesTo_of_le o (hu.trans (ht'.trans hwd.symm)) huw (hu0 ▸ Nat.zero_le _)
      fun z hz _ hzw _ => hw z (hz.trans (hu.trans (ht'.trans hwd.symm))) hzw
  · set e := P.nextInCable j d with he
    have hout : ∀ z, (P.cableCoord j z).1 = e → z ∉ S := fun z hz hzS => by
      have := hS z hzS
      rw [hz, ht'] at this
      exact hmin t' htt this
    have hpos := (P.cableCoord_lt j u).2
    rw [hu] at hpos
    obtain ⟨v, hv1, hv2, hv3⟩ := P.exists_cableIdx_depth_eq j o e
      (hu ▸ P.cableIdx_lt j o u) (s := P.strandMult j (P.rot e) - 1) (by omega)
    refine (passesTo_of_le o (hu.trans hv1.symm) hv2.symm (hu0 ▸ Nat.zero_le _)
      fun z hz _ _ _ => hout z (hz.trans hu)).trans (PassesTo.cons (hout v hv1) ?_)
    obtain ⟨h1, h2⟩ := P.cableCoord_edge_opp_of_eq j (y := v) (by rw [hv1, hv3]; omega)
    rw [hv1] at h1
    refine ih (t - (t' + 1)) (by omega) (P.opp e) _ ?_ ?_ ?_ h1 h2
      (by rw [cableIdx_edge_opp, hv2, huw])
    · exact hu ▸ P.inCable_cableCoord j u
    all_goals
      have hopp : P.opp e = P.strandStep^[t' + 1] d := by
        rw [ht', Function.iterate_succ_apply']
        rfl
      rw [hopp]
    · intro s hs
      rw [← Function.iterate_add_apply]
      exact hmin _ (by omega)
    · rw [hwd, ← Function.iterate_add_apply, Nat.sub_add_cancel htt]

variable (P j m) in
/-- **Selecting copies.**  Increasing maps of the numbers of copies put the cable with the
numbers `m` inside the cable with the numbers `j`. -/
theorem exists_cable_select (σ : P.Component → ℕ → ℕ)
    (hσ : ∀ i, StrictMonoOn (σ i) (Set.Iio (m i))) (hlt : ∀ i, ∀ k < m i, σ i k < j i) :
    ∃ φ : (P.cable m).Dart → (P.cable j).Dart, Function.Injective φ ∧
      (∀ z, z ∈ Set.range φ ↔
        P.cableIdx j o z ∈ σ (P.componentOf (P.cableCoord j z).1) ''
            Set.Iio (m (P.componentOf (P.cableCoord j z).1)) ∧
          P.cableIdx j o ((P.cable j).rot z) ∈
            σ (P.componentOf (P.rot (P.cableCoord j z).1)) ''
              Set.Iio (m (P.componentOf (P.rot (P.cableCoord j z).1)))) ∧
      (∀ c i, φ (c, i) = ((φ (c, 0)).1, (φ (c, 0)).2 + i)) ∧
      (∀ b x, φ ((P.cable m).smooth (fun _ => b) x) = (P.cable j).smooth (fun _ => b) (φ x)) ∧
      ∀ x, ∃ n : ℕ, φ ((P.cable m).edge x) =
          (P.cable j).edge ((fun y => (P.cable j).opp ((P.cable j).edge y))^[n] (φ x)) ∧
        ∀ i < n, (P.cable j).edge
          ((fun y => (P.cable j).opp ((P.cable j).edge y))^[i] (φ x)) ∉ Set.range φ := by
  have hrot' : ∀ x : (P.cable m).Dart, P.cableIdx m o ((P.cable m).rot x) <
      m (P.componentOf (P.rot (P.cableCoord m x).1)) := fun x => by
    have := (P.cableCoord_lt m x).2
    rw [cableIdx_rot]
    unfold strandMult at this ⊢
    split_ifs <;> omega
  have hex : ∀ x : (P.cable m).Dart, ∃ z : (P.cable j).Dart,
      (P.cableCoord j z).1 = (P.cableCoord m x).1 ∧
      P.cableIdx j o z = σ (P.componentOf (P.cableCoord m x).1) (P.cableIdx m o x) ∧
      P.cableIdx j o ((P.cable j).rot z) =
        σ (P.componentOf (P.rot (P.cableCoord m x).1)) (P.cableIdx m o ((P.cable m).rot x)) :=
    fun x =>
    P.exists_cableIdx_eq j o _ (hlt _ _ (P.cableIdx_lt m o x)) (hlt _ _ (hrot' x))
  choose φ hbase hidx hidxr using hex
  have hrbase : ∀ (l : P.Component → ℕ) (z : (P.cable l).Dart),
      (P.cableCoord l ((P.cable l).rot z)).1 = P.rot (P.cableCoord l z).1 := fun l z => by
    rw [cableCoord_rot]
    split_ifs <;> rfl
  have hrr : ∀ (Q : PD) (z : Q.Dart), Q.rot (Q.rot z) = Q.opp z := fun Q z =>
    Prod.ext rfl (by show z.2 + 1 + 1 = z.2 + 2; rw [add_assoc, one_add_one_eq_two])
  have hφrot : ∀ x, φ ((P.cable m).rot x) = (P.cable j).rot (φ x) := fun x => by
    refine cableIdx_ext o ?_ ?_ ?_
    · rw [hbase, hrbase, hrbase, hbase]
    · rw [hidx, hidxr, hrbase]
    · rw [hidxr, hrr, hrr, hrbase, hrr, cableIdx_opp, cableIdx_opp, componentOf_opp, hidx]
  have hφopp : ∀ x, φ ((P.cable m).opp x) = (P.cable j).opp (φ x) := fun x => by
    rw [← hrr, ← hrr, hφrot, hφrot]
  have hinj : Function.Injective φ := fun x y hxy => by
    have hb : (P.cableCoord m x).1 = (P.cableCoord m y).1 := by rw [← hbase, hxy, hbase]
    refine cableIdx_ext o hb ?_ ?_
    · refine (hσ _).injOn (P.cableIdx_lt m o x) ?_ ?_
      · rw [hb]
        exact P.cableIdx_lt m o y
      · rw [← hidx, hxy, hidx, hb]
    · refine (hσ _).injOn (hrot' x) ?_ ?_
      · rw [hb]
        exact hrot' y
      · rw [← hidxr, hxy, hidxr, hb]
  have hrange : ∀ z, z ∈ Set.range φ ↔
      P.cableIdx j o z ∈ σ (P.componentOf (P.cableCoord j z).1) ''
          Set.Iio (m (P.componentOf (P.cableCoord j z).1)) ∧
        P.cableIdx j o ((P.cable j).rot z) ∈ σ (P.componentOf (P.rot (P.cableCoord j z).1)) ''
          Set.Iio (m (P.componentOf (P.rot (P.cableCoord j z).1))) := by
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      rw [hbase]
      exact ⟨⟨_, P.cableIdx_lt m o x, (hidx x).symm⟩, ⟨_, hrot' x, (hidxr x).symm⟩⟩
    · rintro ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := P.exists_cableIdx_eq m o (P.cableCoord j z).1 ha hb
      exact ⟨x, cableIdx_ext o ((hbase x).trans hx1) (by rw [hidx, hx1, hx2, ha'])
        (by rw [hidxr, hx1, hx3, hb'])⟩
  -- the numbers of crossings to the side grow together
  have hmono : ∀ x y : (P.cable m).Dart, (P.cableCoord m x).1 = (P.cableCoord m y).1 →
      (P.cableCoord m x).2.2 < (P.cableCoord m y).2.2 →
      (P.cableCoord j (φ x)).2.2 < (P.cableCoord j (φ y)).2.2 := by
    intro x y hb hxy
    have ex := hidxr x
    have ey := hidxr y
    have lx := (P.cableCoord_lt j (φ x)).2
    have ly := (P.cableCoord_lt j (φ y)).2
    have hy := (P.cableCoord_lt m y).2
    rw [cableIdx_rot, cableIdx_rot, hbase] at ex ey
    rw [hbase] at lx ly
    rw [hb] at ex lx
    unfold strandMult at ex ey lx ly hy
    revert ex ey lx ly hy
    generalize P.componentOf (P.rot (P.cableCoord m y).1) = a
    generalize o.out (P.rot (P.cableCoord m y).1) = b
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> intro ex ey lx ly hy
    · have := (hσ a) (a := m a - 1 - (P.cableCoord m y).2.2)
        (b := m a - 1 - (P.cableCoord m x).2.2) (Set.mem_Iio.2 (by omega))
        (Set.mem_Iio.2 (by omega)) (by omega)
      omega
    · have := (hσ a) (a := (P.cableCoord m x).2.2) (b := (P.cableCoord m y).2.2)
        (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hy) hxy
      omega
  have hiff : ∀ x y : (P.cable m).Dart, (P.cableCoord m x).1 = (P.cableCoord m y).1 →
      P.cableIdx j o (φ x) = P.cableIdx j o (φ y) →
      (P.cableCoord j (φ x)).2.2 < (P.cableCoord j (φ y)).2.2 →
      (P.cableCoord m x).2.2 < (P.cableCoord m y).2.2 := by
    intro x y hb hi hxy
    rcases lt_trichotomy (P.cableCoord m x).2.2 (P.cableCoord m y).2.2 with h | h | h
    · exact h
    · have hr : P.cableIdx m o ((P.cable m).rot x) = P.cableIdx m o ((P.cable m).rot y) := by
        rw [cableIdx_rot, cableIdx_rot, hb, h]
      have : φ x = φ y := cableIdx_ext o (by rw [hbase, hbase, hb]) hi
        (by rw [hidxr, hidxr, hb, hr])
      exact absurd hxy (this ▸ lt_irrefl _)
    · exact absurd hxy (hmono y x hb.symm h).asymm
  refine ⟨φ, hinj, hrange, ?_, ?_, fun x => PassesTo.exists_iterate ?_⟩
  · intro c i
    have hall : ∀ a : ZMod 4, a = 0 ∨ a = 0 + 1 ∨ a = 0 + 1 + 1 ∨ a = 0 + 1 + 1 + 1 := by decide
    rcases hall i with rfl | rfl | rfl | rfl
    · rw [add_zero]
    · exact (hφrot (c, 0)).trans (Prod.ext rfl (by show _ + 1 = _; ring))
    · show φ ((P.cable m).rot ((P.cable m).rot (c, 0))) = _
      rw [hφrot, hφrot]
      exact Prod.ext rfl (by show _ + 1 + 1 = _; ring)
    · show φ ((P.cable m).rot ((P.cable m).rot ((P.cable m).rot (c, 0)))) = _
      rw [hφrot, hφrot, hφrot]
      exact Prod.ext rfl (by show _ + 1 + 1 + 1 = _; ring)
  · intro b x
    have hov : (P.cable j).isOver (φ x) = (P.cable m).isOver x := by
      rw [cable_isOver_eq, cable_isOver_eq, hbase]
    have hback : ∀ (Q : PD) (z : Q.Dart), ((z.1, z.2 - 1) : Q.Dart) = Q.rot (Q.opp z) :=
      fun Q z => Prod.ext rfl ((by decide : ∀ a : ZMod 4, a - 1 = a + 2 + 1) z.2)
    unfold smooth
    rw [hov, hback, hback]
    split_ifs
    · exact hφrot x
    · rw [hφrot, hφopp]
  set w := φ ((P.cable m).edge x) with hw
  set p := (P.cable m).opp x with hp
  have hpb : (P.cableCoord m p).1 = P.opp (P.cableCoord m x).1 := by rw [hp, cableCoord_opp]
  have hpd : (P.cableCoord m p).2.2 =
      P.strandMult m (P.rot (P.cableCoord m x).1) - 1 - (P.cableCoord m x).2.2 := by
    rw [hp, cableCoord_opp]
  have hwq : P.cableIdx j o w = P.cableIdx j o (φ x) := by
    rw [hw, hidx, hidx, componentOf_cableCoord_edge, cableIdx_edge]
  have hxlt := (P.cableCoord_lt m x).2
  have hrot_opp : P.rot (P.opp (P.cableCoord m x).1) = P.opp (P.rot (P.cableCoord m x).1) :=
    Prod.ext rfl (add_right_comm (P.cableCoord m x).1.2 2 1)
  have hpz := P.cableCoord_opp j (φ x)
  rw [← hφopp, hbase] at hpz
  set z := φ x with hz
  have hzlt := (P.cableCoord_lt j z).2
  rw [hbase] at hzlt
  have hstep : (P.cableCoord j z).2.2 ≠ 0 →
      (P.cableCoord j ((P.cable j).edge z)).1 = P.opp (P.cableCoord m x).1 ∧
        (P.cableCoord j ((P.cable j).edge z)).2.2 = (P.cableCoord j (φ p)).2.2 + 1 := by
    intro hne
    rw [P.cableCoord_edge_of_ne_zero j z hne, hbase, strandMult_smooth, hpz]
    refine ⟨rfl, ?_⟩
    dsimp only
    omega
  by_cases hs : (P.cableCoord m x).2.2 = 0
  · -- the arc leaves the grid
    obtain ⟨t, -, hmin, -, ht⟩ := P.nextInCable_spec m _ (P.inCable_cableCoord m x)
    have hxe := P.cableCoord_edge_of_eq_zero m x hs
    obtain ⟨u0, hu1, hu2, hu3⟩ := P.exists_cableIdx_depth_eq j o (P.cableCoord m x).1
      (hbase x ▸ P.cableIdx_lt j o z) (s := 0) (by omega)
    have h1 : (P.cable j).PassesTo (Set.range φ) ((P.cable j).edge z) ((P.cable j).edge u0) := by
      by_cases hne : (P.cableCoord j z).2.2 = 0
      · rw [show z = u0 from
          cableIdx_ext_depth o ((hbase x).trans hu1.symm) hu2.symm (hne.trans hu3.symm)]
        exact PassesTo.refl _ _ _
      · obtain ⟨e1, e2⟩ := hstep hne
        have hzi : P.cableIdx j o ((P.cable j).edge z) = P.cableIdx j o z := cableIdx_edge P j o z
        set v := (P.cable j).opp u0 with hv
        have hvc : (P.cableCoord j v).1 = P.opp (P.cableCoord m x).1 ∧
            (P.cableCoord j v).2.2 = P.strandMult j (P.rot (P.cableCoord m x).1) - 1 := by
          rw [hv, cableCoord_opp, hu1, hu3]
          exact ⟨rfl, Nat.sub_zero _⟩
        have hvi : P.cableIdx j o v = P.cableIdx j o z := by rw [hv, cableIdx_opp, hu2]
        have hnot : ∀ y, (P.cableCoord j y).1 = P.opp (P.cableCoord m x).1 →
            P.cableIdx j o y = P.cableIdx j o z →
            (P.cableCoord j (φ p)).2.2 < (P.cableCoord j y).2.2 → y ∉ Set.range φ := by
          rintro _ hy1 hy2 hy3 ⟨y, rfl⟩
          rw [hbase] at hy1
          have := hiff p y (hpb.trans hy1.symm) ?_ hy3
          · have hylt := (P.cableCoord_lt m y).2
            rw [hy1, hrot_opp, strandMult_opp] at hylt
            omega
          · rw [hy2, hp, hφopp, cableIdx_opp]
        refine PassesTo.trans (passesTo_of_le o (e1.trans hvc.1.symm) (hzi.trans hvi.symm)
          ?_ fun y hy1 hy2 _ hy4 => hnot y (hy1.trans e1) (hy2.trans hzi) (by omega)) ?_
        · have := (P.cableCoord_lt j ((P.cable j).edge z)).2
          rw [e1, hrot_opp, strandMult_opp] at this
          omega
        · refine PassesTo.cons (hnot v hvc.1 hvi ?_) ?_
          · rw [hvc.2, hpz]
            dsimp only
            omega
          · rw [hv, (P.cable j).opp_opp]
            exact PassesTo.refl _ _ _
    refine h1.trans (passesTo_of_nextInCable o (m := m) ?_ ?_ t (P.cableCoord m x).1 _
      (hbase x ▸ P.inCable_cableCoord j z) hmin ?_ ?_ ?_ ?_)
    · rintro _ ⟨y, rfl⟩
      rw [hbase]
      exact P.inCable_cableCoord m y
    · rintro _ hy1 hy2 ⟨y, rfl⟩
      rw [hw, hbase, hbase] at hy1
      have hd0 : (P.cableCoord m ((P.cable m).edge x)).2.2 = 0 := by rw [hxe]
      rcases Nat.eq_zero_or_pos (P.cableCoord m y).2.2 with h0 | h0
      · have hr : P.cableIdx m o ((P.cable m).rot y) =
            P.cableIdx m o ((P.cable m).rot ((P.cable m).edge x)) := by
          rw [cableIdx_rot, cableIdx_rot, hy1, h0, hd0]
        have hi : P.cableIdx j o ((P.cable j).rot (φ y)) = P.cableIdx j o ((P.cable j).rot w) := by
          rw [hw, hidxr, hidxr, hy1, hr]
        rw [cableIdx_rot, cableIdx_rot, hw, hbase, hbase, hy1] at hi
        have l1 := (P.cableCoord_lt j (φ y)).2
        have l2 := (P.cableCoord_lt j (φ ((P.cable m).edge x))).2
        rw [hbase, hy1] at l1
        rw [hbase] at l2
        rw [hw] at hy2
        revert hi
        split_ifs <;> omega
      · exact absurd hy2 (hmono _ y hy1.symm (hd0 ▸ h0)).asymm
    · rw [hw, hbase, hxe]
      exact ht
    · rw [P.cableCoord_edge_of_eq_zero j u0 hu3, hu1]
    · rw [P.cableCoord_edge_of_eq_zero j u0 hu3]
    · rw [cableIdx_edge, hu2, hwq]
  · -- the arc stays in the grid
    have hxe := P.cableCoord_edge_of_ne_zero m x hs
    rw [strandMult_smooth] at hxe
    have hlt' : (P.cableCoord j (φ p)).2.2 < (P.cableCoord j w).2.2 := by
      refine hmono _ _ (hpb.trans (congrArg Prod.fst hxe).symm) ?_
      rw [hpd, hxe]
      dsimp only
      omega
    have hne : (P.cableCoord j z).2.2 ≠ 0 := by
      intro h0
      have := (P.cableCoord_lt j w).2
      rw [hw, hbase, hxe, hrot_opp, strandMult_opp] at this
      rw [hpz, h0, hw] at hlt'
      dsimp only at hlt'
      omega
    obtain ⟨e1, e2⟩ := hstep hne
    refine passesTo_of_le o ?_ ?_ (e2 ▸ hlt') ?_
    · rw [e1, hw, hbase, hxe]
    · rw [cableIdx_edge, hwq]
    rintro _ hy1 hy2 hy3 hy4 ⟨y, rfl⟩
    rw [hbase, e1] at hy1
    have hzi : P.cableIdx j o ((P.cable j).edge z) = P.cableIdx j o z := cableIdx_edge P j o z
    have l1 := hiff p y (hpb.trans hy1.symm)
      (by rw [hy2, hzi, hp, hφopp, cableIdx_opp]) (by omega)
    have l2 := hiff y ((P.cable m).edge x) (hy1.trans (congrArg Prod.fst hxe).symm)
      (by rw [hy2, hzi, ← hw, hwq]) hy3
    rw [hxe] at l2
    dsimp only at l2
    omega

end PD

end Diagram

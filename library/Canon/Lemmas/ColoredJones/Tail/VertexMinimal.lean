/-
The spin states of least drop of an adequate diagram.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexDegree

/-!
# The spin states next to the ground state

For an `A`-adequate diagram the flow that turns one circle of the all-`A` state round has a
potential on the faces, so every other circle lies on one side of it, and the crossings that join
two given circles look alike in the ground state.  A spin state of drop `8` therefore has no mixed
corners with the ground state, and a spin state with a crossing without leaving under darts has
drop at least `16` unless it is the ground state.

## Main results

* `Diagram.PD.groundOut_eq_of_circleSetoid`: circles lie on one side of one another.
* `Diagram.PD.crossForm_add_crossForm_eq_zero`: no mixed corners in drop `8`.
* `Diagram.PD.sixteen_le_vertexDrop_one`: the drop of a crossing without leaving under darts.
-/

open Finset

namespace Diagram

namespace VertexLocal

/-- The number of under darts at which `v` arrives and `w` leaves at the `B`-partner. -/
def mixedWith (b : Bool) (v w : ZMod 4 → Bool) : ℤ :=
  ∑ i, if label b i = false then
    (1 - if v i then 1 else 0) * if w (next b true i) then 1 else 0 else 0

/-- Where the exponents of the crossing and of its smoothing agree, mixed corners with ground
values need one leaving under dart of these and a change of smoothing or of both arcs. -/
theorem mixedWith_add_mixedWith (b : Bool) (v g : ZMod 4 → Bool) (hv : Balanced v)
    (hg : ∀ i, g (next b false i) = !g i) (hu : underCount b g ≠ 0)
    (he : fine b (smoothing b v) v = coarse b v) :
    mixedWith b v g + mixedWith b g v = 0 ∨
      (underCount b g = 1 ∧ (smoothing b v = true ∨ ∀ i, v i = !g i)) := by
  have key : ∀ b p q r s p' q' r' s', let v := values p q r s; let g := values p' q' r' s';
      Balanced v → (∀ i, g (next b false i) = !g i) → underCount b g ≠ 0 →
      fine b (smoothing b v) v = coarse b v →
      mixedWith b v g + mixedWith b g v = 0 ∨
        (underCount b g = 1 ∧ (smoothing b v = true ∨ ∀ i, v i = !g i)) := by decide
  rw [eq_values v] at hv he ⊢
  rw [eq_values g] at hg hu ⊢
  exact key b _ _ _ _ _ _ _ _ hv hg hu he

/-- Without a leaving under dart the exponent of the crossing falls short of that of its
smoothing. -/
theorem fine_ne_coarse_of_underCount (b : Bool) (v : ZMod 4 → Bool) (hv : Balanced v)
    (hu : underCount b v = 0) : fine b (smoothing b v) v ≠ coarse b v := by
  have key : ∀ b p q r s, let v := values p q r s; Balanced v →
      underCount b v = 0 → fine b (smoothing b v) v ≠ coarse b v := by decide
  rw [eq_values v] at hv hu ⊢
  exact key b _ _ _ _ hv hu

/-- Values that follow the `A`-smoothing have it for their smoothing. -/
theorem smoothing_eq_false (b : Bool) (v : ZMod 4 → Bool)
    (hv : ∀ i, v (next b false i) = !v i) : smoothing b v = false := by
  simp [smoothing, hv 0]

/-- One of the first two darts is an under dart. -/
theorem exists_label_eq_false : ∀ b, ∃ i : ZMod 4, label b i = false := by decide

/-- The under darts are opposite. -/
theorem eq_or_eq_add_two_of_label : ∀ b i k, label b i = false → label b k = false →
    k = i ∨ k = i + 2 := by decide

/-- The `A`-partner of an over dart is an under dart. -/
theorem label_next_false : ∀ b i, label b i = true → label b (next b false i) = false := by decide

/-- The `A`-smoothing joins an under dart to the next dart and the `B`-smoothing to the previous
one, and the opposite dart is the other under dart. -/
theorem next_of_label : ∀ b i, label b i = false →
    next b false i = i + 1 ∧ next b true i = i - 1 ∧ next b false (i + 2) = i + 3 ∧
      label b (i + 2) = false := by decide

/-- The count of leaving under darts, from one of the two. -/
theorem underCount_eq (b : Bool) (v : ZMod 4 → Bool) (i : ZMod 4) (h : label b i = false) :
    underCount b v = (if v i then 1 else 0) + if v (i + 2) then 1 else 0 := by
  have key : ∀ b p q r s i, let v := values p q r s; label b i = false →
      underCount b v = (if v i then (1 : ℤ) else 0) + if v (i + 2) then 1 else 0 := by decide
  rw [eq_values v]
  exact key b _ _ _ _ i h

end VertexLocal

namespace PD

variable {D : PD} {τ : D.Dart → ℤ}

/-! ### Circles of a state -/

/-- The ends of an arc lie on one circle. -/
theorem circleSetoid_edge_iff (s : D.State) (e d : D.Dart) :
    StateCircles.circleSetoid D.edge (D.smooth s) e (D.edge d) ↔
      StateCircles.circleSetoid D.edge (D.smooth s) e d :=
  ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (StateCircles.circleSetoid_apply_left _ _ d)),
    fun h => Setoid.trans' _ h (StateCircles.circleSetoid_apply_left _ _ d)⟩

/-- The ends of a smoothing lie on one circle. -/
theorem circleSetoid_smooth_iff (s : D.State) (e d : D.Dart) :
    StateCircles.circleSetoid D.edge (D.smooth s) e (D.smooth s d) ↔
      StateCircles.circleSetoid D.edge (D.smooth s) e d :=
  ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (StateCircles.circleSetoid_apply_right _ _ d)),
    fun h => Setoid.trans' _ h (StateCircles.circleSetoid_apply_right _ _ d)⟩

/-- A function that is the same at the two ends of every arc and of every smoothing is constant on
the circles. -/
theorem eq_of_circleSetoid {β : Type*} {s : D.State} (f : D.Dart → β)
    (he : ∀ d, f (D.edge d) = f d) (hs : ∀ d, f (D.smooth s d) = f d) {d d' : D.Dart}
    (h : StateCircles.circleSetoid D.edge (D.smooth s) d d') : f d = f d' := by
  have h' : StateCircles.circleSetoid D.edge (D.smooth s) ≤ Setoid.ker f :=
    Setoid.eqvGen_le fun x y hxy => by
      rcases hxy with rfl | rfl
      · exact (he x).symm
      · exact (hs x).symm
  exact h' h

/-- The directed circle of a coherently directed state. -/
theorem sameCycle_iff_and {x : D.Dart → Bool} {s : D.State} (h1 : ∀ d, x (D.edge d) = !x d)
    (h2 : ∀ d, x (D.smooth s d) = !x d) (e d : D.Dart) :
    (D.smoothPerm s * D.edgePerm).SameCycle e d ↔
      StateCircles.circleSetoid D.edge (D.smooth s) e d ∧ x d = x e := by
  have hcyc : ∀ d d', (D.smoothPerm s * D.edgePerm).SameCycle d d' → x d = x d' := by
    intro d d' hdd
    obtain ⟨i, -, rfl⟩ := hdd.exists_pow_eq'
    clear hdd
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      show _ = x (D.smooth s (D.edge _))
      rw [h2, h1, Bool.not_not]
      exact ih
  rw [← D.circleRel_iff_circleSetoid]
  refine ⟨fun h => ⟨Or.inl h, (hcyc e d h).symm⟩, fun ⟨h, hx⟩ => h.elim id fun h' => ?_⟩
  have := hcyc e _ h'
  rw [show x (D.edgePerm d) = !x d from h1 d, hx] at this
  cases hxe : x e <;> simp [hxe] at this

variable (D) in
open Classical in
/-- A direction with the circle of the state through a dart turned round. -/
noncomputable def flipCircle (s : D.State) (e : D.Dart) (x : D.Dart → Bool) : D.Dart → Bool :=
  fun d => if StateCircles.circleSetoid D.edge (D.smooth s) e d then !x d else x d

/-- Flipping a circle keeps the rule along edges. -/
theorem flipCircle_edge {x : D.Dart → Bool} (h1 : ∀ d, x (D.edge d) = !x d) (s : D.State)
    (e d : D.Dart) : D.flipCircle s e x (D.edge d) = !D.flipCircle s e x d := by
  classical
  simp only [flipCircle, h1, circleSetoid_edge_iff]
  split <;> rfl

/-- Flipping a circle keeps the rule along smoothings. -/
theorem flipCircle_smooth {x : D.Dart → Bool} {s : D.State}
    (h2 : ∀ d, x (D.smooth s d) = !x d) (e d : D.Dart) :
    D.flipCircle s e x (D.smooth s d) = !D.flipCircle s e x d := by
  classical
  simp only [flipCircle, h2, circleSetoid_smooth_iff]
  split <;> rfl

/-- Turning a circle round takes twice its turning away from that of the state. -/
theorem sum_turnWeight_flipCircle (hτ : D.IsStateTurning τ) {s : D.State} {x : D.Dart → Bool}
    (h1 : ∀ d, x (D.edge d) = !x d) (h2 : ∀ d, x (D.smooth s d) = !x d) {e : D.Dart}
    (he : x e = true) :
    ∑ d with D.flipCircle s e x d = true, D.turnWeight τ s d =
      (∑ d with x d = true, D.turnWeight τ s d) - 2 * D.circleTurn τ s e := by
  classical
  have hfe : x (D.edge e) = false := by rw [h1, he]; rfl
  have hEdge := StateCircles.circleSetoid_apply_left D.edge (D.smooth s) e
  have hout : D.circleTurn τ s e = ∑ d, if StateCircles.circleSetoid D.edge (D.smooth s) e d ∧
      x d = true then D.turnWeight τ s d else 0 := by
    rw [circleTurn, sum_filter]
    exact sum_congr rfl fun d _ => if_congr (by rw [sameCycle_iff_and h1 h2, he]) rfl rfl
  have hin : D.circleTurn τ s (D.edge e) =
      ∑ d, if StateCircles.circleSetoid D.edge (D.smooth s) e d ∧ x d = false
        then D.turnWeight τ s d else 0 := by
    rw [circleTurn, sum_filter]
    refine sum_congr rfl fun d _ => if_congr ?_ rfl rfl
    rw [sameCycle_iff_and h1 h2, hfe]
    exact and_congr_left' ⟨fun h => Setoid.trans' _ hEdge h,
      fun h => Setoid.trans' _ (Setoid.symm' _ hEdge) h⟩
  rw [show (∑ d with x d = true, D.turnWeight τ s d) - 2 * D.circleTurn τ s e =
      (∑ d with x d = true, D.turnWeight τ s d) + D.circleTurn τ s (D.edge e) -
        D.circleTurn τ s e by rw [D.circleTurn_edge hτ.1 s e]; ring, hout, hin, sum_filter,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [flipCircle]
  by_cases hR : StateCircles.circleSetoid D.edge (D.smooth s) e d <;>
    rcases Bool.eq_false_or_eq_true (x d) with hxd | hxd <;> simp [hR, hxd]

/-- Two coherent directions in which all circles turn left agree. -/
theorem eq_of_circleTurn_eq_four (hτ : D.IsStateTurning τ) {s : D.State} {x y : D.Dart → Bool}
    (hx1 : ∀ d, x (D.edge d) = !x d) (hy1 : ∀ d, y (D.edge d) = !y d)
    (hx : ∀ d, x d = true → D.circleTurn τ s d = 4)
    (hy : ∀ d, y d = true → D.circleTurn τ s d = 4) : x = y := by
  funext d
  have h := D.circleTurn_edge hτ.1 s d
  cases hxd : x d <;> cases hyd : y d <;> try rfl
  · have := hx (D.edge d) (by rw [hx1, hxd]; rfl)
    have := hy d hyd
    omega
  · have := hy (D.edge d) (by rw [hy1, hyd]; rfl)
    have := hx d hxd
    omega

/-! ### Circles of the all-`A` state -/

/-- Lying on one circle of the all-`A` state. -/
abbrev groundCircleRel (D : PD) : Setoid D.Dart :=
  StateCircles.circleSetoid D.edge (D.smooth fun _ => false)

/-- A dart and its `A`-partner lie on one circle. -/
theorem groundCircleRel_next (c : D.Crossing) (i : ZMod 4) :
    D.groundCircleRel (c, i) (c, VertexLocal.next (D.oddOver c) false i) := by
  rw [← D.smooth_mk (fun _ => false)]
  exact StateCircles.circleSetoid_apply_right _ _ _

/-- The two arcs at a crossing of an adequate diagram lie on two circles of the all-`A` state. -/
theorem not_groundCircleRel_add_two (hA : D.IsAAdequate) (c : D.Crossing) (i : ZMod 4) :
    ¬ D.groundCircleRel (c, i) (c, i + 2) := by
  have h0 : ¬ D.groundCircleRel (c, 0) (c, 2) := fun h =>
    (D.stateGraph_loopless_iff _).1 hA c ((D.dartCircle_eq_iff_circleSetoid _ _ _).2 h)
  have key : ∀ b (i : ZMod 4),
      VertexLocal.next b false (i + 2) = VertexLocal.next b false i + 2 ∧
        (i = 0 ∨ i = 2 ∨ VertexLocal.next b false i = 0 ∨ VertexLocal.next b false i = 2) := by
    decide
  obtain ⟨h1, h2⟩ := key (D.oddOver c) i
  intro h
  have h' : D.groundCircleRel (c, VertexLocal.next (D.oddOver c) false i)
      (c, VertexLocal.next (D.oddOver c) false i + 2) := by
    rw [← h1]
    exact Setoid.trans' _ (Setoid.symm' _ (groundCircleRel_next c i))
      (Setoid.trans' _ h (groundCircleRel_next c (i + 2)))
  have h22 : (2 : ZMod 4) + 2 = 0 := by decide
  rcases h2 with rfl | rfl | h2 | h2
  · exact h0 (by simpa using h)
  · exact h0 (Setoid.symm' _ (by simpa [h22] using h))
  · rw [h2] at h'
    exact h0 (by simpa using h')
  · rw [h2] at h'
    exact h0 (Setoid.symm' _ (by simpa [h22] using h'))

/-- The `B`-partner of an under dart lies on the circle of the other under dart. -/
theorem groundCircleRel_bPartner {c : D.Crossing} {i : ZMod 4}
    (h : VertexLocal.label (D.oddOver c) i = false) :
    D.groundCircleRel (D.bPartner (c, i)) (c, i + 2) := by
  obtain ⟨-, hB, hA2, -⟩ := VertexLocal.next_of_label _ i h
  rw [bPartner, smooth_mk, hB, (by decide : ∀ i : ZMod 4, i - 1 = i + 3) i, ← hA2]
  exact Setoid.symm' _ (groundCircleRel_next c (i + 2))

/-- Two crossings smoothed by `B` in a state that loses only two circles join the same circles. -/
theorem forall_exists_groundCircleRel (hA : D.IsAAdequate) {s : D.State} {c c₀ : D.Crossing}
    (hc : s c = true) (hc₀ : s c₀ = true)
    (hloss : D.groundCircles + (univ.filter fun c => s c = true).card ≤
      StateCircles.numCircles D.edge (D.smooth s) + 2) (i : ZMod 4) :
    ∃ i', D.groundCircleRel (c, i) (c₀, i') := by
  classical
  have h := D.isSmoothingPair.symm
  set T := univ.filter fun c => s c = true with hT
  have hs : StateCircles.statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
      (Prod.fst : D.Dart → D.Crossing) T = D.smooth s := by
    conv_rhs => rw [smooth_eq_statePairing]
    rw [← StateCircles.statePairing_compl (univ.filter fun c => s c = false)]
    congr 1
    ext c'
    simp [hT]
  have h1 := h.numCircles_add_le T
  rw [hs] at h1
  have hopp : ∀ c : D.Crossing,
      D.groundCircleRel (D.smooth (fun _ => true) (c, 0)) (c, 2) := fun c => by
    have h0 := StateCircles.circleSetoid_apply_right D.edge (D.smooth fun _ => false)
      (D.smooth (fun _ => true) (c, 0))
    rw [D.smooth_false_smooth_true] at h0
    simpa [opp] using h0
  have hne : ∀ c : D.Crossing,
      ¬ D.groundCircleRel (c, 0) (D.smooth (fun _ => true) (c, 0)) := fun c hr =>
    not_groundCircleRel_add_two hA c 0 (by simpa using Setoid.trans' _ hr (hopp c))
  have hsingle : StateCircles.numComponentsB D.edge (D.smooth fun _ => true)
      (D.smooth fun _ => false) Prod.fst (insert c₀ ∅) + 1 = D.groundCircles := by
    rw [StateCircles.numComponentsB, h.graphSetoid_insert ∅ (d := ((c₀, 0) : D.Dart)) rfl,
      Setoid.card_quotient_sup_ofPair_of_not_rel _ (by
        rw [StateCircles.graphSetoid_empty]
        exact fun he => hne c₀ (Quotient.exact he)), StateCircles.graphSetoid_empty]
    exact Nat.card_congr Setoid.quotientBotEquiv
  have hsub : StateCircles.numComponentsB D.edge (D.smooth fun _ => true)
      (D.smooth fun _ => false) Prod.fst T ≤ StateCircles.numComponentsB D.edge
        (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst (insert c (insert c₀ ∅)) :=
    Setoid.card_quotient_le_of_le (Setoid.eqvGen_mono fun p q ⟨d, hd, hp, hq⟩ =>
      ⟨d, by
        rcases mem_insert.1 hd with h | h
        · simp [hT, h, hc]
        · simp only [insert_empty_eq, mem_singleton] at h
          simp [hT, h, hc₀], hp, hq⟩)
  have hrel : StateCircles.graphSetoid D.edge (D.smooth fun _ => true)
      (D.smooth fun _ => false) Prod.fst (insert c₀ ∅)
        (Quotient.mk'' (c, 0)) (Quotient.mk'' (D.smooth (fun _ => true) (c, 0))) := by
    by_contra hn
    have h2 := Setoid.card_quotient_sup_ofPair_of_not_rel _ hn
    rw [← h.graphSetoid_insert (insert c₀ ∅) (c := c) (d := ((c, 0) : D.Dart)) rfl] at h2
    unfold StateCircles.numComponentsB at hsub hsingle h1
    unfold groundCircles at hsingle hloss
    omega
  rw [h.graphSetoid_insert ∅ (d := ((c₀, 0) : D.Dart)) rfl, StateCircles.graphSetoid_empty,
    Setoid.sup_ofPair_rel] at hrel
  have hc02 : (∃ i', D.groundCircleRel (c, 0) (c₀, i')) ∧
      ∃ i', D.groundCircleRel (c, 2) (c₀, i') := by
    rcases hrel with he | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact absurd (Quotient.exact he) (hne c)
    · exact ⟨⟨0, Quotient.exact ha⟩, 2, Setoid.trans' _ (Setoid.symm' _ (hopp c))
        (Setoid.trans' _ (Setoid.symm' _ (Quotient.exact hb)) (hopp c₀))⟩
    · exact ⟨⟨2, Setoid.trans' _ (Quotient.exact ha) (hopp c₀)⟩, 0,
        Setoid.trans' _ (Setoid.symm' _ (hopp c)) (Setoid.symm' _ (Quotient.exact hb))⟩
  have key : ∀ b (i : ZMod 4), i = 0 ∨ i = 2 ∨ VertexLocal.next b false i = 0 ∨
      VertexLocal.next b false i = 2 := by decide
  have hstep := groundCircleRel_next c i
  rcases key (D.oddOver c) i with rfl | rfl | h | h
  · exact hc02.1
  · exact hc02.2
  · rw [h] at hstep
    exact hc02.1.imp fun _ h' => Setoid.trans' _ hstep h'
  · rw [h] at hstep
    exact hc02.2.imp fun _ h' => Setoid.trans' _ hstep h'

/-- On a circle that passes no `B`-smoothing of a state, the turning is that of the all-`A`
state. -/
theorem circleTurn_eq_of_forall_eq_false {s : D.State} {e : D.Dart}
    (hs : ∀ e', D.groundCircleRel e e' → s e'.1 = false) :
    D.circleTurn τ s e = D.circleTurn τ (fun _ => false) e := by
  have hcorner : ∀ e', D.groundCircleRel e e' → s (D.edge e').1 = false := fun e' h =>
    hs _ ((circleSetoid_edge_iff _ _ _).2 h)
  have hstep : ∀ e', D.groundCircleRel e e' →
      D.smooth s (D.edge e') = D.smooth (fun _ => false) (D.edge e') := fun e' h => by
    rw [← Prod.mk.eta (p := D.edge e'), smooth_mk, smooth_mk, hcorner e' h]
  have hpow : ∀ n : ℕ, ((D.smoothPerm s * D.edgePerm) ^ n) e =
      ((D.smoothPerm (fun _ => false) * D.edgePerm) ^ n) e ∧
        D.groundCircleRel e (((D.smoothPerm (fun _ => false) * D.edgePerm) ^ n) e) := fun n => by
    induction n with
    | zero => exact ⟨rfl, Setoid.refl' _ e⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
      exact ⟨hstep _ ih.2,
        (circleSetoid_smooth_iff _ _ _).2 ((circleSetoid_edge_iff _ _ _).2 ih.2)⟩
  have hsame : ∀ e', (D.smoothPerm s * D.edgePerm).SameCycle e e' ↔
      (D.smoothPerm (fun _ => false) * D.edgePerm).SameCycle e e' := fun e' => by
    constructor <;> intro h <;> obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
    · exact ⟨n, by rw [zpow_natCast]; exact (hpow n).1.symm⟩
    · exact ⟨n, by rw [zpow_natCast]; exact (hpow n).1⟩
  refine sum_congr (filter_congr fun e' _ => hsame e') fun e' he' => ?_
  obtain ⟨n, -, rfl⟩ := ((mem_filter.1 he').2).exists_pow_eq'
  simp only [turnWeight, cornerTurn, hcorner _ (hpow n).2]

/-- The crossing form of spin vectors is a sum over the crossings. -/
theorem crossForm_spinVec (x y : D.Dart → Bool) : crossForm (spinVec x) (spinVec y) =
    ∑ c, VertexLocal.mixedWith (D.oddOver c) (fun i => x (c, i)) (fun i => y (c, i)) := by
  rw [crossForm, sum_underDarts]
  refine sum_congr rfl fun c _ => ?_
  simp only [underSum, VertexLocal.mixedWith, isOver_eq, bPartner, smooth_mk, spinVec]
  rfl

section Ground

variable (hτ : D.IsStateTurning τ)
include hτ

/-- The flow that turns one circle of the all-`A` state round has a potential on the faces, which
only changes across that circle. -/
theorem exists_side_potential (d : D.Dart) :
    ∃ p : D.Dart → ℚ, (∀ e, p (D.edge e) = p (D.rot e)) ∧
      (∀ e, ¬ D.groundCircleRel d e → p (D.rot e) = p e) ∧
      ∀ e, D.groundCircleRel d e → p (D.rot e) = p e + if groundOut τ e then 1 else -1 := by
  classical
  have g1 := groundOut_edge hτ
  have g2 := groundOut_smooth hτ
  set x := D.flipCircle (fun _ => false) d (groundOut τ) with hx
  have x1 : ∀ e, x (D.edge e) = !x e := flipCircle_edge g1 _ d
  have x2 : ∀ e, x (D.smooth (fun _ => false) e) = !x e := flipCircle_smooth g2 d
  have hsum : ∀ (y : D.Dart → Bool), (∀ e, y (D.smooth (fun _ => false) e) = !y e) → ∀ c,
      ∑ i : ZMod 4, spinVec y (c, i) = 2 := fun y hy c =>
    VertexLocal.balanced_of_false (D.oddOver c) (fun i => y (c, i)) fun i => by
      have := hy (c, i)
      rwa [smooth_mk] at this
  obtain ⟨p, hp, hpz⟩ := D.isPlanar.exists_flow_potential
    (fun e => spinVec x e - spinVec (groundOut τ) e)
    (fun e => by
      simp only [spinVec, g1, x1]
      cases x e <;> cases groundOut τ e <;> simp)
    (fun c => by rw [sum_sub_distrib, hsum _ x2, hsum _ g2, sub_self])
  have hp' : ∀ e, p (D.edge e) = p (D.rot e) := fun e => by
    have := hp (D.edge e)
    rw [D.edge_edge] at this
    exact this.symm
  refine ⟨p, hp', fun e he => ?_, fun e he => ?_⟩
  · have := hpz e
    simp only [hx, flipCircle, spinVec, if_neg he, sub_self, Int.cast_zero] at this
    rw [← hp']
    linarith
  · have := hpz e
    simp only [hx, flipCircle, spinVec, if_pos he] at this
    rw [← hp']
    cases hg : groundOut τ e <;> simp [hg] at this ⊢ <;> linarith

/-- **Circles of an adequate diagram lie on one side of one another.** Under darts on one circle,
whose crossings lead to one other circle, point alike. -/
theorem groundOut_eq_of_circleSetoid (hA : D.IsAAdequate) {d d' : D.Dart}
    (hd : D.isOver d = false) (hd' : D.isOver d' = false) (h : D.groundCircleRel d d')
    (h' : D.groundCircleRel (D.bPartner d) (D.bPartner d')) :
    groundOut τ d = groundOut τ d' := by
  classical
  obtain ⟨p, hp', hdiff, hflip⟩ := exists_side_potential hτ d
  have g1 := groundOut_edge hτ
  have g2 := groundOut_smooth hτ
  have hb : ¬ D.groundCircleRel d (D.bPartner d) := fun hcon => by
    obtain ⟨c, i⟩ := d
    rw [isOver_eq] at hd
    exact not_groundCircleRel_add_two hA c i (Setoid.trans' _ hcon (groundCircleRel_bPartner hd))
  have hunder : ∀ e, D.isOver e = false → D.smooth (fun _ => false) e = D.rot e := by
    rintro ⟨c, i⟩ he
    rw [isOver_eq] at he
    rw [smooth_mk, (VertexLocal.next_of_label _ i he).1]
    rfl
  have inv : ∀ F : D.Dart → ℚ, (∀ e, D.isOver e = false → F (D.rot e) = F e) →
      ∀ e, F (D.smooth (fun _ => false) e) = F e := fun F hF e => by
    cases he : D.isOver e with
    | false => rw [hunder e he, hF e he]
    | true =>
      have hover : D.isOver (D.smooth (fun _ => false) e) = false := by
        obtain ⟨c, i⟩ := e
        rw [isOver_eq] at he
        rw [smooth_mk, isOver_eq]
        exact VertexLocal.label_next_false _ _ he
      have h1 := hF _ hover
      rw [← hunder _ hover, D.smooth_involutive] at h1
      exact h1.symm
  -- the value on the left of the circle
  let L : D.Dart → ℚ := fun e =>
    if D.groundCircleRel d e then p e + (if groundOut τ e then 0 else -1) else 0
  have hL : L d = L d' := by
    refine eq_of_circleSetoid L (fun e => ?_) (inv L fun e he => ?_) h
    · have hc := circleSetoid_edge_iff (fun _ => false) d e
      by_cases hR : D.groundCircleRel d e
      · simp only [L, if_pos hR, if_pos (hc.2 hR), hp', hflip e hR, g1]
        cases groundOut τ e <;> norm_num
      · simp only [L, if_neg hR, if_neg (mt hc.1 hR)]
    · have hc := circleSetoid_smooth_iff (fun _ => false) d e
      rw [hunder e he] at hc
      by_cases hR : D.groundCircleRel d e
      · have hg : groundOut τ (D.rot e) = !groundOut τ e := by rw [← hunder e he, g2]
        simp only [L, if_pos hR, if_pos (hc.2 hR), hflip e hR, hg]
        cases groundOut τ e <;> norm_num
      · simp only [L, if_neg hR, if_neg (mt hc.1 hR)]
  -- the value along the other circle
  let M : D.Dart → ℚ := fun e => if D.groundCircleRel (D.bPartner d) e then p e else 0
  have hM : M (D.bPartner d) = M (D.bPartner d') := by
    have hrot : ∀ e, D.groundCircleRel (D.bPartner d) e → p (D.rot e) = p e := fun e he =>
      hdiff e fun hde => hb (Setoid.trans' _ hde (Setoid.symm' _ he))
    refine eq_of_circleSetoid M (fun e => ?_) (inv M fun e he => ?_) h'
    · simp only [M, circleSetoid_edge_iff]
      split_ifs with hR <;> try rfl
      rw [hp', hrot e hR]
    · have hc := circleSetoid_smooth_iff (fun _ => false) (D.bPartner d) e
      rw [hunder e he] at hc
      simp only [M, hc]
      split_ifs with hR <;> try rfl
      exact hrot e hR
  have hside : ∀ e, D.isOver e = false → D.groundCircleRel (D.bPartner d) (D.bPartner e) →
      p (D.bPartner e) = p e := by
    intro e he hbe
    have h1 := hdiff _ fun hcon => hb (Setoid.trans' _ hcon (Setoid.symm' _ hbe))
    obtain ⟨c, i⟩ := e
    rw [isOver_eq] at he
    rw [bPartner, smooth_mk, (VertexLocal.next_of_label _ i he).2.1] at h1 ⊢
    rw [← h1]
    congr 1
    exact Prod.ext rfl (sub_add_cancel i 1)
  simp only [L, if_pos (Setoid.refl' _ d), if_pos h] at hL
  simp only [M, if_pos (Setoid.refl' _ (D.bPartner d)), if_pos h',
    hside d hd (Setoid.refl' _ _), hside d' hd' h'] at hM
  cases hg : groundOut τ d <;> cases hg' : groundOut τ d' <;> simp [hg, hg', hM] at hL ⊢

/-- Where every circle of `c` passes `c'`, each under dart of `c` has one of `c'` on its circle,
which points alike. -/
theorem exists_under_of_forall_exists (hA : D.IsAAdequate) {c c' : D.Crossing}
    (h : ∀ i, ∃ i', D.groundCircleRel (c, i) (c', i')) {i : ZMod 4}
    (hi : VertexLocal.label (D.oddOver c) i = false) :
    ∃ i', VertexLocal.label (D.oddOver c') i' = false ∧ D.groundCircleRel (c, i) (c', i') ∧
      D.groundCircleRel (c, i + 2) (c', i' + 2) ∧ groundOut τ (c, i) = groundOut τ (c', i') := by
  have hget : ∀ j, ∃ i', VertexLocal.label (D.oddOver c') i' = false ∧
      D.groundCircleRel (c, j) (c', i') := by
    intro j
    obtain ⟨k, hk⟩ := h j
    cases hl : VertexLocal.label (D.oddOver c') k with
    | false => exact ⟨k, hl, hk⟩
    | true =>
      exact ⟨_, VertexLocal.label_next_false _ _ hl,
        Setoid.trans' _ hk (groundCircleRel_next c' k)⟩
  obtain ⟨i', hl', h'⟩ := hget i
  obtain ⟨k, hlk, hk⟩ := hget (i + 2)
  rcases VertexLocal.eq_or_eq_add_two_of_label _ _ _ hl' hlk with rfl | rfl
  · exact absurd (Setoid.trans' _ h' (Setoid.symm' _ hk)) (not_groundCircleRel_add_two hA c i)
  exact ⟨i', hl', h', hk, groundOut_eq_of_circleSetoid hτ hA (by rwa [isOver_eq])
    (by rwa [isOver_eq]) h' (Setoid.trans' _ (groundCircleRel_bPartner hi)
      (Setoid.trans' _ hk (Setoid.symm' _ (groundCircleRel_bPartner hl'))))⟩

/-- Crossings between the same two circles have as many leaving under darts. -/
theorem underCount_groundOut_eq (hA : D.IsAAdequate) {c c' : D.Crossing}
    (h : ∀ i, ∃ i', D.groundCircleRel (c, i) (c', i')) :
    VertexLocal.underCount (D.oddOver c) (fun i => groundOut τ (c, i)) =
      VertexLocal.underCount (D.oddOver c') fun i => groundOut τ (c', i) := by
  obtain ⟨i, hi⟩ := VertexLocal.exists_label_eq_false (D.oddOver c)
  obtain ⟨i', hi', -, h2, hg⟩ := exists_under_of_forall_exists hτ hA h hi
  obtain ⟨k, hk, hk1, -, hg2⟩ :=
    exists_under_of_forall_exists hτ hA h (VertexLocal.next_of_label _ i hi).2.2.2
  rcases VertexLocal.eq_or_eq_add_two_of_label _ _ _ hi' hk with rfl | rfl
  · exact absurd (Setoid.trans' _ (Setoid.symm' _ hk1) h2) (not_groundCircleRel_add_two hA c' k)
  rw [VertexLocal.underCount_eq _ _ i hi, VertexLocal.underCount_eq _ _ i' hi', hg, hg2]

omit hτ in
/-- The exponent of a crossing is at most that of its smoothing. -/
theorem coarse_le_fine_spinSmoothing {x : D.Dart → Bool} (hx : D.IsSpinState x) (c : D.Crossing) :
    0 ≤ VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) -
      VertexLocal.coarse (D.oddOver c) fun i => x (c, i) := by
  rcases (VertexLocal.smoothing_spec (D.oddOver c) (fun i => x (c, i)) (hx.2 c)).2 with h | h <;>
    simp only [spinSmoothing] <;> omega

/-- The turning of a spin state other than the ground state stays `8` below what its smoothing
allows. -/
theorem eight_le_groundCircles_sub (hA : D.IsAAdequate) {x : D.Dart → Bool}
    (hx : D.IsSpinState x) (hne : x ≠ groundOut τ) :
    8 ≤ 4 * (D.groundCircles : ℤ) +
        4 * ((univ.filter fun c => spinSmoothing x c = true).card : ℤ) -
          ∑ d with x d = true, D.turnWeight τ (spinSmoothing x) d := by
  classical
  obtain ⟨j, hj, hj'⟩ := exists_sum_turnWeight hτ (spinSmoothing x) hx.1 hx.smooth_spinSmoothing
  by_cases hB : ∃ c, spinSmoothing x c = true
  · obtain ⟨c, hc⟩ := hB
    have := numCircles_add_two_le hA hc
    omega
  · have hs : spinSmoothing x = fun _ => false := funext fun c => by
      simpa using not_exists.1 hB c
    rw [hs] at hj hj' ⊢
    have : j ≠ 0 := fun hj0 => hne (eq_of_circleTurn_eq_four hτ hx.1 (groundOut_edge hτ)
      (hj'.1 hj0) fun d hd => by simpa [groundOut] using hd)
    simp only [Bool.false_eq_true, filter_false, card_empty]
    unfold groundCircles
    omega

/-- **A crossing without leaving under darts costs twice.** -/
theorem sixteen_le_vertexDrop_one (hA : D.IsAAdequate) {x : D.Dart → Bool}
    (hx : D.IsSpinState x) (hne : x ≠ groundOut τ) {c : D.Crossing}
    (hu : VertexLocal.underCount (D.oddOver c) (fun i => x (c, i)) = 0) :
    16 ≤ vertexDrop τ 1 (spinVec x) := by
  rw [vertexDrop_one_eq hx.1 (spinSmoothing x)]
  have h := eight_le_groundCircles_sub hτ hA hx hne
  have h' := single_le_sum (fun c _ => coarse_le_fine_spinSmoothing hx c) (mem_univ c)
  have h8 : VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) =
      VertexLocal.coarse (D.oddOver c) (fun i => x (c, i)) + 8 :=
    ((VertexLocal.smoothing_spec _ _ (hx.2 c)).2).resolve_left
      (VertexLocal.fine_ne_coarse_of_underCount _ _ (hx.2 c) hu)
  omega

/-- A state that loses two circles between two of the ground state does not have its circles all
turning left when one leaving under dart of the ground state is at a `B`-smoothing. -/
theorem underCount_groundOut_ne_one (hA : D.IsAAdequate) {x : D.Dart → Bool}
    (hx : D.IsSpinState x) {c₀ : D.Crossing} (hc₀ : spinSmoothing x c₀ = true)
    (hloss : StateCircles.numCircles D.edge (D.smooth (spinSmoothing x)) + 2 =
      D.groundCircles + (univ.filter fun c => spinSmoothing x c = true).card)
    (hleft : ∀ d, x d = true → D.circleTurn τ (spinSmoothing x) d = 4) :
    VertexLocal.underCount (D.oddOver c₀) (fun i => groundOut τ (c₀, i)) ≠ 1 := by
  classical
  intro hu
  set s := spinSmoothing x with hsdef
  obtain ⟨i₀, hi₀, hg₀, hg₀'⟩ : ∃ i, VertexLocal.label (D.oddOver c₀) i = false ∧
      groundOut τ (c₀, i) = true ∧ groundOut τ (c₀, i + 2) = false := by
    obtain ⟨i, hi⟩ := VertexLocal.exists_label_eq_false (D.oddOver c₀)
    rw [VertexLocal.underCount_eq _ _ i hi] at hu
    cases hgi : groundOut τ (c₀, i) <;> cases hgi2 : groundOut τ (c₀, i + 2) <;>
      simp [hgi, hgi2] at hu
    · exact ⟨i + 2, (VertexLocal.next_of_label _ i hi).2.2.2, hgi2, by
        rwa [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]⟩
    · exact ⟨i, hi, hgi, hgi2⟩
  -- the ground state with one of the two circles turned round follows both smoothings
  set y := D.flipCircle (fun _ => false) (c₀, i₀) (groundOut τ) with hy
  have y1 : ∀ d, y (D.edge d) = !y d := flipCircle_edge (groundOut_edge hτ) _ _
  have yA : ∀ c i, y (c, VertexLocal.next (D.oddOver c) false i) = !y (c, i) := fun c i => by
    rw [← D.smooth_mk (fun _ => false)]
    exact flipCircle_smooth (groundOut_smooth hτ) _ (c, i)
  have yu : ∀ c, s c = true → VertexLocal.underCount (D.oddOver c) (fun i => y (c, i)) = 0 := by
    intro c hc
    have hval : ∀ i, VertexLocal.label (D.oddOver c) i = false → y (c, i) = false := by
      intro i hi
      obtain ⟨i', hi', hR, -, hg⟩ := exists_under_of_forall_exists hτ hA
        (forall_exists_groundCircleRel hA hc hc₀ (by omega)) hi
      rcases VertexLocal.eq_or_eq_add_two_of_label _ _ _ hi₀ hi' with rfl | rfl
      · simp [hy, flipCircle, if_pos (Setoid.symm' _ hR), hg, hg₀]
      · have hnot : ¬ D.groundCircleRel (c₀, i₀) (c, i) := fun hcon =>
          not_groundCircleRel_add_two hA c₀ i₀ (Setoid.trans' _ hcon hR)
        simp [hy, flipCircle, if_neg hnot, hg, hg₀']
    obtain ⟨i, hi⟩ := VertexLocal.exists_label_eq_false (D.oddOver c)
    rw [VertexLocal.underCount_eq _ _ i hi, hval i hi,
      hval _ (VertexLocal.next_of_label _ i hi).2.2.2]
    simp
  have ys : ∀ d, y (D.smooth s d) = !y d := by
    rintro ⟨c, i⟩
    rw [smooth_mk]
    cases hc : s c with
    | false => exact yA c i
    | true => exact (VertexLocal.corner_of_false _ (fun i => y (c, i)) (yA c) (yu c hc)).1 i
  have hsum := sum_turnWeight_flipCircle hτ (groundOut_edge hτ) (groundOut_smooth hτ) hg₀
  rw [← hy, sum_turnWeight_groundOut hτ,
    show D.circleTurn τ (fun _ => false) (c₀, i₀) = 4 by simpa [groundOut] using hg₀,
    sum_turnWeight_eq y1] at hsum
  obtain ⟨j, hj, hj'⟩ := exists_sum_turnWeight hτ s y1 ys
  rw [sum_turnWeight_eq y1] at hj
  have hcorner : ∑ c, VertexLocal.corner (D.oddOver c) (s c) (fun i => y (c, i)) =
      (∑ c, VertexLocal.corner (D.oddOver c) false fun i => y (c, i)) +
        4 * ((univ.filter fun c => s c = true).card : ℤ) := by
    rw [← sum_boole (R := ℤ), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    cases hc : s c with
    | false => simp
    | true =>
      rw [(VertexLocal.corner_of_false _ (fun i => y (c, i)) (yA c) (yu c hc)).2]
      simp
  have hxy : x = y := eq_of_circleTurn_eq_four hτ hx.1 y1 hleft (hj'.1 (by omega))
  have hA₀ : s c₀ = false := by
    rw [hsdef, hxy]
    exact VertexLocal.smoothing_eq_false _ _ (yA c₀)
  simp [hA₀] at hc₀

/-- Directions along the all-`A` state with two circles turning right stay `16` below the
turning of the ground state. -/
theorem sum_turnWeight_add_sixteen_le {x : D.Dart → Bool} (h1 : ∀ d, x (D.edge d) = !x d)
    (h2 : ∀ d, x (D.smooth (fun _ => false) d) = !x d) {a b : D.Dart} (hxa : x a = true)
    (hxb : x b = true) (ha : D.circleTurn τ (fun _ => false) a = -4)
    (hb : D.circleTurn τ (fun _ => false) b = -4) (hab : ¬ D.groundCircleRel a b) :
    ∑ d with x d = true, D.turnWeight τ (fun _ => false) d + 16 ≤
      4 * (D.groundCircles : ℤ) := by
  classical
  set y := D.flipCircle (fun _ => false) a x with hy
  have y1 : ∀ d, y (D.edge d) = !y d := flipCircle_edge h1 _ _
  have y2 : ∀ d, y (D.smooth (fun _ => false) d) = !y d := flipCircle_smooth h2 _
  have hyb : y b = true := by simp [hy, flipCircle, if_neg hab, hxb]
  have e₁ := sum_turnWeight_flipCircle hτ h1 h2 hxa
  have e₂ := sum_turnWeight_flipCircle hτ y1 y2 hyb
  rw [← hy, ha] at e₁
  rw [hb, e₁] at e₂
  obtain ⟨j, hj, -⟩ := exists_sum_turnWeight hτ (fun _ => false)
    (flipCircle_edge y1 (fun _ => false) b) (flipCircle_smooth y2 _)
  rw [hj] at e₂
  unfold groundCircles
  omega

/-- **A spin state of drop `8` has no mixed corners with the ground state.** -/
theorem crossForm_add_crossForm_eq_zero (hA : D.IsAAdequate) {x : D.Dart → Bool}
    (hx : D.IsSpinState x) (h8 : vertexDrop τ 1 (spinVec x) ≤ 8) :
    crossForm (spinVec x) (spinVec (groundOut τ)) +
      crossForm (spinVec (groundOut τ)) (spinVec x) = 0 := by
  classical
  have hu0 := underCount_groundOut_ne_zero hτ hA
  rcases eq_or_ne x (groundOut τ) with rfl | hne
  · rw [← cornerForm_one, cornerForm_one_groundOut hτ hA, add_zero]
  have hrest := eight_le_groundCircles_sub hτ hA hx hne
  rw [vertexDrop_one_eq hx.1 (spinSmoothing x)] at h8
  have hnn : ∀ c ∈ (univ : Finset D.Crossing), (0 : ℤ) ≤
      VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) -
        VertexLocal.coarse (D.oddOver c) fun i => x (c, i) := fun c _ =>
    coarse_le_fine_spinSmoothing hx c
  have hfine : ∀ c, VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) =
      VertexLocal.coarse (D.oddOver c) fun i => x (c, i) := fun c => by
    have h' := single_le_sum hnn (mem_univ c)
    refine ((VertexLocal.smoothing_spec (D.oddOver c) (fun i => x (c, i)) (hx.2 c)).2).resolve_right
      fun h => ?_
    have h'' : VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) =
        VertexLocal.coarse (D.oddOver c) (fun i => x (c, i)) + 8 := h
    omega
  rw [sum_eq_zero fun c _ => sub_eq_zero.2 (hfine c), zero_add] at h8
  rw [crossForm_spinVec, crossForm_spinVec, ← sum_add_distrib]
  refine sum_eq_zero fun c _ => ((VertexLocal.mixedWith_add_mixedWith (D.oddOver c)
    (fun i => x (c, i)) (fun i => groundOut τ (c, i)) (hx.2 c)
    (fun i => groundOut_follows hτ c i) (hu0 c) (hfine c)).resolve_right fun ⟨hu1, hcase⟩ => ?_)
  by_cases hB : ∃ c, spinSmoothing x c = true
  · obtain ⟨c₀, hc₀⟩ := hB
    obtain ⟨j, hj, hj'⟩ := exists_sum_turnWeight hτ (spinSmoothing x) hx.1 hx.smooth_spinSmoothing
    have hloss := numCircles_add_two_le hA hc₀
    have hleft := hj'.1 (by omega)
    refine underCount_groundOut_ne_one hτ hA hx hc₀ (by omega) hleft ?_
    rw [← hu1]
    refine (underCount_groundOut_eq hτ hA fun i => ?_).symm
    rcases hcase with hcs | hflip
    · exact forall_exists_groundCircleRel hA hcs hc₀ (by omega) i
    -- away from the two circles `x` is the ground state
    by_contra hfar
    have hsame : ∀ e, D.groundCircleRel (c, i) e → ∀ e', D.groundCircleRel e e' →
        spinSmoothing x e'.1 = false := fun e he ⟨c', k⟩ h' => by
      by_contra hcon
      obtain ⟨i', hi'⟩ := forall_exists_groundCircleRel hA (by simpa using hcon) hc₀ (by omega) k
      exact hfar ⟨i', Setoid.trans' _ he (Setoid.trans' _ h' hi')⟩
    have hout : ∀ e, D.groundCircleRel (c, i) e → x e = true → groundOut τ e = true :=
      fun e he hxe => by
        simp [groundOut, ← circleTurn_eq_of_forall_eq_false (hsame e he), hleft e hxe]
    cases hxi : x (c, i) with
    | true =>
      have h' := hout (c, i) (Setoid.refl' _ _) hxi
      have := hflip i
      simp [hxi, h'] at this
    | false =>
      have h' := hout (D.edge (c, i)) (StateCircles.circleSetoid_apply_left _ _ _)
        (by rw [hx.1, hxi]; rfl)
      rw [groundOut_edge hτ] at h'
      have := hflip i
      simp [hxi] at this h'
      simp [this] at h'
  · -- both circles through the crossing are turned round
    have hsA : spinSmoothing x = fun _ => false := funext fun c => by
      simpa using not_exists.1 hB c
    have hflip : ∀ i, x (c, i) = !groundOut τ (c, i) := hcase.resolve_left fun h => hB ⟨c, h⟩
    have x2 : ∀ d, x (D.smooth (fun _ => false) d) = !x d := hsA ▸ hx.smooth_spinSmoothing
    have hout : ∀ i, ∃ i', D.groundCircleRel (c, i) (c, i') ∧ x (c, i') = true := fun i => by
      cases hxi : x (c, i) with
      | true => exact ⟨i, Setoid.refl' _ _, hxi⟩
      | false =>
        refine ⟨_, groundCircleRel_next c i, ?_⟩
        rw [← D.smooth_mk (fun _ => false), x2, hxi]
        rfl
    obtain ⟨a, ha, hxa⟩ := hout 0
    obtain ⟨b, hb, hxb⟩ := hout 2
    have hright : ∀ i, x (c, i) = true → D.circleTurn τ (fun _ => false) (c, i) = -4 :=
      fun i hi => (hτ.2 _ _).resolve_left fun h4 => by
        have := hflip i
        simp [hi, groundOut, h4] at this
    have h16 := sum_turnWeight_add_sixteen_le hτ hx.1 x2 hxa hxb (hright a hxa) (hright b hxb)
      fun hcon => not_groundCircleRel_add_two hA c 0
        (by simpa using Setoid.trans' _ ha (Setoid.trans' _ hcon (Setoid.symm' _ hb)))
    simp only [hsA, Bool.false_eq_true, filter_false, card_empty] at h8
    omega

end Ground

end PD

end Diagram

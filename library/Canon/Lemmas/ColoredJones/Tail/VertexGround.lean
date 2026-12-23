/-
The ground state of the coloured vertex sum of an adequate diagram.
-/
import Canon.Diagram.Adequate
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.Diagram.CircleParity
import Mathlib.Data.Fintype.Pi

/-!
# The ground state of the vertex sum

For a state turning `τ` and a spin state `x`, a choice of one of two values on every dart, the
drop `Diagram.PD.vertexDrop` is the amount by which the exponent of the weight of `x` stays below
that of the ground state.  The weight is compared with a smoothing that `x` follows: at every
crossing the exponents agree up to a multiple of `8`, and every circle of the smoothing turns once.
For an `A`-adequate diagram the drop is a multiple of `8` and vanishes exactly on the ground
state, the directions in which the circles of the all-`A` state turn to the left.

## Main results

* `Diagram.PD.exists_sum_turnWeight`: the turning of a coherently directed state.
* `Diagram.PD.numCircles_add_two_le`: a state other than the all-`A` state of an adequate diagram.
* `Diagram.PD.eight_dvd_vertexDrop_one`, `Diagram.PD.eight_le_vertexDrop_one`,
  `Diagram.PD.vertexDrop_one_groundOut`, `Diagram.PD.cornerForm_one_groundOut`: the drops of
  spin states.
-/

open Finset

namespace Diagram

namespace VertexLocal

/-- The over label of the dart `i` of a crossing whose dart `1` has the label `b`. -/
def label (b : Bool) (i : ZMod 4) : Bool :=
  decide (i = 1 ∨ i = 3) == b

/-- The dart joined to `i` by the smoothing `t`. -/
def next (b t : Bool) (i : ZMod 4) : ZMod 4 :=
  if label b i = t then i + 1 else i - 1

/-- The quarter turns of the strands that arrive at the darts where `v` is `false`. -/
def corner (b t : Bool) (v : ZMod 4 → Bool) : ℤ :=
  ∑ i, if v i then 0 else if label b i = t then -1 else 1

/-- The exponent of a crossing with the smoothing `t`. -/
def fine (b t : Bool) (v : ZMod 4 → Bool) : ℤ :=
  (if t then -2 else 2) + corner b t v

/-- The number of under darts that arrive with a `B`-partner that leaves. -/
def mixedCount (b : Bool) (v : ZMod 4 → Bool) : ℤ :=
  ∑ i, if label b i = false then
    (1 - if v i then 1 else 0) * if v (next b true i) then 1 else 0 else 0

/-- The number of under darts that leave. -/
def underCount (b : Bool) (v : ZMod 4 → Bool) : ℤ :=
  ∑ i, if label b i = false then (if v i then 1 else 0) else 0

/-- The exponent of a crossing in the vertex sum. -/
def coarse (b : Bool) (v : ZMod 4 → Bool) : ℤ :=
  2 * (1 - 2 * mixedCount b v) + 2 * (underCount b v - 1)

/-- Two darts of the crossing leave. -/
def Balanced (v : ZMod 4 → Bool) : Prop :=
  (∑ i, if v i then (1 : ℤ) else 0) = 2

instance (v : ZMod 4 → Bool) : Decidable (Balanced v) := by
  unfold Balanced; infer_instance

/-- The values at the four darts of a crossing. -/
def values (p q r s : Bool) : ZMod 4 → Bool := fun i =>
  if i = 0 then p else if i = 1 then q else if i = 2 then r else s

/-- A function on the four darts is given by its four values. -/
theorem eq_values (v : ZMod 4 → Bool) : v = values (v 0) (v 1) (v 2) (v 3) := by
  funext i
  have h : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h i with rfl | rfl | rfl | rfl <;> rfl

/-- The smoothing followed by balanced values. -/
def smoothing (b : Bool) (v : ZMod 4 → Bool) : Bool :=
  decide (v (next b false 0) = v 0)

/-- Balanced values follow their smoothing, whose exponent exceeds that of the vertex sum by
`0` or `8`. -/
theorem smoothing_spec (b : Bool) (v : ZMod 4 → Bool) (hv : Balanced v) :
    (∀ i, v (next b (smoothing b v) i) = !v i) ∧
      (fine b (smoothing b v) v = coarse b v ∨ fine b (smoothing b v) v = coarse b v + 8) := by
  have key : ∀ b p q r s, let v := values p q r s; Balanced v →
      (∀ i, v (next b (smoothing b v) i) = !v i) ∧
        (fine b (smoothing b v) v = coarse b v ∨ fine b (smoothing b v) v = coarse b v + 8) := by
    decide
  rw [eq_values v] at hv ⊢
  exact key b _ _ _ _ hv

/-- Values that follow the `A`-smoothing are balanced. -/
theorem balanced_of_false (b : Bool) (v : ZMod 4 → Bool)
    (hv : ∀ i, v (next b false i) = !v i) : Balanced v := by
  have key : ∀ b p q r s, let v := values p q r s;
      (∀ i, v (next b false i) = !v i) → Balanced v := by decide
  rw [eq_values v] at hv ⊢
  exact key b _ _ _ _ hv

/-- Values that follow the `A`-smoothing with a leaving under dart have its exponent. -/
theorem coarse_of_false (b : Bool) (v : ZMod 4 → Bool)
    (hv : ∀ i, v (next b false i) = !v i) (hu : underCount b v ≠ 0) :
    mixedCount b v = 0 ∧ fine b false v = coarse b v := by
  have key : ∀ b p q r s, let v := values p q r s; (∀ i, v (next b false i) = !v i) →
      underCount b v ≠ 0 → mixedCount b v = 0 ∧ fine b false v = coarse b v := by decide
  rw [eq_values v] at hv hu ⊢
  exact key b _ _ _ _ hv hu

/-- Values that follow the `A`-smoothing without a leaving under dart follow the `B`-smoothing,
with four more quarter turns. -/
theorem corner_of_false (b : Bool) (v : ZMod 4 → Bool)
    (hv : ∀ i, v (next b false i) = !v i) (hu : underCount b v = 0) :
    (∀ i, v (next b true i) = !v i) ∧ corner b true v = corner b false v + 4 := by
  have key : ∀ b p q r s, let v := values p q r s; (∀ i, v (next b false i) = !v i) →
      underCount b v = 0 →
        (∀ i, v (next b true i) = !v i) ∧ corner b true v = corner b false v + 4 := by decide
  rw [eq_values v] at hv hu ⊢
  exact key b _ _ _ _ hv hu

end VertexLocal

namespace PD

variable {D : PD} {τ : D.Dart → ℤ}

/-- The circles through crossings of the all-`A` state. -/
noncomputable def groundCircles (D : PD) : ℕ :=
  StateCircles.numCircles D.edge (D.smooth fun _ => false)

/-- The amount by which the exponent of the weight of a state stays below that of the ground
state, in half quarter turns. -/
noncomputable def vertexDrop (τ : D.Dart → ℤ) (N : ℤ) (m : D.Dart → ℤ) : ℤ :=
  4 * N * D.groundCircles + 2 * D.numCrossings * N ^ 2 -
    (2 * D.weightAExponent N m + D.weightTurnExponent τ N m)

/-- The indicator of a spin state. -/
def spinVec (x : D.Dart → Bool) : D.Dart → ℤ := fun d => if x d then 1 else 0

/-- A spin state: one end of every arc leaves, and two darts of every crossing leave. -/
def IsSpinState (x : D.Dart → Bool) : Prop :=
  (∀ d, x (D.edge d) = !x d) ∧ ∀ c : D.Crossing, VertexLocal.Balanced fun i => x (c, i)

/-- The ground state: the directions in which the circles of the all-`A` state turn left. -/
def groundOut (τ : D.Dart → ℤ) (d : D.Dart) : Bool :=
  decide (D.circleTurn τ (fun _ => false) d = 4)

/-! ### Turning of directed circles -/

/-- The smoothing at a crossing is `VertexLocal.next` of the local data. -/
theorem smooth_mk (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.smooth s (c, i) = (c, VertexLocal.next (D.oddOver c) (s c) i) :=
  D.smooth_apply s c i

/-- The turning only depends on the directed circle. -/
theorem circleTurn_congr {s : D.State} {d e : D.Dart}
    (h : (D.smoothPerm s * D.edgePerm).SameCycle d e) :
    D.circleTurn τ s d = D.circleTurn τ s e := by
  classical
  refine sum_congr (filter_congr fun f _ => ?_) fun _ _ => rfl
  exact ⟨h.symm.trans, h.trans⟩

/-- The turning of a coherently directed state is four times the number of its circles, less
eight for each circle that turns to the right. -/
theorem exists_sum_turnWeight (hτ : D.IsStateTurning τ) (s : D.State) {x : D.Dart → Bool}
    (h1 : ∀ d, x (D.edge d) = !x d) (h2 : ∀ d, x (D.smooth s d) = !x d) :
    ∃ j : ℕ, ∑ d with x d = true, D.turnWeight τ s d =
        4 * (StateCircles.numCircles D.edge (D.smooth s) : ℤ) - 8 * j ∧
      (j = 0 ↔ ∀ d, x d = true → D.circleTurn τ s d = 4) := by
  classical
  set σ := D.smoothPerm s * D.edgePerm
  have hx : ∀ d e, σ.SameCycle d e → x d = x e := by
    have h : ∀ d, x (σ d) = x d := fun d => by
      show x (D.smooth s (D.edge d)) = _
      rw [h2, h1, Bool.not_not]
    intro d e hde
    obtain ⟨i, -, rfl⟩ := hde.exists_pow_eq'
    clear hde
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h]; exact ih
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let xq : Q → Bool := Quotient.lift x hx
  let wq : Q → ℤ := Quotient.lift (D.circleTurn τ s) fun d e h => circleTurn_congr h
  let flip : Q → Q := Quotient.map D.edge fun d e h =>
    InvolutionPair.sameCycle_apply_apply (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
      (D.smooth_involutive s) h
  have hflip : Function.Involutive flip := by
    rintro ⟨d⟩
    show Quotient.mk _ (D.edge (D.edge d)) = _
    rw [D.edge_edge]
    rfl
  have hxflip : ∀ q, xq (flip q) = !xq q := by
    rintro ⟨d⟩
    exact h1 d
  set P := univ.filter fun q => xq q = true with hP
  have hcard : P.card = StateCircles.numCircles D.edge (D.smooth s) := by
    have h3 : Nat.card Q = 2 * StateCircles.numCircles D.edge (D.smooth s) := by
      rw [← numCycles_eq_natCard]
      exact numCycles_mul_eq (α := D.edgePerm) (τ := D.smoothPerm s) D.edge_edge D.edge_ne
        (D.smooth_involutive s) (D.smooth_ne s)
    have h4 : (univ.filter fun q => ¬ xq q = true).card = P.card := by
      refine Finset.card_bij' (fun q _ => flip q) (fun q _ => flip q) ?_ ?_
        (fun q _ => hflip q) (fun q _ => hflip q) <;> intro q hq <;>
          simpa [hP, hxflip] using hq
    have h5 := card_filter_add_card_filter_not (s := (univ : Finset Q)) fun q => xq q = true
    rw [card_univ, ← Nat.card_eq_fintype_card, h3] at h5
    simp only [← hP] at h5
    omega
  refine ⟨(P.filter fun q => wq q = -4).card, ?_, ?_⟩
  · have h3 : ∑ d with x d = true, D.turnWeight τ s d = ∑ q ∈ P, wq q := by
      refine (sum_fiberwise_of_maps_to (g := Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
        (fun d hd => ?_) _).symm.trans (sum_congr rfl ?_)
      · simpa [hP, xq] using hd
      · rintro ⟨d⟩ hq
        have hd : x d = true := (mem_filter.1 hq).2
        refine sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨-, he⟩
          exact (Quotient.exact he).symm
        · intro he
          exact ⟨hx d e he ▸ hd, Quotient.sound he.symm⟩
    have h4 : ∀ q, wq q = 4 - 8 * if wq q = -4 then 1 else 0 := by
      rintro ⟨d⟩
      rcases hτ.2 s d with h | h <;> simp [wq, h]
    rw [h3, sum_congr rfl fun q _ => h4 q, sum_sub_distrib, sum_const, ← mul_sum, sum_boole,
      hcard]
    simp [mul_comm]
  · rw [card_eq_zero, filter_eq_empty_iff]
    refine ⟨fun h d hd => (hτ.2 s d).resolve_right fun hw => ?_, fun h => ?_⟩
    · exact h (x := Quotient.mk _ d) (by simpa [hP, xq] using hd) hw
    · rintro ⟨d⟩ hq hw
      have hd := h d (mem_filter.1 hq).2
      change D.circleTurn τ s d = -4 at hw
      omega

/-! ### Spin states against smoothings -/

/-- The sum of the turns of a coherently directed state, by arcs and crossings. -/
theorem sum_turnWeight_eq {x : D.Dart → Bool} (h1 : ∀ d, x (D.edge d) = !x d) (s : D.State) :
    ∑ d with x d = true, D.turnWeight τ s d =
      ∑ d, τ d * spinVec x d +
        ∑ c, VertexLocal.corner (D.oddOver c) (s c) fun i => x (c, i) := by
  have h2 : ∑ d with x d = true, D.cornerTurn s (D.edge d) =
      ∑ d, if x d then 0 else D.cornerTurn s d := by
    rw [sum_filter]
    exact Fintype.sum_equiv D.edgePerm _ _ fun d => by
      show _ = if x (D.edge d) then 0 else D.cornerTurn s (D.edge d)
      rw [h1]
      cases x d <;> rfl
  simp only [turnWeight, sum_add_distrib, h2]
  refine congrArg₂ _ ?_ ?_
  · rw [sum_filter]
    exact sum_congr rfl fun d _ => by simp [spinVec]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    simp [cornerTurn, isOver_eq, VertexLocal.label]

/-- The under sum of a spin state is its local under count. -/
theorem underSum_spinVec (x : D.Dart → Bool) (c : D.Crossing) :
    D.underSum (spinVec x) c = VertexLocal.underCount (D.oddOver c) fun i => x (c, i) := by
  simp [underSum, VertexLocal.underCount, spinVec, isOver_eq, VertexLocal.label]

/-- The corner form of a spin state is the sum of the local mixed counts. -/
theorem cornerForm_spinVec (x : D.Dart → Bool) :
    D.cornerForm 1 (spinVec x) =
      ∑ c, VertexLocal.mixedCount (D.oddOver c) fun i => x (c, i) := by
  rw [cornerForm, sum_underDarts]
  refine sum_congr rfl fun c _ => ?_
  simp only [underSum, VertexLocal.mixedCount, isOver_eq, bPartner, smooth_mk, spinVec]
  rfl

/-- The drop of a spin state against a smoothing. -/
theorem vertexDrop_one_eq {x : D.Dart → Bool} (h1 : ∀ d, x (D.edge d) = !x d) (s : D.State) :
    vertexDrop τ 1 (spinVec x) =
      ∑ c, (VertexLocal.fine (D.oddOver c) (s c) (fun i => x (c, i)) -
          VertexLocal.coarse (D.oddOver c) fun i => x (c, i)) +
        (4 * (D.groundCircles : ℤ) + 4 * ((univ.filter fun c => s c = true).card : ℤ) -
          ∑ d with x d = true, D.turnWeight τ s d) := by
  have hB : ∑ c, (if s c then (-2 : ℤ) else 2) =
      2 * D.numCrossings - 4 * ((univ.filter fun c => s c = true).card : ℤ) := by
    rw [← sum_boole (R := ℤ), mul_sum,
      show (2 : ℤ) * D.numCrossings = ∑ _c : D.Crossing, (2 : ℤ) by simp [mul_comm],
      ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by cases s c <;> simp
  rw [sum_turnWeight_eq h1]
  simp only [vertexDrop, weightAExponent, weightTurnExponent, transferSum, cornerForm_spinVec,
    underSum_spinVec, VertexLocal.fine, VertexLocal.coarse, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, hB, sum_const, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- A state of an `A`-adequate diagram with a `B`-smoothing has at most as many circles as the
all-`A` state plus the number of its `B`-smoothings, less two. -/
theorem numCircles_add_two_le (hA : D.IsAAdequate) {s : D.State} {c : D.Crossing}
    (hc : s c = true) :
    StateCircles.numCircles D.edge (D.smooth s) + 2 ≤
      D.groundCircles + (univ.filter fun c => s c = true).card := by
  classical
  set T := univ.filter fun c => s c = true with hT
  have h := D.isSmoothingPair.symm
  have hs : StateCircles.statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
      (Prod.fst : D.Dart → D.Crossing) T = D.smooth s := by
    conv_rhs => rw [smooth_eq_statePairing]
    rw [← StateCircles.statePairing_compl (univ.filter fun c => s c = false)]
    congr 1
    ext c'
    simp [hT]
  have h1 := h.numCircles_add_le T
  rw [hs] at h1
  have hcT : insert c (∅ : Finset D.Crossing) ⊆ T := by simp [hT, hc]
  have hne : ¬ StateCircles.circleSetoid D.edge (D.smooth fun _ => false) (c, 0)
      (D.smooth (fun _ => true) (c, 0)) := by
    intro hrel
    have h' := (D.stateGraph_loopless_iff _).1 hA c
    refine h' ((D.dartCircle_eq_iff_circleSetoid _ _ _).2 ?_)
    refine Setoid.trans' _ hrel ?_
    have he := D.smooth_false_smooth_true (c, 0)
    have h0 := StateCircles.circleSetoid_apply_right D.edge (D.smooth fun _ => false)
      (D.smooth (fun _ => true) (c, 0))
    rw [he] at h0
    simpa [opp] using h0
  have hk : StateCircles.numComponentsB D.edge (D.smooth fun _ => true)
      (D.smooth fun _ => false) Prod.fst T + 1 ≤ D.groundCircles := by
    have h2 : StateCircles.numComponentsB D.edge (D.smooth fun _ => true)
        (D.smooth fun _ => false) Prod.fst T ≤ StateCircles.numComponentsB D.edge
          (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst (insert c ∅) :=
      Setoid.card_quotient_le_of_le (Setoid.eqvGen_mono fun p q ⟨d, hd, hp, hq⟩ =>
        ⟨d, hcT hd, hp, hq⟩)
    have h3 : StateCircles.numComponentsB D.edge (D.smooth fun _ => true)
        (D.smooth fun _ => false) Prod.fst (insert c ∅) + 1 = D.groundCircles := by
      rw [StateCircles.numComponentsB, h.graphSetoid_insert ∅ (d := ((c, 0) : D.Dart)) rfl,
        Setoid.card_quotient_sup_ofPair_of_not_rel _ (by
          rw [StateCircles.graphSetoid_empty]
          exact fun he => hne (Quotient.exact he)), StateCircles.graphSetoid_empty]
      exact Nat.card_congr Setoid.quotientBotEquiv
    omega
  unfold groundCircles at hk ⊢
  omega

/-- The parity of the circles of a state through crossings. -/
theorem numCircles_add_card_mod_two' (s : D.State) :
    (StateCircles.numCircles D.edge (D.smooth s) + (univ.filter fun c => s c = true).card) % 2 =
      D.groundCircles % 2 := by
  have h := D.isPlanar.numCircles_add_card_mod_two s fun _ => false
  rw [numCircles_eq, numCircles_eq] at h
  simp only [Bool.false_eq_true, filter_false, card_empty, add_zero] at h
  unfold groundCircles
  omega

/-- The smoothing that a spin state follows, `A` where it can be. -/
def spinSmoothing (x : D.Dart → Bool) : D.State := fun c =>
  VertexLocal.smoothing (D.oddOver c) fun i => x (c, i)

/-- A spin state alternates along the smoothing that it follows. -/
theorem IsSpinState.smooth_spinSmoothing {x : D.Dart → Bool} (hx : D.IsSpinState x) (d : D.Dart) :
    x (D.smooth (spinSmoothing x) d) = !x d := by
  obtain ⟨c, i⟩ := d
  rw [smooth_mk]
  exact (VertexLocal.smoothing_spec (D.oddOver c) (fun i => x (c, i)) (hx.2 c)).1 i

variable (hτ : D.IsStateTurning τ)
include hτ

/-- The drop of a spin state is a sum of multiples of `8` and of four times the loss of circles
of its smoothing. -/
theorem exists_vertexDrop_one_eq {x : D.Dart → Bool} (hx : D.IsSpinState x) :
    ∃ n j : ℕ, vertexDrop τ 1 (spinVec x) = 8 * n + 8 * j +
        4 * ((D.groundCircles : ℤ) + (univ.filter fun c => spinSmoothing x c = true).card -
          StateCircles.numCircles D.edge (D.smooth (spinSmoothing x))) ∧
      (j = 0 ↔ ∀ d, x d = true → D.circleTurn τ (spinSmoothing x) d = 4) := by
  classical
  obtain ⟨j, hj, hj'⟩ := exists_sum_turnWeight hτ (spinSmoothing x) hx.1 hx.smooth_spinSmoothing
  refine ⟨(univ.filter fun c => ¬ VertexLocal.fine (D.oddOver c) (spinSmoothing x c)
    (fun i => x (c, i)) = VertexLocal.coarse (D.oddOver c) fun i => x (c, i)).card, j, ?_, hj'⟩
  rw [vertexDrop_one_eq hx.1 (spinSmoothing x), hj]
  have hn : ∀ c, VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) -
      VertexLocal.coarse (D.oddOver c) (fun i => x (c, i)) =
      8 * if ¬ VertexLocal.fine (D.oddOver c) (spinSmoothing x c)
        (fun i => x (c, i)) = VertexLocal.coarse (D.oddOver c) (fun i => x (c, i))
        then 1 else 0 := by
    intro c
    have h : VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) =
          VertexLocal.coarse (D.oddOver c) (fun i => x (c, i)) ∨
        VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) =
          VertexLocal.coarse (D.oddOver c) (fun i => x (c, i)) + 8 :=
      (VertexLocal.smoothing_spec (D.oddOver c) (fun i => x (c, i)) (hx.2 c)).2
    rcases h with h | h
    · rw [if_neg (not_not.2 h), h]
      omega
    · rw [if_pos (by omega), h]
      omega
  rw [sum_congr rfl fun c _ => hn c, ← mul_sum, sum_boole]
  ring

/-- The ground state follows the all-`A` smoothing and changes along the arcs. -/
theorem groundOut_edge (d : D.Dart) : groundOut τ (D.edge d) = !groundOut τ d := by
  have h1 := D.circleTurn_edge hτ.1 (fun _ => false) d
  unfold groundOut
  rcases hτ.2 (fun _ => false) d with h | h <;> simp [h1, h]

/-- The ground state alternates along the all-`A` smoothing. -/
theorem groundOut_smooth (d : D.Dart) :
    groundOut τ (D.smooth (fun _ => false) d) = !groundOut τ d := by
  rw [← groundOut_edge hτ]
  have h : (D.smoothPerm (fun _ => false) * D.edgePerm).SameCycle (D.edge d)
      (D.smooth (fun _ => false) d) := by
    refine ⟨1, ?_⟩
    rw [zpow_one]
    show D.smooth (fun _ => false) (D.edge (D.edge d)) = D.smooth (fun _ => false) d
    rw [D.edge_edge]
  unfold groundOut
  rw [circleTurn_congr h]

/-- At each crossing the ground state follows the all-`A` smoothing. -/
theorem groundOut_follows (c : D.Crossing) (i : ZMod 4) :
    groundOut τ (c, VertexLocal.next (D.oddOver c) false i) = !groundOut τ (c, i) := by
  rw [← groundOut_smooth hτ (c, i), smooth_mk]

/-- The ground state is a spin state. -/
theorem isSpinState_groundOut : D.IsSpinState (groundOut τ) :=
  ⟨groundOut_edge hτ, fun c => VertexLocal.balanced_of_false (D.oddOver c) _ fun i =>
    groundOut_follows hτ c i⟩

/-- The turning of the ground state is four times the number of ground circles. -/
theorem sum_turnWeight_groundOut :
    ∑ d with groundOut τ d = true, D.turnWeight τ (fun _ => false) d =
      4 * (D.groundCircles : ℤ) := by
  obtain ⟨j, hj, hj'⟩ := exists_sum_turnWeight hτ (fun _ => false)
    (groundOut_edge hτ) (groundOut_smooth hτ)
  rw [hj, hj'.2 fun d hd => by simpa [groundOut] using hd, groundCircles]
  simp

variable (hA : D.IsAAdequate)
include hA

/-- At every crossing of an adequate diagram the ground state leaves at an under dart. -/
theorem underCount_groundOut_ne_zero (c : D.Crossing) :
    VertexLocal.underCount (D.oddOver c) (fun i => groundOut τ (c, i)) ≠ 0 := by
  classical
  intro hu
  obtain ⟨hB, hcorner⟩ := VertexLocal.corner_of_false (D.oddOver c) _
    (fun i => groundOut_follows hτ c i) hu
  let s : D.State := Function.update (fun _ => false) c true
  have hs : ∀ d, groundOut τ (D.smooth s d) = !groundOut τ d := by
    rintro ⟨c', i⟩
    rw [smooth_mk]
    rcases eq_or_ne c' c with rfl | h
    · simpa [s] using hB i
    · simpa [s, Function.update_of_ne h] using groundOut_follows hτ c' i
  obtain ⟨j, hj, -⟩ := exists_sum_turnWeight hτ s (groundOut_edge hτ) hs
  have hcard : (univ.filter fun c' => s c' = true).card = 1 := by
    rw [card_eq_one]
    refine ⟨c, ?_⟩
    ext c'
    rcases eq_or_ne c' c with rfl | h <;> simp [s, Function.update_of_ne, *]
  have hle := numCircles_add_two_le hA (s := s) (c := c) (by simp [s])
  rw [hcard] at hle
  have h0 := sum_turnWeight_groundOut hτ
  rw [sum_turnWeight_eq (groundOut_edge hτ)] at h0 hj
  have hdiff : ∑ c', (VertexLocal.corner (D.oddOver c') (s c') fun i => groundOut τ (c', i)) =
      (∑ c', VertexLocal.corner (D.oddOver c') false fun i => groundOut τ (c', i)) + 4 := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib,
      sum_eq_single c (fun c' _ h => by simp [s, Function.update_of_ne h]) (by simp)]
    simp [s, hcorner]
  omega

/-- The ground state has no mixed corner. -/
theorem cornerForm_one_groundOut : D.cornerForm 1 (spinVec (groundOut τ)) = 0 := by
  rw [cornerForm_spinVec]
  exact sum_eq_zero fun c _ => (VertexLocal.coarse_of_false (D.oddOver c) _
    (fun i => groundOut_follows hτ c i) (underCount_groundOut_ne_zero hτ hA c)).1

/-- The ground state has drop `0`. -/
theorem vertexDrop_one_groundOut : vertexDrop τ 1 (spinVec (groundOut τ)) = 0 := by
  rw [vertexDrop_one_eq (groundOut_edge hτ) fun _ => false, sum_turnWeight_groundOut hτ,
    sum_eq_zero fun c _ => by
      rw [(VertexLocal.coarse_of_false (D.oddOver c) _
        (fun i => groundOut_follows hτ c i) (underCount_groundOut_ne_zero hτ hA c)).2, sub_self]]
  simp

omit hA in
/-- The drop of a spin state is a multiple of `8`. -/
theorem eight_dvd_vertexDrop_one {x : D.Dart → Bool} (hx : D.IsSpinState x) :
    8 ∣ vertexDrop τ 1 (spinVec x) := by
  obtain ⟨n, j, h, -⟩ := exists_vertexDrop_one_eq hτ hx
  have hpar := numCircles_add_card_mod_two' (spinSmoothing x)
  omega

/-- Every spin state other than the ground state has drop at least `8`. -/
theorem eight_le_vertexDrop_one {x : D.Dart → Bool} (hx : D.IsSpinState x)
    (hne : x ≠ groundOut τ) : 8 ≤ vertexDrop τ 1 (spinVec x) := by
  classical
  obtain ⟨n, j, h, hj⟩ := exists_vertexDrop_one_eq hτ hx
  by_cases hB : ∃ c, spinSmoothing x c = true
  · obtain ⟨c, hc⟩ := hB
    have := numCircles_add_two_le hA hc
    omega
  · have hs : spinSmoothing x = fun _ => false := funext fun c => by
      simpa using not_exists.1 hB c
    have hj0 : j ≠ 0 := by
      intro hj0
      have hall := hj.1 hj0
      rw [hs] at hall
      refine hne (funext fun d => ?_)
      cases hd : x d with
      | true => simp [groundOut, hall d hd]
      | false =>
        have h1 : x (D.edge d) = true := by rw [hx.1, hd]; rfl
        have h2 : groundOut τ (D.edge d) = true := by simp [groundOut, hall _ h1]
        rw [groundOut_edge hτ] at h2
        cases hg : groundOut τ d <;> simp [hg] at h2 ⊢
    rw [hs] at h
    simp only [Bool.false_eq_true, filter_false, card_empty] at h
    unfold groundCircles at h
    omega

end PD

end Diagram

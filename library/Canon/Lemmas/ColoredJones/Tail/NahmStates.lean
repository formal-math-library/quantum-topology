/-
The states of the vertex sum of an alternating code as centred states.
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Canon.Lemmas.ColoredJones.Tail.ZeroLimit
import Canon.Lemmas.CombinatorialMap.Turning
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# Centred states of an alternating code

In an alternating code every arc has one under dart, so a state of the vertex sum is given by the
numbers of strands that leave at the over darts.  Number the under darts by the crossings and
`Fin 2`.  The step from an under dart around the crossing to the next dart and along its arc is a
permutation `Diagram.PD.centredSucc` whose cycles are the circles of the all-`A` state, and the
states become the centred states of `ColoredJones.Tail.Centred` for this permutation.  Their
weights have the form `± q ^ ω` times the `q`-factors of the centred states, with `4 ω` twice the
pairing plus the linear form `∑ e, (1 + τ e) * u e`.

## Main definitions

* `Diagram.PD.underEquiv`, `Diagram.PD.underEnd`, `Diagram.PD.endAt`: the numbering of under darts.
* `Diagram.PD.centredSucc`: the next under dart on a circle of the all-`A` state.
* `Diagram.PD.centredDarts`: the state of the vertex sum of a centred state.
* `Diagram.PD.centredLinear`, `Diagram.PD.centredWeight`, `Diagram.PD.centredSign`: the linear
  form, the exponent and the sign of a centred state.
-/

open Finset
open ColoredJones.Tail

namespace CombinatorialMapB

variable {X Y : Type*} {f : Equiv.Perm X} {g : Equiv.Perm Y} {ι : X → Y}

/-- A cycle through an image consists of images when the permutations are intertwined. -/
theorem exists_of_sameCycle_map [Finite Y] (h : ∀ a, g (ι a) = ι (f a)) {a : X} {y : Y}
    (hy : g.SameCycle (ι a) y) : ∃ b, ι b = y ∧ f.SameCycle a b := by
  obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
  refine ⟨(f ^ n) a, ?_, Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl f a)⟩
  clear hy
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih, h]

/-- An injective map that intertwines two permutations keeps and reflects their cycles. -/
theorem sameCycle_map_iff [Finite Y] (hι : Function.Injective ι) (h : ∀ a, g (ι a) = ι (f a))
    {a b : X} : g.SameCycle (ι a) (ι b) ↔ f.SameCycle a b := by
  constructor
  · intro hab
    obtain ⟨b', hb, hab'⟩ := exists_of_sameCycle_map h hab
    exact hι hb ▸ hab'
  · intro hab
    have : Finite X := Finite.of_injective ι hι
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← h]
      exact Equiv.Perm.sameCycle_apply_right.2 ih

/-- Sums over cycles along an injective map that intertwines two permutations. -/
theorem cycleSum_map [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hι : Function.Injective ι) (h : ∀ a, g (ι a) = ι (f a)) (F : Y → ℤ) (a : X) :
    cycleSum g F (ι a) = cycleSum f (fun b => F (ι b)) a := by
  have hset : (univ.filter fun y => g.SameCycle (ι a) y) =
      (univ.filter fun b => f.SameCycle a b).image ι := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hy => let ⟨b, hb, hab⟩ := exists_of_sameCycle_map h hy; ⟨b, hab, hb⟩,
      fun ⟨b, hab, hb⟩ => hb ▸ (sameCycle_map_iff hι h).2 hab⟩
  rw [cycleSum, hset, sum_image fun x _ y _ hxy => hι hxy, cycleSum]

end CombinatorialMapB

namespace Diagram

namespace PD

variable (D : PD)

/-! ### The under darts -/

/-- The number of an under dart: its crossing and which of the two under darts it is. -/
def endAt (d : D.Dart) : D.Crossing × Fin 2 :=
  (d.1, if d.2 = 0 ∨ d.2 = 1 then 0 else 1)

/-- The under darts, numbered by the crossings and `Fin 2`. -/
def underEquiv : D.Crossing × Fin 2 ≃ {d : D.Dart // D.isOver d = false} where
  toFun e := ⟨(e.1, (if D.oddOver e.1 then 0 else 1) + if e.2 = 0 then 0 else 2), by
    have key : ∀ (b : Bool) (j : Fin 2), (decide
        (((if b then 0 else 1) + if j = 0 then 0 else 2 : ZMod 4) = 1 ∨
          ((if b then 0 else 1) + if j = 0 then 0 else 2 : ZMod 4) = 3) == b) = false := by decide
    rw [D.isOver_eq]
    exact key _ _⟩
  invFun d := D.endAt d
  left_inv e := by
    have key : ∀ (b : Bool) (j : Fin 2),
        (if ((if b then 0 else 1) + if j = 0 then 0 else 2 : ZMod 4) = 0 ∨
          ((if b then 0 else 1) + if j = 0 then 0 else 2 : ZMod 4) = 1 then (0 : Fin 2) else 1) =
          j := by decide
    exact Prod.ext rfl (key _ _)
  right_inv d := by
    obtain ⟨⟨c, i⟩, hd⟩ := d
    have key : ∀ (b : Bool) (i : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = false →
        ((if b then 0 else 1) + if (if i = 0 ∨ i = 1 then (0 : Fin 2) else 1) = 0 then 0 else 2 :
          ZMod 4) = i := by decide
    rw [D.isOver_eq] at hd
    exact Subtype.ext (Prod.ext rfl (key _ _ hd))

/-- The under dart with a given number. -/
def underEnd (e : D.Crossing × Fin 2) : D.Dart := D.underEquiv e

variable {D}

/-- The numbered darts are under darts. -/
theorem isOver_underEnd (e : D.Crossing × Fin 2) : D.isOver (D.underEnd e) = false :=
  (D.underEquiv e).2

/-- Numbering the under darts is injective. -/
theorem underEnd_injective : Function.Injective D.underEnd :=
  Subtype.val_injective.comp D.underEquiv.injective

/-- The number of a numbered dart. -/
theorem endAt_underEnd (e : D.Crossing × Fin 2) : D.endAt (D.underEnd e) = e :=
  D.underEquiv.symm_apply_apply e

/-- Every under dart is numbered. -/
theorem underEnd_endAt {d : D.Dart} (hd : D.isOver d = false) : D.underEnd (D.endAt d) = d :=
  congrArg Subtype.val (D.underEquiv.apply_symm_apply ⟨d, hd⟩)

/-- The other under dart at a crossing is the opposite one. -/
theorem underEnd_other (e : D.Crossing × Fin 2) :
    D.underEnd (Centred.other e) = D.opp (D.underEnd e) := by
  have key : ∀ (b : Bool) (j : Fin 2),
      ((if b then 0 else 1) + if j.rev = 0 then 0 else 2 : ZMod 4) =
        ((if b then 0 else 1) + if j = 0 then 0 else 2 : ZMod 4) + 2 := by decide
  exact Prod.ext rfl (key _ _)

/-- A sum over the two under darts of a crossing. -/
theorem underSum_eq {M : Type*} [AddCommMonoid M] (F : D.Dart → M) (c : D.Crossing) :
    D.underSum F c = F (D.underEnd (c, 0)) + F (D.underEnd (c, 1)) := by
  unfold underSum underEnd underEquiv
  simp only [Equiv.coe_fn_mk, D.isOver_eq c]
  show ∑ i : Fin 4, _ = _
  rw [Fin.sum_univ_four]
  cases D.oddOver c <;>
    simp +decide [show ((1 : ZMod 4) + 2) = 3 from rfl] <;> rfl

/-- A sum over the four darts of a crossing by the under darts and those that follow them. -/
theorem sum_crossing_under {M : Type*} [AddCommMonoid M] (F : D.Dart → M) (c : D.Crossing) :
    ∑ i : ZMod 4, F (c, i) =
      ∑ j : Fin 2, (F (D.underEnd (c, j)) + F (D.rot (D.underEnd (c, j)))) := by
  unfold underEnd underEquiv rot
  simp only [Equiv.coe_fn_mk, Fin.sum_univ_two]
  show ∑ i : Fin 4, _ = _
  rw [Fin.sum_univ_four]
  cases D.oddOver c <;>
    simp +decide [show ((1 : ZMod 4) + 1) = 2 from rfl, show ((1 : ZMod 4) + 2) = 3 from rfl,
      show ((2 : ZMod 4) + 1) = 3 from rfl, show ((3 : ZMod 4) + 1) = 0 from rfl] <;>
    ac_rfl

/-- A sum over all darts by the under darts and those that follow them. -/
theorem sum_darts {M : Type*} [AddCommMonoid M] (F : D.Dart → M) :
    ∑ d, F d = ∑ e, (F (D.underEnd e) + F (D.rot (D.underEnd e))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => sum_crossing_under F c

/-- A sum over the under darts by their numbers. -/
theorem sum_underDarts_eq {M : Type*} [AddCommMonoid M] (F : D.Dart → M) :
    ∑ d ∈ D.underDarts, F d = ∑ e, F (D.underEnd e) := by
  rw [sum_underDarts, Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => by rw [underSum_eq, Fin.sum_univ_two]

/-! ### The successor on the circles -/

/-- The step from an under dart to the next under dart on its circle of the all-`A` state: around
the crossing to the next dart and along its arc. -/
def centredSucc (h : D.IsAlternating) : Equiv.Perm (D.Crossing × Fin 2) :=
  (D.underEquiv.trans ((D.edgePerm * D.rotPerm).subtypePerm fun x => by
    show D.isOver (D.edge (D.rot x)) = false ↔ D.isOver x = false
    rw [h, isOver_rot_eq_not, Bool.not_not])).trans D.underEquiv.symm

variable (h : D.IsAlternating)

/-- The dart of the next under dart on a circle. -/
theorem underEnd_centredSucc (e : D.Crossing × Fin 2) :
    D.underEnd (centredSucc h e) = D.edge (D.rot (D.underEnd e)) := by
  simp [underEnd, centredSucc, edgePerm, rotPerm]
  rfl

/-- The dart that follows an under dart is the far end of the arc of the next one. -/
theorem edge_underEnd_centredSucc (e : D.Crossing × Fin 2) :
    D.edge (D.underEnd (centredSucc h e)) = D.rot (D.underEnd e) := by
  rw [underEnd_centredSucc, D.edge_edge]

/-- The walk around a region takes the far end of the arc of an under dart to that of the next
under dart on its circle. -/
theorem nextCorner_edge_underEnd (e : D.Crossing × Fin 2) :
    D.nextCorner (D.edge (D.underEnd e)) = D.edge (D.underEnd (centredSucc h e)) := by
  rw [nextCorner_edge, edge_underEnd_centredSucc]

/-- The far ends of the arcs of under darts are numbered injectively. -/
theorem edge_underEnd_injective :
    Function.Injective fun e : D.Crossing × Fin 2 => D.edge (D.underEnd e) :=
  D.edgePerm.injective.comp underEnd_injective

include h in
/-- Every over dart is the far end of the arc of a numbered under dart. -/
theorem edge_underEnd_endAt {d : D.Dart} (hd : D.isOver d = true) :
    D.edge (D.underEnd (D.endAt (D.edge d))) = d := by
  rw [underEnd_endAt (by rw [h, hd]; rfl), D.edge_edge]

/-- The `B`-smoothing partner of an under dart follows the other under dart. -/
theorem bPartner_underEnd (e : D.Crossing × Fin 2) :
    D.bPartner (D.underEnd e) = D.rot (D.underEnd (Centred.other e)) := by
  rw [bPartner, smooth_not_isOver D _ (by simpa using isOver_underEnd e), underEnd_other]
  exact Prod.ext rfl ((by decide : ∀ i : ZMod 4, i - 1 = i + 2 + 1) _)

/-- An adequate alternating code has adequate centred data. -/
theorem isAdequate_centredSucc (hA : D.IsAAdequate) : Centred.IsAdequate (centredSucc h) := by
  intro c hc
  set ι := fun e : D.Crossing × Fin 2 => D.edge (D.underEnd e)
  have hov : ∀ e, D.isOver (ι e) = true := fun e => by
    show D.isOver (D.edge (D.underEnd e)) = true
    rw [h, isOver_underEnd]; rfl
  have hsame : D.nextCorner.SameCycle (ι (c, 0)) (ι (c, 1)) :=
    (CombinatorialMapB.sameCycle_map_iff edge_underEnd_injective
      (fun e => nextCorner_edge_underEnd h e)).2 hc
  have hstep : ∀ x, D.isOver x = true →
      D.dartCircle (fun _ => false) (D.nextCorner x) = D.dartCircle (fun _ => false) x := by
    intro x hx
    rw [nextCorner_apply, ← smooth_isOver D (D.edge x) (b := false) (by rw [h, hx]; rfl),
      dartCircle_smooth_self, dartCircle_edge_self]
  have hcirc : ∀ x y, D.isOver x = true → D.nextCorner.SameCycle x y →
      D.dartCircle (fun _ => false) y = D.dartCircle (fun _ => false) x := by
    intro x y hx hxy
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep _ (by rw [h.isOver_nextCorner_pow, hx]), ih]
  have he := hcirc _ _ (hov _) hsame
  simp only [ι, dartCircle_edge_self] at he
  rw [show ((c, 1) : D.Crossing × Fin 2) = Centred.other (c, 0) from rfl, underEnd_other] at he
  have hp := D.sym2_dartCircle_opp (fun _ => false) c (D.underEnd (c, 0)).2
  rw [show ((c, (D.underEnd (c, 0)).2) : D.Dart) = D.underEnd (c, 0) from rfl,
    show ((c, (D.underEnd (c, 0)).2 + 2) : D.Dart) = D.opp (D.underEnd (c, 0)) from rfl, he] at hp
  refine (D.isAAdequate_iff_dartCircle_ne).1 hA c ?_
  rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]

/-! ### States of the vertex sum -/

/-- The state of the vertex sum of a centred state: `u` leaves at an over dart and `N - u` at
the under dart of the same arc. -/
def centredDarts (D : PD) (N : ℕ) (u : D.Crossing × Fin 2 → ℕ) (d : D.Dart) : ℕ :=
  if D.isOver d then u (D.endAt (D.edge d)) else N - u (D.endAt d)

/-- The value at an under dart. -/
theorem centredDarts_underEnd (N : ℕ) (u : D.Crossing × Fin 2 → ℕ) (e : D.Crossing × Fin 2) :
    D.centredDarts N u (D.underEnd e) = N - u e := by
  simp [centredDarts, isOver_underEnd, endAt_underEnd]

include h in
/-- The value at the far end of the arc of an under dart. -/
theorem centredDarts_edge_underEnd (N : ℕ) (u : D.Crossing × Fin 2 → ℕ)
    (e : D.Crossing × Fin 2) : D.centredDarts N u (D.edge (D.underEnd e)) = u e := by
  simp [centredDarts, h (D.underEnd e), isOver_underEnd, D.edge_edge, endAt_underEnd]

/-- The value at the dart that follows an under dart. -/
theorem centredDarts_rot_underEnd (N : ℕ) (u : D.Crossing × Fin 2 → ℕ)
    (e : D.Crossing × Fin 2) :
    D.centredDarts N u (D.rot (D.underEnd e)) = u (centredSucc h e) := by
  rw [← edge_underEnd_centredSucc h, centredDarts_edge_underEnd h]

/-- The values of a state in a box are at most its bound. -/
theorem le_of_mem_box {succ : Equiv.Perm (D.Crossing × Fin 2)} {N : ℕ}
    {u : D.Crossing × Fin 2 → ℕ} (hu : u ∈ Centred.box succ N) (e : D.Crossing × Fin 2) :
    u e ≤ N := by
  have h1 := Centred.load_eq u e
  have h2 := (Centred.mem_box.1 hu).2 e.1
  omega

/-- **The states of the vertex sum are the centred states.** -/
theorem sum_vertexStates {M : Type*} [AddCommMonoid M] (N : ℕ) (F : (D.Dart → ℕ) → M) :
    ∑ m ∈ D.vertexStates N, F m =
      ∑ u ∈ Centred.box (centredSucc h) N, F (D.centredDarts N u) := by
  classical
  refine (Finset.sum_bij' (fun u _ => D.centredDarts N u)
    (fun m _ e => m (D.edge (D.underEnd e))) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro u hu
    have hle := le_of_mem_box hu
    obtain ⟨hs, hload⟩ := Centred.mem_box.1 hu
    refine D.mem_vertexStates.2 ⟨fun d => ?_, fun c => ?_, fun c => ?_⟩
    · cases hd : D.isOver d
      · rw [← underEnd_endAt hd, centredDarts_underEnd, centredDarts_edge_underEnd h]
        have := hle (D.endAt d)
        omega
      · conv_lhs => rw [← edge_underEnd_endAt h hd]
        rw [D.edge_edge, centredDarts_edge_underEnd h, centredDarts_underEnd]
        have := hle (D.endAt (D.edge d))
        omega
    · rw [sum_crossing_under, Fin.sum_univ_two]
      simp only [centredDarts_underEnd, centredDarts_rot_underEnd h]
      have h1 := hle (c, 0)
      have h2 := hle (c, 1)
      have h3 := hs (c, 0)
      rw [show Centred.other ((c, 0) : D.Crossing × Fin 2) = (c, 1) from rfl] at h3
      omega
    · rw [underSum_eq, centredDarts_underEnd, centredDarts_underEnd]
      have h1 := hle (c, 0)
      have h2 := hle (c, 1)
      have h3 : u (c, 0) + u (c, 1) ≤ N := hload c
      omega
  · intro m hm
    obtain ⟨harc, hsum, hunder⟩ := D.mem_vertexStates.1 hm
    have hev : ∀ e, m (D.edge (D.underEnd e)) + m (D.underEnd e) = N := fun e => by
      rw [add_comm]; exact harc _
    refine Centred.mem_box.2 ⟨fun e => ?_, fun c => ?_⟩
    · simp only [edge_underEnd_centredSucc h]
      obtain ⟨c, j⟩ := e
      have h1 := hsum c
      rw [sum_crossing_under, Fin.sum_univ_two] at h1
      have h2 := hev (c, 0)
      have h3 := hev (c, 1)
      fin_cases j
      · show m (D.edge (D.underEnd (c, 0))) + m (D.edge (D.underEnd (c, 1))) = _
        show _ = m (D.rot (D.underEnd (c, 0))) + m (D.rot (D.underEnd (c, 1)))
        omega
      · show m (D.edge (D.underEnd (c, 1))) + m (D.edge (D.underEnd (c, 0))) =
          m (D.rot (D.underEnd (c, 1))) + m (D.rot (D.underEnd (c, 0)))
        omega
    · have h1 := hunder c
      rw [underSum_eq] at h1
      have h2 := hev (c, 0)
      have h3 := hev (c, 1)
      show m (D.edge (D.underEnd (c, 0))) + m (D.edge (D.underEnd (c, 1))) ≤ N
      omega
  · intro u _
    funext e
    exact centredDarts_edge_underEnd h N u e
  · intro m hm
    obtain ⟨harc, -, -⟩ := D.mem_vertexStates.1 hm
    funext d
    cases hd : D.isOver d
    · rw [← underEnd_endAt hd, centredDarts_underEnd]
      have := harc (D.underEnd (D.endAt d))
      omega
    · rw [← edge_underEnd_endAt h hd, centredDarts_edge_underEnd h]

/-- The series of the weight of a state is the product of the factors of the centred state. -/
theorem vertexSeries_centredDarts {N : ℕ} {u : D.Crossing × Fin 2 → ℕ}
    (hu : u ∈ Centred.box (centredSucc h) N) :
    D.vertexSeries N (D.centredDarts N u) = Centred.weightPowerSeries N u := by
  have hle := le_of_mem_box hu
  unfold vertexSeries Centred.weightPowerSeries
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun c _ => ?_)
  · refine (Finset.prod_bij' (fun e _ => D.underEnd e) (fun d _ => D.endAt d)
      (fun e _ => ?_) (fun _ _ => mem_univ _) (fun e _ => endAt_underEnd e)
      (fun d hd => underEnd_endAt (mem_filter.1 hd).2) fun e _ => ?_).symm
    · simp [isOver_underEnd]
    · rw [centredDarts_underEnd]
      congr 4
      have := hle e
      omega
  · rw [underSum_eq, centredDarts_underEnd, centredDarts_underEnd]
    congr 2
    have h1 := hle (c, 0)
    have h2 := hle (c, 1)
    show N - u (c, 0) + (N - u (c, 1)) - N = N - (u (c, 0) + u (c, 1))
    omega

/-- The corner form of a centred state is its pairing. -/
theorem cornerForm_centredDarts {N : ℕ} {u : D.Crossing × Fin 2 → ℕ} (hle : ∀ e, u e ≤ N) :
    D.cornerForm N (fun d => (D.centredDarts N u d : ℤ)) =
      Centred.pairing (centredSucc h) u := by
  rw [cornerForm, sum_underDarts_eq, Centred.pairing, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [bPartner_underEnd, centredDarts_rot_underEnd h, centredDarts_underEnd, Nat.cast_mul,
    Nat.cast_sub (hle e), sub_sub_cancel]

/-- The transfers of a centred state add up to `c N` less the sum of its values. -/
theorem transferSum_centredDarts {N : ℕ} {u : D.Crossing × Fin 2 → ℕ} (hle : ∀ e, u e ≤ N) :
    D.transferSum N (fun d => (D.centredDarts N u d : ℤ)) =
      D.numCrossings * (N : ℤ) - ∑ e, (u e : ℤ) := by
  rw [transferSum, Fintype.sum_prod_type,
    show (D.numCrossings : ℤ) * N = ∑ _c : D.Crossing, (N : ℤ) by simp, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [underSum_eq, Fin.sum_univ_two, centredDarts_underEnd, centredDarts_underEnd,
    Nat.cast_sub (hle _), Nat.cast_sub (hle _)]
  ring

/-! ### The weight -/

/-- The linear form `∑ e, (1 + τ e) * u e` on centred states. -/
def centredLinear (D : PD) (τ : D.Dart → ℤ) : (D.Crossing × Fin 2 → ℕ) →+ ℤ where
  toFun u := ∑ e, (1 + τ (D.underEnd e)) * u e
  map_zero' := by simp
  map_add' u v := by simp [mul_add, sum_add_distrib]

/-- The exponent of `q` of a centred state: half of its pairing plus a quarter of the linear
form. -/
def centredWeight (D : PD) (h : D.IsAlternating) (τ : D.Dart → ℤ)
    (u : D.Crossing × Fin 2 → ℕ) : ℤ :=
  (2 * (Centred.pairing (centredSucc h) u : ℤ) + D.centredLinear τ u) / 4

/-- The sign of a centred state: `-1` to the half of the linear form. -/
def centredSign (D : PD) (τ : D.Dart → ℤ) (u : D.Crossing × Fin 2 → ℕ) : ℤ :=
  (((-1 : ℤˣ) ^ (D.centredLinear τ u / 2) : ℤˣ) : ℤ)

variable {τ : D.Dart → ℤ}

include h in
/-- The exponent of `η` in the weight of a centred state. -/
theorem weightTurnExponent_centredDarts (hodd : ∀ d, τ (D.edge d) = -τ d) {N : ℕ}
    {u : D.Crossing × Fin 2 → ℕ} (hle : ∀ e, u e ≤ N) :
    D.weightTurnExponent τ N (fun d => (D.centredDarts N u d : ℤ)) =
      N * (2 * D.numCrossings + ∑ e, τ (D.underEnd e)) - 2 * D.centredLinear τ u := by
  have h1 : ∑ e, τ (D.rot (D.underEnd e)) * (u (centredSucc h e) : ℤ) =
      -∑ e, τ (D.underEnd e) * (u e : ℤ) := by
    rw [← sum_neg_distrib, ← Equiv.sum_comp (centredSucc h) fun e => -(τ (D.underEnd e) * (u e : ℤ))]
    refine sum_congr rfl fun e _ => ?_
    rw [← edge_underEnd_centredSucc h, hodd, neg_mul]
  have h2 : ∑ e, τ (D.underEnd e) * ((N : ℤ) - u e) =
      N * ∑ e, τ (D.underEnd e) - ∑ e, τ (D.underEnd e) * (u e : ℤ) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have h3 : D.centredLinear τ u = ∑ e, (u e : ℤ) + ∑ e, τ (D.underEnd e) * (u e : ℤ) := by
    show ∑ e, (1 + τ (D.underEnd e)) * (u e : ℤ) = _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  rw [weightTurnExponent, transferSum_centredDarts hle, sum_darts, sum_add_distrib]
  simp only [centredDarts_underEnd, centredDarts_rot_underEnd h, Nat.cast_sub (hle _)]
  rw [h1, h2, h3]
  ring

end PD

end Diagram

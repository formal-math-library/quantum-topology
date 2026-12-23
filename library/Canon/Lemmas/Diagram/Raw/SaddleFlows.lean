/-
Euler's formula for arcs with a crossing whose smoothing is planar and joins one face.
-/
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Tactic.LinearCombination

/-!
# Flows through a crossing whose smoothing is planar

Let `E` pair the ends of strands at `N` crossings and let `c` be a crossing.  Replacing `c` by the
two arcs that join its ends `0` and `3`, and its ends `1` and `2`, gives the arcs of a smoothing.
A flow of the smoothing is a flow of `E` that passes through `c` along these two arcs; the faces
of the smoothing are the cycles of "follow an arc, then turn", where at `c` the turn is the
passage along the arc of the smoothing (`Diagram.saddleTurn`).

The arcs `E` need not be planar when the smoothing is: the crossing may join two arcs that do not
lie on a common face, or lie on one with the wrong sides.  This file shows that nothing else can
go wrong.

## Main results

* `Diagram.exists_flow_potential_of_saddle`: if every flow of the smoothing has a potential on the
  faces of the smoothing that takes the same value at the ends `1` and `3` of `c`
  (`Diagram.HasSaddlePotentials`: the two arcs of the smoothing lie on one face, each with that
  face on its right), then every flow of `E` has a face potential.
* `Diagram.faceCount_eq_of_saddle`: hence `E` satisfies Euler's formula for the sphere.
* `Diagram.exists_potential_of_detach`: a face potential for a pairing with a pair cut out gives
  one for the pairing.
* `Diagram.hasSaddlePotentials_of_smoothed`, `Diagram.faceCount_eq_of_smoothed_saddle`: the same
  with the smoothing given as arcs `e` at the other crossings, as a code of the smoothed diagram
  is: if every flow of `e` has a face potential with equal values at the two ends from which arcs
  of `E` run to the ends `0` and `2` of `c`, then `E` satisfies Euler's formula.  Arcs of `E`
  with both ends at `c` are allowed.

This is the combinatorial half of the planarity of the code with a crossing at a saddle disc of
a plane diagram (`Canon/Lemmas/Diagram/SaddleStations.lean`): there the smoothing is the code of
the diagram itself, its flows have the winding potentials of the plane, and the two arcs in the
disc face each other.
-/

open Equiv

namespace Diagram

variable {N : ℕ}

/-- The turn about the crossings after the crossing `c` has been replaced by the two arcs joining
its ends `0` and `3`, and its ends `1` and `2`: at `c` it passes along these arcs, at the other
crossings it is the quarter turn. -/
def saddleTurn (c : Fin N) (d : Fin N × ZMod 4) : Fin N × ZMod 4 :=
  swap (c, (1 : ZMod 4)) (c, (3 : ZMod 4)) (d.1, d.2 + 1)

theorem saddleTurn_of_ne {c : Fin N} {d : Fin N × ZMod 4} (h : d.1 ≠ c) :
    saddleTurn c d = (d.1, d.2 + 1) :=
  swap_apply_of_ne_of_ne (fun h' => h (congrArg Prod.fst h')) fun h' => h (congrArg Prod.fst h')

theorem saddleTurn_zero (c : Fin N) : saddleTurn c (c, 0) = (c, 3) :=
  swap_apply_left _ _

theorem saddleTurn_one (c : Fin N) : saddleTurn c (c, 1) = (c, 2) := by
  have h1 : (2 : ZMod 4) ≠ 1 := by decide
  have h3 : (2 : ZMod 4) ≠ 3 := by decide
  exact swap_apply_of_ne_of_ne (fun h => h1 (congrArg Prod.snd h)) fun h => h3 (congrArg Prod.snd h)

theorem saddleTurn_two (c : Fin N) : saddleTurn c (c, 2) = (c, 1) :=
  swap_apply_right _ _

theorem saddleTurn_three (c : Fin N) : saddleTurn c (c, 3) = (c, 0) := by
  have h1 : (0 : ZMod 4) ≠ 1 := by decide
  have h3 : (0 : ZMod 4) ≠ 3 := by decide
  exact swap_apply_of_ne_of_ne (fun h => h1 (congrArg Prod.snd h)) fun h => h3 (congrArg Prod.snd h)

/-- The sum over the four ends at a crossing of a function is not changed by a quarter turn. -/
theorem sum_quarterTurn (u : ZMod 4 → ℤ) : ∑ i : ZMod 4, u (i + 1) = ∑ i : ZMod 4, u i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) u

/-- A function on the four ends at a crossing that is not changed by a quarter turn is
constant. -/
theorem eq_zero_of_quarterTurn (u : ZMod 4 → ℚ) (h : ∀ i, u (i + 1) = u i) (i : ZMod 4) :
    u i = u 0 := by
  have h1 : u 1 = u 0 := h 0
  have h2 : u 2 = u 1 := h 1
  have h3 : u 3 = u 2 := h 2
  fin_cases i
  · rfl
  · exact h1
  · exact h2.trans h1
  · exact h3.trans (h2.trans h1)

/-- Every flow of the smoothing of the crossing `c` that joins the ends `0` and `3`, and the ends
`1` and `2`, has a potential on the faces of this smoothing which takes the same value at the ends
`1` and `3` of `c`.  A flow of the smoothing is an integer function on the ends that changes sign
along the arcs `E` and along the two arcs of the smoothing, with sum zero at every other
crossing; the faces of the smoothing are traced by following an arc and then turning, at `c`
along the arc of the smoothing. -/
def HasSaddlePotentials (E : Fin N × ZMod 4 → Fin N × ZMod 4) (c : Fin N) : Prop :=
  ∀ z : Fin N × ZMod 4 → ℤ, (∀ d, z (E d) = -z d) →
    (∀ c', c' ≠ c → ∑ i : ZMod 4, z (c', i) = 0) → z (c, 0) + z (c, 3) = 0 →
    z (c, 1) + z (c, 2) = 0 →
    ∃ g : Fin N × ZMod 4 → ℚ, (∀ d, (z d : ℚ) = g d - g (E d)) ∧
      (∀ d, g (saddleTurn c (E d)) = g d) ∧ g (c, 1) = g (c, 3)

/-- **Flows through a crossing whose smoothing joins one face.**  Let every flow of the smoothing
of `c` that joins the ends `0` and `3`, and the ends `1` and `2`, have a potential on the faces of
the smoothing with the same value at the ends `1` and `3` of `c`.  Then every flow of the arcs
`E` has a face potential.

A potential of the first kind is constant around the faces of `E` as well.  If the ends `1` and
`3` of `c` lie on different faces of `E`, the indicator of the face of the end `1` is the
potential of a flow that carries one unit from one arc of the smoothing to the other, and every
flow of `E` is a flow of the smoothing plus a multiple of it.  If they lie on one face of `E`,
they lie on different faces of the smoothing, and then the hypothesis shows that the two arcs of
the smoothing lie in different connected pieces, so that every flow of `E` is a flow of the
smoothing. -/
theorem exists_flow_potential_of_saddle (E : Fin N × ZMod 4 → Fin N × ZMod 4)
    (hE : ∀ d, E (E d) = d) (c : Fin N) (h : HasSaddlePotentials E c)
    (z : Fin N × ZMod 4 → ℤ) (hz : ∀ d, z (E d) = -z d) (hc : ∀ c', ∑ i : ZMod 4, z (c', i) = 0) :
    ∃ g : Fin N × ZMod 4 → ℚ, (∀ d, g ((E d).1, (E d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (E d) := by
  classical
  set ψ : Perm (Fin N × ZMod 4) := quarterTurn N * Function.Involutive.toPerm E hE with hψ
  have hψa : ∀ d, ψ d = ((E d).1, (E d).2 + 1) := fun d => rfl
  have hψE : ∀ (c' : Fin N) (i : ZMod 4), ψ (E (c', i)) = (c', i + 1) := fun c' i => by
    rw [hψa, hE]
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have hne13 : ((c, 1) : Fin N × ZMod 4) ≠ (c, 3) := fun h' => h13 (congrArg Prod.snd h')
  have hsum4 : ∀ u : ZMod 4 → ℤ, ∑ i : ZMod 4, u i = u 0 + u 1 + u 2 + u 3 := fun u =>
    Fin.sum_univ_four u
  -- a potential of a flow of the smoothing is constant around the faces of `E`
  have key : ∀ z' : Fin N × ZMod 4 → ℤ, (∀ d, z' (E d) = -z' d) →
      (∀ c', ∑ i : ZMod 4, z' (c', i) = 0) → z' (c, 0) + z' (c, 3) = 0 →
      ∃ g : Fin N × ZMod 4 → ℚ, (∀ d, g (ψ d) = g d) ∧ ∀ d, (z' d : ℚ) = g d - g (E d) := by
    intro z' h1 h2 h3
    have h4 : z' (c, 1) + z' (c, 2) = 0 := by
      have := h2 c
      rw [hsum4 fun i => z' (c, i)] at this
      linarith
    obtain ⟨g, hg, hinv, h13⟩ := h z' h1 (fun c' _ => h2 c') h3 h4
    have hsw : ∀ x, g (swap (c, (1 : ZMod 4)) (c, (3 : ZMod 4)) x) = g x := by
      intro x
      by_cases hx1 : x = (c, 1)
      · rw [hx1, swap_apply_left, h13]
      · by_cases hx3 : x = (c, 3)
        · rw [hx3, swap_apply_right, h13]
        · rw [swap_apply_of_ne_of_ne hx1 hx3]
    exact ⟨g, fun d => (hsw (ψ d)).symm.trans (hinv d), hg⟩
  by_cases hs : ψ.SameCycle (c, 1) (c, 3)
  · -- the ends `1` and `3` lie on different faces of the smoothing
    set ψ' : Perm (Fin N × ZMod 4) := swap (c, (1 : ZMod 4)) (c, (3 : ZMod 4)) * ψ with hψ'
    have hns : ¬ ψ'.SameCycle (c, 1) (c, 3) := Perm.not_sameCycle_swap_mul_of_sameCycle ψ hs hne13
    have hψ'E : ∀ d, ψ' (E d) = saddleTurn c d := fun d => by
      change swap (c, (1 : ZMod 4)) (c, (3 : ZMod 4)) (ψ (E d)) = _
      rw [hψa, hE]
      rfl
    set G : Fin N × ZMod 4 → ℤ := fun d => if ψ'.SameCycle (c, 3) d then 1 else 0 with hG
    have hGψ : ∀ d, G (ψ' d) = G d := fun d => by
      simp only [hG, Perm.sameCycle_apply_right]
    have hGE : ∀ d, G (E d) = G (saddleTurn c d) := fun d => by rw [← hGψ (E d), hψ'E]
    have hG3 : G (c, 3) = 1 := if_pos (Perm.SameCycle.refl _ _)
    have hG1 : G (c, 1) = 0 := if_neg fun h' => hns h'.symm
    -- the flow of the indicator of the face of the end `3`
    obtain ⟨g, hg, hinv, h13⟩ := h (fun d => G d - G (E d))
      (fun d => by simp only [hE]; ring)
      (fun c' hc' => by
        have e : ∀ i : ZMod 4, G (E (c', i)) = G (c', i + 1) := fun i => by
          rw [hGE, saddleTurn_of_ne (d := (c', i)) hc']
        simp only [e, Finset.sum_sub_distrib, sum_quarterTurn fun i => G (c', i), sub_self])
      (by simp only [hGE, saddleTurn_zero, saddleTurn_three]; ring)
      (by simp only [hGE, saddleTurn_one, saddleTurn_two]; ring)
    -- the difference of the two potentials is constant on the connected pieces of the smoothing
    set u : Fin N × ZMod 4 → ℚ := fun d => g d - (G d : ℚ) with hu
    have huE : ∀ d, u (E d) = u d := fun d => by
      have := hg d
      push_cast at this
      simp only [hu]
      linarith
    have huT : ∀ d, u (saddleTurn c d) = u d := fun d => by
      have h1 := hinv (E d)
      rw [hE] at h1
      rw [← huE d]
      simp only [hu, h1, hGE]
    have hu13 : u (c, 1) - u (c, 3) = 1 := by
      simp only [hu, hG1, hG3, h13]
      push_cast
      ring
    have hu30 : u (c, 3) = u (c, 0) := by
      have := huT (c, 0)
      rwa [saddleTurn_zero] at this
    have hu21 : u (c, 2) = u (c, 1) := by
      have := huT (c, 1)
      rwa [saddleTurn_one] at this
    have huc : ∀ c', c' ≠ c → ∀ i : ZMod 4, u (c', i) = u (c', 0) := fun c' hc' i =>
      eq_zero_of_quarterTurn (fun i => u (c', i)) (fun i => by
        have := huT (c', i)
        rwa [saddleTurn_of_ne (d := (c', i)) hc'] at this) i
    -- hence no flow passes from one arc of the smoothing to the other
    have hS : ∑ d, u d * (z d : ℚ) = 0 := by
      have h1 : ∑ d, u (E d) * (z (E d) : ℚ) = ∑ d, u d * (z d : ℚ) :=
        Equiv.sum_comp (Function.Involutive.toPerm E hE) fun d => u d * (z d : ℚ)
      have h2 : ∑ d, u (E d) * (z (E d) : ℚ) = -∑ d, u d * (z d : ℚ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [huE, hz]
        push_cast
        ring
      linarith
    have hw : z (c, 0) + z (c, 3) = 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single c] at hS
      · have h1 : ∑ i : ZMod 4, u (c, i) * (z (c, i) : ℚ) =
            u (c, 0) * z (c, 0) + u (c, 1) * z (c, 1) + u (c, 2) * z (c, 2) + u (c, 3) * z (c, 3) :=
          Fin.sum_univ_four fun i : ZMod 4 => u (c, i) * (z (c, i) : ℚ)
        have h2 := hc c
        rw [hsum4 fun i => z (c, i)] at h2
        have h3 : ((z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) : ℤ) : ℚ) = 0 := by
          rw [h2, Int.cast_zero]
        push_cast at h3
        rw [h1, hu30, hu21] at hS
        have h4 : (u (c, 0) - u (c, 1)) * ((z (c, 0) : ℚ) + z (c, 3)) = 0 := by
          linear_combination hS - u (c, 1) * h3
        have h5 : u (c, 0) - u (c, 1) ≠ 0 := by
          rw [← hu30]
          intro h6
          linarith
        have h7 : ((z (c, 0) : ℚ) + z (c, 3)) = 0 := by
          rcases mul_eq_zero.1 h4 with h8 | h8
          · exact absurd h8 h5
          · exact h8
        exact_mod_cast h7
      · intro c' hc'
        have h1 : ∑ i : ZMod 4, u (c', i) * (z (c', i) : ℚ) =
            u (c', 0) * ∑ i : ZMod 4, (z (c', i) : ℚ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [huc c' hc' i]
        rw [h1, ← Int.cast_sum, hc c', Int.cast_zero, mul_zero]
    exact key z hz hc hw
  · -- the ends `1` and `3` lie on different faces of `E`
    set G : Fin N × ZMod 4 → ℤ := fun d => if ψ.SameCycle (c, 1) d then 1 else 0 with hG
    have hGψ : ∀ d, G (ψ d) = G d := fun d => by
      simp only [hG, Perm.sameCycle_apply_right]
    have hGE : ∀ (c' : Fin N) (i : ZMod 4), G (E (c', i)) = G (c', i + 1) := fun c' i => by
      rw [← hGψ (E (c', i)), hψE]
    have hG1 : G (c, 1) = 1 := if_pos (Perm.SameCycle.refl _ _)
    have hG3 : G (c, 3) = 0 := if_neg hs
    have hG30 : G (E (c, 3)) = G (c, 0) := hGE c 3
    have hG01 : G (E (c, 0)) = G (c, 1) := hGE c 0
    set w : ℤ := z (c, 0) + z (c, 3) with hw
    obtain ⟨g, hinv, hg⟩ := key (fun d => z d + w * (G d - G (E d)))
      (fun d => by simp only [hE, hz]; ring)
      (fun c' => by
        simp only [hGE, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          sum_quarterTurn fun i => G (c', i), sub_self, mul_zero, add_zero]
        exact hc c')
      (by simp only [hG30, hG01, hG1, hG3]; ring)
    refine ⟨fun d => g d - w * (G d : ℚ), fun d => ?_, fun d => ?_⟩
    · have := hinv d
      rw [hψa] at this
      have h2 := hGψ d
      rw [hψa] at h2
      simp only [this, h2]
    · have := hg d
      push_cast at this
      simp only
      linarith

/-- **Euler's formula for arcs with a crossing whose smoothing joins one face.**  If every flow
of the smoothing of `c` that joins the ends `0` and `3`, and the ends `1` and `2`, has a potential
on the faces of the smoothing with the same value at the ends `1` and `3` of `c`, the arcs `E`
satisfy Euler's formula for the sphere. -/
theorem faceCount_eq_of_saddle (E : Fin N × ZMod 4 → Fin N × ZMod 4) (hE : ∀ d, E (E d) = d)
    (hne : ∀ d, E d ≠ d) (c : Fin N) (h : HasSaddlePotentials E c) :
    faceCount E hE = N + 2 * pieceCount E :=
  faceCount_eq_of_flows E hE hne fun z hz hc => exists_flow_potential_of_saddle E hE c h z hz hc

/-! ### Potentials after a pair has been cut out of the arcs -/

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- A function that changes sign along a pairing and between the two points `a`, `b` changes sign
along the pairing with the pair `a`, `b` cut out. -/
theorem detach_antisymm {a b : α} {z : α → ℤ} (hz : ∀ d, z (e d) = -z d)
    (hab : z a + z b = 0) (d : α) : z (detach e a b d) = -z d := by
  have hsw : ∀ x, z (swap a (e b) x) = z x := by
    intro x
    have h1 : z (e b) = z a := by
      rw [hz b]
      linarith
    by_cases hxa : x = a
    · rw [hxa, swap_apply_left, h1]
    · by_cases hxb : x = e b
      · rw [hxb, swap_apply_right, h1]
      · rw [swap_apply_of_ne_of_ne hxa hxb]
  change z (swap a (e b) (e (swap a (e b) d))) = -z d
  rw [hsw, hz, hsw]

/-- **Putting a point back on an arc.**  Let `ρ` exchange the two points `a` and `b`, as the turn
about a point on an arc exchanges its two ends, and let `g'` be a face potential of `z` for the
pairing `e` with the pair `a`, `b` cut out, in which `a` and `b` are partners and the former
partners of `a` and `b` are joined to one arc.  Then `z` has a face potential `g` for `e`, which
agrees with `g'` away from `a` and `b`; if `a` and `b` are not partners in `e`, its values at
`a` and `b` are the values of `g'` at the former partners of `b` and `a`. -/
theorem exists_potential_of_detach (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) {ρ : α → α}
    (hρ : Function.Injective ρ) {a b : α} (hab : a ≠ b) (hρa : ρ a = b) (hρb : ρ b = a)
    {z : α → ℤ} (hz : ∀ d, z (e d) = -z d) {g' : α → ℚ}
    (hg' : ∀ d, (z d : ℚ) = g' d - g' (detach e a b d))
    (hinv' : ∀ d, g' (ρ (detach e a b d)) = g' d) :
    ∃ g : α → ℚ, (∀ d, (z d : ℚ) = g d - g (e d)) ∧ (∀ d, g (ρ (e d)) = g d) ∧
      (∀ d, d ≠ a → d ≠ b → g d = g' d) ∧ (e a = b → g a = g' a ∧ g b = g' b) ∧
      (e a ≠ b → g a = g' (e b) ∧ g b = g' (e a)) := by
  by_cases hp : e a = b
  · have h1 : detach e a b = e := detach_of_eq he hp
    rw [h1] at hg' hinv'
    exact ⟨g', hg', hinv', fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd hp h⟩
  · have hba : e b ≠ a := fun h => hp (by rw [← h, he])
    have haa : e a ≠ a := hne a
    have hbb : e b ≠ b := hne b
    have e3 : detach e a b (e a) = e b := detach_partner he hne hab
    have e4 : detach e a b (e b) = e a := by
      have := detach_detach he a b (e a)
      rwa [e3] at this
    have e5 : ∀ d, d ≠ a → d ≠ b → d ≠ e a → d ≠ e b → detach e a b d = e d := fun d h1 h2 h3 h4 =>
      detach_of_ne he h1 h2 h3 h4
    set g : α → ℚ := fun d => if d = a then g' (e b) else if d = b then g' (e a) else g' d with hg
    have ga : g a = g' (e b) := if_pos rfl
    have gb : g b = g' (e a) := by
      change (if b = a then g' (e b) else if b = b then g' (e a) else g' b) = g' (e a)
      rw [if_neg (Ne.symm hab), if_pos rfl]
    have gd : ∀ d, d ≠ a → d ≠ b → g d = g' d := fun d h1 h2 => by
      change (if d = a then g' (e b) else if d = b then g' (e a) else g' d) = g' d
      rw [if_neg h1, if_neg h2]
    have hza : (z (e a) : ℚ) = -z a := by rw [hz a, Int.cast_neg]
    have hzb : (z (e b) : ℚ) = -z b := by rw [hz b, Int.cast_neg]
    have p3 := hg' (e a)
    have p4 := hg' (e b)
    rw [e3] at p3
    rw [e4] at p4
    have i3 := hinv' (e a)
    have i4 := hinv' (e b)
    rw [e3] at i3
    rw [e4] at i4
    -- the turn after an arc does not lead to `a` or `b`, except from their partners
    have hρne : ∀ d, d ≠ e a → d ≠ e b → ρ (e d) ≠ a ∧ ρ (e d) ≠ b := by
      intro d h1 h2
      refine ⟨fun h => h2 ?_, fun h => h1 ?_⟩
      · have : e d = b := hρ (h.trans hρb.symm)
        rw [← this, he]
      · have : e d = a := hρ (h.trans hρa.symm)
        rw [← this, he]
    refine ⟨g, fun d => ?_, fun d => ?_, gd, fun h => absurd h hp, fun _ => ⟨ga, gb⟩⟩
    · by_cases h1 : d = a
      · rw [h1, ga, gd (e a) haa hp]
        linarith
      by_cases h2 : d = b
      · rw [h2, gb, gd (e b) hba hbb]
        linarith
      by_cases h3 : d = e a
      · rw [h3, he, ga, gd (e a) haa hp]
        exact p3
      by_cases h4 : d = e b
      · rw [h4, he, gb, gd (e b) hba hbb]
        exact p4
      have h5 : e d ≠ a := fun h => h3 (by rw [← h, he])
      have h6 : e d ≠ b := fun h => h4 (by rw [← h, he])
      rw [gd d h1 h2, gd (e d) h5 h6, ← e5 d h1 h2 h3 h4]
      exact hg' d
    · by_cases h1 : d = a
      · have h7 := hρne a (fun h => haa h.symm) (fun h => hba h.symm)
        rw [h1, gd _ h7.1 h7.2, ga]
        exact i4
      by_cases h2 : d = b
      · have h7 := hρne b (fun h => hp h.symm) (fun h => hbb h.symm)
        rw [h2, gd _ h7.1 h7.2, gb]
        exact i3
      by_cases h3 : d = e a
      · rw [h3, he, hρa, gb, gd (e a) haa hp]
      by_cases h4 : d = e b
      · rw [h4, he, hρb, ga, gd (e b) hba hbb]
      have h7 := hρne d h3 h4
      rw [gd _ h7.1 h7.2, gd d h1 h2, ← e5 d h1 h2 h3 h4]
      exact hinv' d

end Detach

/-! ### From the smoothed arcs to the arcs with the crossing -/

/-- **The potentials of a smoothing, on the arcs with the crossing.**  Let `E` pair the ends at
`N` crossings, with the ends `0` and `2` of the crossing `c` not joined by an arc, and let `e`
pair the ends at the other crossings, numbered by `f`, as `E` does once the two arcs joining the
ends `0`, `3` and `2`, `1` of `c` have been cut out.  Suppose that every flow of `e` has a face
potential that takes the same value at the end from which an arc of `E` runs to the end `0` of
`c` and at the end from which an arc runs to the end `2` of `c`, whenever these two ends lie at
other crossings.  Then every flow of the smoothing of `c` in `E` has a potential on the faces of
the smoothing with the same value at the ends `1` and `3` of `c`. -/
theorem hasSaddlePotentials_of_smoothed {n : ℕ} (E : Fin N × ZMod 4 → Fin N × ZMod 4)
    (hE : ∀ d, E (E d) = d) (hne : ∀ d, E d ≠ d) (c : Fin N) (he0 : E (c, 0) ≠ (c, 2))
    (e : Fin n × ZMod 4 → Fin n × ZMod 4) (f : Fin n → Fin N) (hf : Function.Injective f)
    (hc : ∀ x, f x ≠ c) (hsurj : ∀ c', c' ≠ c → ∃ x, f x = c')
    (hedge : ∀ x : Fin n × ZMod 4, (f (e x).1, (e x).2) =
      detach (detach E (c, 0) (c, 3)) (c, 2) (c, 1) (f x.1, x.2))
    (h : ∀ z₀ : Fin n × ZMod 4 → ℤ, (∀ d, z₀ (e d) = -z₀ d) →
      (∀ x, ∑ i : ZMod 4, z₀ (x, i) = 0) →
      ∃ g₀ : Fin n × ZMod 4 → ℚ, (∀ d, g₀ ((e d).1, (e d).2 + 1) = g₀ d) ∧
        (∀ d, (z₀ d : ℚ) = g₀ d - g₀ (e d)) ∧
        ∀ xA xB : Fin n × ZMod 4, (f xA.1, xA.2) = E (c, 0) → (f xB.1, xB.2) = E (c, 2) →
          g₀ xA = g₀ xB) :
    HasSaddlePotentials E c := by
  classical
  intro z hz hk h03 h12
  -- the four ends at `c`
  have n01 : (0 : ZMod 4) ≠ 1 := by decide
  have n02 : (0 : ZMod 4) ≠ 2 := by decide
  have n03 : (0 : ZMod 4) ≠ 3 := by decide
  have n12 : (1 : ZMod 4) ≠ 2 := by decide
  have n13 : (1 : ZMod 4) ≠ 3 := by decide
  have n23 : (2 : ZMod 4) ≠ 3 := by decide
  have dne : ∀ {i j : ZMod 4}, i ≠ j → ((c, i) : Fin N × ZMod 4) ≠ (c, j) := fun hij h' =>
    hij (congrArg Prod.snd h')
  have hcases : ∀ d : Fin N × ZMod 4, d.1 = c →
      d = (c, 0) ∨ d = (c, 1) ∨ d = (c, 2) ∨ d = (c, 3) := by
    rintro ⟨c', i⟩ hd
    obtain rfl : c' = c := hd
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  -- the pairings with one and with two arcs of the smoothing cut out
  set E₁ : Fin N × ZMod 4 → Fin N × ZMod 4 := detach E (c, 0) (c, 3) with hE₁def
  set E₂ : Fin N × ZMod 4 → Fin N × ZMod 4 := detach E₁ (c, 2) (c, 1) with hE₂def
  have hE₁ : ∀ d, E₁ (E₁ d) = d := detach_detach hE _ _
  have hne₁ : ∀ d, E₁ d ≠ d := detach_ne hne _ _
  obtain ⟨q0, q3, q2, q1⟩ : E₂ (c, 0) = (c, 3) ∧ E₂ (c, 3) = (c, 0) ∧ E₂ (c, 2) = (c, 1) ∧
      E₂ (c, 1) = (c, 2) :=
    detach_detach_apply (e := E) hE hne (dne n03) (dne n02) (dne n01) (dne n23).symm
      (dne n13).symm (dne n12).symm
  have hz₁ : ∀ d, z (E₁ d) = -z d := detach_antisymm hz h03
  have hz₂ : ∀ d, z (E₂ d) = -z d := detach_antisymm hz₁ (by linarith)
  -- the ends at the other crossings
  set φ : Fin n × ZMod 4 → Fin N × ZMod 4 := fun x => (f x.1, x.2) with hφ
  have hφinj : Function.Injective φ := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hxy
    have h1 : f x = f y := congrArg Prod.fst hxy
    have h2 : i = j := congrArg Prod.snd hxy
    rw [hf h1, h2]
  have hφc : ∀ x, (φ x).1 ≠ c := fun x => hc x.1
  have hφsurj : ∀ d : Fin N × ZMod 4, d.1 ≠ c → ∃ x, φ x = d := by
    rintro ⟨c', i⟩ hd
    obtain ⟨x, hx⟩ := hsurj c' hd
    exact ⟨(x, i), by rw [hφ]; simp only [hx]⟩
  have hφE₂ : ∀ x, φ (e x) = E₂ (φ x) := hedge
  -- the flow of the smoothed arcs and its potential
  obtain ⟨g₀, hinv₀, hg₀, hM⟩ := h (fun x => z (φ x)) (fun x => by rw [hφE₂, hz₂])
    (fun x => hk (f x) (hc x))
  -- the potential on the pairing with both arcs cut out
  set t₃ : ℚ := if hx : ∃ xB, φ xB = E (c, 2) then g₀ hx.choose else 0 with ht₃
  set t₁ : ℚ := if hx : ∃ xA, φ xA = E (c, 0) then g₀ hx.choose else 0 with ht₁
  set g₂ : Fin N × ZMod 4 → ℚ := fun d =>
    if hd : ∃ x, φ x = d then g₀ hd.choose
    else if d = (c, 0) then t₃ + z (c, 0) else if d = (c, 3) then t₃
    else if d = (c, 1) then t₁ else t₁ - z (c, 1) with hg₂
  have g₂φ : ∀ x, g₂ (φ x) = g₀ x := fun x => by
    have hd : ∃ y, φ y = φ x := ⟨x, rfl⟩
    change (if hd : ∃ y, φ y = φ x then g₀ hd.choose else _) = _
    rw [dif_pos hd, hφinj hd.choose_spec]
  have hnoφ : ∀ i : ZMod 4, ¬ ∃ x, φ x = (c, i) := fun i ⟨x, hx⟩ => hφc x (congrArg Prod.fst hx)
  have g₂0 : g₂ (c, 0) = t₃ + z (c, 0) := by
    change (if hd : ∃ y, φ y = (c, 0) then g₀ hd.choose else _) = _
    rw [dif_neg (hnoφ 0), if_pos rfl]
  have g₂3 : g₂ (c, 3) = t₃ := by
    change (if hd : ∃ y, φ y = (c, 3) then g₀ hd.choose else _) = _
    rw [dif_neg (hnoφ 3), if_neg (dne n03).symm, if_pos rfl]
  have g₂1 : g₂ (c, 1) = t₁ := by
    change (if hd : ∃ y, φ y = (c, 1) then g₀ hd.choose else _) = _
    rw [dif_neg (hnoφ 1), if_neg (dne n01).symm, if_neg (dne n13), if_pos rfl]
  have g₂2 : g₂ (c, 2) = t₁ - z (c, 1) := by
    change (if hd : ∃ y, φ y = (c, 2) then g₀ hd.choose else _) = _
    rw [dif_neg (hnoφ 2), if_neg (dne n02).symm, if_neg (dne n23), if_neg (dne n12).symm]
  have hρinj : Function.Injective (saddleTurn c) := fun d d' hdd => by
    have h1 : ((d.1, d.2 + 1) : Fin N × ZMod 4) = (d'.1, d'.2 + 1) :=
      (swap (c, (1 : ZMod 4)) (c, (3 : ZMod 4))).injective hdd
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext h2 (add_right_cancel h3)
  have h03' : (z (c, 3) : ℚ) = -z (c, 0) := by
    have : ((z (c, 0) + z (c, 3) : ℤ) : ℚ) = 0 := by rw [h03, Int.cast_zero]
    push_cast at this
    linarith
  have h12' : (z (c, 2) : ℚ) = -z (c, 1) := by
    have : ((z (c, 1) + z (c, 2) : ℤ) : ℚ) = 0 := by rw [h12, Int.cast_zero]
    push_cast at this
    linarith
  have pot₂ : ∀ d, (z d : ℚ) = g₂ d - g₂ (E₂ d) := by
    intro d
    by_cases hd : d.1 = c
    · rcases hcases d hd with rfl | rfl | rfl | rfl
      · rw [q0, g₂0, g₂3]
        ring
      · rw [q1, g₂1, g₂2]
        ring
      · rw [q2, g₂2, g₂1, h12']
        ring
      · rw [q3, g₂3, g₂0, h03']
        ring
    · obtain ⟨x, rfl⟩ := hφsurj d hd
      rw [← hφE₂, g₂φ, g₂φ]
      exact hg₀ x
  have inv₂ : ∀ d, g₂ (saddleTurn c (E₂ d)) = g₂ d := by
    intro d
    by_cases hd : d.1 = c
    · rcases hcases d hd with rfl | rfl | rfl | rfl
      · rw [q0, saddleTurn_three]
      · rw [q1, saddleTurn_two]
      · rw [q2, saddleTurn_one]
      · rw [q3, saddleTurn_zero]
    · obtain ⟨x, rfl⟩ := hφsurj d hd
      rw [← hφE₂, saddleTurn_of_ne (hφc (e x))]
      exact (g₂φ ((e x).1, (e x).2 + 1)).trans ((hinv₀ x).trans (g₂φ x).symm)
  -- put the two arcs of the smoothing back, one after the other
  obtain ⟨g₁, pot₁, inv₁, off₁, same₁, cut₁⟩ := exists_potential_of_detach hE₁ hne₁ hρinj
    (dne n12).symm (saddleTurn_two c) (saddleTurn_one c) hz₁ pot₂ inv₂
  obtain ⟨g, pot, inv, off, same, cut⟩ := exists_potential_of_detach hE hne hρinj
    (dne n03) (saddleTurn_zero c) (saddleTurn_three c) hz pot₁ inv₁
  refine ⟨g, pot, inv, ?_⟩
  -- the values at the ends `1` and `3` of `c`
  have hg1 : g (c, 1) = g₁ (c, 1) := off _ (dne n01).symm (dne n13)
  have away : ∀ d : Fin N × ZMod 4, d.1 ≠ c → g₁ d = g₂ d := fun d hd =>
    off₁ d (fun h' => hd (congrArg Prod.fst h')) fun h' => hd (congrArg Prod.fst h')
  have t₁eq : ∀ xA, φ xA = E (c, 0) → t₁ = g₀ xA := fun xA hxA => by
    have hx : ∃ xA, φ xA = E (c, 0) := ⟨xA, hxA⟩
    rw [ht₁, dif_pos hx, hφinj (hx.choose_spec.trans hxA.symm)]
  have t₃eq : ∀ xB, φ xB = E (c, 2) → t₃ = g₀ xB := fun xB hxB => by
    have hx : ∃ xB, φ xB = E (c, 2) := ⟨xB, hxB⟩
    rw [ht₃, dif_pos hx, hφinj (hx.choose_spec.trans hxB.symm)]
  have he2 : E (c, 2) ≠ (c, 0) := fun h' => he0 (by rw [← h', hE])
  by_cases hA : E (c, 0) = (c, 3)
  · -- the ends `0` and `3` are joined by an arc
    have hE₁eq : E₁ = E := detach_of_eq hE hA
    have hg3 : g (c, 3) = t₃ := by
      rw [(same hA).2, off₁ _ (dne n23).symm (dne n13).symm, g₂3]
    have h30 : E (c, 3) = (c, 0) := by rw [← hA, hE]
    by_cases hB : E (c, 2) = (c, 1)
    · have h1 : g₁ (c, 1) = t₁ := by
        rw [(same₁ (by rw [hE₁eq]; exact hB)).2, g₂1]
      have h2 : t₁ = 0 := by
        rw [ht₁, dif_neg]
        rintro ⟨x, hx⟩
        exact hφc x (by rw [hx, hA])
      have h3 : t₃ = 0 := by
        rw [ht₃, dif_neg]
        rintro ⟨x, hx⟩
        exact hφc x (by rw [hx, hB])
      rw [hg1, h1, hg3, h2, h3]
    · have h1 : g₁ (c, 1) = g₂ (E (c, 2)) := by
        rw [(cut₁ (by rw [hE₁eq]; exact hB)).2, hE₁eq]
      have h2 : (E (c, 2)).1 ≠ c := by
        intro h'
        rcases hcases _ h' with h4 | h4 | h4 | h4
        · exact he2 h4
        · exact hB h4
        · exact hne _ h4
        · exact dne n02 ((hE (c, 0)).symm.trans ((congrArg E hA).trans ((congrArg E h4.symm).trans
            (hE (c, 2)))))
      obtain ⟨xB, hxB⟩ := hφsurj _ h2
      rw [hg1, h1, hg3, ← hxB, g₂φ, t₃eq xB hxB]
  · -- the end `0` is joined to another end
    have hg3 : g (c, 3) = g₁ (E (c, 0)) := (cut hA).2
    by_cases hA1 : E (c, 0) = (c, 1)
    · rw [hg1, hg3, hA1]
    have hA' : (E (c, 0)).1 ≠ c := by
      intro h'
      rcases hcases _ h' with h4 | h4 | h4 | h4
      · exact hne _ h4
      · exact hA1 h4
      · exact he0 h4
      · exact hA h4
    obtain ⟨xA, hxA⟩ := hφsurj _ hA'
    have hg3' : g (c, 3) = g₀ xA := by rw [hg3, away _ hA', ← hxA, g₂φ]
    by_cases hB3 : E (c, 2) = (c, 3)
    · -- the ends `2` and `3` are joined by an arc
      have h1 : E₁ (c, 2) = E (c, 0) := by
        have h2 : (c, (2 : ZMod 4)) = E (c, 3) := by rw [← hB3, hE]
        rw [h2]
        have := detach_detach hE (c, 0) (c, 3) (E (c, 0))
        rw [detach_partner hE hne (dne n03)] at this
        exact this
      have h2 : E₁ (c, 2) ≠ (c, 1) := by
        rw [h1]
        exact hA1
      rw [hg1, (cut₁ h2).2, h1, ← hxA, g₂φ, hg3']
    · have h1 : E₁ (c, 2) = E (c, 2) := by
        refine detach_of_ne hE (dne n02).symm (dne n23) ?_ ?_
        · intro h'
          exact hA' (by rw [← h'])
        · intro h'
          exact hB3 (by rw [h', hE])
      by_cases hB1 : E (c, 2) = (c, 1)
      · rw [hg1, (same₁ (h1.trans hB1)).2, g₂1, t₁eq xA hxA, hg3']
      · have hB' : (E (c, 2)).1 ≠ c := by
          intro h'
          rcases hcases _ h' with h4 | h4 | h4 | h4
          · exact he2 h4
          · exact hB1 h4
          · exact hne _ h4
          · exact hB3 h4
        obtain ⟨xB, hxB⟩ := hφsurj _ hB'
        rw [hg1, (cut₁ (by rw [h1]; exact hB1)).2, h1, ← hxB, g₂φ, hg3']
        exact (hM xA xB hxA hxB).symm

/-- **Euler's formula for arcs with a crossing, from the smoothed arcs.**  Let `E` pair the ends
at `N` crossings, with the ends `0` and `2` of the crossing `c` not joined by an arc, and let `e`
pair the ends at the other crossings as `E` does once the two arcs joining the ends `0`, `3` and
`2`, `1` of `c` have been cut out.  If every flow of `e` has a face potential that takes the same
value at the two ends from which arcs of `E` run to the ends `0` and `2` of `c`, then `E`
satisfies Euler's formula for the sphere.  For arcs read off a plane curve this says that the two
arcs of the smoothing lie on one face, each with the face on its right. -/
theorem faceCount_eq_of_smoothed_saddle {n : ℕ} (E : Fin N × ZMod 4 → Fin N × ZMod 4)
    (hE : ∀ d, E (E d) = d) (hne : ∀ d, E d ≠ d) (c : Fin N) (he0 : E (c, 0) ≠ (c, 2))
    (e : Fin n × ZMod 4 → Fin n × ZMod 4) (f : Fin n → Fin N) (hf : Function.Injective f)
    (hc : ∀ x, f x ≠ c) (hsurj : ∀ c', c' ≠ c → ∃ x, f x = c')
    (hedge : ∀ x : Fin n × ZMod 4, (f (e x).1, (e x).2) =
      detach (detach E (c, 0) (c, 3)) (c, 2) (c, 1) (f x.1, x.2))
    (h : ∀ z₀ : Fin n × ZMod 4 → ℤ, (∀ d, z₀ (e d) = -z₀ d) →
      (∀ x, ∑ i : ZMod 4, z₀ (x, i) = 0) →
      ∃ g₀ : Fin n × ZMod 4 → ℚ, (∀ d, g₀ ((e d).1, (e d).2 + 1) = g₀ d) ∧
        (∀ d, (z₀ d : ℚ) = g₀ d - g₀ (e d)) ∧
        ∀ xA xB : Fin n × ZMod 4, (f xA.1, xA.2) = E (c, 0) → (f xB.1, xB.2) = E (c, 2) →
          g₀ xA = g₀ xB) :
    faceCount E hE = N + 2 * pieceCount E :=
  faceCount_eq_of_saddle E hE hne c
    (hasSaddlePotentials_of_smoothed E hE hne c he0 e f hf hc hsurj hedge h)

end Diagram

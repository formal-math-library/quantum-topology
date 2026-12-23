/-
The circles of a state, and planarity, after one crossing of a diagram has been smoothed.
-/
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.FirstReturn

/-!
# Cutting a pair out of a pairing and counting circles

The circles of a state of a diagram are counted through the cycles of the product of two
pairings of the darts: the arcs and the smoothing.  This file computes the effect on this count
of cutting an arc of the smoothing out of the arcs of the diagram, and deduces that a diagram in
which one crossing has been replaced by its smoothing has the same state circles.

## Main results

* `Diagram.PD.numCircles_eq_of_smoothed`: if the arcs of `D'` are the arcs of `D` with the two
  arcs of the smoothing of a state `s` at one crossing cut out, then `D'` has as many circles in
  the state induced by `s` as `D` has in the state `s`.
* `Diagram.PD.IsPlanar.of_smoothed`: in the same situation `D'` is planar when `D` is.

## Planarity

A code is planar exactly when each of its integer flows has a face potential
(`Diagram.PD.isPlanar_iff_flows_coboundaries`).  A flow on the smoothed code runs along arcs that
are arcs of the original code joined through the two arcs of the smoothing.  Letting the flow run
through the smoothed crossing along these two arcs gives a flow on the original code; a face
potential of that flow takes the same value on the two corners that each arc of the smoothing
joins, and so restricts to a face potential on the smoothed code.
-/

namespace Diagram

open Equiv

section Cycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Multiplying a permutation by the transposition of two different points of one of its cycles
adds a cycle. -/
private theorem numCycles_mul_swap_of_sameCycle (f : Perm α) {x y : α} (h : f.SameCycle x y)
    (hxy : x ≠ y) : numCycles (f * swap x y) = numCycles f + 1 := by
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  exact Equiv.Perm.card_cycles_mul_swap_of_sameCycle f h hxy

/-- Let `e` be a pairing and let `a`, `b` be partners in another pairing `S`.  Cutting the pair
`a`, `b` out of `e` turns `a` and `b` into fixed points of `S * e`: the number of cycles grows by
two, unless `a` and `b` were already partners in `e`, in which case nothing changes. -/
private theorem numCycles_mul_detach {e S : α → α} (he : Function.Involutive e)
    (hne : ∀ d, e d ≠ d)
    (hS : Function.Involutive S) {a b : α} (hab : a ≠ b) (hSa : S a = b) :
    numCycles (hS.toPerm S * (detach_involutive he a b).toPerm _) + (if e a = b then 2 else 0) =
      numCycles (hS.toPerm S * he.toPerm e) + 2 := by
  have hSb : S b = a := by rw [← hSa, hS]
  by_cases h : e a = b
  · have h1 : (detach_involutive he a b).toPerm _ = he.toPerm e := by
      ext d
      exact congrFun (detach_of_eq he h) d
    rw [h1, if_pos h]
  · rw [if_neg h, add_zero]
    have hba : a ≠ e b := fun h' => h (by rw [h', he])
    have hdet : (detach_involutive he a b).toPerm _ = swap a (e b) * he.toPerm e * swap a (e b) := by
      ext d
      rfl
    have hcomm : swap a (e b) * he.toPerm e = he.toPerm e * swap (e a) b := by
      rw [Equiv.mul_swap_eq_swap_mul]
      simp only [Function.Involutive.coe_toPerm, he a]
    have key : hS.toPerm S * (detach_involutive he a b).toPerm _ =
        hS.toPerm S * he.toPerm e * swap (e a) b * swap a (e b) := by
      rw [hdet, hcomm, mul_assoc, mul_assoc, mul_assoc]
    have c1 : (hS.toPerm S * he.toPerm e).SameCycle (e a) b := by
      refine ⟨1, ?_⟩
      rw [zpow_one, Perm.mul_apply, Function.Involutive.coe_toPerm, Function.Involutive.coe_toPerm,
        he, hSa]
    have c2 : (hS.toPerm S * he.toPerm e * swap (e a) b).SameCycle a (e b) := by
      refine Perm.SameCycle.symm ⟨1, ?_⟩
      rw [zpow_one, Perm.mul_apply, Perm.mul_apply, Function.Involutive.coe_toPerm,
        Function.Involutive.coe_toPerm,
        swap_apply_of_ne_of_ne (fun h' => hab (he.injective h').symm) (hne b), he, hSb]
    rw [key, numCycles_mul_swap_of_sameCycle _ c2 hba, numCycles_mul_swap_of_sameCycle _ c1 h]

/-- If a permutation `π` of `α` restricts, along an injection `φ : β → α`, to the permutation
`π'` of `β`, and fixes every point outside the image of `φ`, then `π` has as many cycles as `π'`
and in addition one cycle for each point outside the image. -/
private theorem numCycles_eq_add_card_of_fixed {β : Type*} [Fintype β] [DecidableEq β] (φ : β → α)
    (hφ : Function.Injective φ) (π : Perm α) (π' : Perm β) (h : ∀ y, π (φ y) = φ (π' y))
    (hfix : ∀ x, (∀ y, φ y ≠ x) → π x = x) :
    numCycles π = numCycles π' + Nat.card {x : α // ∀ y, φ y ≠ x} := by
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  have hpow : ∀ (n : ℕ) (y : β), (π ^ n) (φ y) = φ ((π' ^ n) y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, h]
  have hrel : ∀ a b, (Perm.SameCycle.setoid π') a b ↔ (Perm.SameCycle.setoid π) (φ a) (φ b) := by
    intro a b
    constructor
    · intro hab
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hab
      exact ⟨n, by rw [zpow_natCast, hpow, hn]⟩
    · intro hab
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hab
      rw [hpow] at hn
      exact ⟨n, by rw [zpow_natCast]; exact hφ hn⟩
  rw [Setoid.card_quotient_eq_add_card_not_range _ _ φ hrel]
  congr 1
  symm
  have hfixpow : ∀ x, (∀ y, φ y ≠ x) → ∀ i : ℤ, (π ^ i) x = x := fun x hx i =>
    Perm.zpow_apply_eq_self_of_apply_eq_self (hfix x hx) i
  refine Nat.card_congr (Equiv.ofBijective
    (fun x : {x : α // ∀ y, φ y ≠ x} => (⟨Quotient.mk _ x.1, fun y hy => ?_⟩ :
      {q : Quotient (Perm.SameCycle.setoid π) // ∀ y, q ≠ Quotient.mk _ (φ y)})) ⟨?_, ?_⟩)
  · obtain ⟨i, hi⟩ := Quotient.exact hy
    rw [hfixpow x.1 x.2 i] at hi
    exact x.2 y hi.symm
  · intro x x' hxx'
    obtain ⟨i, hi⟩ := Quotient.exact (congrArg Subtype.val hxx')
    rw [hfixpow x.1 x.2 i] at hi
    exact Subtype.ext hi
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨⟨x, fun y hy => hq y (by rw [hy])⟩, rfl⟩

end Cycles

section Flows

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- Let `e` be a pairing and let `z₁` be an integer function that changes sign along every pair of
the pairing `e` with the pair `a`, `b` cut out, except possibly along the pair `a`, `b` itself.
Then `z₁` can be changed at `a` and at `b` so that it changes sign along every pair of `e`; the new
values at `a` and `b` add up to zero. -/
theorem exists_antisymm_of_detach (he : Function.Involutive e) (hne : ∀ d, e d ≠ d) {a b : α}
    (hab : a ≠ b) (z₁ : α → ℤ) (hz₁ : ∀ d, d ≠ a → d ≠ b → z₁ (detach e a b d) = -z₁ d) :
    ∃ z : α → ℤ, (∀ d, z (e d) = -z d) ∧ (∀ d, d ≠ a → d ≠ b → z d = z₁ d) ∧ z a + z b = 0 := by
  by_cases hab' : e a = b
  · have hba : e b = a := by rw [← hab', he]
    have hdet : detach e a b = e := detach_of_eq he hab'
    refine ⟨fun d => if d = a ∨ d = b then 0 else z₁ d, fun d => ?_, fun d h1 h2 => ?_, ?_⟩
    · by_cases hd : d = a ∨ d = b
      · have hd' : e d = a ∨ e d = b := by
          rcases hd with rfl | rfl
          · exact Or.inr hab'
          · exact Or.inl hba
        simp only [if_pos hd, if_pos hd', neg_zero]
      · have hd' : ¬ (e d = a ∨ e d = b) := by
          rintro (h | h)
          · exact hd (Or.inr (by rw [← hab', ← h, he]))
          · exact hd (Or.inl (by rw [← hba, ← h, he]))
        simp only [if_neg hd, if_neg hd']
        have h := hz₁ d (fun h => hd (Or.inl h)) (fun h => hd (Or.inr h))
        rwa [hdet] at h
    · have hd : ¬ (d = a ∨ d = b) := fun h => h.elim h1 h2
      simp only [if_neg hd]
    · simp
  · have hba : e b ≠ a := fun h => hab' (by rw [← h, he])
    have hp : detach e a b (e a) = e b := detach_partner he hne hab
    have hsum : z₁ (e b) = -z₁ (e a) := by
      have h := hz₁ (e a) (hne a) hab'
      rwa [hp] at h
    refine ⟨fun d => if d = a then -z₁ (e a) else if d = b then -z₁ (e b) else z₁ d,
      fun d => ?_, fun d h1 h2 => ?_, ?_⟩
    · by_cases h1 : d = a
      · subst h1
        simp only [if_neg (hne d), if_neg hab', if_true, neg_neg]
      · by_cases h2 : d = b
        · subst h2
          simp only [if_neg (hne d), if_neg hba, if_neg h1, if_true, neg_neg]
        · by_cases h3 : d = e a
          · subst h3
            simp only [he a, if_true, if_neg h1, if_neg h2]
          · by_cases h4 : d = e b
            · subst h4
              simp only [he b, if_true, if_neg h1, if_neg h2, if_neg (Ne.symm hab)]
            · have h5 : e d ≠ a := fun h => h3 (by rw [← h, he])
              have h6 : e d ≠ b := fun h => h4 (by rw [← h, he])
              simp only [if_neg h1, if_neg h2, if_neg h5, if_neg h6]
              have h := hz₁ d h1 h2
              rwa [detach_of_ne he h1 h2 h3 h4] at h
    · simp only [if_neg h1, if_neg h2]
    · simp only [if_true, if_neg (Ne.symm hab), hsum]
      ring

end Flows

namespace PD

/-- **Smoothing one crossing does not change the circles of a state.**  Let `s` be a state of a
diagram `D` and `c` a crossing.  Suppose that the darts of a diagram `D'` are identified by an
injection `φ` with the darts of `D` away from `c`, in such a way that the arcs of `D'` are the
arcs of `D` after the two arcs of the smoothing of `s` at `c` have been cut out, that the
smoothing of a state `s'` of `D'` is the smoothing of `s`, and that `D'` has one more component
without crossings for each circle that closes up at `c`.  Then `D'` has as many circles in the
state `s'` as `D` has in the state `s`. -/
theorem numCircles_eq_of_smoothed (D D' : PD) (c : D.Crossing) (s : D.State) (s' : D'.State)
    (φ : D'.Dart → D.Dart) (hφ : Function.Injective φ) (hc : ∀ x, (φ x).1 ≠ c)
    (hsurj : ∀ d : D.Dart, d.1 ≠ c → ∃ x, φ x = d)
    (hedge : ∀ x, φ (D'.edge x) =
      detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) (φ x))
    (hsmooth : ∀ x, φ (D'.smooth s' x) = D.smooth s (φ x))
    (hloops : D'.loops = D.loops + ((if D.edge (c, 0) = D.smooth s (c, 0) then 1 else 0) +
      (if detach D.edge (c, 0) (D.smooth s (c, 0)) (c, 2) = D.smooth s (c, 2) then 1 else 0))) :
    D'.numCircles s' = D.numCircles s := by
  have hS := D.smooth_involutive s
  have he1 := detach_involutive D.edge_edge (c, 0) (D.smooth s (c, 0))
  have hne1 := detach_ne D.edge_ne (c, 0) (D.smooth s (c, 0))
  have hE := detach_involutive he1 (c, 2) (D.smooth s (c, 2))
  obtain ⟨n1, -, -, -, -, n6⟩ := D.smooth_zero_two_ne s c
  have step1 := numCycles_mul_detach D.edge_edge D.edge_ne hS n1 rfl
  have step2 := numCycles_mul_detach he1 hne1 hS n6 rfl
  have hat : ∀ x : D.Dart, (∀ y, φ y ≠ x) → x.1 = c := by
    intro x hx
    by_contra hxc
    obtain ⟨y, hy⟩ := hsurj x hxc
    exact hx y hy
  have step3 := numCycles_eq_add_card_of_fixed φ hφ (hS.toPerm _ * hE.toPerm _)
    (D'.smoothPerm s' * D'.edgePerm)
    (fun y => by
      change D.smooth s (detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2)
        (D.smooth s (c, 2)) (φ y)) = φ (D'.smooth s' (D'.edge y))
      rw [hsmooth, hedge])
    (fun x hx => by
      obtain ⟨j, i⟩ := x
      have hj : j = c := hat _ hx
      subst hj
      change D.smooth s (detach (detach D.edge (j, 0) (D.smooth s (j, 0))) (j, 2)
        (D.smooth s (j, 2)) (j, i)) = (j, i)
      rw [D.detach_smooth_eq_smooth s j i, hS])
  have hcard : Nat.card {x : D.Dart // ∀ y, φ y ≠ x} = 4 := by
    have e : {x : D.Dart // ∀ y, φ y ≠ x} ≃ ZMod 4 :=
      { toFun := fun x => x.1.2
        invFun := fun i => ⟨(c, i), fun y hy => hc y (congrArg Prod.fst hy)⟩
        left_inv := fun x => Subtype.ext (Prod.ext (hat x.1 x.2).symm rfl)
        right_inv := fun i => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard] at step3
  have hD : D.numCircles s =
      numCycles (hS.toPerm _ * Function.Involutive.toPerm D.edge D.edge_edge) / 2 + D.loops := rfl
  have hD' : D'.numCircles s' = numCycles (D'.smoothPerm s' * D'.edgePerm) / 2 + D'.loops := rfl
  rw [hD, hD', hloops]
  split_ifs at step1 step2 ⊢ <;> omega


variable (D : PD)

/-- A smoothing joins every dart to the next dart at its crossing, or to the one before it. -/
theorem smooth_eq_rot_or_rot_smooth_eq (s : D.State) (x : D.Dart) :
    D.smooth s x = D.rot x ∨ D.rot (D.smooth s x) = x := by
  unfold smooth rot
  split
  · exact Or.inl rfl
  · exact Or.inr (Prod.ext rfl (sub_add_cancel x.2 1))

/-- Let `g` be a face potential of a flow `z`.  If the flow changes sign between a dart `x` and
the dart that a smoothing joins to it, then `g` takes the same value at that dart and at the other
end of the arc of `x`: the arc of the smoothing joins two corners of one value. -/
theorem potential_smooth_eq {g : D.Dart → ℚ} {z : D.Dart → ℤ}
    (hface : ∀ d, g (D.rot (D.edge d)) = g d) (hpot : ∀ d, (z d : ℚ) = g d - g (D.edge d))
    (s : D.State) {x : D.Dart} (hx : z (D.smooth s x) = -z x) :
    g (D.smooth s x) = g (D.edge x) := by
  have hrot : ∀ y, g (D.rot y) = g (D.edge y) := fun y => by
    have h := hface (D.edge y)
    rwa [D.edge_edge] at h
  rcases D.smooth_eq_rot_or_rot_smooth_eq s x with h | h
  · rw [h, hrot]
  · have h1 : g x = g (D.edge (D.smooth s x)) := by rw [← hrot, h]
    have h2 := hpot (D.smooth s x)
    have h3 := hpot x
    rw [hx, Int.cast_neg] at h2
    linarith

/-- Let `g` be a face potential of a flow `z` that changes sign along the two arcs of the
smoothing of a state `s` at the crossing `c`.  Then at a dart away from `c` the potential has the
same value at the other end of its arc and at the other end of its arc after the two arcs of the
smoothing have been cut out. -/
theorem potential_detach_smooth_eq {g : D.Dart → ℚ} {z : D.Dart → ℤ}
    (hface : ∀ d, g (D.rot (D.edge d)) = g d) (hpot : ∀ d, (z d : ℚ) = g d - g (D.edge d))
    (s : D.State) (c : D.Crossing) (hS : ∀ x : D.Dart, x.1 = c → z (D.smooth s x) = -z x)
    (d : D.Dart) (hd : d.1 ≠ c) :
    g (detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) d) =
      g (D.edge d) := by
  have key : ∀ x : D.Dart, x.1 = c → g (D.edge (D.smooth s x)) = g x := by
    intro x hx
    have h := D.potential_smooth_eq hface hpot s (x := D.smooth s x)
      (hS _ ((D.smooth_fst _ x).trans hx))
    rw [D.smooth_involutive s x] at h
    exact h.symm
  by_cases h1 : (D.edge d).1 = c
  · by_cases h2 : (D.edge (D.smooth s (D.edge d))).1 = c
    · rw [D.detach_smooth_of_edge_edge s c d hd h1 h2, key _ h2, key _ h1]
    · rw [D.detach_smooth_of_edge s c d hd h1 h2, key _ h1]
  · rw [D.detach_smooth_of_ne s c d hd h1]

/-- A flow on a code with the two arcs of the smoothing of a state `s` at the crossing `c` cut
out comes from a flow on the code: an integer function on the darts that changes sign along the
arcs after the cut can be changed at the darts at `c` so that it changes sign along the arcs of
the code and along the two arcs of the smoothing. -/
theorem exists_flow_of_detach_smooth (s : D.State) (c : D.Crossing) (zE : D.Dart → ℤ)
    (hzE : ∀ d, zE (detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2)
      (D.smooth s (c, 2)) d) = -zE d) :
    ∃ z : D.Dart → ℤ, (∀ d, z (D.edge d) = -z d) ∧ (∀ d : D.Dart, d.1 ≠ c → z d = zE d) ∧
      ∀ x : D.Dart, x.1 = c → z (D.smooth s x) = -z x := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne s c
  have he1 : Function.Involutive (detach D.edge (c, 0) (D.smooth s (c, 0))) :=
    detach_involutive D.edge_edge _ _
  have hne1 : ∀ d, detach D.edge (c, 0) (D.smooth s (c, 0)) d ≠ d :=
    detach_ne D.edge_ne _ _
  obtain ⟨z1, hz1, hz1', hz1s⟩ := exists_antisymm_of_detach he1 hne1 n6 zE (fun d _ _ => hzE d)
  obtain ⟨z, hz, hz', hzs⟩ := exists_antisymm_of_detach (e := D.edge) D.edge_edge D.edge_ne n1 z1
    (fun d _ _ => hz1 d)
  have hfst0 : (D.smooth s (c, 0)).1 = c := D.smooth_fst _ _
  have hfst2 : (D.smooth s (c, 2)).1 = c := D.smooth_fst _ _
  have hzs2 : z (c, 2) + z (D.smooth s (c, 2)) = 0 := by
    rw [hz' _ (Ne.symm n2) (Ne.symm n4), hz' _ (Ne.symm n3) (Ne.symm n5)]
    exact hz1s
  refine ⟨z, hz, fun d hd => ?_, fun x hx => ?_⟩
  · have hne : ∀ y : D.Dart, y.1 = c → d ≠ y := fun y hy h => hd (h ▸ hy)
    rw [hz' d (hne _ rfl) (hne _ hfst0), hz1' d (hne _ rfl) (hne _ hfst2)]
  · rcases D.eq_zero_or_smooth_of_fst s c x hx with rfl | rfl | rfl | rfl
    · linarith
    · rw [D.smooth_involutive s (c, 0)]
      linarith
    · linarith
    · rw [D.smooth_involutive s (c, 2)]
      linarith

/-- **A code with a crossing smoothed is planar when the code is.**  Let `c` be a crossing of a
planar code `D` and `s` a state.  Suppose that the crossings of a code `D'` are identified by an
injection `f` with the crossings of `D` other than `c`, in such a way that the arcs of `D'` are
the arcs of `D` after the two arcs of the smoothing of `s` at `c` have been cut out.  Then `D'`
is planar. -/
theorem IsPlanar.of_smoothed {D D' : PD} (hD : D.IsPlanar) (c : D.Crossing) (s : D.State)
    (f : D'.Crossing → D.Crossing) (hf : Function.Injective f) (hc : ∀ x, f x ≠ c)
    (hsurj : ∀ d, d ≠ c → ∃ x, f x = d)
    (hedge : ∀ x : D'.Dart, (f (D'.edge x).1, (D'.edge x).2) =
      detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2))
        (f x.1, x.2)) :
    D'.IsPlanar := by
  classical
  refine isPlanar_of_flows_coboundaries _ fun z' hz' hc' => ?_
  -- the flow of `D'`, as a function on the darts of `D` away from `c`
  have hex : ∃ zE : D.Dart → ℤ, (∀ x : D'.Dart, zE (f x.1, x.2) = z' x) ∧
      ∀ d : D.Dart, d.1 = c → zE d = 0 := by
    refine ⟨fun d => if h : ∃ x, f x = d.1 then z' (h.choose, d.2) else 0, fun x => ?_,
      fun d hd => dif_neg fun ⟨x, hx⟩ => hc x (hx.trans hd)⟩
    have h : ∃ y, f y = ((f x.1, x.2) : D.Dart).1 := ⟨x.1, rfl⟩
    change (if h : ∃ y, f y = ((f x.1, x.2) : D.Dart).1 then z' (h.choose, x.2) else 0) = z' x
    rw [dif_pos h]
    exact congrArg z' (Prod.ext (hf h.choose_spec) rfl)
  obtain ⟨zE, hzE, hzEc⟩ := hex
  have hzE_edge : ∀ d, zE (detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2)
      (D.smooth s (c, 2)) d) = -zE d := by
    intro d
    by_cases hd : d.1 = c
    · have hd' : ((c, d.2) : D.Dart) = d := Prod.ext hd.symm rfl
      have h := D.detach_smooth_fst_eq s c d.2
      rw [hd'] at h
      rw [hzEc _ h, hzEc _ hd, neg_zero]
    · obtain ⟨x, hx⟩ := hsurj d.1 hd
      have hd' : d = (f x, d.2) := Prod.ext hx.symm rfl
      rw [hd', ← hedge (x, d.2), hzE, hzE (x, d.2), hz']
  -- its extension to a flow of `D`
  obtain ⟨z, hz, hzaway, hzS⟩ := D.exists_flow_of_detach_smooth s c zE hzE_edge
  have hkirchhoff : ∀ c', ∑ i : ZMod 4, z (c', i) = 0 := by
    intro c'
    by_cases hcc : c' = c
    · rw [hcc]
      have h0 := hzS (c, 0) rfl
      have h2 := hzS (c, 2) rfl
      have hsum : ∑ i : ZMod 4, z (c, i) = z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) :=
        Fin.sum_univ_four fun i : ZMod 4 => z (c, i)
      rw [hsum]
      rcases D.smooth_zero_two s c with ⟨e0, e2⟩ | ⟨e0, e2⟩
      · rw [e0] at h0
        rw [e2] at h2
        linarith
      · rw [e0] at h0
        rw [e2] at h2
        linarith
    · obtain ⟨x, rfl⟩ := hsurj c' hcc
      have e : ∀ i : ZMod 4, z (f x, i) = z' (x, i) := fun i => by
        rw [hzaway (f x, i) hcc]
        exact hzE (x, i)
      rw [Finset.sum_congr rfl fun i _ => e i]
      exact hc' x
  -- a face potential on `D` restricts to one on `D'`
  obtain ⟨g, hface, hpot⟩ := hD.exists_flow_potential z hz hkirchhoff
  have hrot : ∀ y, g (D.rot y) = g (D.edge y) := fun y => by
    have h := hface (D.edge y)
    rwa [D.edge_edge] at h
  have hres := D.potential_detach_smooth_eq hface hpot s c hzS
  refine ⟨fun x => g (f x.1, x.2), fun x => ?_, fun x => ?_⟩
  · have hx : ((f x.1, x.2) : D.Dart).1 ≠ c := hc x.1
    have h2 := hres _ (D.detach_smooth_fst_ne s c _ hx)
    rw [detach_involutive (detach_involutive D.edge_edge _ _) _ _ (f x.1, x.2)] at h2
    change g (D.rot (f (D'.edge x).1, (D'.edge x).2)) = g (f x.1, x.2)
    rw [hedge x, hrot, h2]
  · have hx : ((f x.1, x.2) : D.Dart).1 ≠ c := hc x.1
    change (z' x : ℚ) = g (f x.1, x.2) - g (f (D'.edge x).1, (D'.edge x).2)
    rw [hedge x, hres _ hx, ← hpot, hzaway _ hx, hzE]

end PD

end Diagram

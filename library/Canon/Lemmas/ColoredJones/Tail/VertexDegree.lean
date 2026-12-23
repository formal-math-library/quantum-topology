/-
The degrees of the weights in the coloured vertex sum.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexGround
import Canon.Lemmas.Diagram.PlanarityCriterion
import Mathlib.Data.Rat.Floor

/-!
# The degrees of the weights of the vertex sum

A state of colour `N` of a planar code differs from `N` times the ground state by the coboundary
of an integer function `h` on the faces, and the functions `⌊(h + t) / N⌋`, `t < N`, cut it into
`N` spin states, its layers.  The drop of the state is the sum of the drops of the layers and of
four times a sum of products of nonnegative numbers, the mixed corners of two layers.  So the drop
is a multiple of `8`, is at least `8` times the distance to the ground state, and along a fixed
difference from the ground state it is an affine function of `N`.

## Main results

* `Diagram.PD.eight_dvd_vertexDrop`, `Diagram.PD.eight_mul_abs_le_vertexDrop`: the bound.
* `Diagram.PD.vertexDrop_smul_groundOut`, `Diagram.PD.vertexDrop_add_smul_groundOut`: the ground
  state and its neighbours.
-/

open Finset

namespace Diagram

namespace VertexLocal

/-- With balanced values, the labels and values at the `B`-partners of two neighbouring darts
differ as the values at the darts, with one more. -/
theorem label_add_next (b : Bool) (v : ZMod 4 → Bool) (hv : Balanced v) (i : ZMod 4) :
    ((label b i).toNat + (v (next b true i)).toNat +
        ((label b (i - 1)).toNat + (v (next b true (i - 1))).toNat) : ZMod 2) =
      (v i).toNat + (v (i - 1)).toNat + 1 := by
  have key : ∀ b p q r s, let v := values p q r s; Balanced v → ∀ i,
      ((label b i).toNat + (v (next b true i)).toNat +
          ((label b (i - 1)).toNat + (v (next b true (i - 1))).toNat) : ZMod 2) =
        (v i).toNat + (v (i - 1)).toNat + 1 := by decide
  rw [eq_values v] at hv ⊢
  exact key b _ _ _ _ hv i

/-- Two even functions at a crossing pair along the `B`-smoothing as along the identity. -/
theorem sum_mul_next (b : Bool) (a c : ZMod 4 → ZMod 2) (ha : ∑ i, a i = 0) (hc : ∑ i, c i = 0) :
    ∑ i, a i * c (next b true i) = ∑ i, a i * c i := by
  have key : ∀ (b : Bool) (p q r x y z : ZMod 2),
      let a : ZMod 4 → ZMod 2 := fun i =>
        if i = 0 then p else if i = 1 then q else if i = 2 then r else p + q + r
      let c : ZMod 4 → ZMod 2 := fun i =>
        if i = 0 then x else if i = 1 then y else if i = 2 then z else x + y + z
      ∑ i, a i * c (next b true i) = ∑ i, a i * c i := by decide
  have hsum : ∀ f : ZMod 4 → ZMod 2, ∑ i, f i = 0 → f = fun i =>
      if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else f 0 + f 1 + f 2 := by
    intro f hf
    funext i
    have h : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have h3 : ∀ s t : ZMod 2, s + t = 0 → t = s := by decide
    rcases h i with rfl | rfl | rfl | rfl <;> try rfl
    refine h3 (f 0 + f 1 + f 2) (f 3) ?_
    rw [← hf]
    exact (Fin.sum_univ_four f).symm
  rw [hsum a ha, hsum c hc]
  exact key b _ _ _ _ _ _

end VertexLocal

namespace PD

variable {D : PD} {τ : D.Dart → ℤ}

/-- The mixed corners of two spin states. -/
def crossForm (x y : D.Dart → ℤ) : ℤ :=
  ∑ d ∈ D.underDarts, (1 - x d) * y (D.bPartner d)

/-- The corner form at the value one is the crossing form of a vector with itself. -/
theorem cornerForm_one (x : D.Dart → ℤ) : D.cornerForm 1 x = crossForm x x := rfl

/-- The sum at the under darts commutes with finite sums. -/
theorem underSum_sum {ι : Type*} (s : Finset ι) (f : ι → D.Dart → ℤ) (c : D.Crossing) :
    D.underSum (fun d => ∑ t ∈ s, f t d) c = ∑ t ∈ s, D.underSum (f t) c := by
  simp only [underSum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by split <;> simp

/-- The drop of a sum of spin states. -/
theorem vertexDrop_sum (N : ℕ) (x : ℕ → D.Dart → ℤ) :
    vertexDrop τ N (fun d => ∑ t ∈ range N, x t d) =
      ∑ t ∈ range N, vertexDrop τ 1 (x t) +
        4 * (∑ t ∈ range N, ∑ u ∈ range N, crossForm (x t) (x u) -
          ∑ t ∈ range N, crossForm (x t) (x t)) := by
  have hR : D.cornerForm N (fun d => ∑ t ∈ range N, x t d) =
      ∑ t ∈ range N, ∑ u ∈ range N, crossForm (x t) (x u) := by
    have hd : ∀ d, (N : ℤ) - ∑ t ∈ range N, x t d = ∑ t ∈ range N, (1 - x t d) := fun d => by
      simp [sum_sub_distrib]
    simp only [cornerForm, crossForm, hd, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_comm
  have hT : ∑ d, τ d * ∑ t ∈ range N, x t d = ∑ t ∈ range N, ∑ d, τ d * x t d := by
    simp only [mul_sum]
    exact sum_comm
  have hU : ∑ c, D.underSum (fun d => ∑ t ∈ range N, x t d) c =
      ∑ t ∈ range N, ∑ c, D.underSum (x t) c := by
    simp only [underSum_sum]
    exact sum_comm
  simp only [vertexDrop, weightAExponent, weightTurnExponent, transferSum, cornerForm_one,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, hR, hT, hU, sum_const, card_univ,
    Fintype.card_fin, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The crossing form of two spin vectors is non-negative. -/
theorem crossForm_spinVec_nonneg (x y : D.Dart → Bool) :
    0 ≤ crossForm (spinVec x) (spinVec y) :=
  sum_nonneg fun d _ => by simp only [spinVec]; split_ifs <;> simp

/-- The spin states of a potential on the faces pair to an even number of mixed corners. -/
theorem two_dvd_crossForm_add {g : D.Dart → Bool} (hg : D.IsSpinState g) {x y : D.Dart → ℤ}
    {a b : D.Dart → ℤ} (ha : ∀ d, a (D.edge d) = a (D.rot d))
    (hb : ∀ d, b (D.edge d) = b (D.rot d))
    (hx : ∀ d, x d = spinVec g d + a d - a (D.edge d))
    (hy : ∀ d, y d = spinVec g d + b d - b (D.edge d)) :
    2 ∣ crossForm x y + crossForm y x := by
  classical
  rw [← show ((2 : ℕ) : ℤ) = 2 from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have neg2 : ∀ z : ZMod 2, -z = z := by decide
  have two0 : ∀ z : ZMod 2, z + z = 0 := by decide
  let O : D.Dart → ZMod 2 := fun d => ((D.isOver d).toNat : ℕ)
  let G : D.Dart → ZMod 2 := fun d => ((g d).toNat : ℕ)
  let dl : (D.Dart → ℤ) → D.Dart → ZMod 2 := fun h d => (h d : ZMod 2) + (h (D.edge d) : ZMod 2)
  let P : D.Dart ≃ D.Dart := (D.smooth_involutive fun _ => true).toPerm
  have hP : ∀ d, D.bPartner d = P d := fun _ => rfl
  have hPP : ∀ d, P (P d) = d := fun d => D.smooth_involutive (fun _ => true) d
  have hOP : ∀ d, O (P d) = O d + 1 := by
    rintro ⟨c, i⟩
    have key : ∀ b i, ((VertexLocal.label b (VertexLocal.next b true i)).toNat : ZMod 2) =
        (VertexLocal.label b i).toNat + 1 := by decide
    show ((D.isOver (D.smooth (fun _ => true) (c, i))).toNat : ZMod 2) = _
    simp only [O, smooth_mk, isOver_eq]
    exact key _ _
  have hG : ∀ d, ((spinVec g d : ℤ) : ZMod 2) = G d := fun d => by
    simp only [spinVec, G]
    cases g d <;> simp
  have hval : ∀ {z h : D.Dart → ℤ}, (∀ d, z d = spinVec g d + h d - h (D.edge d)) →
      ∀ d, (z d : ZMod 2) = G d + dl h d := fun {z h} hz d => by
    rw [hz]
    push_cast
    rw [hG, sub_eq_add_neg, neg2, add_assoc]
  have hunder : ∀ f : D.Dart → ZMod 2, ∑ d ∈ D.underDarts, f d = ∑ d, (1 + O d) * f d := by
    intro f
    rw [underDarts, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp only [O]
    cases D.isOver d <;> simp [two0]
  have hswap : ∀ f : D.Dart → ZMod 2, ∑ d, f (P d) = ∑ d, f d := fun f => Equiv.sum_comp P f
  -- a function that is the same at the two ends of a pairing without fixed points sums to zero
  have hpairs : ∀ (σ : D.Dart → D.Dart), (∀ d, σ (σ d) = d) → (∀ d, σ d ≠ d) →
      ∀ f : D.Dart → ZMod 2, (∀ d, f (σ d) = f d) → ∑ d, f d = 0 := fun σ h1 h2 f hf =>
    sum_involution (fun d _ => σ d) (fun d _ => by rw [hf]; exact two0 _) (fun d _ _ => h2 d)
      (fun d _ => mem_univ _) fun d _ => h1 d
  set X : D.Dart → ZMod 2 := fun d => G d + dl a d with hXdef
  set Y : D.Dart → ZMod 2 := fun d => G d + dl b d with hYdef
  have hS : ((crossForm x y + crossForm y x : ℤ) : ZMod 2) =
      ∑ d, O d * X d + ∑ d, O d * Y d + ∑ d, X d * Y (P d) := by
    have h0 : ∀ (u v : D.Dart → ℤ) (U V : D.Dart → ZMod 2),
        (∀ d, (u d : ZMod 2) = U d) → (∀ d, (v d : ZMod 2) = V d) →
        ((crossForm u v : ℤ) : ZMod 2) = ∑ d, O d * V d + ∑ d, (1 + O d) * U d * V (P d) := by
      intro u v U V hu hv
      simp only [crossForm, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_one, hu, hv, hP,
        hunder]
      simp only [sub_eq_add_neg, neg2]
      rw [← hswap fun d => O d * V d, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [hOP]
      ring
    have h1 : ∑ d, (1 + O d) * Y d * X (P d) = ∑ d, O d * X d * Y (P d) := by
      rw [← hswap]
      refine sum_congr rfl fun d _ => ?_
      rw [hOP, hPP]
      have : (1 : ZMod 2) + (O d + 1) = O d := by rw [add_left_comm, two0 1, add_zero]
      rw [this]
      ring
    rw [Int.cast_add, h0 x y X Y (hval hx) (hval hy), h0 y x Y X (hval hy) (hval hx), h1]
    have h2 : ∑ d, X d * Y (P d) =
        ∑ d, (1 + O d) * X d * Y (P d) + ∑ d, O d * X d * Y (P d) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      linear_combination (-(X d * Y (P d))) * two0 (O d)
    rw [h2]
    ring
  have hT : ∀ h : D.Dart → ℤ, (∀ d, h (D.edge d) = h (D.rot d)) →
      ∑ d, O d * dl h d + ∑ d, dl h d * G (P d) = 0 := by
    intro h hh
    let H : D.Dart → ZMod 2 := fun d => (h d : ZMod 2)
    have hF : ∀ d, O d + G (P d) + (O (D.rotPerm.symm d) + G (P (D.rotPerm.symm d))) =
        G d + G (D.rotPerm.symm d) + 1 := by
      rintro ⟨c, i⟩
      have hr : D.rotPerm.symm (c, i) = (c, i - 1) := rfl
      simp only [hr, O, G, ← hP, bPartner, smooth_mk, isOver_eq]
      exact VertexLocal.label_add_next (D.oddOver c) (fun j => g (c, j)) (hg.2 c) i
    have hre : ∀ F : D.Dart → ZMod 2,
        ∑ d, H (D.edge d) * F d = ∑ d, H d * F (D.rotPerm.symm d) := fun F => by
      rw [← Equiv.sum_comp D.rotPerm fun d => H d * F (D.rotPerm.symm d)]
      refine sum_congr rfl fun d _ => ?_
      rw [Equiv.symm_apply_apply]
      show _ = H (D.rot d) * _
      simp only [H, hh]
    have h1 : ∑ d, O d * dl h d + ∑ d, dl h d * G (P d) =
        ∑ d, H d * (G d + G (D.rotPerm.symm d) + 1) := by
      have h2 : ∀ d, O d * dl h d + dl h d * G (P d) =
          H d * (O d + G (P d)) + H (D.edge d) * (O d + G (P d)) := fun d => by
        simp only [dl, H]
        ring
      rw [← sum_add_distrib, sum_congr rfl fun d _ => h2 d, sum_add_distrib, hre,
        ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by rw [← mul_add, hF]
    have h3 : ∑ d, H d * G (D.rotPerm.symm d) = ∑ d, H d * G (D.edge d) := by
      rw [← hre G, ← Equiv.sum_comp D.edgePerm fun d => H d * G (D.edge d)]
      refine sum_congr rfl fun d _ => ?_
      show _ = H (D.edge d) * G (D.edge (D.edge d))
      rw [D.edge_edge]
    have h4 : ∀ d, H d * G d + H d * G (D.edge d) + H d = 0 := fun d => by
      have : G d + G (D.edge d) = 1 := by
        simp only [G, hg.1]
        cases g d <;> simp
      linear_combination H d * this + two0 (H d)
    refine h1.trans (Eq.trans ?_ (sum_eq_zero (s := univ) fun d _ => h4 d))
    simp only [mul_add, mul_one, sum_add_distrib, h3]
  have hQ : ∑ d, dl a d * dl b (P d) = 0 := by
    have hev : ∀ h : D.Dart → ℤ, (∀ d, h (D.edge d) = h (D.rot d)) → ∀ c : D.Crossing,
        ∑ i, dl h (c, i) = 0 := fun h hh c => by
      simp only [dl, hh, sum_add_distrib]
      rw [show ∑ i : ZMod 4, ((h (D.rot (c, i)) : ℤ) : ZMod 2) = ∑ i, (h (c, i) : ZMod 2) from
        Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun i => (h (c, i) : ZMod 2), two0]
    refine Eq.trans ?_ (hpairs D.edge D.edge_edge D.edge_ne (fun d => dl a d * dl b d) fun d => by
      simp only [dl, D.edge_edge]
      ring)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    simp only [← hP, bPartner, smooth_mk]
    exact VertexLocal.sum_mul_next (D.oddOver c) (fun i => dl a (c, i)) (fun i => dl b (c, i))
      (hev a ha c) (hev b hb c)
  have hGG : ∑ d, G d * G (P d) = 0 :=
    hpairs P hPP (fun d => D.smooth_ne (fun _ => true) d) _ fun d => by rw [hPP]; ring
  have hGY : ∑ d, G d * dl b (P d) = ∑ d, dl b d * G (P d) := by
    rw [← hswap]
    exact sum_congr rfl fun d _ => by rw [hPP]; ring
  rw [hS, hXdef, hYdef]
  simp only [mul_add, add_mul, sum_add_distrib, hGG, hGY, hQ]
  linear_combination two0 (∑ d, O d * G d) + hT a ha + hT b hb

/-- A sum over pairs of a form whose symmetric part is even is even, up to its diagonal. -/
theorem two_dvd_sum_sub_diag (B : ℕ → ℕ → ℤ) (hB : ∀ t u, 2 ∣ B t u + B u t) (N : ℕ) :
    2 ∣ ∑ t ∈ range N, ∑ u ∈ range N, B t u - ∑ t ∈ range N, B t t := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨k, hk⟩ := ih
    have h : 2 ∣ ∑ t ∈ range N, (B t N + B N t) := dvd_sum fun t _ => hB t N
    obtain ⟨l, hl⟩ := h
    refine ⟨k + l, ?_⟩
    simp only [sum_range_succ, sum_add_distrib] at hl ⊢
    linarith

/-- **Hermite's identity.** -/
theorem sum_range_add_div {N : ℕ} (hN : 0 < N) (h : ℤ) :
    ∑ t ∈ range N, (h + t) / (N : ℤ) = h := by
  have hN' : (N : ℤ) ≠ 0 := by omega
  have step : ∀ h : ℤ,
      ∑ t ∈ range N, (h + 1 + t) / (N : ℤ) = ∑ t ∈ range N, (h + t) / (N : ℤ) + 1 := by
    intro h
    have h1 := sum_range_succ' (fun t : ℕ => (h + t) / (N : ℤ)) N
    have h2 := sum_range_succ (fun t : ℕ => (h + t) / (N : ℤ)) N
    have h3 : ∑ t ∈ range N, (h + 1 + t) / (N : ℤ) =
        ∑ t ∈ range N, (h + ((t + 1 : ℕ) : ℤ)) / (N : ℤ) :=
      sum_congr rfl fun t _ => by push_cast; ring_nf
    have h4 : (h + (N : ℤ)) / (N : ℤ) = h / (N : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hN']
    simp only [Nat.cast_zero, add_zero] at h1
    rw [h3]
    linarith
  induction h using Int.induction_on with
  | zero =>
    refine sum_eq_zero fun t ht => ?_
    rw [zero_add, Int.ediv_eq_zero_of_lt (by omega) (by simpa using mem_range.1 ht)]
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    omega

variable (hτ : D.IsStateTurning τ)
include hτ

/-- **Layers.** A state is a sum of spin states, each of which differs from the ground state by
the coboundary of a function on the faces. -/
theorem exists_layers {N : ℕ} {m : D.Dart → ℤ} (hb : ∀ d, 0 ≤ m d)
    (he : ∀ d, m d + m (D.edge d) = N) (hc : ∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N) :
    ∃ (x : ℕ → D.Dart → Bool) (a : ℕ → D.Dart → ℤ),
      (∀ d, m d = ∑ t ∈ range N, spinVec (x t) d) ∧
      (∀ t < N, D.IsSpinState (x t)) ∧ (∀ t d, a t (D.edge d) = a t (D.rot d)) ∧
      ∀ t < N, ∀ d, spinVec (x t) d =
        spinVec (groundOut τ) d + a t d - a t (D.edge d) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ _ => false, fun _ _ => 0, fun d => ?_, fun t ht => by omega, fun _ _ => rfl,
      fun t ht => by omega⟩
    have := hb (D.edge d)
    have := hb d
    have := he d
    simp only [range_zero, sum_empty] at *
    omega
  have hg := isSpinState_groundOut hτ
  set g := groundOut τ
  have hge : ∀ d, spinVec g d + spinVec g (D.edge d) = 1 := fun d => by
    simp only [spinVec, hg.1]
    cases g d <;> simp
  obtain ⟨p, hp, hpz⟩ := D.isPlanar.exists_flow_potential (fun d => m d - N * spinVec g d)
    (fun d => by linear_combination he d - (N : ℤ) * hge d)
    (fun c => by
      have h2 : ∑ i : ZMod 4, spinVec g (c, i) = 2 := hg.2 c
      rw [sum_sub_distrib, hc, ← mul_sum, h2]
      ring)
  set h : D.Dart → ℤ := fun d => ⌊p d⌋ with hh
  have hz : ∀ d, m d - N * spinVec g d = h d - h (D.edge d) := fun d => by
    have h1 : p d = p (D.edge d) + ((m d - N * spinVec g d : ℤ) : ℚ) := by rw [hpz d]; ring
    simp only [hh, h1, Int.floor_add_intCast]
    ring
  have hrot : ∀ d, h (D.edge d) = h (D.rot d) := fun d => by
    have := hp (D.edge d)
    rw [D.edge_edge] at this
    simp only [hh, this]
  set a : ℕ → D.Dart → ℤ := fun t d => (h d + t) / (N : ℤ) with ha
  set w : ℕ → D.Dart → ℤ := fun t d => spinVec g d + a t d - a t (D.edge d) with hw
  have hw01 : ∀ t d, w t d = 0 ∨ w t d = 1 := fun t d => by
    have h1 := hb d
    have h2 := hb (D.edge d)
    have h3 := he d
    have h4 := hz d
    have hN' : (0 : ℤ) < N := by omega
    have hshift : ∀ z : ℤ, (z + N) / (N : ℤ) = z / (N : ℤ) + 1 := fun z => by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
    simp only [hw, ha]
    cases hd : g d
    · have e0 : spinVec g d = 0 := by simp [spinVec, hd]
      rw [e0] at h4 ⊢
      have m1 := Int.ediv_le_ediv hN' (show h (D.edge d) + t ≤ h d + t by omega)
      have m2 := Int.ediv_le_ediv hN' (show h d + t ≤ h (D.edge d) + t + N by omega)
      rw [hshift] at m2
      omega
    · have e1 : spinVec g d = 1 := by simp [spinVec, hd]
      rw [e1] at h4 ⊢
      have m1 := Int.ediv_le_ediv hN' (show h d + t ≤ h (D.edge d) + t by omega)
      have m2 := Int.ediv_le_ediv hN' (show h (D.edge d) + t ≤ h d + t + N by omega)
      rw [hshift] at m2
      omega
  refine ⟨fun t d => decide (w t d = 1), a, ?_, ?_, fun t d => by simp only [ha, hrot], ?_⟩
  · intro d
    have h1 : ∀ t ∈ range N, spinVec (fun d => decide (w t d = 1)) d = w t d := fun t _ => by
      rcases hw01 t d with h | h <;> simp [spinVec, h]
    rw [sum_congr rfl h1]
    simp only [hw, ha, sum_sub_distrib, sum_add_distrib, sum_range_add_div hN, sum_const,
      card_range, nsmul_eq_mul]
    linarith [hz d]
  · intro t _
    refine ⟨fun d => ?_, fun c => ?_⟩
    · have h1 : w t (D.edge d) = 1 - w t d := by
        simp only [hw, D.edge_edge]
        linarith [hge d]
      rcases hw01 t d with h | h <;> simp [h1, h]
    · have h1 : ∑ i : ZMod 4, w t (c, i) = 2 := by
        have h2 : ∑ i : ZMod 4, a t (D.edge (c, i)) = ∑ i : ZMod 4, a t (c, i) := by
          simp only [ha, hrot]
          exact Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun i => (h (c, i) + t) / (N : ℤ)
        have h3 : ∑ i : ZMod 4, spinVec g (c, i) = 2 := hg.2 c
        simp only [hw, sum_sub_distrib, sum_add_distrib, h2, h3]
        ring
      rw [VertexLocal.Balanced, ← h1]
      refine sum_congr rfl fun i _ => ?_
      rcases hw01 t (c, i) with h | h <;> simp [h]
  · intro t _ d
    show _ = w t d
    rcases hw01 t d with h | h <;> simp [spinVec, h]

/-- **The drop of a state is a multiple of `8`.** -/
theorem eight_dvd_vertexDrop {N : ℕ} {m : D.Dart → ℤ} (hb : ∀ d, 0 ≤ m d)
    (he : ∀ d, m d + m (D.edge d) = N) (hc : ∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N) :
    8 ∣ vertexDrop τ N m := by
  obtain ⟨x, a, hm, hx, ha, hxa⟩ := exists_layers hτ hb he hc
  rw [funext hm, vertexDrop_sum N fun t => spinVec (x t)]
  refine dvd_add (dvd_sum fun t ht => eight_dvd_vertexDrop_one hτ (hx t (mem_range.1 ht))) ?_
  have h := two_dvd_sum_sub_diag (fun t u => if t < N ∧ u < N then
      crossForm (spinVec (x t)) (spinVec (x u)) else 0) (fun t u => ?_) N
  · have h1 : ∀ t ∈ range N, ∀ u ∈ range N, (if t < N ∧ u < N then
        crossForm (spinVec (x t)) (spinVec (x u)) else 0) =
        crossForm (spinVec (x t)) (spinVec (x u)) := fun t ht u hu =>
      if_pos ⟨mem_range.1 ht, mem_range.1 hu⟩
    rw [sum_congr rfl fun t ht => sum_congr rfl fun u hu => h1 t ht u hu,
      sum_congr rfl fun t ht => h1 t ht t ht] at h
    exact mul_dvd_mul_left 4 h
  · by_cases htu : t < N ∧ u < N
    · rw [if_pos htu, if_pos htu.symm]
      exact two_dvd_crossForm_add (isSpinState_groundOut hτ) (ha t) (ha u) (hxa t htu.1)
        (hxa u htu.2)
    · rw [if_neg htu, if_neg fun h => htu h.symm]
      simp

variable (hA : D.IsAAdequate)
include hA

/-- **The drop of a state of an adequate diagram is at least `8` times its distance from the
ground state.** -/
theorem eight_mul_abs_le_vertexDrop {N : ℕ} {m : D.Dart → ℤ} (hb : ∀ d, 0 ≤ m d)
    (he : ∀ d, m d + m (D.edge d) = N) (hc : ∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N) (d : D.Dart) :
    8 * |m d - N * spinVec (groundOut τ) d| ≤ vertexDrop τ N m := by
  classical
  obtain ⟨x, a, hm, hx, ha, hxa⟩ := exists_layers hτ hb he hc
  have h1 : 8 * |m d - N * spinVec (groundOut τ) d| ≤
      ∑ t ∈ range N, vertexDrop τ 1 (spinVec (x t)) := by
    have h2 : m d - N * spinVec (groundOut τ) d =
        ∑ t ∈ range N, (spinVec (x t) d - spinVec (groundOut τ) d) := by
      simp [hm d, sum_sub_distrib]
    rw [h2]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rcases eq_or_ne (x t) (groundOut τ) with h | h
    · simp [h, vertexDrop_one_groundOut hτ hA]
    · refine le_trans ?_ (eight_le_vertexDrop_one hτ hA (hx t (mem_range.1 ht)) h)
      simp only [spinVec]
      split_ifs <;> simp
  rw [funext hm, vertexDrop_sum N fun t => spinVec (x t)]
  have h3 : 0 ≤ ∑ t ∈ range N, ∑ u ∈ range N, crossForm (spinVec (x t)) (spinVec (x u)) -
      ∑ t ∈ range N, crossForm (spinVec (x t)) (spinVec (x t)) := by
    rw [← sum_sub_distrib]
    refine sum_nonneg fun t ht => sub_nonneg.2 ?_
    exact single_le_sum (f := fun u => crossForm (spinVec (x t)) (spinVec (x u)))
      (fun u _ => crossForm_spinVec_nonneg _ _) ht
  simp only [funext hm] at h1
  linarith

/-- The drop and the mixed corners along a fixed difference `z` from the ground state. -/
theorem vertexDrop_add_smul_groundOut (z : D.Dart → ℤ) :
    ∃ α β γ : ℤ, ∀ N : ℤ,
      D.cornerForm N (fun d => z d + N * spinVec (groundOut τ) d) = α * N + β ∧
        vertexDrop τ N (fun d => z d + N * spinVec (groundOut τ) d) = 4 * α * N + γ := by
  set g := spinVec (groundOut τ) with hgdef
  have hR : crossForm g g = 0 := cornerForm_one_groundOut hτ hA
  have hL : vertexDrop τ 1 g = 0 := vertexDrop_one_groundOut hτ hA
  refine ⟨∑ d ∈ D.underDarts, ((1 - g d) * z (D.bPartner d) - z d * g (D.bPartner d)),
    ∑ d ∈ D.underDarts, -(z d * z (D.bPartner d)),
    vertexDrop τ 0 z, fun N => ?_⟩
  have h1 : D.cornerForm N (fun d => z d + N * g d) =
      (∑ d ∈ D.underDarts, ((1 - g d) * z (D.bPartner d) - z d * g (D.bPartner d))) * N +
        ∑ d ∈ D.underDarts, -(z d * z (D.bPartner d)) := by
    have h2 : D.cornerForm N (fun d => z d + N * g d) = N ^ 2 * crossForm g g +
        (∑ d ∈ D.underDarts, ((1 - g d) * z (D.bPartner d) - z d * g (D.bPartner d))) * N +
          ∑ d ∈ D.underDarts, -(z d * z (D.bPartner d)) := by
      simp only [cornerForm, crossForm, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    rw [h2, hR]
    ring
  refine ⟨h1, ?_⟩
  have hU : ∀ c, D.underSum (fun d => z d + N * g d) c =
      D.underSum z c + N * D.underSum g c := fun c => by
    simp only [underSum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  simp only [vertexDrop, weightAExponent, weightTurnExponent, transferSum, h1, cornerForm_one,
    sum_sub_distrib, sum_add_distrib, hU, mul_add, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hR] at hL ⊢
  have h3 : D.cornerForm 0 z = ∑ d ∈ D.underDarts, -(z d * z (D.bPartner d)) := by
    simp [cornerForm]
  have h4 : ∑ d, τ d * (N * g d) = N * ∑ d, τ d * g d := by
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [h3, h4]
  linear_combination N * hL

/-- The ground state has drop `0` in every colour. -/
theorem vertexDrop_smul_groundOut (N : ℤ) :
    vertexDrop τ N (fun d => N * spinVec (groundOut τ) d) = 0 := by
  obtain ⟨α, β, γ, h⟩ := vertexDrop_add_smul_groundOut hτ hA 0
  have h0 := (h 0).2
  have h1 := (h 1).2
  have hN := (h N).2
  simp only [Pi.zero_apply, zero_add, zero_mul, one_mul, mul_zero, mul_one,
    vertexDrop_one_groundOut hτ hA] at h0 h1 hN
  have hγ : γ = 0 := by
    simpa [vertexDrop, weightAExponent, weightTurnExponent, transferSum, cornerForm, underSum]
      using h0.symm
  rw [hN, show α = 0 by omega, hγ]
  simp

end PD

end Diagram

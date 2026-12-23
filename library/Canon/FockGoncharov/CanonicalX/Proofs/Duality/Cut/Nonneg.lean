import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Face

/-!
# The values of a band on a top face

A band consists of two edges `z₀`, `z₁` that follow each other at both their vertices; the flip
at `z₁` gives a band again. For a good function, on the exponents of largest weight at a point
whose shear vanishes on the band, the largest value of the band is not negative. When it is zero
the entries at `z₀` of the exponents that attain it are symmetric about zero.

The proof follows an exponent along the flips of the band and compares its weight, in the last
chart, at the point minus one at the positive edge with the weights in the first chart.

## Main definitions

* `IsBand`: two edges that form a band, the second one with the positive shear of the band.
* `bandClass`: the class of a band.

## Main results

* `IsBand.exists_nonneg`: the largest value of a band is not negative.
* `IsBand.exists_le_neg`: the symmetry at the value zero.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E]

/-- At both ends of `z₁` the next edge is `z₀`, and `z₁` is no loop. -/
structure IsBand (Γ : TrivalentRibbonGraph E) (z₀ z₁ : E) : Prop where
  /-- The second edge is not a loop. -/
  not_isLoop : ¬ Γ.IsLoop z₁
  /-- The first edge follows both ends of the second. -/
  rot_fst : ∀ i, (Γ.rot (z₁, i)).1 = z₀

/-- The class of a band: one on each of the two edges. -/
def bandClass (z₀ z₁ : E) : E → ℤ :=
  Pi.single z₀ 1 + Pi.single z₁ 1

/-- The class of a band does not depend on the order of the edges. -/
theorem bandClass_comm (z₀ z₁ : E) : bandClass z₀ z₁ = bandClass z₁ z₀ :=
  add_comm _ _

namespace IsBand

variable {Γ : TrivalentRibbonGraph E} {z₀ z₁ : E}

omit [DecidableEq E] in
/-- The two edges are different. -/
theorem ne (hb : IsBand Γ z₀ z₁) : z₀ ≠ z₁ := by
  obtain ⟨hp, -, -, -⟩ := fst_ne_of_not_isLoop Γ z₁ hb.not_isLoop
  exact fun h => hp ((hb.rot_fst false).trans h)

/-- Each end of the first edge follows an end of the second. -/
theorem exists_rot_eq (hb : IsBand Γ z₀ z₁) (i : Bool) : ∃ j, Γ.rot (z₁, j) = (z₀, i) := by
  by_contra h
  push Not at h
  have hne : ∀ j, (Γ.rot (z₁, j)).2 ≠ i := fun j e => h j (Prod.ext (hb.rot_fst j) e)
  have e : Γ.rot (z₁, false) = Γ.rot (z₁, true) :=
    Prod.ext ((hb.rot_fst false).trans (hb.rot_fst true).symm)
      ((Bool.eq_not.2 (hne false)).trans (Bool.eq_not.2 (hne true)).symm)
  simpa using Γ.rot.injective e

/-- The legs are no edges of the band. -/
theorem leg_ne (hb : IsBand Γ z₀ z₁) (i : Bool) :
    (Γ.rot (Γ.rot (z₁, i))).1 ≠ z₀ ∧ (Γ.rot (Γ.rot (z₁, i))).1 ≠ z₁ := by
  obtain ⟨-, h5, -, h7⟩ := fst_ne_of_not_isLoop Γ z₁ hb.not_isLoop
  refine ⟨fun h => ?_, by cases i; exacts [h5, h7]⟩
  obtain ⟨j, hj⟩ := hb.exists_rot_eq (Γ.rot (Γ.rot (z₁, i))).2
  have e : Γ.rot (Γ.rot (z₁, i)) = Γ.rot (z₁, j) := by rw [hj]; exact Prod.ext h rfl
  exact hb.ne ((hb.rot_fst i).symm.trans (congrArg Prod.fst (Γ.rot.injective e)))

/-- The vectors of the ends around the band. -/
theorem ends (hb : IsBand Γ z₀ z₁) :
    afterEnds Γ z₁ = Pi.single z₀ 1 + Pi.single z₀ 1 ∧
      afterEnds Γ z₀ = beforeEnds Γ z₁ ∧
      beforeEnds Γ z₀ = Pi.single z₁ 1 + Pi.single z₁ 1 := by
  obtain ⟨a, ha⟩ := hb.exists_rot_eq false
  obtain ⟨b, hb'⟩ := hb.exists_rot_eq true
  have hab : b = !a := Bool.eq_not.2 fun h => by
    rw [h, ha] at hb'
    simp at hb'
  subst hab
  cases a <;> simp only [Bool.not_false, Bool.not_true] at hb' <;>
    simp [afterEnds, beforeEnds, ← ha, ← hb', hb.rot_fst, Γ.rot_rot_rot, add_comm]

variable [Fintype E]

/-- The shears on the band. -/
theorem shear_eq (hb : IsBand Γ z₀ z₁) (a : E → ℤ) :
    shear Γ a z₁ = 2 * a z₀ - pairing a (beforeEnds Γ z₁) ∧
      shear Γ a z₀ = pairing a (beforeEnds Γ z₁) - 2 * a z₁ := by
  obtain ⟨h1, h0, h0'⟩ := hb.ends
  rw [shear_eq_pairing, shear_eq_pairing, h1, h0, h0']
  simp only [pairing_add_right, pairing_single]
  constructor <;> ring

omit [Fintype E] in
/-- The flip at the second edge gives a band with the two edges exchanged and the same legs. -/
theorem flip (hb : IsBand Γ z₀ z₁) :
    IsBand (Γ.flip z₁) z₁ z₀ ∧ beforeEnds (Γ.flip z₁) z₀ = beforeEnds Γ z₁ := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ z₁ hb.not_isLoop
  have hfst : ∀ i, ((Γ.flip z₁).rot (z₀, i)).1 = z₁ := fun i => by
    obtain ⟨j, hj⟩ := hb.exists_rot_eq i
    cases j <;> rw [← hj] <;> simp [r3, r6]
  have hl : ¬ (Γ.flip z₁).IsLoop z₀ := by
    rintro (h | h) <;> exact hb.ne ((congrArg Prod.fst h).symm.trans (hfst _))
  have hb' : IsBand (Γ.flip z₁) z₁ z₀ := ⟨hl, hfst⟩
  refine ⟨hb', ?_⟩
  rw [← hb'.ends.2.1, afterEnds_flip Γ z₁ hb.not_isLoop]

/-- The value of the class on an exponent. -/
theorem pairing_bandClass (z₀ z₁ : E) (m : E → ℤ) :
    pairing (bandClass z₀ z₁) m = m z₀ + m z₁ := by
  rw [pairing_comm, bandClass, pairing_add_right, pairing_single, pairing_single, mul_one, mul_one]

/-- The vectors that take one value on the band and whose shear vanishes there, or is the one of
the class of the band, do not change at the flip. -/
theorem tropAFlip_eq_self (hb : IsBand Γ z₀ z₁) {a : E → ℤ} (h : a z₀ = a z₁)
    (hs : 0 ≤ shear Γ a z₁) : tropAFlip Γ z₁ a = a := by
  rw [tropAFlip_eq_update_afterEnds Γ z₁ hb.not_isLoop a hs, hb.ends.1, pairing_add_right,
    pairing_single, h]
  simp

/-- The shear of the class. -/
theorem shear_bandClass (hb : IsBand Γ z₀ z₁) : shear Γ (bandClass z₀ z₁) z₁ = 2 := by
  rw [(hb.shear_eq _).1, pairing_beforeEnds]
  simp [bandClass, hb.ne, hb.leg_ne]

/-- A point whose shear vanishes on the band takes one value there. -/
theorem apply_eq_of_shear_eq_zero (hb : IsBand Γ z₀ z₁) {v : E → ℤ}
    (h₀ : shear Γ v z₀ = 0) (h₁ : shear Γ v z₁ = 0) : v z₀ = v z₁ := by
  obtain ⟨h1, h0⟩ := hb.shear_eq v
  omega

variable {Γ : TrivalentRibbonGraph E} {f : FractionRing (MvPolynomial E ℤ)}
  (hf : f ∈ goodLaurent (aAtlas Γ)) {v : E → ℤ} {t Λ β : ℤ}

include hf in
/-- One flip of a band: the exponents of the layer move to a layer of the band of the new chart,
and the flipped edge takes the opposite entry. -/
theorem exists_step {w : List E} {z₀ z₁ : E} {P : LPoly E} {m : E → ℤ}
    (hb : IsBand (flips Γ w) z₀ z₁) (hv : v z₀ = v z₁) (hsv : shear (flips Γ w) v z₁ = 0)
    (hP : evalLP (aAtlas Γ w) P = f) (hm : m ∈ P.coeff.support) (hmt : pairing v m = t)
    (hmβ : pairing (bandClass z₀ z₁) m = β)
    (hlayer : ∀ k ∈ P.coeff.support, pairing (Λ • v + bandClass z₀ z₁) k ≤ Λ * t + β) :
    ∃ (Q : LPoly E) (m' : E → ℤ),
      IsBand (flips Γ (w ++ [z₁])) z₁ z₀ ∧ shear (flips Γ (w ++ [z₁])) v z₀ = 0 ∧
      evalLP (aAtlas Γ (w ++ [z₁])) Q = f ∧ m' ∈ Q.coeff.support ∧ pairing v m' = t ∧
      pairing (bandClass z₁ z₀) m' = β ∧
      (∀ k ∈ Q.coeff.support, pairing (Λ • v + bandClass z₁ z₀) k ≤ Λ * t + β) ∧
      m' z₁ = -m z₁ ∧
      ∀ (q : E → ℤ) (s : ℤ), (∀ k ∈ P.coeff.support, pairing q k ≤ s) →
        ∀ k ∈ Q.coeff.support, pairing (tropAFlip (flips Γ w) z₁ q) k ≤ s := by
  obtain ⟨hb', hlegs⟩ := hb.flip
  obtain ⟨Q, hQ⟩ := exists_evalLP_aAtlas Γ hf (w ++ [z₁])
  have hQ' : evalLP (aFlip (flips Γ w) z₁ (aAtlas Γ w)) Q = evalLP (aAtlas Γ w) P := by
    rw [hP, ← hQ, show aAtlas Γ (w ++ [z₁]) = _ from aChart_concat Γ z₁ coord w]
    rfl
  have hx := algebraicIndependent_aAtlas Γ w
  have hy := algebraicIndependent_aFlip_aAtlas Γ w z₁
  set a := Λ • v + bandClass z₀ z₁ with ha
  have ha1 : shear (flips Γ w) a z₁ = 2 := by
    rw [ha, shear_add, shear_smul, Pi.add_apply, Pi.smul_apply, hsv, hb.shear_bandClass]
    simp
  have hafix : tropAFlip (flips Γ w) z₁ a = a := hb.tropAFlip_eq_self
    (by simp [ha, bandClass, hv, hb.ne, hb.ne.symm]) (by omega)
  have hmtop : pairing a m = Λ * t + β := by rw [ha, pairing_add_left, pairing_smul_left, hmt, hmβ]
  have hbound : ∀ (q : E → ℤ) (s : ℤ), (∀ k ∈ P.coeff.support, pairing q k ≤ s) →
      ∀ k ∈ Q.coeff.support, pairing (tropAFlip (flips Γ w) z₁ q) k ≤ s := fun q s =>
    (forall_pairing_le_aFlip (flips Γ w) z₁ hx hy hQ' (v := q) (t := s)).1
  have hlayer' := hbound a _ hlayer
  rw [hafix, ha, bandClass_comm] at hlayer'
  have hcoeff := coeff_afterFlip (flips Γ w) hx hy hQ' hb.not_isLoop (v := a) (by omega) hlayer
    hmtop
  have hvm : pairing v (afterFlip (flips Γ w) z₁ m) = t := by
    have e1 := pairing_afterFlip (flips Γ w) hb.not_isLoop (v := v) (by omega) m
    rwa [hb.tropAFlip_eq_self hv (by omega), hmt] at e1
  have hβm : pairing (bandClass z₁ z₀) (afterFlip (flips Γ w) z₁ m) = β := by
    have e := pairing_afterFlip (flips Γ w) hb.not_isLoop (v := a) (by omega) m
    rw [hafix, hmtop, ha, pairing_add_left, pairing_smul_left, hvm, bandClass_comm] at e
    omega
  have hval : afterFlip (flips Γ w) z₁ m z₁ = -m z₁ := by
    simp [afterFlip, afterEnds_self _ _ hb.not_isLoop]
  rw [show flips Γ (w ++ [z₁]) = (flips Γ w).flip z₁ from flips_concat Γ z₁ w]
  refine ⟨Q, _, hb', ?_, hQ,
    Finsupp.mem_support_iff.2 (by rw [hcoeff]; exact Finsupp.mem_support_iff.1 hm),
    hvm, hβm, hlayer', hval, hbound⟩
  rw [(hb'.shear_eq v).1, hlegs, ← hv]
  have := (hb.shear_eq v).1
  omega

include hf in
/-- The weight, after `n + 2` flips, at the point minus one at the positive edge bounds from below
the weights in the first chart at the descending test point. -/
theorem le_of_forall_pairing_le (n : ℕ) : ∀ {w : List E} {z₀ z₁ : E} {P : LPoly E} {m : E → ℤ}
    {s : ℤ}, IsBand (flips Γ w) z₀ z₁ → v z₀ = v z₁ → shear (flips Γ w) v z₁ = 0 →
    evalLP (aAtlas Γ w) P = f → m ∈ P.coeff.support → pairing v m = t →
    pairing (bandClass z₀ z₁) m = β →
    (∀ k ∈ P.coeff.support, pairing (Λ • v + bandClass z₀ z₁) k ≤ Λ * t + β) →
    (∀ k ∈ P.coeff.support,
      pairing (Λ • v + ((n : ℤ) • bandClass z₀ z₁ + Pi.single z₁ 1)) k ≤ s) →
    Λ * t - (m z₁ + (n + 2) * β) ≤ s := by
  induction n with
  | zero =>
    intro w z₀ z₁ P m s hb hv hsv hP hm hmt hmβ hlayer hs
    obtain ⟨Q, m', hb', hsv', hQ, hm', hvm, hβm, hlayer', hval, hbound⟩ :=
      exists_step hf hb hv hsv hP hm hmt hmβ hlayer
    obtain ⟨R, m'', -, -, -, hm'', hvm', hβm', -, hval', hbound'⟩ :=
      exists_step hf hb' hv.symm hsv' hQ hm' hvm hβm hlayer'
    simp only [Nat.cast_zero, zero_smul, zero_add] at hs
    obtain ⟨-, hlegs⟩ := hb.flip
    have hs1 : shear (flips Γ w) (Pi.single z₁ 1 : E → ℤ) z₁ = 0 := by
      rw [(hb.shear_eq _).1, pairing_beforeEnds]
      simp [hb.ne, hb.leg_ne]
    have hq1 : tropAFlip (flips Γ w) z₁ (Λ • v + Pi.single z₁ 1) = Λ • v - Pi.single z₁ 1 := by
      rw [tropAFlip_eq_update_afterEnds _ z₁ hb.not_isLoop _ (le_of_eq (by
          rw [shear_add, shear_smul, Pi.add_apply, Pi.smul_apply, hsv, hs1, smul_zero, add_zero])),
        hb.ends.1, pairing_add_right, pairing_single]
      funext e
      by_cases he : e = z₁
      · subst he
        simp [hv, hb.ne]
      · simp [he]
    rw [flips_concat] at hb' hsv' hbound'
    have hlegs1 : pairing (Pi.single z₁ 1 : E → ℤ) (beforeEnds (flips Γ w) z₁) = 0 := by
      rw [pairing_beforeEnds]
      simp [hb.leg_ne]
    have hval0 := (hb.shear_eq v).1
    rw [hsv] at hval0
    have hq2 : tropAFlip ((flips Γ w).flip z₁) z₀ (Λ • v - Pi.single z₁ 1) =
        Λ • v - Pi.single z₁ 1 := by
      have hshear : shear ((flips Γ w).flip z₁) (Λ • v - Pi.single z₁ 1) z₀ = -2 := by
        rw [shear_sub, shear_smul, Pi.sub_apply, Pi.smul_apply, hsv', (hb'.shear_eq _).1, hlegs,
          hlegs1]
        simp
      rw [tropAFlip_eq_update_beforeEnds _ z₀ hb'.not_isLoop _ (by omega), hlegs]
      funext e
      by_cases he : e = z₀
      · subst he
        rw [Function.update_self, pairing_comm, pairing_sub_right, pairing_smul_right,
          pairing_comm _ v, pairing_comm _ (Pi.single z₁ 1 : E → ℤ), hlegs1]
        simp [hb.ne]
        linear_combination Λ * hval0
      · simp [he]
    have key := hbound' _ _ (hbound _ _ hs) _ hm''
    rw [hq1, hq2, pairing_comm, pairing_sub_right, pairing_smul_right, pairing_comm _ v, hvm',
      pairing_single, mul_one] at key
    rw [pairing_bandClass] at hβm hβm'
    push_cast
    omega
  | succ n ih =>
    intro w z₀ z₁ P m s hb hv hsv hP hm hmt hmβ hlayer hs
    obtain ⟨Q, m', hb', hsv', hQ, hm', hvm, hβm, hlayer', hval, hbound⟩ :=
      exists_step hf hb hv hsv hP hm hmt hmβ hlayer
    push_cast at hs
    set q := Λ • v + (((n : ℤ) + 1) • bandClass z₀ z₁ + Pi.single z₁ 1) with hq
    have hq1 : tropAFlip (flips Γ w) z₁ q =
        Λ • v + ((n : ℤ) • bandClass z₁ z₀ + Pi.single z₀ 1) := by
      have hs1 : shear (flips Γ w) (Pi.single z₁ 1 : E → ℤ) z₁ = 0 := by
        rw [(hb.shear_eq _).1, pairing_beforeEnds]
        simp [hb.ne, hb.leg_ne]
      have hshear : 0 ≤ shear (flips Γ w) q z₁ := by
        rw [hq, shear_add, shear_add, shear_smul, shear_smul]
        simp only [Pi.add_apply, Pi.smul_apply, hsv, hb.shear_bandClass, hs1, smul_eq_mul]
        omega
      rw [tropAFlip_eq_update_afterEnds _ z₁ hb.not_isLoop q hshear, hb.ends.1,
        pairing_add_right, pairing_single, mul_one]
      funext e
      by_cases he : e = z₁
      · subst he
        simp [hq, bandClass, hv, hb.ne, hb.ne.symm]
        ring
      · by_cases he0 : e = z₀
        · subst he0
          simp [hq, bandClass, he]
        · simp [hq, bandClass, he, he0]
    have h := ih hb' hv.symm hsv' hQ hm' hvm hβm hlayer' (hq1 ▸ hbound q s hs)
    rw [pairing_bandClass] at hβm
    push_cast
    linarith

variable {w : List E} {P : LPoly E} (hb : IsBand (flips Γ w) z₀ z₁)
  (hv₀ : shear (flips Γ w) v z₀ = 0) (hv₁ : shear (flips Γ w) v z₁ = 0)
  (hP : evalLP (aAtlas Γ w) P = f) (ht : IsTopWeight v P t)

include hf hb hv₀ hv₁ hP ht in
/-- The comparison of the last chart with the first one for an exponent of the layer of value
`β`, when the test values on the face are at most `C`. -/
theorem le_of_layer {m : E → ℤ} (hm : m ∈ P.coeff.support) (hmt : pairing v m = t)
    (hmax : ∀ k ∈ P.coeff.support, pairing v k = t →
      pairing (bandClass z₀ z₁) k ≤ pairing (bandClass z₀ z₁) m) (C : ℤ) (n : ℕ)
    (hC : ∀ k ∈ P.coeff.support, pairing v k = t →
      (n + 1) * (pairing (bandClass z₀ z₁) k - pairing (bandClass z₀ z₁) m) - k z₀ ≤ C) :
    -(m z₁ + (n + 2) * pairing (bandClass z₀ z₁) m) ≤
      (n + 1) * pairing (bandClass z₀ z₁) m + C := by
  set d := bandClass z₀ z₁ with hd
  set β := pairing d m with hβ
  set q : E → ℤ := (n : ℤ) • d + Pi.single z₁ 1 with hq
  have hqk : ∀ k, pairing q k = (n + 1) * pairing d k - k z₀ := fun k => by
    rw [hq, pairing_add_left, pairing_smul_left, pairing_comm (Pi.single z₁ 1), pairing_single,
      hd, pairing_bandClass]
    ring
  set B : ℤ := ∑ k ∈ P.coeff.support, (|pairing d k - β| + |pairing q k - ((n + 1) * β + C)|)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => by positivity
  have hB : ∀ k ∈ P.coeff.support,
      pairing d k - β ≤ B ∧ pairing q k - ((n + 1) * β + C) ≤ B := fun k hk => by
    have := Finset.single_le_sum (f := fun k => |pairing d k - β| +
      |pairing q k - ((n + 1) * β + C)|) (fun k _ => by positivity) hk
    have h1 := le_abs_self (pairing d k - β)
    have h2 := le_abs_self (pairing q k - ((n + 1) * β + C))
    have h3 := abs_nonneg (pairing d k - β)
    have h4 := abs_nonneg (pairing q k - ((n + 1) * β + C))
    constructor <;> linarith
  have hsplit : ∀ k ∈ P.coeff.support, pairing v k = t ∨ B * pairing v k ≤ B * t - B :=
    fun k hk => (eq_or_lt_of_le (ht.1 k hk)).imp_right fun h => by nlinarith
  have h := le_of_forall_pairing_le hf n (Λ := B) (t := t) (β := β) (s := B * t + ((n + 1) * β + C))
    hb (hb.apply_eq_of_shear_eq_zero hv₀ hv₁) hv₁ hP hm hmt rfl (fun k hk => ?_) fun k hk => ?_
  · linarith
  · rw [pairing_add_left, pairing_smul_left]
    rcases hsplit k hk with h | h
    · rw [h]; linarith [hmax k hk h]
    · linarith [(hB k hk).1]
  · rw [pairing_add_left, pairing_smul_left, ← hq]
    rcases hsplit k hk with h | h
    · have := hC k hk h
      rw [h, hqk]
      linarith
    · linarith [(hB k hk).2]

include hf hb hv₀ hv₁ hP ht in
/-- **The largest value of a band on a top face is not negative.** -/
theorem exists_nonneg :
    ∃ m ∈ P.coeff.support, pairing v m = t ∧ 0 ≤ pairing (bandClass z₀ z₁) m := by
  classical
  obtain ⟨m₀, hm₀, hm₀t⟩ := ht.2
  obtain ⟨m, hm, hmax⟩ := (P.coeff.support.filter fun k => pairing v k = t).exists_max_image
    (pairing (bandClass z₀ z₁)) ⟨m₀, Finset.mem_filter.2 ⟨hm₀, hm₀t⟩⟩
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, ?_⟩
  by_contra hneg
  push Not at hneg
  set C : ℤ := ∑ k ∈ P.coeff.support, |k z₀|
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C + m z₁ < 2 * (n : ℤ) + 3 :=
    ⟨(C + m z₁).toNat, by omega⟩
  have h := le_of_layer hf hb hv₀ hv₁ hP ht hm.1 hm.2
    (fun k hk hkt => hmax k (Finset.mem_filter.2 ⟨hk, hkt⟩)) C n fun k hk hkt => by
      have h1 := hmax k (Finset.mem_filter.2 ⟨hk, hkt⟩)
      have h2 : -k z₀ ≤ C := (neg_le_abs _).trans
        (Finset.single_le_sum (f := fun k : E → ℤ => |k z₀|) (fun _ _ => abs_nonneg _) hk)
      have h3 : ((n : ℤ) + 1) * (pairing (bandClass z₀ z₁) k - pairing (bandClass z₀ z₁) m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  nlinarith

include hf hb hv₀ hv₁ hP ht in
/-- **Symmetry at the value zero**: the entry at `z₀` of an exponent of the top face with the
value zero is at most the negative of another one, when no value is positive. -/
theorem exists_le_neg
    (hle : ∀ k ∈ P.coeff.support, pairing v k = t → pairing (bandClass z₀ z₁) k ≤ 0)
    {m : E → ℤ} (hm : m ∈ P.coeff.support) (hmt : pairing v m = t)
    (hm0 : pairing (bandClass z₀ z₁) m = 0) :
    ∃ k ∈ P.coeff.support, pairing v k = t ∧ pairing (bandClass z₀ z₁) k = 0 ∧
      k z₀ ≤ -m z₀ := by
  by_contra hno
  push Not at hno
  set A : ℤ := ∑ k ∈ P.coeff.support, |k z₀|
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A - m z₀ + 1 ≤ n + 1 := ⟨(A - m z₀).toNat, by omega⟩
  have h := le_of_layer hf hb hv₀ hv₁ hP ht hm hmt (fun k hk hkt => hm0 ▸ hle k hk hkt)
    (m z₀ - 1) n fun k hk hkt => by
      rw [hm0, sub_zero]
      rcases (hle k hk hkt).lt_or_eq with hlt | heq
      · have h2 : -k z₀ ≤ A := (neg_le_abs _).trans
          (Finset.single_le_sum (f := fun k : E → ℤ => |k z₀|) (fun _ _ => abs_nonneg _) hk)
        nlinarith
      · have := hno k hk hkt heq
        rw [heq]
        omega
  rw [hm0] at h
  rw [pairing_bandClass] at hm0
  omega

end IsBand

end ConjectureProofs.FGDuality

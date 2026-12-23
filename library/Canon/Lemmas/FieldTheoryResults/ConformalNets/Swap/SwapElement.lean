/-
The element that exchanges the two collapses of an identity defect.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleStandard
import Canon.Lemmas.FieldTheoryResults.ConformalNets.GapShift
import Canon.FieldTheoryResults.ConformalNets.Units
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorFaithful
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.ExtendedImplementer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.UpperDuality

/-!
# The element of the swap

For a gap shift and an element that carries its left collapse to one that is the identity from
`-2/3` on, the flip followed by the two conversions moves nothing from `-1/3` on. By Haag duality
it therefore comes from one element of the left part, and this element is unique.

## Main results

* `FieldTheoryResults.ConformalNets.exists_of_commute_blackEnd`: duality inside an interval of a finite net.
* `FieldTheoryResults.ConformalNets.commute_product_of_ge`: what the product does not move.
* `FieldTheoryResults.ConformalNets.exists_swapElement`: the element.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A : FiniteNet}

/-- **Duality inside an interval**: what commutes with the black end of the standard interval
comes from the left part. -/
theorem exists_of_commute_blackEnd (z : (A.net.alg standard.oriented).Elements)
    (i : Interval.Emb standard.leftPart.oriented standard.oriented) (hi : ∀ t, (i t : ℝ) = t)
    (hz : ∀ {L : Interval} (e : Interval.Emb L standard.oriented), (∀ t, 1 / 3 ≤ (e t : ℝ)) →
      ∀ y, Commute z (A.net.map e y)) :
    ∃ s, A.net.map i s = z := by
  let D := Defect.identity A
  obtain ⟨H, hH⟩ := exists_isVacuum D
  obtain ⟨s, hs⟩ := exists_upper_of_commute_lower hH A.isConformal D.isDefect
    (H.upper standard isUpper_standard z)
    (fun y => H.upper_lower_comm isUpper_standard isLower_standard_reverse
      (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse]) z y)
    fun y => by
      rw [← H.upper_black isBlack_upperBlackEnd isUpper_standard (le_refl (1 : ℝ))]
      refine Commute.map (hz (standard.toOriented.comp
        (BlackEmb.incl (J := upperBlackEnd) (I := standard) isBlack_upperBlackEnd.1
          (le_refl (1 : ℝ))).toEmb) (fun t => ?_) y) _
      show (1 / 3 : ℝ) ≤ standard.sign * (t : ℝ)
      rw [show standard.sign = 1 from if_pos rfl, one_mul]
      exact t.2.1
  refine ⟨s, ?_⟩
  apply injective_upper_of_lo hH A.isConformal D.isDefect isUpper_standard le_rfl
  refine Eq.trans ?_ hs.symm
  refine Eq.trans (congrArg (H.upper standard isUpper_standard) ?_)
    (H.upper_incl isUpper_leftPart isUpper_standard le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num) s)
  refine A.net.map_congr (fun t => ?_) s
  show (i t : ℝ) = standard.sign * (standard.leftPart.sign * (t : ℝ))
  rw [hi, show standard.sign = 1 from if_pos rfl, show standard.leftPart.sign = 1 from if_pos rfl,
    one_mul, one_mul]

variable {c w : ℝ → ℝ} {G : GapShift} {J K : Interval} {g : Interval.Emb K K}
  {a : (A.net.alg K).Elements} {u : (A.net.alg G.gap).Elements} {eA₂ eA : Interval.Emb K J}
  {eU : Interval.Emb G.gap J}

/-- The gap, moved by `-1/3`, lies inside. -/
theorem gap_shift_bounds (hJlo : J.lo = -1) : J.lo < G.gap.lo + -(1 / 3) := by
  rw [hJlo, G.gap_lo]
  linarith [G.margin_pos]

/-- **The flip followed by the two conversions moves nothing from `-1/3` on.** -/
theorem commute_product_of_ge (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hc : StrictMono c)
    (hJlo : J.lo = -1) (hJhi : J.hi < 0) (hJK : K.hi < J.hi)
    (hJG : G.gap.hi + -(1 / 3) < J.hi) (hKlo : -1 < K.lo) (ha : IsImplementer A.net g a)
    (hws : ContDiff ℝ ∞ w) (hwd : ∀ x, 0 < deriv w x) (hgw : ∀ x, (g x : ℝ) = w x)
    (hwfix : ∀ x : ℝ, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hwc : ∀ y ∈ Icc (-(5 / 3) : ℝ) 1, w (G.left (y + 1 / 3)) = c y)
    (hu : IsCommutatorImplementer A.net G.first G.second u)
    (hA₂ : ∀ t, (eA₂ t : ℝ) = c ((t : ℝ) - 2 / 3)) (hA : ∀ t, (eA t : ℝ) = t)
    (hU : ∀ t, (eU t : ℝ) = (t : ℝ) - 1 / 3) {L : Interval} (k : Interval.Emb L J)
    (hk : ∀ t, -(1 / 3) ≤ (k t : ℝ)) (y : (A.net.alg L).Elements) :
    Commute (star (A.net.map eA₂ a) * A.net.map eA a * A.net.map eU u) (A.net.map k y) := by
  let θ : ℝ → ℝ := fun x => G.shift (x + 1 / 3) - 1 / 3
  have hθs : ContDiff ℝ ∞ θ :=
    (G.shift_contDiff.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hθd : ∀ x, 0 < deriv θ x := fun x => by
    show 0 < deriv (fun x => G.shift (x + 1 / 3) - 1 / 3) x
    rw [deriv_sub_const, deriv_comp_add_const]
    exact G.shift_deriv _
  have hθfix : ∀ x : ℝ, x ≤ G.gap.lo + -(1 / 3) ∨ G.gap.hi + -(1 / 3) ≤ x → θ x = x := fun x hx => by
    show G.shift (x + 1 / 3) - 1 / 3 = x
    rw [G.shift_fixed, add_sub_cancel_right]
    rw [G.gap_lo, G.gap_hi] at hx
    exact hx.imp (fun h => by linarith [G.margin_pos]) fun h => by linarith [G.margin_pos]
  have hm : StrictMono θ := strictMono_of_deriv_pos hθd
  have hJmem : ∀ t ∈ J.carrier, θ t ∈ J.carrier := fun t ht => by
    have h₁ := hm.monotone ht.1
    have h₂ := hm.monotone ht.2
    rw [hθfix _ (Or.inl (gap_shift_bounds hJlo).le)] at h₁
    rw [hθfix _ (Or.inr hJG.le)] at h₂
    exact ⟨h₁, h₂⟩
  let Θ : Interval.Emb J J := Interval.Emb.ofFun θ hθs (fun t _ => (hθd t).ne') hJmem
  let k' : Interval.Emb L J := Θ.comp k
  -- the flip
  have e₁ : A.net.map eU u * A.net.map k y = A.net.map k' y * A.net.map eU u :=
    (hu.isImplementer G.first_comp G.second_comp).extend A.isConformal
      (gap_shift_bounds hJlo) hJG (i := eU) (fun t => (hU t).trans (sub_eq_add_neg _ _)) hθs hθd
      (fun x => by
        show _ = G.shift ((x : ℝ) + -(1 / 3) + 1 / 3) - 1 / 3
        rw [G.commutator_eq, neg_add_cancel_right, sub_eq_add_neg])
      hθfix k k' (fun _ => rfl) y
  -- the conversion
  have e₂ : A.net.map eA a * A.net.map k' y = A.net.map k y * A.net.map eA a := by
    refine ha.extend A.isConformal (r := 0) (by rw [hJlo, add_zero]; exact hKlo)
      (by rw [add_zero]; exact hJK) (i := eA) (fun t => by rw [hA, add_zero]) hws hwd
      (fun x => by rw [add_zero, add_zero, hgw]) (fun x hx => hwfix x (by simpa using hx)) k' k
      (fun t => ?_) y
    show (k t : ℝ) = w (G.shift ((k t : ℝ) + 1 / 3) - 1 / 3)
    have h₁ := hk t
    have h₂ : (k t : ℝ) ≤ J.hi := (k t).2.2
    have hR : G.right ((k t : ℝ) + 1) - 1 / 3 = (k t : ℝ) + 1 / 3 := by
      rw [G.right_hi _ (by linarith [G.margin_pos])]
      ring
    have hS : G.shift ((k t : ℝ) + 1 / 3) - 1 / 3 = G.left ((k t : ℝ) + 1 / 3) := by
      rw [← hR, G.shift_collapse, show (k t : ℝ) + 1 - 2 / 3 = (k t : ℝ) + 1 / 3 by ring,
        add_sub_cancel_right]
      rw [hR]
    rw [hS, hwc _ ⟨by linarith, by linarith⟩, hid _ (by linarith)]
  -- the moved conversion
  have e₃ : ∀ y', Commute (A.net.map eA₂ a) (A.net.map k y') := fun y' => by
    refine A.isConformal.locality eA₂ k (disjoint_left.2 fun t h h' => ?_) a y'
    have h₁ : t ∈ interior (Iic (-(1 / 3) : ℝ)) := interior_mono (by
      rintro _ ⟨s, rfl⟩
      show (eA₂ s : ℝ) ≤ -(1 / 3)
      rw [hA₂]
      have hs : (s : ℝ) - 2 / 3 ≤ -(2 / 3) := by linarith [s.2.2]
      linarith [hc.monotone hs, hid (-(2 / 3)) le_rfl]) h
    have h₂ : t ∈ interior (Ici (-(1 / 3) : ℝ)) := interior_mono (by
      rintro _ ⟨s, rfl⟩
      exact hk s) h'
    rw [interior_Iic, mem_Iio] at h₁
    rw [interior_Ici, mem_Ioi] at h₂
    exact lt_asymm h₁ h₂
  have e₄ : Commute (star (A.net.map eA₂ a)) (A.net.map k y) := by
    simpa only [A.net.map_star, star_star] using (e₃ (star y)).star_star
  show _ * _ * _ * _ = _ * (_ * _ * _)
  rw [mul_assoc, e₁, ← mul_assoc, mul_assoc (star _), e₂, ← mul_assoc, e₄.eq]
  simp only [mul_assoc]

/-- **The element of the swap.** -/
theorem exists_swapElement (hc : IsGapCollapse c) (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    (hJlo : J.lo = -1) (hJhi : J.hi < 0) (hJ : -(1 / 3) < J.hi) (hJK : K.hi < J.hi)
    (hJG : G.gap.hi + -(1 / 3) < J.hi) (hKlo : -1 < K.lo) (ha : IsImplementer A.net g a)
    (hws : ContDiff ℝ ∞ w) (hwd : ∀ x, 0 < deriv w x) (hgw : ∀ x, (g x : ℝ) = w x)
    (hwfix : ∀ x : ℝ, x ≤ K.lo ∨ K.hi ≤ x → w x = x)
    (hwc : ∀ y ∈ Icc (-(5 / 3) : ℝ) 1, w (G.left (y + 1 / 3)) = c y)
    (hu : IsCommutatorImplementer A.net G.first G.second u)
    (hA₂ : ∀ t, (eA₂ t : ℝ) = c ((t : ℝ) - 2 / 3)) (hA : ∀ t, (eA t : ℝ) = t)
    (hU : ∀ t, (eU t : ℝ) = (t : ℝ) - 1 / 3) (eS : Interval.Emb standard.leftPart.oriented J)
    (hS : ∀ t, (eS t : ℝ) = c ((t : ℝ) - 2 / 3)) :
    ∃ s, A.net.map eS s = star (A.net.map eA₂ a) * A.net.map eA a * A.net.map eU u := by
  obtain ⟨f, hfs, hfd, ε, hε, hflo, hfhi⟩ := exists_interpolation (p := (1 / 3 : ℝ)) (q := 1)
    (P := -(1 / 3)) (Q := J.hi) (a := 1) (by norm_num) hJ one_pos
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  have hf₀ : ∀ x, x ≤ 1 / 3 → f x = x - 2 / 3 := fun x hx => by
    rw [hflo x (by linarith)]
    ring
  have hf₁ : f 1 = J.hi := by
    rw [hfhi 1 (by linarith)]
    ring
  obtain ⟨η, hη, hctr, -⟩ := hc.2
  have hlo : c (f (-1)) = J.lo := by
    rw [hf₀ _ (by norm_num), hctr _ (by linarith), hJlo]
    norm_num
  have hhi : c (f 1) = J.hi := by rw [hf₁, hid _ (by linarith)]
  have hmem : ∀ t ∈ standard.oriented.carrier, c (f t) ∈ J.carrier := fun t ht => by
    have ht' : (-1 : ℝ) ≤ t ∧ t ≤ 1 := ht
    exact ⟨hlo ▸ hc.1.strictMono.monotone (hfm.monotone ht'.1),
      hhi ▸ hc.1.strictMono.monotone (hfm.monotone ht'.2)⟩
  let Ψ : Interval.Emb standard.oriented J := Interval.Emb.ofFun (fun t => c (f t))
    (hc.1.contDiff.comp hfs) (fun t _ => ne_of_gt <| by
      rw [show deriv (fun t => c (f t)) t = _ from
        ((hc.1.contDiff.differentiable (by simp) _).hasDerivAt.comp t
          (hfs.differentiable (by simp) t).hasDerivAt).deriv]
      exact mul_pos (hc.1.deriv_pos _) (hfd t)) hmem
  have hΨ : Ψ.IsPreserving := fun s t h => hc.1.strictMono (hfm h)
  have hrange : Ψ.range = J.carrier := by
    refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (Ψ t).2) fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (hc.1.contDiff.comp hfs).continuous.continuousOn
      (show t ∈ Icc ((c ∘ f) (-1)) ((c ∘ f) 1) by rw [Function.comp, Function.comp, hlo, hhi]; exact ht)
    exact ⟨⟨s, hs⟩, hst⟩
  obtain ⟨z, hz⟩ := A.isConformal.map_surjective_of_range Ψ hΨ hrange
    (star (A.net.map eA₂ a) * A.net.map eA a * A.net.map eU u)
  let i : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  obtain ⟨s, hs⟩ := exists_of_commute_blackEnd z i (fun _ => rfl) fun {L} e he y => by
    refine A.net.map_injective Ψ ?_
    rw [A.net.map_mul Ψ hΨ, A.net.map_mul Ψ hΨ, hz, ← A.net.map_comp]
    refine (commute_product_of_ge hid hc.1.strictMono hJlo hJhi hJK hJG hKlo ha hws hwd hgw hwfix
      hwc hu hA₂ hA hU (Ψ.comp e) (fun t => ?_) y).eq
    show -(1 / 3 : ℝ) ≤ c (f (e t : ℝ))
    have h₁ := hfm.monotone (he t)
    rw [hf₀ _ le_rfl] at h₁
    rw [hid _ (by linarith)]
    linarith
  refine ⟨s, ?_⟩
  rw [← hz, ← hs, ← A.net.map_comp]
  refine A.net.map_congr (fun t => ?_) s
  show (eS t : ℝ) = c (f t)
  rw [hS, hf₀ _ t.2.2]

end FieldTheoryResults.ConformalNets

end

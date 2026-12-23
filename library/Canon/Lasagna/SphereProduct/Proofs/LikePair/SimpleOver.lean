/-
Crossings over a small disc at the saddle of two like parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ExactColumns
import Canon.Lasagna.SphereProduct.Proofs.CapCup.SaddleDisc
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Records

/-!
# Two like parallels over a disc

Over a small disc of the plane there lies only a piece of one model tube, close to the angle `b` of
the saddle.  There the two crossed parallels cross once, the first one above the second one in the
record, and neither the merged curve nor the edge of the thin disc crosses itself.  No component
lies over the disc.

## Main results

* `StatementNotions.LikePair.IsFree.isSingleCrossing`,
  `StatementNotions.LikePair.IsFree.planeCross_pos`: the crossed parallels have a single crossing over
  the disc, a positive one.
* `StatementNotions.LikePair.IsFree.isSimpleOver_merged`,
  `StatementNotions.LikePair.IsFree.isSimpleOver_thin`: the merged curve and the edge have none.
-/

open Real Diagram Braid.ClosedBraid Lasagna Lasagna.CableBraid
open Canon (roundDisc openRoundDisc)
open scoped ContDiff

noncomputable section

namespace StatementNotions.LikePair

variable {m : ℕ} {W : Winding m} {j : Fin m} {η σ γ C ε s b d A κ r : ℝ} {c : ℝ × ℝ}

/-! ### Curves and their shadows -/

section curves

variable {ι : Type} {S : Strings m ι} {X : DrawnRecord} {e : Fin X.frame.n ≃ ι}
  {i i' : Fin X.frame.n} {t t' : ℝ}

/-- Equal points of the curves are equal points of the record. -/
theorem curve_eq_of_samePoint (h : Strings.SamePoint (e i) (e i') (2 * π * t) (2 * π * t')) :
    X.link.toPeriodOne.curve i t = X.link.toPeriodOne.curve i' t' := by
  obtain ⟨h, k, hk⟩ := h
  obtain rfl := e.injective h
  rw [show t = t' + k from mul_left_cancel₀ two_pi_pos.ne' (by linarith)]
  simpa using (X.link.toPeriodOne.periodic i).int_mul k t'

variable (he : ∀ i t, X.link.mirror i t = S.curve W ε (e i) t)

include he

/-- The shadows of a record with the given mirror image. -/
theorem shadow_eq (i : Fin X.frame.n) (t : ℝ) : X.link.toPeriodOne.shadow i t =
    (vertProj (S.curve W ε (e i) (2 * π * t)) 0, vertProj (S.curve W ε (e i) (2 * π * t)) 1) := by
  rw [← he]
  rfl

/-- The heights of a record with the given mirror image. -/
theorem height_eq (i : Fin X.frame.n) (t : ℝ) :
    X.link.toPeriodOne.curve i t 2 = -S.curve W ε (e i) (2 * π * t) 2 := by
  rw [← he]
  exact (neg_neg _).symm

/-- The velocities of the shadows. -/
theorem deriv_shadow (i : Fin X.frame.n) (t : ℝ) : deriv (X.link.toPeriodOne.shadow i) t =
    (2 * π * deriv (fun t => vertProj (S.curve W ε (e i) t)) (2 * π * t) 0,
      2 * π * deriv (fun t => vertProj (S.curve W ε (e i) t)) (2 * π * t) 1) := by
  have h : Differentiable ℝ fun t => vertProj (S.curve W ε (e i) t) :=
    (vertProjL.contDiff.comp (Strings.contDiff_curve (e i))).differentiable (by simp)
  have h1 := fun k : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
    ((h (2 * π * t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_mul (2 * π)))
  rw [show X.link.toPeriodOne.shadow i = _ from funext (shadow_eq he i)]
  simpa using ((h1 0).prodMk (h1 1)).deriv

/-- The velocities of the shadows have the sign of those of the mirror image. -/
theorem planeCross_deriv_shadow (i i' : Fin X.frame.n) (t t' : ℝ) :
    Canon.Link.planeCross (deriv (X.link.toPeriodOne.shadow i) t)
        (deriv (X.link.toPeriodOne.shadow i') t') = (2 * π) ^ 2 *
      planeDet (deriv (fun t => vertProj (S.curve W ε (e i) t)) (2 * π * t))
        (deriv (fun t => vertProj (S.curve W ε (e i') t)) (2 * π * t')) := by
  refine (congrArg₂ _ (deriv_shadow he i t) (deriv_shadow he i' t')).trans ?_
  simp only [Canon.Link.planeCross, planeDet]
  ring

end curves

/-- A link without double points over the closed disc none of whose components lies over it. -/
theorem isSmallDisc_and_isSimpleOver {L : Canon.Link}
    (h : ∀ i i' t t', L.shadow i t ∈ roundDisc c r → L.shadow i t = L.shadow i' t' →
      L.curve i t = L.curve i' t') (h' : ∀ i, ∃ t, L.shadow i t ∉ roundDisc c r) :
    IsSmallDisc L c r ∧ IsSimpleOver L c r := by
  have hc : openRoundDisc c r ⊆ roundDisc c r := fun x (hx : (_ : ℝ) < _) => hx.le
  exact ⟨⟨⟨c, fun i s i' t hd hs hne => absurd (h i i' s t hd hs) hne⟩, h'⟩,
    fun i i' t t' hd => h i i' t t' (hc hd), fun i => (h' i).imp fun t => mt (hc ·)⟩

/-! ### The saddle -/

/-- The projection of a point of a model tube depends only on the angle and the real part. -/
theorem vertProj_tubePoint (θ : ℝ) (k : ℤ) {z w : ℂ} (h : z.re = w.re) :
    vertProj (W.tubePoint ε j (θ + k * (2 * π), z)) = vertProj (W.tubePoint ε j (θ, w)) := by
  have h0 : (W.turns j : ℝ) * (θ + k * (2 * π)) =
      W.turns j * θ + (W.turns j * k : ℤ) * (2 * π) := by
    push_cast
    ring
  simp only [Winding.tubePoint, Winding.tubeOffset, (W.periodic_radius j).int_mul k θ, h, h0,
    cyl_add_int_mul_two_pi]
  rfl

theorem tilt_self (b d : ℝ) : tilt b d b = 0 := tilt_eq_zero_iff.2 (.inl ⟨0, by simp⟩)

/-- At the saddle the crossed parallels lie over the middle. -/
theorem vertProj_curve_crossed {ι : Type} {R : Strings m ι} (a : Bool) (k : ℤ) :
    vertProj ((R.sum (crossed j b d A)).curve W ε (.inr a) (b + k * (2 * π))) =
      vertProj (W.tubePoint ε j (b, 7 / 12)) := by
  refine vertProj_tubePoint b k ?_
  change (crossed j b d A).across a _ = _
  rw [across_crossed, (periodic_tilt b d).int_mul k, tilt_self]
  norm_num

/-- There the second one is above the first one. -/
theorem curve_crossed_lt {ι : Type} {R : Strings m ι} (hε : 0 < ε) :
    (R.sum (crossed j b d A)).curve W ε (.inr false) b 2 <
      (R.sum (crossed j b d A)).curve W ε (.inr true) b 2 := by
  have h : ∀ a, (R.sum (crossed j b d A)).curve W ε (.inr a) b 2 =
      W.height j b + ε * arctan (side a / 12 / ε) := fun a => by
    have h1 : ((crossed j b d A).place a b).im = side a / 12 := by
      show (7 / 12 + ((side a / 12 : ℝ) : ℂ) * slant b d A b).im = _
      rw [Complex.add_im, Complex.im_ofReal_mul, slant, tilt_self]
      norm_num
    rw [← h1]
    simp [Strings.curve, Winding.tubePoint, Winding.tubeOffset, cyl, Strings.sum, crossed]
  rw [h, h]
  gcongr
  norm_num [side]

namespace IsFree

variable {ι β : Type} {R : Strings m ι} {S : Strings m β} {X : DrawnRecord}

section disc

variable (h : IsFree W j η b d A) (hκ : κ ≤ 2 * d)
  (near : ∀ i θ z, (W.tubePoint ε i (θ, z) 0, W.tubePoint ε i (θ, z) 1) ∈ roundDisc c r →
    i = j ∧ ∃ k : ℤ, |θ - b - k * (2 * π)| < κ) (hj : ∀ a, R.comp a ≠ j)

include h hκ near hj

/-- No component lies over the disc. -/
theorem exists_shadow_notMem {e : Fin X.frame.n ≃ ι ⊕ β}
    (he : ∀ i t, X.link.mirror i t = (R.sum S).curve W ε (e i) t)
    (hS : ∀ a, ∃ t, S.param a t = b + π) (i : Fin X.frame.n) :
    ∃ t, X.link.toPeriodOne.shadow i t ∉ roundDisc c r := by
  have hn : ∀ t, X.link.toPeriodOne.shadow i t ∈ roundDisc c r → (R.sum S).comp (e i) = j ∧
      ∃ k : ℤ, |(R.sum S).param (e i) (2 * π * t) - b - k * (2 * π)| < κ := fun t ht => by
    rw [shadow_eq he] at ht
    exact near _ _ _ ht
  generalize e i = x at hn
  rcases x with a | a
  · exact ⟨0, fun h0 => hj a (hn 0 h0).1⟩
  obtain ⟨t, ht⟩ := hS a
  refine ⟨t / (2 * π), fun h0 => ?_⟩
  obtain ⟨-, k, hk⟩ := hn _ h0
  rw [mul_div_cancel₀ t two_pi_pos.ne'] at hk
  change |S.param a t - b - k * (2 * π)| < κ at hk
  have h1 := _root_.abs_lt.1 (hk.trans_le (hκ.trans h.two_mul_le_pi))
  rw [ht] at h1
  have h2 : (0 : ℝ) < k := by nlinarith [pi_pos]
  have h3 : (k : ℝ) < 1 := by nlinarith [pi_pos]
  have h4 : 0 < k := by exact_mod_cast h2
  have h5 : k < 1 := by exact_mod_cast h3
  omega

variable (hW : W.IsWindows η σ γ) (hN : Strings.IsNarrow W ε σ γ C)

include hW hN

/-- Over the disc there are only crossings of the curves in one solid torus at one angle, and it is
not that of the second crossing. -/
theorem curve_eq_or_samePass {e : Fin X.frame.n ≃ ι ⊕ β}
    (he : ∀ i t, X.link.mirror i t = (R.sum S).curve W ε (e i) t) {i i' : Fin X.frame.n} {t t' : ℝ}
    (hd : X.link.toPeriodOne.shadow i t ∈ roundDisc c r)
    (hs : X.link.toPeriodOne.shadow i t = X.link.toPeriodOne.shadow i' t') :
    X.link.toPeriodOne.curve i t = X.link.toPeriodOne.curve i' t' ∨
      ∃ a a', e i = .inr a ∧ S.SamePass a a' (2 * π * t) (2 * π * t') ∧
        S.across a (2 * π * t) = S.across a' (2 * π * t') ∧
          ¬ Strings.SamePoint a a' (2 * π * t) (2 * π * t') ∧
            ∀ l : ℤ, S.param a (2 * π * t) ≠ b - 2 * d + l * (2 * π) := by
  by_cases hp : Strings.SamePoint (e i) (e i') (2 * π * t) (2 * π * t')
  · exact .inl (curve_eq_of_samePoint hp)
  rw [shadow_eq he] at hd hs
  rw [shadow_eq he] at hs
  obtain ⟨h0, k, hk⟩ := near _ _ _ hd
  obtain ⟨h1, h2⟩ := hN.vertProj_curve_eq_iff.1
    (PiLp.ext (Fin.forall_fin_two.2 (Prod.ext_iff.1 hs)))
  rcases hN.samePass_or_nearMeet hW h1 h2 with ⟨h3, h4⟩ | ⟨s₀, t₀, hm, h3, -⟩
  · generalize e i = x at *
    generalize e i' = x' at *
    rcases x with a | a
    · exact absurd h0 (hj a)
    rcases x' with a' | a'
    · exact absurd (h3.1.symm.trans h0) (hj a')
    refine .inr ⟨a, a', rfl, h3, h4, fun h5 => hp (h5.imp_left (congrArg _)), fun l hl => ?_⟩
    change |S.param a (2 * π * t) - b - k * (2 * π)| < κ at hk
    rw [hl, show b - 2 * d + l * (2 * π) - b - k * (2 * π) = (l - k : ℤ) * (2 * π) - 2 * d by
      push_cast; ring] at hk
    have h5 := _root_.abs_lt.1 hk
    have h6 : (0 : ℝ) < (l - k : ℤ) := by nlinarith [pi_pos]
    have h7 : ((l - k : ℤ) : ℝ) < 1 := by nlinarith [pi_pos, h.two_mul_le_pi]
    have h8 : 0 < l - k := by exact_mod_cast h6
    have h9 : l - k < 1 := by exact_mod_cast h7
    omega
  · have h4 := h.le_abs_add (h0 ▸ hm) k
    have h5 := abs_sub ((R.sum S).param (e i) (2 * π * t) - b - k * (2 * π))
      ((R.sum S).param (e i) (2 * π * t) - s₀)
    rw [show (R.sum S).param (e i) (2 * π * t) - b - k * (2 * π) -
      ((R.sum S).param (e i) (2 * π * t) - s₀) = s₀ - b - k * (2 * π) by ring] at h5
    linarith [h.two_mul_le]

/-- **The crossed parallels have a single crossing over the disc.** -/
theorem isSingleCrossing {e : Fin X.frame.n ≃ ι ⊕ Bool}
    (he : ∀ i t, X.link.mirror i t = (R.sum (crossed j b d A)).curve W ε (e i) t)
    (hc : (W.tubePoint ε j (b, 7 / 12) 0, W.tubePoint ε j (b, 7 / 12) 1) ∈ openRoundDisc c r) :
    IsSingleCrossing X.link.toPeriodOne c r (e.symm (.inr false)) (e.symm (.inr true))
      (b / (2 * π)) (b / (2 * π)) := by
  have h0 : ∀ i a t (k : ℤ), e i = .inr a → 2 * π * t = b + k * (2 * π) →
      X.link.toPeriodOne.shadow i t =
        (W.tubePoint ε j (b, 7 / 12) 0, W.tubePoint ε j (b, 7 / 12) 1) := fun i a t k hi ht => by
    rw [shadow_eq he, hi, ht, vertProj_curve_crossed]
    rfl
  have h1 : ∀ a, X.link.toPeriodOne.shadow (e.symm (.inr a)) (b / (2 * π)) =
      (W.tubePoint ε j (b, 7 / 12) 0, W.tubePoint ε j (b, 7 / 12) 1) := fun a =>
    h0 _ a _ 0 (e.apply_symm_apply _) (by rw [mul_div_cancel₀ b two_pi_pos.ne']; simp)
  have h2 := fun i => height_eq he (e.symm i) (b / (2 * π))
  simp only [e.apply_symm_apply, mul_div_cancel₀ b two_pi_pos.ne'] at h2
  have hsub : openRoundDisc c r ⊆ roundDisc c r := fun x (hx : (_ : ℝ) < _) => hx.le
  refine ⟨by simp, (h1 _).trans (h1 _).symm, (h1 false).symm ▸ hc,
    (h2 _).trans_lt ((neg_lt_neg (curve_crossed_lt hN.pos)).trans_eq (h2 _).symm),
    fun i i' t t' hd hs => ?_, fun i => (h.exists_shadow_notMem hκ near hj he
      (fun _ => ⟨b + π, rfl⟩) i).imp fun t => mt (hsub ·)⟩
  refine (h.curve_eq_or_samePass hκ near hj hW hN he (hsub hd) hs).imp_right ?_
  rintro ⟨a, a', h3, h4, h5, h6, h7⟩
  obtain ⟨k, hk⟩ := (tilt_eq_zero_iff.1 (tilt_eq_zero_of_crossed h.ne_zero h.abs_lt h4 h5
    h6).2.1).resolve_right fun ⟨k, hk⟩ => h7 k hk
  exact (h0 i a t k h3 hk).trans (h1 false).symm

/-- **The merged curve has no crossing over the disc.** -/
theorem isSimpleOver_merged (hs : 0 < s) (hs1 : s < 1) {ρ : ℝ → ℂ} {hρ : ContDiff ℝ ∞ ρ}
    {hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ} (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ)
    {e : Fin X.frame.n ≃ ι ⊕ Unit}
    (he : ∀ i t, X.link.mirror i t = (R.sum (merged j ρ hρ hper)).curve W ε (e i) t) :
    IsSmallDisc X.link.toPeriodOne c r ∧ IsSimpleOver X.link.toPeriodOne c r := by
  refine isSmallDisc_and_isSimpleOver (fun i i' t t' hd hs' =>
    (h.curve_eq_or_samePass hκ near hj hW hN he hd hs').resolve_right ?_)
    (h.exists_shadow_notMem hκ near hj he fun _ => ⟨(b + π) / 2, mul_div_cancel₀ _ two_ne_zero⟩)
  rintro ⟨⟨⟩, ⟨⟩, -, h1, h2, h3, h4⟩
  obtain ⟨k, hk⟩ := eq_of_root_re_eq_zero hs hs1 h.ne_zero h.abs_lt hsq
    (re_eq_zero_of_merged h1 h2 h3).1
  exact h4 k hk

/-- **The edge of the thin disc has no crossing over the disc.** -/
theorem isSimpleOver_thin {hs : 0 < s} {hs1 : s < 1} {e : Fin X.frame.n ≃ ι ⊕ Unit}
    (he : ∀ i t, X.link.mirror i t = (R.sum (thin j b d A hs hs1)).curve W ε (e i) t) :
    IsSmallDisc X.link.toPeriodOne c r ∧ IsSimpleOver X.link.toPeriodOne c r := by
  refine isSmallDisc_and_isSimpleOver (fun i i' t t' hd hs' =>
    (h.curve_eq_or_samePass hκ near hj hW hN he hd hs').resolve_right ?_)
    (h.exists_shadow_notMem hκ near hj he fun _ => ⟨π / 2, ?_⟩)
  · rintro ⟨⟨⟩, ⟨⟩, -, h1, h2, h3, h4⟩
    rcases tilt_eq_zero_iff.1 (tilt_eq_zero_of_thin h.ne_zero h.abs_lt h1 h2 h3).2.2.2.2 with
      ⟨k, hk⟩ | ⟨k, hk⟩
    · have h5 := bend_mem hs b (2 * π * t)
      rw [hk] at h5
      have h6 : (0 : ℝ) < k := by nlinarith [h5.1, pi_pos]
      have h7 : (k : ℝ) < 1 := by nlinarith [h5.2, pi_pos]
      have h8 : 0 < k := by exact_mod_cast h6
      have h9 : k < 1 := by exact_mod_cast h7
      omega
    · exact h4 k hk
  · show bend s b (π / 2) = b + π
    rw [bend, cos_pi_div_two, zero_div, arccos_zero]
    ring

end disc

/-- **The crossing is positive** if the angle has the sign against the turns of the core. -/
theorem planeCross_pos (h : IsFree W j η b d A) (hN : Strings.IsNarrow W ε σ γ C)
    (hA : A * W.turns j < 0) {e : Fin X.frame.n ≃ ι ⊕ Bool}
    (he : ∀ i t, X.link.mirror i t = (R.sum (crossed j b d A)).curve W ε (e i) t) :
    0 < Canon.Link.planeCross
      (deriv (X.link.toPeriodOne.shadow (e.symm (.inr false))) (b / (2 * π)))
      (deriv (X.link.toPeriodOne.shadow (e.symm (.inr true))) (b / (2 * π))) := by
  refine lt_of_lt_of_eq ?_ (planeCross_deriv_shadow he _ _ _ _).symm
  rw [e.apply_symm_apply, e.apply_symm_apply, mul_div_cancel₀ b two_pi_pos.ne']
  have h0 := fun a => vertProj_curve_crossed (W := W) (ε := ε) (j := j) (b := b) (d := d) (A := A)
    (R := R) a 0
  rw [Int.cast_zero, zero_mul, add_zero] at h0
  obtain ⟨h1, h2⟩ := hN.vertProj_curve_eq_iff.1 ((h0 false).trans (h0 true).symm)
  have h4 : ∀ a, deriv ((R.sum (crossed j b d A)).across (.inr a)) b = side a / 12 * (A * sin d) :=
    fun a => (hasDerivAt_across_crossed j b d A a b).deriv.trans (by
      rw [tilt_self, mul_zero, cos_zero, sub_self, zero_add]
      ring)
  have h5 : ∀ a, (R.sum (crossed j b d A)).across (.inr a) b = 7 / 12 := fun a =>
    (across_crossed j b d A a b).trans (by rw [tilt_self, mul_zero, sin_zero, mul_zero, sub_zero])
  have h6 : ∀ a, deriv ((R.sum (crossed j b d A)).param (.inr a)) b = 1 := fun a => deriv_id b
  rw [Strings.planeDet_deriv h2 h1, h4, h4, h5, h5, h6, h6]
  change 0 < _ * (_ * (W.slope j j b b * _ + (_ * (W.turns j * _) - _ * (W.turns j * _))))
  rw [show W.slope j j b b = 0 from sub_self _]
  have h7 := mul_pos (mul_pos (hN.radius_pos (S := R.sum (crossed j b d A)) (.inr false) b)
    (Strings.shrink_pos hN.pos (7 / 12)))
    (mul_pos (neg_pos.2 hA) (sin_pos_of_pos_of_lt_pi h.pos h.lt_pi))
  refine (mul_pos (by positivity : 0 < (2 * π) ^ 2 / 6) h7).trans_eq ?_
  simp only [side, cond_true, cond_false]
  ring

end IsFree

end StatementNotions.LikePair

end

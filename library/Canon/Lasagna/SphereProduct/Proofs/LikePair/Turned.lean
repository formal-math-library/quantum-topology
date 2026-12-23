/-
Records of a pair of like parallels in a tube with turned discs.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Map
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Records
import Canon.Lasagna.SphereProduct.Proofs.LikePair.SaddleCover

/-!
# A pair of parallels in a tube with turned discs

In a narrow model tube of a winding link the discs beside one component are turned about the place
`7/12`, so that the two parallels at `1/2` and `2/3` become the crossed ones.  So the cable with two
parallels of this component is the mirror image of a drawn record, and so are the closed curves into
which the two parallels are merged and which bounds the flat disc between them, each with the
parallels of the other components.

## Main definitions

* `StatementNotions.LikePair.turn`: the angles by which the discs are turned.
* `StatementNotions.LikePair.IsTurned`: tubes with turned discs.

## Main results

* `StatementNotions.LikePair.IsFree.exists_cableRecord`,
  `StatementNotions.LikePair.IsFree.exists_mergedRecord`,
  `StatementNotions.LikePair.IsFree.exists_thinRecord`: the records.
-/

open Real Lasagna Lasagna.CableBraid
open scoped ContDiff

noncomputable section

namespace StatementNotions.LikePair

variable {m : ℕ} {W : Winding m} {j : Fin m} {η σ γ ε s b d A θ : ℝ} {q : Fin m → ℕ}
  {T : Fin m → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The angle by which a disc is turned. -/
def turn (b d A θ : ℝ) : ℝ := π / 2 + A * tilt b d θ

theorem exp_turn (b d A θ : ℝ) : Complex.exp (turn b d A θ * Complex.I) = slant b d A θ := by
  rw [turn, slant, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- The tube is the model tube of width `ε` with the discs of the component `j` turned. -/
structure IsTurned (W : Winding m) (ε : ℝ) (j : Fin m) (b d A : ℝ)
    (T : Fin m → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The turned discs. -/
  self : ∀ t z, ‖z‖ ≤ 1 → T j (t, z) =
    W.tubePoint ε j (t, 7 / 12 + Complex.exp (turn b d A t * Complex.I) * (z - 7 / 12))
  /-- The other components. -/
  other : ∀ i ≠ j, ∀ p, T i p = W.tubePoint ε i p

/-- The parallels of the other components. -/
abbrev OtherStrand (q : Fin m → ℕ) (j : Fin m) : Type :=
  {a : Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ)) // a.1 ≠ j}

theorem im_point {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) : a.point.im = 0 := by
  obtain ⟨i, x | x⟩ := a <;> simp [Strand.point]

/-- The curves of these parallels. -/
def others (q : Fin m → ℕ) (j : Fin m) : Strings m (OtherStrand q j) :=
  Strings.parallels (fun a => a.1.1) (fun _ => 1) fun a => a.1.point.re

theorem curve_others (hT : IsTurned W ε j b d A T) (a : OtherStrand q j) (t : ℝ) :
    (others q j).curve W ε a t = T a.1.1 (t, a.1.point) := by
  rw [hT.other _ a.2]
  show W.tubePoint ε a.1.1 (((1 : ℤˣ) : ℤ) * t, (a.1.point.re : ℂ)) = _
  rw [Units.val_one, Int.cast_one, one_mul]
  congr 2
  exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (im_point _).symm)

/-- One of the two parallels of the component `j`. -/
def pairStrand (hq : q j = 2) (e : Bool) : Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ)) :=
  ⟨j, .inl (Fin.cast hq.symm (bif e then 1 else 0))⟩

theorem point_pairStrand (hq : q j = 2) (e : Bool) :
    (pairStrand hq e).point = 7 / 12 + (side e / 12 : ℝ) := by
  cases e
  · show (copyRadius 0 : ℂ) = _
    norm_num [copyRadius, side]
  · show (copyRadius 1 : ℂ) = _
    norm_num [copyRadius, side]

theorem bijective_pairStrand (hq : q j = 2) : Function.Bijective
    (Sum.elim Subtype.val (pairStrand hq) : OtherStrand q j ⊕ Bool → _) := by
  constructor
  · rintro (a | e) (a' | e') h
    · exact congrArg _ (Subtype.ext h)
    · exact absurd (congrArg Sigma.fst h) a.2
    · exact absurd (congrArg Sigma.fst h).symm a'.2
    · have h1 := congrArg Strand.point h
      simp only [Sum.elim_inr, point_pairStrand] at h1
      have h2 := Complex.ofReal_injective (add_left_cancel h1)
      exact congrArg _ (side_injective (by linarith))
  · intro a
    by_cases ha : a.1 = j
    · rcases (Strand.point_of_two hq rfl ha).1 with h | h
      · exact ⟨.inr false, Strand.point_injective ha.symm (by
          simp only [Sum.elim_inr, point_pairStrand, h, side]; norm_num)⟩
      · exact ⟨.inr true, Strand.point_injective ha.symm (by
          simp only [Sum.elim_inr, point_pairStrand, h, side]; norm_num)⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩

/-- The parallels of the other components and the two of the component `j` are all. -/
def pairEquiv (hq : q j = 2) :
    OtherStrand q j ⊕ Bool ≃ Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ)) :=
  Equiv.ofBijective _ (bijective_pairStrand hq)

theorem others_injective (a a' : OtherStrand q j) (h : a.1.1 = a'.1.1)
    (h' : a.1.point.re = a'.1.point.re) : a = a' :=
  Subtype.ext (Strand.point_injective h (Complex.ext h' ((im_point _).trans (im_point _).symm)))

theorem curve_crossed (hT : IsTurned W ε j b d A T) (hq : q j = 2) (e : Bool) (t : ℝ) :
    (crossed j b d A).curve W ε e t = T j (t, (pairStrand hq e).point) := by
  have h1 : ‖(pairStrand hq e).point‖ ≤ 1 := by
    rw [point_pairStrand]
    cases e <;> norm_num [side]
  rw [hT.self _ _ h1, exp_turn, point_pairStrand, add_sub_cancel_left, mul_comm (slant b d A t)]
  rfl

theorem curve_thin (hT : IsTurned W ε j b d A T) {hs : 0 < s} {hs1 : s < 1} (t : ℝ) :
    (thin j b d A hs hs1).curve W ε () t = T j (bend s b t, 7 / 12 + (reach s t / 12 : ℝ)) := by
  have h0 : |reach s t| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, reach_sq hs hs1 b t]
    linarith [bump_nonneg hs hs1 b (bend s b t)]
  have h1 : ‖(7 / 12 + (reach s t / 12 : ℝ) : ℂ)‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_eq_abs, abs_div]
    norm_num
    linarith
  rw [hT.self _ _ h1, exp_turn, add_sub_cancel_left, mul_comm (slant b d A _)]
  rfl

theorem curve_merged (hT : IsTurned W ε j b d A T) (hs : 0 < s) (hs1 : s < 1 / 2) {ρ : ℝ → ℂ}
    {hρ : ContDiff ℝ ∞ ρ} {hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ}
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) (t : ℝ) : (merged j ρ hρ hper).curve W ε () t =
      T j (2 * t, 7 / 12 + turnedRoot b d A ρ (2 * t)) := by
  have h0 : slant b d A (2 * t) * turnedRoot b d A ρ (2 * t) = ρ (2 * t) / 12 := by
    have h := Complex.exp_add ((A * tilt b d (2 * t) : ℝ) * Complex.I)
      ((-(A * tilt b d (2 * t)) : ℝ) * Complex.I)
    rw [← add_mul, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero] at h
    rw [slant, turnedRoot]
    linear_combination Complex.I ^ 2 * ρ (2 * t) / 12 * h - ρ (2 * t) / 12 * Complex.I_sq
  have h1 : ‖7 / 12 + turnedRoot b d A ρ (2 * t)‖ ≤ 1 := by
    have h2 := congrArg norm h0
    have h3 : ‖ρ (2 * t)‖ ^ 2 ≤ 3 := by
      rw [← norm_pow, hsq, cover]
      refine (norm_sub_le _ _).trans ?_
      have h4 : (1 - s ^ 2)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        norm_of_nonneg (bump_nonneg hs (by linarith) b _)]
      linarith [bump_le hs (by linarith) b (2 * t)]
    rw [norm_mul, slant, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul,
      norm_div] at h2
    refine (norm_add_le _ _).trans ?_
    rw [h2]
    norm_num
    nlinarith [norm_nonneg (ρ (2 * t))]
  rw [hT.self _ _ h1, exp_turn, add_sub_cancel_left, h0]
  rfl

/-- The curves of the cable. -/
theorem IsTurned.curve_pair (hT : IsTurned W ε j b d A T) (hq : q j = 2)
    (a : OtherStrand q j ⊕ Bool) (t : ℝ) : ((others q j).sum (crossed j b d A)).curve W ε a t =
      T (pairEquiv hq a).1 (t, (pairEquiv hq a).point) := by
  rcases a with a | a
  exacts [curve_others hT a t, curve_crossed hT hq a t]

/-- The merged curve with the parallels of the other components. -/
theorem IsTurned.curve_sum_merged (hT : IsTurned W ε j b d A T) (hs : 0 < s) (hs1 : s < 1 / 2)
    {ρ : ℝ → ℂ} {hρ : ContDiff ℝ ∞ ρ} {hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ}
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) (a : OtherStrand q j ⊕ Unit) (t : ℝ) :
    ((others q j).sum (merged j ρ hρ hper)).curve W ε a t =
      Sum.elim (fun a => T a.1.1 (t, a.1.point))
        (fun _ => T j (2 * t, 7 / 12 + turnedRoot b d A ρ (2 * t))) a := by
  rcases a with a | a
  exacts [curve_others hT a t, curve_merged (hρ := hρ) (hper := hper) hT hs hs1 hsq t]

/-- The edge of the flat disc with the parallels of the other components. -/
theorem IsTurned.curve_sum_thin (hT : IsTurned W ε j b d A T) {hs : 0 < s} {hs1 : s < 1}
    (a : OtherStrand q j ⊕ Unit) (t : ℝ) :
    ((others q j).sum (thin j b d A hs hs1)).curve W ε a t =
      Sum.elim (fun a => T a.1.1 (t, a.1.point))
        (fun _ => T j (bend s b t, 7 / 12 + (reach s t / 12 : ℝ))) a := by
  rcases a with a | a
  exacts [curve_others hT a t, curve_thin (hs := hs) (hs1 := hs1) hT t]

namespace IsFree

variable (h : IsFree W j η b d A) (hW : W.IsWindows η σ γ) (hN : Strings.IsNarrow W ε σ γ 1)
  (hT : IsTurned W ε j b d A T)

include h hW hN hT

/-- **The record of the cable** with two parallels of the component `j`. -/
theorem exists_cableRecord (hq : q j = 2) :
    ∃ (X : DrawnRecord) (e : Fin X.frame.n ≃ Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))),
      ∀ i t, X.link.mirror i t = T (e i).1 (t, (e i).point) := by
  obtain ⟨X, e, he⟩ := h.exists_crossed (R := others q j) hW hN
    (Strings.isApart_parallels others_injective)
    (Strings.isTame_parallels zero_le_one others_injective) fun a => a.2
  exact ⟨X, e.trans (pairEquiv hq), fun i t => (he i t).trans (hT.curve_pair hq (e i) t)⟩

/-- **The record of the merged curve** with the parallels of the other components. -/
theorem exists_mergedRecord (hs : 0 < s) (hs1 : s < 1 / 2)
    (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0) {ρ : ℝ → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hper : ∀ θ, ρ (θ + 2 * π) = -ρ θ)
    (hsq : ∀ θ, ρ θ ^ 2 = cover s b d A θ) :
    ∃ (Y : DrawnRecord) (e : Fin Y.frame.n ≃ OtherStrand q j ⊕ Unit), ∀ i t,
      Y.link.mirror i t = Sum.elim (fun a => T a.1.1 (t, a.1.point))
        (fun _ => T j (2 * t, 7 / 12 + turnedRoot b d A ρ (2 * t))) (e i) := by
  obtain ⟨Y, e, he⟩ := h.exists_merged (R := others q j) hW hN
    (Strings.isApart_parallels others_injective)
    (Strings.isTame_parallels zero_le_one others_injective) (fun a => a.2) hs (by linarith) hb hρ
    hper hsq
  exact ⟨Y, e, fun i t => (he i t).trans (hT.curve_sum_merged hs hs1 hsq (e i) t)⟩

/-- **The record of the edge of the flat disc** with the parallels of the other components. -/
theorem exists_thinRecord (hs : 0 < s) (hs1 : s < 1)
    (hb : ∀ θ, (∀ k : ℤ, 2 * d ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0) :
    ∃ (Z : DrawnRecord) (e : Fin Z.frame.n ≃ OtherStrand q j ⊕ Unit), ∀ i t,
      Z.link.mirror i t = Sum.elim (fun a => T a.1.1 (t, a.1.point))
        (fun _ => T j (bend s b t, 7 / 12 + (reach s t / 12 : ℝ))) (e i) := by
  obtain ⟨Z, e, he⟩ := h.exists_thin (R := others q j) hW hN
    (Strings.isApart_parallels others_injective)
    (Strings.isTame_parallels zero_le_one others_injective) (fun a => a.2) hs hs1 hb
  exact ⟨Z, e, fun i t => (he i t).trans (hT.curve_sum_thin (e i) t)⟩

end IsFree

end StatementNotions.LikePair

end

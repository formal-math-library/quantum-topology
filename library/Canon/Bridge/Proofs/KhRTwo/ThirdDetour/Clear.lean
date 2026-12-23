/-
Clearing the disc of a triple point after a finger move.
-/
import Canon.Bridge.Proofs.KhRTwo.ThirdDetour.Clearable
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Crossings
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.PushTrack

/-!
# Clearing the disc of a triple point

When the first of three strands has made a finger over the two others, a second push lifts it off
them in a whole round disc, at rest outside.

## Main definitions

* `FloerLinks.ClearThird.IsLift`: the profile of the second push and its cutoff.

## Main results

* `FloerLinks.ClearThird.IsPicture.isClearable`: the disc can be cleared.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real
open Diagram (PlaneDiagram SameParam vertProj)
open Knot (Link)

namespace FloerLinks.ClearThird

variable {n : ℕ}

/-- The profile of the push that clears a disc and its cutoff, all bounded by `K`. -/
structure IsLift (K : ℝ) (f C : ℝ → ℝ) : Prop where
  cut : IsCutProfile f C
  mem_Ioo : ∀ y, f y ≠ 0 → y ∈ Ioo (-1) 3
  apply_le : ∀ y, f y ≤ K
  four_le : ∀ y ∈ Icc (-1 / 2) (3 / 2), 4 ≤ f y
  eq_one : ∀ y, |y| ≤ 6 * exp 4 + 1 → C y = 1
  abs_le : ∀ y, C y ≠ 0 → |y| ≤ K

/-- There is such a profile. -/
theorem exists_isLift : ∃ K f C, IsLift K f C := by
  obtain ⟨f, K, hf, h0, hK, hIoo, h4⟩ := exists_hill
  obtain ⟨C, M, hC, hC', h1, hM, hslow⟩ := exists_cutoff (6 * exp 4 + 1) K ((h0 0).trans (hK 0))
  exact ⟨max K M, f, C, ⟨hf, h0, hC, hC', fun y z t =>
    (mul_le_mul_of_nonneg_right (hK y) (abs_nonneg _)).trans (hslow z t)⟩, hIoo,
    fun y => (hK y).trans (le_max_left _ _), h4, h1, fun y hy => (hM y hy).trans (le_max_right _ _)⟩

/-- The points that the second push may move project to a round disc, and the points over a bigger
one have bounded coordinates, with a bound that does not depend on the unit `η`. -/
theorem exists_disc (A : Axes) (x : EuclideanSpace ℝ (Fin 2)) (K : ℝ) :
    ∃ Λ : ℝ, 3 ≤ Λ ∧ ∀ η (hη : η ≠ 0), 0 < η → ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ r₀ < r₁ ∧
      (∀ p, |(A.scale hη).fst x p| ≤ 3 → |(A.scale hη).snd x p| ≤ K →
        vertProj p ∈ Metric.closedBall x r₀) ∧
      ∀ p, vertProj p ∈ Metric.closedBall x r₁ →
        |(A.scale hη).fst x p| ≤ Λ ∧ |(A.scale hη).snd x p| ≤ Λ := by
  let R : ℝ := 3 * ‖A.e₁‖ + |K| * ‖A.e₂‖ + 1
  have hR : 0 < R := by positivity
  refine ⟨3 + 2 * R * (‖A.along‖ + ‖A.across‖), le_add_of_nonneg_right (by positivity),
    fun η hη h0 => ⟨η * R, η * (2 * R), by positivity, by nlinarith, fun p h1 h2 => ?_,
      fun p hp => ?_⟩⟩
  · rw [mem_closedBall_iff_norm]
    replace h2 := h2.trans (le_abs_self K)
    have e : ∀ v : EuclideanSpace ℝ (Fin 2), ‖η • v‖ = η * ‖v‖ := fun v => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    calc _ ≤ |(A.scale hη).fst x p| * ‖η • A.e₁‖ + |(A.scale hη).snd x p| * ‖η • A.e₂‖ :=
          (A.scale hη).norm_le _
      _ ≤ 3 * (η * ‖A.e₁‖) + |K| * (η * ‖A.e₂‖) := by
          rw [e, e]
          gcongr
      _ = η * (R - 1) := by ring
      _ ≤ η * R := by nlinarith
  · rw [mem_closedBall_iff_norm] at hp
    have key : ∀ f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        |η⁻¹ * f (vertProj p - x)| ≤ 2 * R * ‖f‖ := fun f => by
      rw [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0]
      refine (f.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg f)).trans_eq ?_)
      ring
    have h1 : 0 ≤ 2 * R * ‖A.along‖ := by positivity
    have h2 : 0 ≤ 2 * R * ‖A.across‖ := by positivity
    constructor
    · exact (key A.along).trans (by linarith)
    · exact (key A.across).trans (by linarith)

/-- The points that the second push moves lie in a box. -/
theorem IsLift.abs_le_of_amount_ne_zero {A : Axes} {x : EuclideanSpace ℝ (Fin 2)} {K : ℝ}
    {χ f C : ℝ → ℝ} (h : IsLift K f C) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : amount A x f C χ p ≠ 0) : |A.fst x p| ≤ 3 ∧ |A.snd x p| ≤ K := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  obtain ⟨h3, h4⟩ := h.mem_Ioo _ h1
  exact ⟨_root_.abs_le.2 ⟨by linarith, h4.le⟩, h.abs_le _ h2⟩

/-- They stay in a bigger one. -/
theorem IsLift.abs_le_finger {A : Axes} {x : EuclideanSpace ℝ (Fin 2)} {K Λ : ℝ} {χ f C : ℝ → ℝ}
    (h : IsLift K f C) (hΛ : 3 ≤ Λ) (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : amount A x f C χ p ≠ 0) : |A.fst x (finger (amount A x f C χ) A.lift 1 p)| ≤ Λ ∧
      |A.snd x (finger (amount A x f C χ) A.lift 1 p)| ≤ Λ + 2 * K := by
  obtain ⟨h1, h2⟩ := h.abs_le_of_amount_ne_zero h0
  obtain ⟨h3, h4⟩ := amount_le (A := A) (x := x) h.cut h.apply_le hχ p
  rw [fst_finger, snd_finger, one_mul]
  refine ⟨h1.trans hΛ, (abs_add_le _ _).trans ?_⟩
  rw [abs_of_nonneg h3]
  linarith

namespace IsPicture

variable {A : Axes} {x : EuclideanSpace ℝ (Fin 2)} {σ : Fin 3 → ℝ} {ε B N K K' Λ : ℝ}
  {χ f C f' C' : ℝ → ℝ} {on : Fin 3 → Fin n → ℝ → Prop}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  (hP : IsPicture A x σ ε B χ on L) (hR : IsReach N K f C) (hσ : IsNearOne σ ε K)
  (hf' : IsLift K' f' C') (hB : 3 * K + 3 * K' + Λ + 3 ≤ B) (hΛ : 3 ≤ Λ) (hN : Λ + 1 / 2 ≤ N)
  (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (h : IsSlow (amount A x f C χ) A.lift)
  (h' : IsSlow (amount A x f' C' χ) A.lift)

include hP hR hσ hf' in
/-- The second coordinate on the first strand after both pushes. -/
theorem snd_lift {l : Fin n} {τ : ℝ} (h0 : on 0 l τ) :
    A.snd x (fingerLink h' 1 (fingerLink h 1 L) l τ) =
      A.snd x (L l τ) + f (A.fst x (L l τ)) + f' (A.fst x (L l τ)) := by
  rw [fingerLink_apply, fingerLink_apply, snd_finger, snd_finger, Icc.coe_one, one_mul, one_mul,
    hP.amount_eq hR hσ h0, amount, fst_finger, snd_finger, finger_apply_two, hP.eq_one l τ h0,
    mul_one, one_mul, hP.amount_eq hR hσ h0]
  congr 1
  by_cases h1 : f' (A.fst x (L l τ)) = 0
  · rw [h1, zero_mul]
  rw [hf'.eq_one, mul_one]
  have h2 := hP.abs_snd_sub_le 0 l τ h0
  obtain ⟨h3, h4⟩ := hf'.mem_Ioo _ h1
  rw [hσ.zero, zero_mul, sub_zero] at h2
  have h5 : |A.fst x (L l τ)| ≤ 3 := abs_le.2 ⟨by linarith, h4.le⟩
  have h6 := hR.rise.le_of_le _ h4.le
  have h7 := hR.rise.nonneg (A.fst x (L l τ))
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h7]
  nlinarith [hσ.le, hσ.pos]

include hP in
/-- The two other strands rest in both pushes. -/
theorem lift_eq {b : Fin 3} (hb : b ≠ 0) {l : Fin n} {τ : ℝ} (h0 : on b l τ) :
    fingerLink h' 1 (fingerLink h 1 L) l τ = L l τ := by
  rw [fingerLink_apply, fingerLink_apply, finger_of_eq_zero (hP.amount_eq_zero hb h0),
    finger_of_eq_zero (hP.amount_eq_zero hb h0)]

include hP hR hσ hf' hN in
/-- **The first strand is lifted off the two others.** -/
theorem snd_lt_snd_lift {b : Fin 3} (hb : b ≠ 0) {l l' : Fin n} {τ τ' : ℝ} (h0 : on 0 l τ)
    (h1 : on b l' τ') (he : A.fst x (L l τ) = A.fst x (L l' τ')) (hle : A.fst x (L l τ) ≤ Λ) :
    A.snd x (L l' τ') < A.snd x (fingerLink h' 1 (fingerLink h 1 L) l τ) := by
  rw [hP.snd_lift hR hσ hf' h h' h0]
  have p1 := hP.abs_snd_sub_le 0 l τ h0
  have p2 := hP.abs_snd_sub_le b l' τ' h1
  obtain ⟨s1, s2⟩ := hσ.mem_Icc b hb
  rw [hσ.zero, zero_mul, sub_zero] at p1
  rw [← he] at p2
  have hε := hσ.pos
  have hε' := hσ.le
  generalize A.fst x (L l τ) = y at *
  have a1 := hR.rise.nonneg y
  have a2 := hf'.cut.nonneg y
  have a3 := hR.rise.two_mul_le y
  have a4 := hf'.four_le y
  have p3 : ε * (|y| + 1) ≤ (|y| + 1) / 16 := by nlinarith [abs_nonneg y]
  replace p1 := (abs_le.1 (p1.trans p3)).1
  replace p2 := (abs_le.1 (p2.trans p3)).2
  rcases le_or_gt y (-1 / 2) with h2 | h2
  · have h3 : σ b * y ≤ 3 / 4 * y := by nlinarith
    rw [abs_of_neg (by linarith)] at p1 p2
    linarith
  have h4 : σ b * y ≤ 5 / 4 * |y| := by
    nlinarith [abs_nonneg y, mul_le_mul_of_nonneg_left (le_abs_self y) (show 0 ≤ σ b by linarith)]
  rcases le_or_gt y (3 / 2) with h3 | h3
  · have h5 := a4 ⟨h2.le, h3⟩
    have h6 : |y| ≤ 3 / 2 := abs_le.2 ⟨by linarith, h3⟩
    linarith
  · have h5 := a3 h3.le (by linarith)
    rw [abs_of_pos (by linarith)] at p1 p2 h4
    linarith

include hP hR hf' hB hχ in
/-- The points of the lifted link in a box lie on the strands. -/
theorem exists_on_lift {l : Fin n} {τ : ℝ}
    (h₁ : |A.fst x (fingerLink h' 1 (fingerLink h 1 L) l τ)| ≤ Λ)
    (h₂ : |A.snd x (fingerLink h' 1 (fingerLink h 1 L) l τ)| ≤ Λ + 2 * K') : ∃ b, on b l τ := by
  rw [fingerLink_apply, fingerLink_apply, fst_finger, fst_finger] at h₁
  rw [fingerLink_apply, fingerLink_apply, snd_finger, snd_finger, Icc.coe_one, one_mul,
    one_mul] at h₂
  obtain ⟨a1, a2⟩ := amount_le (A := A) (x := x) hR.cut hR.apply_le hχ (L l τ)
  obtain ⟨a3, a4⟩ := amount_le (A := A) (x := x) hf'.cut hf'.apply_le hχ
    (finger (amount A x f C χ) A.lift 1 (L l τ))
  obtain ⟨h3, h4⟩ := abs_le.1 h₂
  exact hP.exists_on l τ (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)

include hP hR hσ hf' hB hN hχ in
/-- Two different points of the lifted link over one point of the box lie on the two strands that
rest. -/
theorem exists_on_of_eq_lift {l l' : Fin n} {τ τ' : ℝ}
    (he : vertProj (fingerLink h' 1 (fingerLink h 1 L) l τ) =
      vertProj (fingerLink h' 1 (fingerLink h 1 L) l' τ')) (hne : ¬SameParam l l' τ τ')
    (h₁ : |A.fst x (fingerLink h' 1 (fingerLink h 1 L) l τ)| ≤ Λ)
    (h₂ : |A.snd x (fingerLink h' 1 (fingerLink h 1 L) l τ)| ≤ Λ + 2 * K') :
    ∃ b b', b ≠ 0 ∧ b' ≠ 0 ∧ b ≠ b' ∧ on b l τ ∧ on b' l' τ' := by
  have e₁ := congrArg (fun p => A.along (p - x)) he
  have e₂ := congrArg (fun p => A.across (p - x)) he
  change A.fst x _ = A.fst x _ at e₁
  change A.snd x _ = A.snd x _ at e₂
  obtain ⟨b, hb⟩ := hP.exists_on_lift hR hf' hB hχ h h' h₁ h₂
  obtain ⟨b', hb'⟩ := hP.exists_on_lift hR hf' hB hχ h h' (e₁ ▸ h₁) (e₂ ▸ h₂)
  simp only [fingerLink_apply, fst_finger] at e₁ h₁
  have hbb : b ≠ b' := by
    rintro rfl
    exact hne (hP.sameParam b l l' τ τ' hb hb' e₁)
  refine ⟨b, b', ?_, ?_, hbb, hb, hb'⟩
  · rintro rfl
    have h3 := hP.snd_lt_snd_lift hR hσ hf' hN h h' hbb.symm hb hb' e₁ (le_of_abs_le h₁)
    rw [e₂, hP.lift_eq h h' hbb.symm hb'] at h3
    exact lt_irrefl _ h3
  · rintro rfl
    have h3 := hP.snd_lt_snd_lift hR hσ hf' hN h h' hbb hb' hb e₁.symm (e₁ ▸ le_of_abs_le h₁)
    rw [← e₂, hP.lift_eq h h' hbb hb] at h3
    exact lt_irrefl _ h3

include hP hR hσ hf' hB hΛ hN hχ in
/-- A point that the second push moves meets no other point. -/
theorem amount_lift_eq_zero {l l' : Fin n} {τ τ' : ℝ}
    (he : vertProj (fingerLink h' 1 (fingerLink h 1 L) l τ) =
      vertProj (fingerLink h' 1 (fingerLink h 1 L) l' τ')) (hne : ¬SameParam l l' τ τ') :
    amount A x f' C' χ (fingerLink h 1 L l τ) = 0 := by
  by_contra h0
  obtain ⟨h₁, h₂⟩ := hf'.abs_le_finger hΛ hχ h0
  obtain ⟨b, -, hb, -, -, hb', -⟩ := hP.exists_on_of_eq_lift hR hσ hf' hB hN hχ h h' he hne h₁ h₂
  rw [amount, fingerLink_apply, finger_apply_two, hP.eq_zero b l τ hb hb', mul_zero] at h0
  exact h0 rfl

include hP hR hσ hf' hB hΛ hN hχ in
/-- The lifted link has a diagram. -/
theorem exists_isProjectionOf_lift (hχ' : ContDiff ℝ ∞ χ)
    (hL : ∃ D : PlaneDiagram n, D.IsProjectionOf L) :
    ∃ E : PlaneDiagram n, E.IsProjectionOf (fingerLink h' 1 (fingerLink h 1 L)) := by
  obtain ⟨hc, hno⟩ := exists_isProjectionOf_iff.1 hL
  have hK' : 0 ≤ K' := (hf'.cut.nonneg 0).trans (hf'.apply_le 0)
  have hB' : 3 * K ≤ B := by linarith
  have hrest := fun {l l' τ τ'} => hP.amount_lift_eq_zero hR hσ hf' hB hΛ hN hχ h h'
    (l := l) (l' := l') (τ := τ) (τ' := τ')
  refine exists_isProjectionOf_iff.2 ⟨ClearThird.isClean_fingerLink
    (hP.isClean_fingerLink hR hσ hB' hχ' hχ h hc) h' 1 (fun l τ h0 h1 => ?_)
    fun l m τ σ h0 he hne => absurd (hrest he hne) h0, fun l m o τ σ ρ ht => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hf'.abs_le_finger hΛ hχ h0
    obtain ⟨b, hb⟩ := hP.exists_on_lift hR hf' hB hχ h h' h₁ h₂
    refine (hP.velocity b l τ hb).1 ?_
    rw [← along_deriv_fingerLink h 1, ← along_deriv_fingerLink h' 1, h1, map_zero]
  · exact hno _ _ _ _ _ _ (hP.isTriple_of_fingerLink hR hσ hB' hχ h (ht.of_fingerLink h'
      (hrest ht.eq₁₂ ht.not_sameParam₁₂) (hrest ht.eq₂₃ ht.not_sameParam₂₃)
      (hrest ht.eq₂₃.symm (mt SameParam.symm ht.not_sameParam₂₃)))).1

include hP hR hσ hf' hB hN hχ in
/-- The lifted link has at most one crossing in the disc. -/
theorem subsingleton_crossings_lift {r : ℝ}
    (hout : ∀ p, vertProj p ∈ Metric.closedBall x r → |A.fst x p| ≤ Λ ∧ |A.snd x p| ≤ Λ)
    {E : PlaneDiagram n} (hE : E.IsProjectionOf (fingerLink h' 1 (fingerLink h 1 L))) :
    (E.crossings ∩ Metric.closedBall x r).Subsingleton := by
  have hK' : 0 ≤ K' := (hf'.cut.nonneg 0).trans (hf'.apply_le 0)
  have key : ∀ c ∈ E.crossings ∩ Metric.closedBall x r, ∃ l l' τ τ', on 1 l τ ∧ on 2 l' τ' ∧
      vertProj (L l τ) = c ∧ vertProj (L l' τ') = c := by
    rintro c ⟨⟨l, l', τ, τ', h1, h2, hne⟩, hc⟩
    rw [hE.1] at h1 h2
    obtain ⟨h3, h4⟩ := hout _ (h1.symm ▸ hc)
    obtain ⟨b, b', hb, hb', hbb, h5, h6⟩ := hP.exists_on_of_eq_lift hR hσ hf' hB hN hχ h h'
      (h1.trans h2.symm) hne h3 (h4.trans (by linarith))
    rw [hP.lift_eq h h' hb h5] at h1
    rw [hP.lift_eq h h' hb' h6] at h2
    fin_cases b <;> fin_cases b' <;> first
      | exact absurd rfl hb
      | exact absurd rfl hb'
      | exact absurd rfl hbb
      | exact ⟨l, l', τ, τ', h5, h6, h1, h2⟩
      | exact ⟨l', l, τ', τ, h6, h5, h2, h1⟩
  intro c hc c' hc'
  obtain ⟨i, j, s, t, h1, h2, h3, h4⟩ := key c hc
  obtain ⟨i', j', s', t', h1', h2', h3', h4'⟩ := key c' hc'
  have a1 := hP.slope 1 i i' s s' h1 h1'
  have a2 := hP.slope 2 j j' t t' h2 h2'
  simp only [Axes.fst, Axes.snd, h3, h4, h3', h4'] at a1 a2
  have a3 := abs_sub (A.across (c - x) - A.across (c' - x) -
    σ 2 * (A.along (c - x) - A.along (c' - x))) (A.across (c - x) - A.across (c' - x) -
      σ 1 * (A.along (c - x) - A.along (c' - x)))
  rw [sub_sub_sub_cancel_left, ← sub_mul, abs_mul] at a3
  have hd : A.along (c - x) - A.along (c' - x) = 0 := by
    by_contra h0
    nlinarith [abs_pos.2 h0, hσ.lt_abs, hσ.pos]
  rw [hd, mul_zero, sub_zero, abs_zero, mul_zero, abs_nonpos_iff] at a1
  exact sub_left_injective (A.ext_apply (sub_eq_zero.1 hd) (sub_eq_zero.1 a1))

include hP hR hf' hB hχ in
/-- The lifted link makes no loop in the disc. -/
theorem ne_of_lift_mem {r : ℝ}
    (hout : ∀ p, vertProj p ∈ Metric.closedBall x r → |A.fst x p| ≤ Λ ∧ |A.snd x p| ≤ Λ)
    {i : Fin n} {s t : ℝ} (hst : s < t) (hmem : ∀ u ∈ Icc s t,
      vertProj (fingerLink h' 1 (fingerLink h 1 L) i u) ∈ Metric.closedBall x r) :
    vertProj (fingerLink h' 1 (fingerLink h 1 L) i s) ≠
      vertProj (fingerLink h' 1 (fingerLink h 1 L) i t) := by
  intro he
  have hK : 0 ≤ K := (hR.cut.nonneg 0).trans (hR.apply_le 0)
  have hK' : 0 ≤ K' := (hf'.cut.nonneg 0).trans (hf'.apply_le 0)
  obtain ⟨h1, h2⟩ := hout _ (hmem s ⟨le_rfl, hst.le⟩)
  obtain ⟨b, hb⟩ := hP.exists_on_lift hR hf' hB hχ h h' h1 (h2.trans (by linarith))
  obtain ⟨s', t', hs, ht, hlt, hon, -, hB'⟩ := hP.arc b i s hb
  have htt : t < t' := by
    by_contra! h3
    have h4 := (hout _ (hmem t' ⟨ht, h3⟩)).1
    simp only [fingerLink_apply, fst_finger] at h4
    linarith
  have e₁ := congrArg (fun p => A.along (p - x)) he
  change A.fst x _ = A.fst x _ at e₁
  simp only [fingerLink_apply, fst_finger] at e₁
  obtain ⟨-, z, hz⟩ := hP.sameParam b i i s t hb (hon t ⟨by linarith, htt.le⟩) e₁
  have h3 : (-1 : ℝ) < z := lt_of_mul_lt_mul_right (by linarith) two_pi_pos.le
  have h4 : (z : ℝ) < 0 := lt_of_mul_lt_mul_right (by linarith) two_pi_pos.le
  norm_cast at h3 h4
  omega

include hP hR hσ hf' hB hΛ hN in
/-- **Clearing the disc.**  After the finger of the first strand the disc of the triple point can
be cleared. -/
theorem isClearable (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {r₀ r₁ : ℝ}
    (hr : r₀ < r₁)
    (hin : ∀ p, |A.fst x p| ≤ 3 → |A.snd x p| ≤ K' → vertProj p ∈ Metric.closedBall x r₀)
    (hout : ∀ p, vertProj p ∈ Metric.closedBall x r₁ → |A.fst x p| ≤ Λ ∧ |A.snd x p| ≤ Λ)
    (h : IsSlow (amount A x f C χ) A.lift) (hL : ∃ D : PlaneDiagram n, D.IsProjectionOf L) {r : ℝ}
    (hr₀ : r ≤ r₀) : KhRTwo.IsClearable (fingerLink h 1 L) x r := by
  have h' : IsSlow (amount A x f' C' χ) A.lift := hf'.cut.isSlow hχ hχ' A x
  obtain ⟨E, hE⟩ := hP.exists_isProjectionOf_lift hR hσ hf' hB hΛ hN hχ' h h' hχ hL
  obtain ⟨hpath, -⟩ := exists_isotopicB_push h' (G := fun _ => fingerLink h 1 L) (s := 0) (t := 0)
    (fun i => ((fingerLink h 1 L).contDiff i).comp contDiff_snd)
    ⟨fun i => ((fingerLink h 1 L).contDiff i).comp contDiff_snd, 1, one_pos, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hrest : ∀ p, vertProj p ∉ Metric.closedBall x r₀ → amount A x f' C' χ p = 0 := fun p hp => by
    by_contra h0
    obtain ⟨h1, h2⟩ := hf'.abs_le_of_amount_ne_zero h0
    exact hp (hin p h1 h2)
  refine ⟨_, _, E, x, r₀, r₁, hpath, fun t _ i θ => ?_, hE, Metric.closedBall_subset_closedBall hr₀,
    hr, hP.subsingleton_crossings_lift hR hσ hf' hB hN hχ' h h' hout hE, fun i s t hst hmem => ?_⟩
  · simp only [unitStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num), fingerLink_zero]
    refine ⟨fun h0 => finger_of_eq_zero (hrest _ h0) _, fun h0 => ?_⟩
    by_contra h1
    have h2 := finger_of_eq_zero (W := A.lift) (hrest _ h1) (unitStep t)
    exact h1 (h'.injective_finger (unitStep t).2 h2 ▸ h0)
  · simp only [hE.1] at hmem ⊢
    exact hP.ne_of_lift_mem hR hf' hB hχ' h h' hout hst hmem

end IsPicture

end FloerLinks.ClearThird

end

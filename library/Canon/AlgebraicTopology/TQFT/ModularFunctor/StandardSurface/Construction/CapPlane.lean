import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace CapPlane

/-- the radial profile: f c / c with f affine from (ρ₁, σ₁) to (ρ₂, ρ₂), c = clamp of s -/
def prof (ρ₁ σ₁ ρ₂ s : ℝ) : ℝ :=
  (σ₁ + (max ρ₁ (min s ρ₂) - ρ₁) / (ρ₂ - ρ₁) * (ρ₂ - σ₁)) / max ρ₁ (min s ρ₂)

lemma prof_pos {ρ₁ σ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₂) (h3 : 0 < σ₁) (h4 : σ₁ < ρ₂)
    (s : ℝ) : 0 < prof ρ₁ σ₁ ρ₂ s := by
  unfold prof
  have hc : ρ₁ ≤ max ρ₁ (min s ρ₂) := le_max_left _ _
  have : 0 ≤ (max ρ₁ (min s ρ₂) - ρ₁) / (ρ₂ - ρ₁) * (ρ₂ - σ₁) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
  positivity

lemma prof_lo {ρ₁ σ₁ ρ₂ s : ℝ} (h2 : ρ₁ < ρ₂) (hs : s ≤ ρ₁) :
    prof ρ₁ σ₁ ρ₂ s = σ₁ / ρ₁ := by
  unfold prof
  rw [min_eq_left (by linarith), max_eq_left hs]; simp

lemma prof_mid {ρ₁ σ₁ ρ₂ s : ℝ} (hs : ρ₁ ≤ s) (hs' : s ≤ ρ₂) :
    prof ρ₁ σ₁ ρ₂ s = (σ₁ + (s - ρ₁) / (ρ₂ - ρ₁) * (ρ₂ - σ₁)) / s := by
  unfold prof
  rw [min_eq_left hs', max_eq_right hs]

lemma prof_hi {ρ₁ σ₁ ρ₂ s : ℝ} (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₂) (hs : ρ₂ ≤ s) :
    prof ρ₁ σ₁ ρ₂ s = 1 := by
  unfold prof
  rw [min_eq_right hs, max_eq_right h2.le]
  have : ρ₂ - ρ₁ ≠ 0 := by linarith
  have : ρ₂ ≠ 0 := by linarith
  field_simp; ring

lemma prof_cont {ρ₁ σ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) : Continuous (prof ρ₁ σ₁ ρ₂) := by
  unfold prof
  have hc : Continuous fun s : ℝ => max ρ₁ (min s ρ₂) := by fun_prop
  refine Continuous.div (by fun_prop) hc fun s => ?_
  have : ρ₁ ≤ max ρ₁ (min s ρ₂) := le_max_left _ _
  linarith

lemma prof_inv {ρ₁ σ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₂) (h3 : 0 < σ₁) (h4 : σ₁ < ρ₂)
    (s : ℝ) : prof σ₁ ρ₁ ρ₂ (prof ρ₁ σ₁ ρ₂ s * s) * prof ρ₁ σ₁ ρ₂ s = 1 := by
  rcases le_total s ρ₁ with h | h
  · rw [prof_lo h2 h]
    have : σ₁ / ρ₁ * s ≤ σ₁ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1]; nlinarith
    rw [prof_lo h4 this]; field_simp
  rcases le_total s ρ₂ with h' | h'
  · rw [prof_mid h h']
    have hs0 : 0 < s := by linarith
    have ht0 : 0 ≤ (s - ρ₁) / (ρ₂ - ρ₁) := div_nonneg (by linarith) (by linarith)
    have ht1 : (s - ρ₁) / (ρ₂ - ρ₁) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    set t := (s - ρ₁) / (ρ₂ - ρ₁) with ht
    have hu : (σ₁ + t * (ρ₂ - σ₁)) / s * s = σ₁ + t * (ρ₂ - σ₁) := by field_simp
    rw [hu, prof_mid (by nlinarith) (by nlinarith)]
    have e1 : ρ₂ - ρ₁ ≠ 0 := by linarith
    have e2 : ρ₂ - σ₁ ≠ 0 := by linarith
    have e3 : σ₁ + t * (ρ₂ - σ₁) ≠ 0 := by nlinarith
    have : (σ₁ + t * (ρ₂ - σ₁) - σ₁) / (ρ₂ - σ₁) = t := by field_simp; ring
    have hs' : ρ₁ + t * (ρ₂ - ρ₁) = s := by rw [ht]; field_simp; ring
    rw [this, hs']; field_simp
  · rw [prof_hi h1 h2 h', one_mul, prof_hi h3 h4 h', one_mul]

/-- the radial homeomorphism about o with profile prof -/
def radH (o : ℂ) {ρ₁ σ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₂) (h3 : 0 < σ₁) (h4 : σ₁ < ρ₂) :
    ℂ ≃ₜ ℂ where
  toFun z := o + (prof ρ₁ σ₁ ρ₂ ‖z - o‖ : ℂ) * (z - o)
  invFun w := o + (prof σ₁ ρ₁ ρ₂ ‖w - o‖ : ℂ) * (w - o)
  left_inv z := by
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (prof_pos h1 h2 h3 h4 _)]
    rw [← mul_assoc, ← Complex.ofReal_mul, prof_inv h1 h2 h3 h4]; simp
  right_inv w := by
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (prof_pos h3 h4 h1 h2 _)]
    rw [← mul_assoc, ← Complex.ofReal_mul, prof_inv h3 h4 h1 h2]; simp
  continuous_toFun := by
    have := prof_cont (σ₁ := σ₁) (ρ₂ := ρ₂) h1
    fun_prop
  continuous_invFun := by
    have := prof_cont (σ₁ := ρ₁) (ρ₂ := ρ₂) h3
    fun_prop

lemma radH_apply (o : ℂ) {ρ₁ σ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₂) (h3 : 0 < σ₁)
    (h4 : σ₁ < ρ₂) (z : ℂ) :
    radH o h1 h2 h3 h4 z = o + (prof ρ₁ σ₁ ρ₂ ‖z - o‖ : ℂ) * (z - o) := rfl

/-- cut-off: 1 below a, affine down to 0 at b, 0 beyond -/
def cut (a b s : ℝ) : ℝ := min 1 (max 0 ((b - s) / (b - a)))

lemma cut_lip {a b : ℝ} (hab : a < b) (x y : ℝ) : |cut a b x - cut a b y| ≤ |x - y| / (b - a) := by
  unfold cut
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.2 hab), abs_sub_comm]; ring_nf

lemma cut_lo {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : cut a b s = 1 := by
  unfold cut
  refine min_eq_left ?_
  rw [le_max_iff]; right; rw [le_div_iff₀ (by linarith)]; linarith

lemma cut_hi {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : cut a b s = 0 := by
  unfold cut
  have : max 0 ((b - s) / (b - a)) = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [this]; simp

/-- the shift w ↦ w + cut ‖w‖ • o -/
def shiftF (o : ℂ) (a b : ℝ) (w : ℂ) : ℂ := w + (cut a b ‖w‖ : ℂ) * o

lemma shift_approx {o : ℂ} {a b : ℝ} (hab : a < b) :
    ApproximatesLinearOn (shiftF o a b)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ
      (Real.toNNReal (‖o‖ / (b - a))) := by
  intro x _ y _
  simp only [shiftF, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
  have e : x + (cut a b ‖x‖ : ℂ) * o - (y + (cut a b ‖y‖ : ℂ) * o) - (x - y) =
      ((cut a b ‖x‖ - cut a b ‖y‖ : ℝ) : ℂ) * o := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) (by linarith))]
  calc |cut a b ‖x‖ - cut a b ‖y‖| * ‖o‖ ≤ |‖x‖ - ‖y‖| / (b - a) * ‖o‖ :=
        mul_le_mul_of_nonneg_right (cut_lip hab _ _) (norm_nonneg _)
    _ ≤ ‖x - y‖ / (b - a) * ‖o‖ := by
        gcongr
        exact abs_norm_sub_norm_le x y
    _ = ‖o‖ / (b - a) * ‖x - y‖ := by ring

/-- the shift as a homeomorphism when ‖o‖ < b - a -/
def shiftH (o : ℂ) {a b : ℝ} (hab : a < b) (ho : ‖o‖ < b - a) : ℂ ≃ₜ ℂ :=
  (shift_approx (o := o) hab).toHomeomorph (shiftF o a b) (Or.inr (by
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      simp
    rw [this, inv_one, Real.toNNReal_lt_one, div_lt_one (by linarith)]; exact ho))

lemma shiftH_apply (o : ℂ) {a b : ℝ} (hab : a < b) (ho : ‖o‖ < b - a) (w : ℂ) :
    shiftH o hab ho w = w + (cut a b ‖w‖ : ℂ) * o := rfl

lemma rad_eq (n : ℕ) : modelRadius n = 1 / (2 * (n : ℝ)) := rfl

lemma centre_sub (n : ℕ) (i j : Fin n) :
    ‖modelCentre n i - modelCentre n j‖ = |2 * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / n| := by
  unfold modelCentre
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; congr 1; ring

lemma centre_norm (n : ℕ) (j : Fin n) :
    ‖modelCentre n j‖ = |(2 * ((j : ℕ) : ℝ) - n) / n| := by
  unfold modelCentre; rw [Complex.norm_real, Real.norm_eq_abs]

/-- the left side of the image clause: the last hole is filled -/
lemma lhs_iff (m : ℕ) (z : ℂ) : z ∈ modelSurface (m + 2) ∪
    Metric.closedBall (modelCentre (m + 2) (Fin.last (m + 1))) (modelRadius (m + 2)) ↔
    ‖z‖ ≤ 1 ∧ ∀ k : Fin (m + 1), (k : ℕ) ≠ 0 →
      modelRadius (m + 2) ≤ ‖z - modelCentre (m + 2) k.castSucc‖ := by
  have hr : modelRadius (m + 2) = 1 / (2 * ((m : ℝ) + 2)) := by rw [rad_eq]; push_cast; ring
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  simp only [modelSurface, Set.mem_union, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨h1, fun k hk => h2 k.castSucc (by simpa using hk)⟩
    · have hc := centre_norm (m + 2) (Fin.last (m + 1))
      simp only [Fin.val_last] at hc
      push_cast at hc
      refine ⟨?_, fun k hk => ?_⟩
      · have : ‖z‖ ≤ ‖z - modelCentre (m + 2) (Fin.last (m + 1))‖ +
            ‖modelCentre (m + 2) (Fin.last (m + 1))‖ := norm_le_norm_sub_add _ _
        rw [hc, abs_of_nonneg (by apply div_nonneg <;> linarith)] at this
        rw [hr] at h
        have e : (2 * ((m : ℝ) + 1) - (m + 2)) / (m + 2) + 1 / (2 * (m + 2)) ≤ 1 := by
          rw [div_add_div _ _ hm.ne' (by positivity), div_le_one (by positivity)]; nlinarith
        linarith
      · have hd := centre_sub (m + 2) (Fin.last (m + 1)) k.castSucc
        simp only [Fin.val_last, Fin.val_castSucc] at hd
        have hk' : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 k.2
        rw [abs_of_nonneg (by apply div_nonneg <;> push_cast <;> linarith)] at hd
        have := norm_sub_le_norm_sub_add_norm_sub (modelCentre (m + 2) (Fin.last (m + 1))) z
          (modelCentre (m + 2) k.castSucc)
        rw [norm_sub_rev (modelCentre _ _) z] at this
        rw [hd] at this
        rw [hr] at h ⊢
        have e : 2 / (2 * ((m : ℝ) + 2)) ≤ 2 * ((((m + 1 : ℕ) : ℝ)) - (k : ℝ)) / ((m + 2 : ℕ)) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have e2 : 2 / (2 * ((m : ℝ) + 2)) = 1 / (2 * (m + 2)) + 1 / (2 * (m + 2)) := by ring
        linarith
  · rintro ⟨h1, h2⟩
    by_cases h : modelRadius (m + 2) ≤ ‖z - modelCentre (m + 2) (Fin.last (m + 1))‖
    · refine Or.inl ⟨h1, fun j hj => ?_⟩
      induction j using Fin.lastCases with
      | last => exact h
      | cast k => exact h2 k (by simpa using hj)
    · exact Or.inr (le_of_lt (not_le.1 h))

/-- the image clause follows from the first two clauses and injectivity -/
lemma image_clause (m : ℕ) (F : ℂ ≃ₜ ℂ) (h1 : ∀ z, 1 - dlt (m + 2) ≤ ‖z‖ → F z = z)
    (h2 : ∀ (j : Fin (m + 1)) (w : ℂ), (j : ℕ) ≠ 0 →
      ‖w - modelCentre (m + 2) j.castSucc‖ ≤ modelRadius (m + 2) + dlt (m + 2) →
      F w = modelCentre (m + 1) j + ((modelRadius (m + 1) / modelRadius (m + 2) : ℝ) : ℂ) *
        (w - modelCentre (m + 2) j.castSucc)) :
    Set.image F (modelSurface (m + 2) ∪
      Metric.closedBall (modelCentre (m + 2) (Fin.last (m + 1)))
      (modelRadius (m + 2))) = modelSurface (m + 1) := by
  have hr : 0 < modelRadius (m + 2) := by rw [rad_eq]; positivity
  have hr' : 0 < modelRadius (m + 1) := by rw [rad_eq]; positivity
  have hd : 0 < dlt (m + 2) := by unfold dlt; positivity
  have hd1 : dlt (m + 2) ≤ 1 := by
    unfold dlt; rw [rad_eq, div_div, div_le_one (by positivity)]; push_cast; linarith
  set L := modelRadius (m + 1) / modelRadius (m + 2) with hL
  have hL0 : 0 < L := div_pos hr' hr
  have hLr : L * modelRadius (m + 2) = modelRadius (m + 1) := by
    rw [hL]; field_simp
  have hR : ∀ z, ‖F z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
    intro z
    by_cases h : 1 - dlt (m + 2) ≤ ‖z‖
    · rw [h1 z h]
    · have : ‖F z‖ < 1 - dlt (m + 2) := by
        by_contra h'
        have e := h1 (F z) (not_lt.1 h')
        rw [F.injective e] at h'; exact h (not_lt.1 h')
      constructor <;> intro _ <;> linarith
  have hk : ∀ (k : Fin (m + 1)), (k : ℕ) ≠ 0 → ∀ z,
      modelRadius (m + 1) ≤ ‖F z - modelCentre (m + 1) k‖ ↔
        modelRadius (m + 2) ≤ ‖z - modelCentre (m + 2) k.castSucc‖ := by
    intro k hk0 z
    by_cases h : ‖z - modelCentre (m + 2) k.castSucc‖ ≤ modelRadius (m + 2) + dlt (m + 2)
    · rw [h2 k z hk0 h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hL0, ← hLr, mul_le_mul_iff_right₀ hL0]
    · refine ⟨fun _ => by linarith, fun _ => ?_⟩
      by_contra h'
      set w := modelCentre (m + 2) k.castSucc +
        ((L⁻¹ : ℝ) : ℂ) * (F z - modelCentre (m + 1) k) with hw
      have hwn : ‖w - modelCentre (m + 2) k.castSucc‖ < modelRadius (m + 2) := by
        rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hL0)]
        rw [← hLr] at h'
        rw [inv_mul_lt_iff₀ hL0]; linarith
      have e := h2 k w hk0 (by linarith)
      have e2 : F w = F z := by
        rw [e, hw, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hL0.ne']
        simp
      rw [F.injective e2] at hwn
      linarith
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [lhs_iff] at hz
    refine ⟨(hR z).2 hz.1, fun k hk0 => (hk k hk0 z).2 (hz.2 k hk0)⟩
  · intro hw
    refine ⟨F.symm w, ?_, F.apply_symm_apply w⟩
    rw [lhs_iff]
    have hw' : F (F.symm w) ∈ modelSurface (m + 1) := by rwa [F.apply_symm_apply]
    exact ⟨(hR _).1 hw'.1, fun k hk0 => (hk k hk0 _).1 (hw'.2 k hk0)⟩

/-- the centres of the holes 1 ≤ k ≤ m lie within (m - 1) / (m + 2) of o = -1 / (m + 2) -/
lemma centre_o (m : ℕ) (k : Fin (m + 1)) (hk0 : (k : ℕ) ≠ 0) :
    ‖modelCentre (m + 2) k.castSucc - ((-(1 / ((m : ℝ) + 2)) : ℝ) : ℂ)‖ ≤
      ((m : ℝ) - 1) / ((m : ℝ) + 2) := by
  unfold modelCentre
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Fin.val_castSucc]
  have hk1 : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hk2 : ((k : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 k.2
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have e : (2 * ((k : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ)) / ((m + 2 : ℕ) : ℝ) - -(1 / ((m : ℝ) + 2)) =
      (2 * (k : ℝ) - m - 1) / (m + 2) := by push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos hm, div_le_div_iff_of_pos_right hm, abs_le]
  constructor <;> linarith

lemma centre_o_eq (m : ℕ) (k : Fin (m + 1)) :
    ((modelRadius (m + 1) / modelRadius (m + 2) : ℝ) : ℂ) *
      (modelCentre (m + 2) k.castSucc - ((-(1 / ((m : ℝ) + 2)) : ℝ) : ℂ)) =
      modelCentre (m + 1) k := by
  unfold modelCentre
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Fin.val_castSucc, rad_eq, rad_eq]
  congr 1
  have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  push_cast; field_simp; ring

end CapPlane

open StandardSurfaceConstruction.CapPlane in
/-- the capping homeomorphism: for m ≥ 1 a radial stretch about -2 r followed by the inverse of a
shift, the identity for m = 0 -/
theorem capPlane2 : CapPlane2 := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨Homeomorph.refl ℂ, fun z _ => rfl, fun k z hk0 => ?_, ?_⟩
    · exact absurd (Fin.val_eq_zero k) hk0
    · exact image_clause 0 _ (fun z _ => rfl) fun k z hk0 => absurd (Fin.val_eq_zero k) hk0
  have hn : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set n : ℝ := (m : ℝ) with hnm
  have h1 : 0 < (4 * n - 1) / (4 * (n + 2)) := by apply div_pos <;> linarith
  have h2 : (4 * n - 1) / (4 * (n + 2)) < (4 * n + 3) / (4 * (n + 2)) := by
    apply div_lt_div_of_pos_right _ (by linarith); linarith
  have h3 : 0 < (4 * n - 1) / (4 * (n + 1)) := by apply div_pos <;> linarith
  have h4 : (4 * n - 1) / (4 * (n + 1)) < (4 * n + 3) / (4 * (n + 2)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hab : (4 * n - 1) / (4 * (n + 1)) < (4 * n + 7) / (4 * (n + 2)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  set o : ℂ := ((-(1 / (n + 2)) : ℝ) : ℂ) with ho
  have hon : ‖o‖ = 1 / (n + 2) := by
    rw [ho, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hob : ‖o‖ < (4 * n + 7) / (4 * (n + 2)) - (4 * n - 1) / (4 * (n + 1)) := by
    rw [hon, div_sub_div _ _ (by linarith) (by linarith), div_lt_div_iff₀ (by linarith)
      (by positivity)]
    nlinarith
  have hdl : 1 - dlt (m + 2) = (4 * n + 7) / (4 * (n + 2)) := by
    unfold dlt; rw [rad_eq]; push_cast; field_simp; ring
  let S := radH o h1 h2 h3 h4
  let G := shiftH o hab hob
  have hL : (4 * n - 1) / (4 * (n + 1)) / ((4 * n - 1) / (4 * (n + 2))) =
      modelRadius (m + 1) / modelRadius (m + 2) := by
    rw [rad_eq, rad_eq]; push_cast
    have : 4 * n - 1 ≠ 0 := by linarith
    rw [← hnm]; field_simp
  have hin : ∀ z, ‖z - o‖ ≤ (4 * n - 1) / (4 * (n + 2)) →
      S.trans G.symm z = ((modelRadius (m + 1) / modelRadius (m + 2) : ℝ) : ℂ) * (z - o) := by
    intro z hz
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
    change radH o h1 h2 h3 h4 z = shiftH o hab hob _
    rw [radH_apply, shiftH_apply, prof_lo h2 hz, hL, cut_lo hab]
    · push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hL,
      abs_of_pos (div_pos h3 h1)]
    calc _ ≤ (4 * n - 1) / (4 * (n + 1)) / ((4 * n - 1) / (4 * (n + 2))) *
          ((4 * n - 1) / (4 * (n + 2))) := by gcongr
      _ = _ := by field_simp
  have hc1 : ∀ z, 1 - dlt (m + 2) ≤ ‖z‖ → S.trans G.symm z = z := by
    intro z hz
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
    change radH o h1 h2 h3 h4 z = shiftH o hab hob _
    have hzo : (4 * n + 3) / (4 * (n + 2)) ≤ ‖z - o‖ := by
      have := norm_sub_norm_le z o
      rw [hdl] at hz
      have e : (4 * n + 3) / (4 * (n + 2)) = (4 * n + 7) / (4 * (n + 2)) - 1 / (n + 2) := by
        field_simp; ring
      linarith
    rw [radH_apply, prof_hi h1 h2 hzo, shiftH_apply, cut_hi hab (by rw [← hdl]; exact hz)]
    simp
  have hc2 : ∀ (j : Fin (m + 1)) (w : ℂ), (j : ℕ) ≠ 0 →
      ‖w - modelCentre (m + 2) j.castSucc‖ ≤ modelRadius (m + 2) + dlt (m + 2) →
      S.trans G.symm w = modelCentre (m + 1) j +
        ((modelRadius (m + 1) / modelRadius (m + 2) : ℝ) : ℂ) *
          (w - modelCentre (m + 2) j.castSucc) := by
    intro j w hj0 hw
    have hwo : ‖w - o‖ ≤ (4 * n - 1) / (4 * (n + 2)) := by
      have := norm_sub_le_norm_sub_add_norm_sub w (modelCentre (m + 2) j.castSucc) o
      have hc := centre_o m j hj0
      have e : modelRadius (m + 2) + dlt (m + 2) = 3 / (4 * (n + 2)) := by
        unfold dlt; rw [rad_eq]; push_cast; field_simp; ring
      have e2 : (4 * n - 1) / (4 * (n + 2)) = 3 / (4 * (n + 2)) + (n - 1) / (n + 2) := by
        field_simp; ring
      rw [e] at hw
      linarith
    rw [hin w hwo]
    linear_combination centre_o_eq m j
  exact ⟨S.trans G.symm, hc1, hc2, image_clause m _ hc1 hc2⟩

end StandardSurfaceConstruction

end

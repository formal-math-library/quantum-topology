import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

open Raw

namespace Flatten

/-- ρ = r + δ, the radius of the holes of the half core -/
def rho (n : ℕ) : ℝ := modelRadius n + dlt n
/-- R = 1 - δ, the radius of the outer circle -/
def Rad (n : ℕ) : ℝ := 1 - dlt n
/-- the real centre c_j -/
def cr (n : ℕ) (j : Fin n) : ℝ := (2 * ((j : ℕ) : ℝ) - n) / n
/-- the upper half of the circle of radius ρ about c_j, as a graph (zero for j = 0) -/
def hb (n : ℕ) (j : Fin n) (x : ℝ) : ℝ :=
  if (j : ℕ) = 0 then 0 else √(rho n ^ 2 - (x - cr n j) ^ 2)
/-- the lower boundary of the half core, as a graph -/
def gg (n : ℕ) (hn : 0 < n) (x : ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun j => hb n j x)
/-- the upper boundary of the half core, as a graph -/
def GG (n : ℕ) (x : ℝ) : ℝ := √(Rad n ^ 2 - x ^ 2)
/-- the vertical slope of the flattening -/
def aa (n : ℕ) (hn : 0 < n) (x : ℝ) : ℝ := 1 - gg n hn x / max (GG n x) (rho n)
/-- the flattening on all of ℂ -/
def F (n : ℕ) (hn : 0 < n) (sg : ℝ) (z : ℂ) : ℂ :=
  (z.re : ℂ) + ((sg * gg n hn z.re + z.im * aa n hn z.re : ℝ) : ℂ) * Complex.I
/-- its inverse -/
def Fi (n : ℕ) (hn : 0 < n) (sg : ℝ) (w : ℂ) : ℂ :=
  (w.re : ℂ) + (((w.im - sg * gg n hn w.re) / aa n hn w.re : ℝ) : ℂ) * Complex.I

lemma modelCentre_eq {n : ℕ} (j : Fin n) : modelCentre n j = (cr n j : ℂ) := rfl

lemma rho_eq {n : ℕ} : rho n = 3 / 2 * modelRadius n := by unfold rho dlt; ring
lemma Rad_eq {n : ℕ} : Rad n = 1 - modelRadius n / 2 := by unfold Rad dlt; ring

lemma hb_nonneg {n : ℕ} (j : Fin n) (x : ℝ) : 0 ≤ hb n j x := by
  unfold hb; split_ifs <;> positivity

variable {n : ℕ} (hn : 0 < n)
include hn

lemma r_pos : 0 < modelRadius n := by
  unfold modelRadius; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma r_mul : modelRadius n * n = 1 / 2 := by
  unfold modelRadius; have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma rho_pos : 0 < rho n := by rw [rho_eq]; have := r_pos hn; positivity

lemma cr_eq (j : Fin n) : cr n j = 4 * modelRadius n * (j : ℕ) - 1 := by
  unfold cr modelRadius; have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

lemma hb_zero (x : ℝ) : hb n ⟨0, hn⟩ x = 0 := by simp [hb]

lemma gg_nonneg (x : ℝ) : 0 ≤ gg n hn x := by
  unfold gg
  exact le_trans (hb_nonneg _ _) (Finset.le_sup' (fun j => hb n j x) (Finset.mem_univ ⟨0, hn⟩))

lemma gg_le_iff (x t : ℝ) (ht : 0 ≤ t) : gg n hn x ≤ t ↔
    ∀ j : Fin n, (j : ℕ) ≠ 0 → rho n ^ 2 ≤ (x - cr n j) ^ 2 + t ^ 2 := by
  unfold gg; rw [Finset.sup'_le_iff]
  constructor
  · intro h j hj
    have := h j (Finset.mem_univ _)
    simp only [hb, hj, if_false, Real.sqrt_le_iff] at this
    linarith [this.2]
  · intro h j _
    unfold hb; split_ifs with hj
    · exact ht
    · rw [Real.sqrt_le_iff]; exact ⟨ht, by linarith [h j hj]⟩

lemma gg_le_rho (x : ℝ) : gg n hn x ≤ rho n := by
  rw [gg_le_iff hn x _ (rho_pos hn).le]; intro j _; nlinarith [sq_nonneg (x - cr n j)]

lemma cr_mem (j : Fin n) (hj : (j : ℕ) ≠ 0) :
    4 * modelRadius n - 1 ≤ cr n j ∧ cr n j ≤ 1 - 4 * modelRadius n := by
  rw [cr_eq hn]
  have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have h2 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have := r_pos hn; have := r_mul hn
  constructor <;> nlinarith

lemma two_le (j : Fin n) (hj : (j : ℕ) ≠ 0) : modelRadius n ≤ 1 / 4 := by
  have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have h2 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have := r_pos hn; have := r_mul hn
  nlinarith

lemma GG_gt (x : ℝ) (h : gg n hn x ≠ 0) : rho n < GG n x := by
  obtain ⟨j, hj, hlt⟩ : ∃ j : Fin n, (j : ℕ) ≠ 0 ∧ (x - cr n j) ^ 2 < rho n ^ 2 := by
    by_contra hc; simp only [not_exists, not_and, not_lt] at hc
    exact h (le_antisymm ((gg_le_iff hn x 0 le_rfl).2 fun j hj => by
      simpa using hc j hj) (gg_nonneg hn x))
  have hr := r_pos hn; have h4 := two_le hn j hj; have hc := cr_mem hn j hj
  rw [rho_eq] at hlt
  have hx : |x - cr n j| < 3 / 2 * modelRadius n :=
    abs_lt_of_sq_lt_sq hlt (by positivity)
  rw [abs_lt] at hx
  unfold GG; rw [Real.lt_sqrt (rho_pos hn).le, rho_eq, Rad_eq]
  have hx2 : x ^ 2 < (1 - 5 / 2 * modelRadius n) ^ 2 := by
    exact sq_lt_sq' (by linarith) (by linarith)
  nlinarith

lemma max_eq (x : ℝ) (h : gg n hn x ≠ 0) : max (GG n x) (rho n) = GG n x :=
  max_eq_left (GG_gt hn x h).le

lemma aa_pos (x : ℝ) : 0 < aa n hn x := by
  unfold aa
  by_cases h : gg n hn x = 0
  · simp [h]
  · rw [max_eq hn x h, sub_pos, div_lt_one (by linarith [GG_gt hn x h, rho_pos hn])]
    linarith [GG_gt hn x h, gg_le_rho hn x]

lemma key (x t : ℝ) : gg n hn x + t * aa n hn x ≤ GG n x ↔ t ≤ GG n x := by
  by_cases h : gg n hn x = 0
  · simp [aa, h]
  · have hG : GG n x ≠ 0 := by linarith [GG_gt hn x h, rho_pos hn]
    have : gg n hn x + t * aa n hn x - GG n x = (t - GG n x) * aa n hn x := by
      unfold aa; rw [max_eq hn x h]; field_simp; ring
    have ha := aa_pos hn x
    constructor
    · intro h1; by_contra h2; rw [not_le] at h2; nlinarith
    · intro h1; nlinarith

lemma Rad_pos : 0 < Rad n := by
  rw [Rad_eq]; have := r_mul hn; have := r_pos hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

omit hn in
lemma hb_cont (j : Fin n) : Continuous (hb n j) := by
  unfold hb; split_ifs <;> fun_prop

lemma gg_cont : Continuous (gg n hn) :=
  Continuous.finset_sup'_apply _ fun j _ => hb_cont j

lemma aa_cont : Continuous (aa n hn) := by
  have hG : Continuous (GG n) := by unfold GG; fun_prop
  exact continuous_const.sub ((gg_cont hn).div (hG.max continuous_const)
    fun x => (lt_of_lt_of_le (rho_pos hn) (le_max_right _ _)).ne')

lemma F_cont (sg : ℝ) : Continuous (F n hn sg) := by
  have := gg_cont hn; have := aa_cont hn
  unfold F; fun_prop

lemma Fi_cont (sg : ℝ) : Continuous (Fi n hn sg) := by
  have h1 : Continuous fun w : ℂ => (w.im - sg * gg n hn w.re) / aa n hn w.re :=
    Continuous.div (by have := gg_cont hn; fun_prop) (by have := aa_cont hn; fun_prop)
      fun w => (aa_pos hn _).ne'
  unfold Fi; fun_prop

lemma Fi_F (sg : ℝ) (z : ℂ) : Fi n hn sg (F n hn sg z) = z := by
  have := (aa_pos hn z.re).ne'
  apply Complex.ext <;> simp [F, Fi]; field_simp

lemma F_Fi (sg : ℝ) (w : ℂ) : F n hn sg (Fi n hn sg w) = w := by
  have := (aa_pos hn w.re).ne'
  apply Complex.ext <;> simp [F, Fi]; field_simp; ring

omit hn in
lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_le_iff (z : ℂ) : ‖z‖ ≤ Rad n ↔ z.re ^ 2 + z.im ^ 2 ≤ Rad n ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Rad_pos hn).le, nsq]

lemma rho_le_iff (z : ℂ) (j : Fin n) :
    rho n ≤ ‖z - modelCentre n j‖ ↔ rho n ^ 2 ≤ (z.re - cr n j) ^ 2 + z.im ^ 2 := by
  rw [← sq_le_sq₀ (rho_pos hn).le (norm_nonneg _), nsq, modelCentre_eq]; simp

omit hn in
lemma sg_sq (sg y : ℝ) (hs : sg = 1 ∨ sg = -1) : (sg * y) ^ 2 = y ^ 2 := by
  rcases hs with rfl | rfl <;> ring

lemma memD (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (z : ℂ) :
    z ∈ {z : ℂ | 0 ≤ sg * z.im ∧ ‖z‖ ≤ 1 - dlt n} ↔
      0 ≤ sg * z.im ∧ z.re ^ 2 + (sg * z.im) ^ 2 ≤ Rad n ^ 2 := by
  show _ ∧ ‖z‖ ≤ Rad n ↔ _
  rw [norm_le_iff hn, sg_sq sg _ hs]

lemma memCore (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (z : ℂ) : z ∈ halfCore n sg ↔
    0 ≤ sg * z.im ∧ z.re ^ 2 + (sg * z.im) ^ 2 ≤ Rad n ^ 2 ∧ gg n hn z.re ≤ sg * z.im := by
  show _ ∧ ‖z‖ ≤ Rad n ∧ _ ↔ _
  rw [norm_le_iff hn, sg_sq sg _ hs]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, (gg_le_iff hn _ _ h0).2 fun j hj => ?_⟩
    rw [sg_sq sg _ hs, ← rho_le_iff hn]; exact h2 j hj
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun j hj => ?_⟩
    show rho n ≤ _
    rw [rho_le_iff hn, ← sg_sq sg z.im hs]; exact (gg_le_iff hn _ _ h0).1 h2 j hj

omit hn in
lemma le_GG (x t : ℝ) (hx : x ^ 2 ≤ Rad n ^ 2) (ht : 0 ≤ t) :
    t ≤ GG n x ↔ x ^ 2 + t ^ 2 ≤ Rad n ^ 2 := by
  unfold GG; rw [Real.le_sqrt ht (by linarith)]; constructor <;> intro h <;> linarith

omit hn in
lemma sg_mul (sg y : ℝ) (hs : sg = 1 ∨ sg = -1) : sg * (sg * y) = y := by
  rcases hs with rfl | rfl <;> ring

lemma im_F (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (z : ℂ) :
    sg * (F n hn sg z).im = gg n hn z.re + sg * z.im * aa n hn z.re := by
  simp only [F, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add]
  rcases hs with rfl | rfl <;> ring

lemma im_Fi (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (w : ℂ) :
    sg * (Fi n hn sg w).im = (sg * w.im - gg n hn w.re) / aa n hn w.re := by
  simp only [Fi, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add]
  rcases hs with rfl | rfl <;> ring

lemma mapsF (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (z : ℂ)
    (hz : z ∈ {z : ℂ | 0 ≤ sg * z.im ∧ ‖z‖ ≤ 1 - dlt n}) : F n hn sg z ∈ halfCore n sg := by
  rw [memD hn sg hs] at hz
  obtain ⟨h0, h1⟩ := hz
  have hre : (F n hn sg z).re = z.re := by simp [F]
  have hx : z.re ^ 2 ≤ Rad n ^ 2 := by nlinarith
  have hg := gg_nonneg hn z.re
  have ha := aa_pos hn z.re
  have ht : 0 ≤ sg * z.im * aa n hn z.re := mul_nonneg h0 ha.le
  rw [memCore hn sg hs, hre, im_F hn sg hs]
  refine ⟨by linarith, ?_, by linarith⟩
  rw [← le_GG _ _ hx (by linarith), key hn, le_GG _ _ hx h0]
  exact h1

lemma mapsFi (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (w : ℂ) (hw : w ∈ halfCore n sg) :
    Fi n hn sg w ∈ {z : ℂ | 0 ≤ sg * z.im ∧ ‖z‖ ≤ 1 - dlt n} := by
  rw [memCore hn sg hs] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  have hre : (Fi n hn sg w).re = w.re := by simp [Fi]
  have hx : w.re ^ 2 ≤ Rad n ^ 2 := by nlinarith
  have ha := aa_pos hn w.re
  have h3 : 0 ≤ (sg * w.im - gg n hn w.re) / aa n hn w.re := div_nonneg (by linarith) ha.le
  rw [memD hn sg hs, hre, im_Fi hn sg hs]
  refine ⟨h3, ?_⟩
  rw [← le_GG _ _ hx h3, ← key hn, div_mul_cancel₀ _ ha.ne', add_sub_cancel,
    le_GG _ _ hx h0]
  exact h1

lemma law_arc (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (z : ℂ)
    (hz : z ∈ {z : ℂ | 0 ≤ sg * z.im ∧ ‖z‖ ≤ 1 - dlt n}) (h : ‖z‖ = 1 - dlt n) :
    F n hn sg z = z := by
  have h0 : 0 ≤ sg * z.im := hz.1
  have hR : z.re ^ 2 + (sg * z.im) ^ 2 = Rad n ^ 2 := by
    rw [sg_sq sg _ hs, ← nsq]; exact congrArg (· ^ 2) h
  apply Complex.ext
  · simp [F]
  · simp only [F, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add,
      add_zero]
    by_cases hg : gg n hn z.re = 0
    · simp [aa, hg]
    · have hG : GG n z.re = sg * z.im := by
        unfold GG; rw [← Real.sqrt_sq h0]; congr 1; linarith
      have ht : sg * z.im ≠ 0 := by rw [← hG]; linarith [GG_gt hn z.re hg, rho_pos hn]
      have hy : z.im = sg * (sg * z.im) := (sg_mul sg z.im hs).symm
      unfold aa; rw [max_eq hn z.re hg, hG]
      generalize sg * z.im = t at hy ht
      rw [hy]; field_simp; ring

lemma law_gap (sg : ℝ) (z : ℂ) (hy : z.im = 0)
    (h : ∀ j : Fin n, (j : ℕ) ≠ 0 → modelRadius n + dlt n ≤ ‖z - modelCentre n j‖) :
    F n hn sg z = z := by
  have hg : gg n hn z.re = 0 := by
    refine le_antisymm ((gg_le_iff hn z.re 0 le_rfl).2 fun j hj => ?_) (gg_nonneg hn _)
    have := (rho_le_iff hn z j).1 (h j hj); simpa [hy] using this
  apply Complex.ext <;> simp [F, hg, hy]

lemma sep (x : ℝ) (j k : Fin n) (hjk : j ≠ k)
    (hx : (x - cr n j) ^ 2 ≤ rho n ^ 2) : rho n ^ 2 ≤ (x - cr n k) ^ 2 := by
  have hr := r_pos hn
  rw [rho_eq] at hx ⊢
  have hx' := abs_le.1 (abs_le_of_sq_le_sq hx (by positivity))
  have hne : (j : ℕ) ≠ (k : ℕ) := fun e => hjk (Fin.ext e)
  rw [cr_eq hn] at hx' ⊢
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
    have e := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * modelRadius n)
    have h1 : x - (4 * modelRadius n * (k : ℕ) - 1) ≤ -(5 / 2 * modelRadius n) := by linarith
    nlinarith
  · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    have e := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * modelRadius n)
    have h1 : 5 / 2 * modelRadius n ≤ x - (4 * modelRadius n * (k : ℕ) - 1) := by linarith
    nlinarith

lemma law_bump (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (z : ℂ) (j : Fin n) (hy : z.im = 0)
    (hj : (j : ℕ) ≠ 0) (h : ‖z - modelCentre n j‖ ≤ modelRadius n + dlt n) :
    ‖F n hn sg z - modelCentre n j‖ = modelRadius n + dlt n := by
  have hx : (z.re - cr n j) ^ 2 ≤ rho n ^ 2 := by
    have := (sq_le_sq₀ (norm_nonneg _) (rho_pos hn).le).2 h
    rw [nsq, modelCentre_eq] at this; simpa [hy] using this
  have hg : gg n hn z.re = hb n j z.re := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ => ?_)
      (Finset.le_sup' (fun k => hb n k z.re) (Finset.mem_univ j))
    by_cases hkj : k = j
    · rw [hkj]
    by_cases hk : (k : ℕ) = 0
    · simp only [hb, hk, if_true]; exact hb_nonneg _ _
    · have := sep hn z.re j k (Ne.symm hkj) hx
      simp only [hb, hk, if_false]
      rw [Real.sqrt_eq_zero'.2 (by linarith)]; exact hb_nonneg _ _
  have hg2 : gg n hn z.re ^ 2 = rho n ^ 2 - (z.re - cr n j) ^ 2 := by
    rw [hg]; simp only [hb, hj, if_false]; rw [Real.sq_sqrt (by linarith)]
  show _ = rho n
  rw [← sq_eq_sq₀ (norm_nonneg _) (rho_pos hn).le, nsq, modelCentre_eq]
  simp only [F, sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
    sub_zero, add_zero, sub_im, add_im, mul_im, zero_add, hy, zero_mul]
  rw [sg_sq sg _ hs, hg2]; ring

end Flatten

theorem flatten : Flatten := by
  intro n hn sg hs
  refine ⟨{ toFun := fun z => ⟨Flatten.F n hn sg z, Flatten.mapsF hn sg hs z z.2⟩
            invFun := fun w => ⟨Flatten.Fi n hn sg w, Flatten.mapsFi hn sg hs w w.2⟩
            left_inv := fun z => Subtype.ext (Flatten.Fi_F hn sg z)
            right_inv := fun w => Subtype.ext (Flatten.F_Fi hn sg w)
            continuous_toFun :=
              ((Flatten.F_cont hn sg).comp continuous_subtype_val).subtype_mk _
            continuous_invFun :=
              ((Flatten.Fi_cont hn sg).comp continuous_subtype_val).subtype_mk _ },
    fun z => ?_, fun z h => Flatten.law_arc hn sg hs z z.2 h,
    fun z hy h => Flatten.law_gap hn sg z hy h,
    fun z j hy hj h => Flatten.law_bump hn sg hs z j hy hj h⟩
  simp [Flatten.F]

end StandardSurfaceConstruction

end

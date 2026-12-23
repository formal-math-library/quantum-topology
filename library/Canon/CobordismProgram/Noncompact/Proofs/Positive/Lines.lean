import Canon.CobordismProgram.Noncompact.Proofs.Positive.Data
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The line of the largest value of a Hessian of the plane

A symmetric Hessian is given by its three values on the coordinate vectors.  Where it is no
multiple of the square of the norm and is positive somewhere, it is positive on its eigenline of
the larger eigenvalue, which has two charts: the slope over the second coordinate vector and the
slope over the first, inverse to each other on the overlap.  Taking from an adapted label part of
its component on this line keeps it adapted.

## Main definitions

* `CobordismProgram.Noncompact.gap`, `IsSplit`: the difference of the eigenvalues and where the
  line is defined.
* `CobordismProgram.Noncompact.slopeOverSnd`, `slopeOverFst`: the two slopes of the line.
* `CobordismProgram.Noncompact.lineComponent`: the component of a label on the line.

## Main results

* `CobordismProgram.Noncompact.isLabelled_sub_lineComponent`: adapted labels stay adapted.
* `CobordismProgram.Noncompact.isSplit_of_not_isLabelled`: where the line is defined.
-/

open Set
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Noncompact

/-- The difference of the eigenvalues of the Hessian with values `h = (H(x,x), H(x,v), H(v,v))`. -/
def gap (h : ℝ × ℝ × ℝ) : ℝ :=
  √((h.1 - h.2.2) ^ 2 + (2 * h.2.1) ^ 2)

/-- The eigenvalues differ and the larger one is positive. -/
def IsSplit (h : ℝ × ℝ × ℝ) : Prop :=
  0 < gap h ∧ 0 < h.1 + h.2.2 + gap h

/-- The slope of the line over the second coordinate vector. -/
def slopeOverSnd (h : ℝ × ℝ × ℝ) : ℝ :=
  2 * h.2.1 / (gap h - (h.1 - h.2.2))

/-- The slope of the line over the first coordinate vector. -/
def slopeOverFst (h : ℝ × ℝ × ℝ) : ℝ :=
  2 * h.2.1 / (gap h + (h.1 - h.2.2))

/-- The component on the line of a label. -/
def lineComponent (h : ℝ × ℝ × ℝ) (l : ℝ × ℝ) : ℝ × ℝ :=
  (((gap h + (h.1 - h.2.2)) * l.1 + 2 * h.2.1 * l.2) / (2 * gap h),
    (2 * h.2.1 * l.1 + (gap h - (h.1 - h.2.2)) * l.2) / (2 * gap h))

/-- The first chart of the line: it is not the first coordinate axis. -/
def sndDomain : Set (ℝ × ℝ × ℝ) :=
  {h | IsSplit h ∧ 0 < gap h - (h.1 - h.2.2)}

/-- The second chart of the line: it is not the second coordinate axis. -/
def fstDomain : Set (ℝ × ℝ × ℝ) :=
  {h | IsSplit h ∧ 0 < gap h + (h.1 - h.2.2)}

variable {h : ℝ × ℝ × ℝ}

/-- The square of the gap. -/
theorem gap_sq (h : ℝ × ℝ × ℝ) : gap h ^ 2 = (h.1 - h.2.2) ^ 2 + (2 * h.2.1) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The charts cover the line. -/
theorem mem_domain_of_isSplit (hh : IsSplit h) : h ∈ sndDomain ∨ h ∈ fstDomain := by
  rcases le_or_gt (h.1 - h.2.2) 0 with hc | hc
  · exact Or.inl ⟨hh, by linarith [hh.1]⟩
  · exact Or.inr ⟨hh, by linarith [hh.1]⟩

/-- The domains are open. -/
theorem isOpen_domains : IsOpen sndDomain ∧ IsOpen fstDomain := by
  have hg : Continuous gap := by
    unfold gap
    fun_prop
  have hs : IsOpen {h : ℝ × ℝ × ℝ | IsSplit h} :=
    (isOpen_lt continuous_const hg).inter (isOpen_lt continuous_const
      ((continuous_fst.add continuous_snd.snd).add hg))
  have hc : Continuous fun h : ℝ × ℝ × ℝ ↦ h.1 - h.2.2 := by fun_prop
  exact ⟨hs.inter (isOpen_lt continuous_const (hg.sub hc)),
    hs.inter (isOpen_lt continuous_const (hg.add hc))⟩

/-- The gap is smooth where it is not zero. -/
theorem contDiffAt_gap (hh : 0 < gap h) : ContDiffAt ℝ ∞ gap h :=
  ContDiffAt.sqrt (by fun_prop) (Real.sqrt_pos.1 hh).ne'

/-- The slopes are smooth on their domains. -/
theorem contDiffOn_slopes :
    ContDiffOn ℝ ∞ slopeOverSnd sndDomain ∧ ContDiffOn ℝ ∞ slopeOverFst fstDomain :=
  ⟨fun h hh ↦ ((ContDiffAt.div (by fun_prop) ((contDiffAt_gap hh.1.1).sub (by fun_prop))
      hh.2.ne') : ContDiffAt ℝ ∞ slopeOverSnd h).contDiffWithinAt,
    fun h hh ↦ ((ContDiffAt.div (by fun_prop) ((contDiffAt_gap hh.1.1).add (by fun_prop))
      hh.2.ne') : ContDiffAt ℝ ∞ slopeOverFst h).contDiffWithinAt⟩

/-- The component on the line is continuous in both variables. -/
theorem continuousAt_lineComponent (hh : IsSplit h) (l : ℝ × ℝ) :
    ContinuousAt (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ lineComponent z.1 z.2) (h, l) := by
  have hg : Continuous gap := by
    unfold gap
    fun_prop
  have hne : (2 : ℝ) * gap h ≠ 0 := by linarith [hh.1]
  unfold lineComponent
  refine ContinuousAt.prodMk ?_ ?_ <;>
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hne

/-- On the overlap the slopes are inverse to each other. -/
theorem slope_mul_slope (h₁ : h ∈ sndDomain) (h₂ : h ∈ fstDomain) :
    slopeOverSnd h * slopeOverFst h = 1 := by
  have ha := h₁.2.ne'
  have hb := h₂.2.ne'
  rw [slopeOverSnd, slopeOverFst]
  field_simp
  linear_combination -gap_sq h

/-- The label minus its component on the line vanishes on the line. -/
theorem labelValue_sub_lineComponent (l : ℝ × ℝ) :
    (h ∈ sndDomain → labelValue (l - lineComponent h l) (slopeOverSnd h, 1) = 0) ∧
      (h ∈ fstDomain → labelValue (l - lineComponent h l) (1, slopeOverFst h) = 0) := by
  constructor <;> intro hh <;>
  · have := hh.1.1.ne'
    have := hh.2.ne'
    simp only [labelValue, lineComponent, slopeOverSnd, slopeOverFst, Prod.fst_sub, Prod.snd_sub]
    field_simp
    first
      | linear_combination l.2 * gap_sq h
      | linear_combination l.1 * gap_sq h

variable {z : CriticalJet} (hz : ∀ v w, z.1 v w = z.1 w v)

/-- The three values of a Hessian. -/
def hessValues (J : CriticalData) : ℝ × ℝ × ℝ :=
  (J.hessXX, J.hessXV, J.hessVV)

include hz

/-- The Hessian is positive on the line. -/
theorem hessian_line_pos :
    (hessValues (ofJet z) ∈ sndDomain →
      0 < z.1 (slopeOverSnd (hessValues (ofJet z)), 1) (slopeOverSnd (hessValues (ofJet z)), 1)) ∧
    (hessValues (ofJet z) ∈ fstDomain →
      0 < z.1 (1, slopeOverFst (hessValues (ofJet z)))
        (1, slopeOverFst (hessValues (ofJet z)))) := by
  set h := hessValues (ofJet z)
  have hH : ∀ v, z.1 v v = v.1 * v.1 * h.1 + (v.1 * v.2 + v.2 * v.1) * h.2.1 + v.2 * v.2 * h.2.2 :=
    fun v ↦ ofJet_hessian_eq hz v v
  constructor <;> intro hh <;> rw [hH]
  · have hd := hh.2
    have e : slopeOverSnd h * slopeOverSnd h * h.1 + (slopeOverSnd h * 1 + 1 * slopeOverSnd h) *
        h.2.1 + 1 * 1 * h.2.2 =
        gap h * (h.1 + h.2.2 + gap h) / (gap h - (h.1 - h.2.2)) := by
      have := hd.ne'
      rw [slopeOverSnd]
      field_simp
      linear_combination -(gap h + h.2.2) * gap_sq h
    rw [e]
    exact div_pos (mul_pos hh.1.1 hh.1.2) hd
  · have hd := hh.2
    have e : 1 * 1 * h.1 + (1 * slopeOverFst h + slopeOverFst h * 1) * h.2.1 +
        slopeOverFst h * slopeOverFst h * h.2.2 =
        gap h * (h.1 + h.2.2 + gap h) / (gap h + (h.1 - h.2.2)) := by
      have := hd.ne'
      rw [slopeOverFst]
      field_simp
      linear_combination -(gap h + h.1) * gap_sq h
    rw [e]
    exact div_pos (mul_pos hh.1.1 hh.1.2) hd

omit hz in
/-- In each chart the line is an eigenline, and the component of a label on it is the orthogonal
projection. -/
theorem exists_eigenvector (hh : IsSplit h) (l : ℝ × ℝ) :
    ∃ E : ℝ × ℝ, 0 < E.1 * E.1 + E.2 * E.2 ∧
      (∀ w : ℝ × ℝ, E.1 * w.1 * h.1 + (E.1 * w.2 + E.2 * w.1) * h.2.1 + E.2 * w.2 * h.2.2 =
        (h.1 + h.2.2 + gap h) / 2 * (E.1 * w.1 + E.2 * w.2)) ∧
      lineComponent h l = (labelValue l E / (E.1 * E.1 + E.2 * E.2)) • E := by
  have hg := hh.1.ne'
  have hsq := gap_sq h
  rcases mem_domain_of_isSplit hh with hd | hd
  · refine ⟨(2 * h.2.1, gap h - (h.1 - h.2.2)), ?_, fun w ↦ ?_, ?_⟩
    · nlinarith [mul_pos hd.2 hd.2, mul_self_nonneg (2 * h.2.1)]
    · linear_combination -w.2 / 2 * hsq
    · rw [show (2 * h.2.1) * (2 * h.2.1) + (gap h - (h.1 - h.2.2)) * (gap h - (h.1 - h.2.2)) =
        2 * gap h * (gap h - (h.1 - h.2.2)) by linear_combination -hsq]
      have := hd.2.ne'
      ext <;> simp only [lineComponent, labelValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp
      linear_combination l.1 * hsq
  · refine ⟨(gap h + (h.1 - h.2.2), 2 * h.2.1), ?_, fun w ↦ ?_, ?_⟩
    · nlinarith [mul_pos hd.2 hd.2, mul_self_nonneg (2 * h.2.1)]
    · linear_combination -w.1 / 2 * hsq
    · rw [show (gap h + (h.1 - h.2.2)) * (gap h + (h.1 - h.2.2)) + (2 * h.2.1) * (2 * h.2.1) =
        2 * gap h * (gap h + (h.1 - h.2.2)) by linear_combination -hsq]
      have := hd.2.ne'
      ext <;> simp only [lineComponent, labelValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp
      linear_combination l.2 * hsq

/-- **Labels taken off the line.** Taking from an adapted label part of its component on the line
keeps it adapted. -/
theorem isLabelled_sub_lineComponent (hh : IsSplit (hessValues (ofJet z)))
    (hL : IsLabelled (ofJet z)) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsLabelled (ofJet (z.1, z.2.1, z.2.2.1,
      z.2.2.2 - θ • lineComponent (hessValues (ofJet z)) z.2.2.2)) := by
  obtain ⟨E, hn, heig, hcomp⟩ := exists_eigenvector hh z.2.2.2
  have hμ : 0 < ((hessValues (ofJet z)).1 + (hessValues (ofJet z)).2.2 +
      gap (hessValues (ofJet z))) / 2 := half_pos hh.2
  have hH : ∀ w, z.1 E w = ((hessValues (ofJet z)).1 + (hessValues (ofJet z)).2.2 +
      gap (hessValues (ofJet z))) / 2 * (E.1 * w.1 + E.2 * w.2) := fun w ↦
    (ofJet_hessian_eq hz E w).trans (heig w)
  refine isLabelled_killed hz hL (E := E) ?_ hθ fun w ↦ ?_
  · rw [hH]
    exact mul_pos hμ hn
  · rw [hH, hH, hcomp, mul_div_mul_left _ _ hμ.ne']
    simp only [labelValue, ofJet, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    field_simp
    ring

/-- Where some vector is positive and the label is not adapted, the line is defined. -/
theorem isSplit_of_not_isLabelled (hp : HasPositiveDirection (ofJet z))
    (hl : ¬ IsLabelled (ofJet z)) : IsSplit (hessValues (ofJet z)) := by
  obtain ⟨w, hw : 0 < z.1 w w⟩ := hp
  set h := hessValues (ofJet z)
  have hH : ∀ v w, z.1 v w = v.1 * w.1 * h.1 + (v.1 * w.2 + v.2 * w.1) * h.2.1 +
      v.2 * w.2 * h.2.2 := ofJet_hessian_eq hz
  rw [hH] at hw
  have hsq := gap_sq h
  refine ⟨(Real.sqrt_nonneg _).lt_of_ne' fun h0 ↦ hl ?_, ?_⟩
  · change gap h = 0 at h0
    rw [h0] at hsq
    have h₁ : h.2.1 = 0 := by nlinarith [sq_nonneg (h.1 - h.2.2), sq_nonneg h.2.1]
    have h₂ : h.1 = h.2.2 := by nlinarith [sq_nonneg (h.1 - h.2.2), sq_nonneg h.2.1]
    rw [h₁, h₂] at hw
    have h₃ : 0 < h.2.2 := by
      by_contra hn
      nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
    have hdef : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < z.1 v v := fun v hv ↦ by
      rw [hH, h₁, h₂]
      have : 0 < v.1 * v.1 + v.2 * v.2 := by
        rcases ne_or_eq v.1 0 with h' | h'
        · nlinarith [mul_self_pos.2 h']
        · have : v.2 ≠ 0 := fun h'' ↦ hv (Prod.ext h' h'')
          nlinarith [mul_self_pos.2 this]
      nlinarith
    refine ⟨fun v hv _ ↦ hdef v hv, fun v hv hk ↦ absurd (hdef v hv) ?_⟩
    exact (hk v : z.1 v v = 0).not_gt
  · by_contra hn
    have hg : 0 ≤ gap h := Real.sqrt_nonneg _
    have hd : h.2.1 ^ 2 ≤ h.1 * h.2.2 := by nlinarith
    have ha : h.1 ≤ 0 := by nlinarith [sq_nonneg h.2.1]
    rcases ha.lt_or_eq with ha | ha
    · nlinarith [sq_nonneg (h.1 * w.1 + h.2.1 * w.2), mul_neg_of_neg_of_pos ha hw,
        mul_nonneg (sub_nonneg.2 hd) (mul_self_nonneg w.2)]
    · rw [ha] at hd hw
      have h₁ : h.2.1 = 0 := by nlinarith [sq_nonneg h.2.1]
      rw [h₁] at hw
      nlinarith [mul_self_nonneg w.2]

end CobordismProgram.Noncompact

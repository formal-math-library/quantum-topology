/-
The meridians of the rounded standard handlebody.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus

/-!
# The meridians of the rounded standard handlebody

The vertical sections of the rounded standard handlebody beside its holes are discs whose rims
form a maximal cut system of the boundary surface.

## Main results

* `Canon.StandardSurface.exists_meridianDisc`: the disc filling the curve beside a hole;
* `Canon.StandardSurface.exists_arcVertex`, `Canon.StandardSurface.exists_meridianVertex`: the
  maximal cut system of these curves with their discs.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}


/-- The curve beside a hole is the rim of a disc in the rounded handlebody. -/
theorem exists_meridianDisc (hk : k < g) :
    ∃ D : ℂ → Space, ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ HandlebodyProfile.rounded g (D w)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) =
        incl (arcCurve g true hk t) := by
  set c := arcAbscissa k 0 with hc
  set m := arcMiddle g k c
  set R := arcRadius g k c
  set ρ : ℂ → ℝ := fun w => max ‖w‖ (1 / 2) with hρdef
  have hρ : ∀ w, 0 < ρ w := fun w => lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set y : ℂ → ℝ := fun w => m + R * (w.re / ρ w)
  set z : ℂ → ℝ := fun w => max 0 (2 * ‖w‖ - 1) * (w.im / ρ w) * R * √(arcStretch g k (c, y w))
  set D : ℂ → Space := fun w => !₂[c, y w, z w] with hDdef
  have hρc : Continuous ρ := by fun_prop
  have hyc : Continuous y :=
    continuous_const.add (continuous_const.mul (Complex.continuous_re.div hρc fun w => (hρ w).ne'))
  have hst : Continuous fun s : ℝ => arcStretch g k (c, s) := by
    have := collarRatio_spec.1.continuous
    unfold arcStretch holeEdge rim
    fun_prop
  have hzc : Continuous z := by
    refine (((continuous_const.max ((continuous_const.mul continuous_norm).sub
      continuous_const)).mul (Complex.continuous_im.div hρc fun w => (hρ w).ne')).mul
      continuous_const).mul (Real.continuous_sqrt.comp (hst.comp hyc))
  have hDc : Continuous D := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  refine ⟨D, hDc.continuousOn, fun w hw => ?_, fun t => ?_⟩
  · have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    set q := w.re / ρ w with hq
    have hq1 : |q| ≤ 1 := by
      rw [hq, abs_div, abs_of_pos (hρ w), div_le_one (hρ w)]
      exact (Complex.abs_re_le_norm w).trans (le_max_left _ _)
    obtain ⟨hqa, hqb⟩ := abs_le.1 hq1
    -- the point of the curve over the same ordinate
    set t := Real.arccos q / (2 * Real.pi)
    have harg : 2 * Real.pi * t = Real.arccos q := by
      have := Real.two_pi_pos.ne'
      simp only [t]
      field_simp
    set p := arcBand g k true (t, 0)
    have hpp : incl p = !₂[c, y w, R * Real.sin (Real.arccos q) * √(arcStretch g k (c, y w))] := by
      rw [incl_arcBand hk]
      simp only [arcPoint, arcPlane, sign, if_true, one_mul, harg, Real.cos_arccos hqa hqb]
      rfl
    have h0 : profile g (incl p) = incl p 2 ^ 2 := (sq_height p).symm
    have hprof : profile g (D w) = incl p 2 ^ 2 := by
      rw [← h0]
      exact profile_congr (by simp [hpp, hDdef]) (by simp [hpp, hDdef])
    rw [HandlebodyProfile.rounded, sub_nonneg, hprof, hpp]
    simp only [hDdef, Matrix.cons_val]
    simp only [z]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sin_arccos,
      Real.sq_sqrt (show 0 ≤ 1 - q ^ 2 by nlinarith [sq_abs q, abs_nonneg q]),
      mul_comm (R ^ 2) (1 - q ^ 2)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)) (sq_nonneg _)
    rcases le_or_gt ‖w‖ (1 / 2) with h | h
    · rw [max_eq_left (show 2 * ‖w‖ - 1 ≤ 0 by linarith)]
      nlinarith [sq_abs q, abs_nonneg q]
    · have hr : ρ w = ‖w‖ := max_eq_left h.le
      have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have e : (w.im / ρ w) ^ 2 = 1 - q ^ 2 := by
        rw [hq, hr]
        have : ‖w‖ ≠ 0 := by linarith [norm_nonneg w]
        field_simp
        linarith [hn]
      rw [max_eq_right (show 0 ≤ 2 * ‖w‖ - 1 by linarith), ← e]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [sq_le_one_iff₀ (by linarith)]
      linarith
  · have he : Complex.exp (2 * Real.pi * Complex.I * t) =
        Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring_nf
    have hn : ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    show D _ = incl (arcBand g k true (t, 0))
    rw [incl_arcBand hk, he]
    have hρ1 : ρ (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) = 1 := by
      simp only [ρ, hn]
      norm_num
    simp only [hDdef, y, z, hρ1, hn, div_one, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, arcPoint, arcPlane, sign, if_true, one_mul]
    norm_num
    simp only [hc, m, R]
    ring_nf
    simp

/-- The curves beside the holes form a maximal cut system of the surface of the rounded
handlebody, and they bound discs in it. -/
theorem exists_arcVertex (g : ℕ) [ConnectedSpace (Surface g)] :
    ∃ x : CutVertex g (Surface g), (∀ i, x.curve i = arcCurve g true i.isLt) ∧
      ∀ i, ∃ D : ℂ → Space, ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ HandlebodyProfile.rounded g (D w)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = incl (x.curve i t) := by
  choose a _ ha using fun i : Fin g => exists_holeCircle i.isLt
  let b : Fin g → SimpleClosedCurve (𝓡 2) (Surface g) := fun i => arcCurve g true i.isLt
  have hb : ∀ (i : Fin g) t, incl (b i t) 0 = 3 * (((i : ℕ) : ℝ) + 1) ∧ 1 ≤ incl (b i t) 1 := by
    intro i t
    obtain ⟨hy, -, -, -⟩ := arcPlane_mem i.isLt (t, 0)
    refine ⟨(arcBand_coord i.isLt true (t, 0)).1.trans (by simp [arcAbscissa, holeAbscissa]), ?_⟩
    simpa [b, arcCurve, incl_arcBand i.isLt, arcPoint, sign, holeEdge, arcAbscissa, holeAbscissa]
      using hy.1
  have ht : ∀ i : Fin g, incl (b i (1 / 2)) = !₂[3 * (((i : ℕ) : ℝ) + 1), 1, 0] := fun i => by
    show incl (arcBand g i true (1 / 2, 0)) = _
    simp [incl_arcBand i.isLt, arcPoint, arcPlane, arcMiddle, arcRadius, sign, holeEdge,
      arcAbscissa, holeAbscissa, show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
    ring
  have hgap : ∀ i j : Fin g, i ≠ j → 3 ≤ |(3 : ℝ) * ((i : ℕ) + 1) - 3 * ((j : ℕ) + 1)| := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have hdis : ∀ i j, i ≠ j → Disjoint (b i).range (b j).range := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, e⟩
    have h := congrArg (fun p => incl p 0) e
    simp only [(hb i s).1, (hb j t).1] at h
    have := hgap i j hij
    rw [h, sub_self, abs_zero] at this
    norm_num at this
  have hx : IsCutSystem b := by
    refine isCutSystem_of_meetsOnce (StandardCollar.orientation g) hdis (y := a)
      (fun i => ?_) fun i j hij => disjoint_left.2 ?_
    · obtain ⟨htr, hcard⟩ := isTransverse_and_ncard_of_circles (ha i) (hb i) (ht i)
      exact ⟨htr.symm, by rwa [inter_comm]⟩
    · rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      have h := congrArg (fun p => incl p 0) e
      simp only [(hb i s).1, ha] at h
      simp at h
      obtain ⟨h1, h2⟩ := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
      have := hgap i j hij
      rw [le_abs] at this
      rcases this with this | this <;> linarith
  have : ConnectedSpace (StandardCollar.surface g).carrier := ‹ConnectedSpace (Surface g)›
  exact ⟨⟨b, hx, hx.not_isPreconnected_compl_sdiff (S := StandardCollar.surface g)
    (hasEulerChar_surface g)⟩, fun _ => rfl, fun i => exists_meridianDisc i.isLt⟩

/-- The surface of the rounded handlebody has a maximal cut system of curves bounding discs in
the rounded handlebody. -/
theorem exists_meridianVertex (g : ℕ) [ConnectedSpace (Surface g)] :
    ∃ x : CutVertex g (Surface g), ∀ i, ∃ D : ℂ → Space, ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ HandlebodyProfile.rounded g (D w)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = incl (x.curve i t) :=
  (exists_arcVertex g).imp fun _ h => h.2

end Canon.StandardSurface

end

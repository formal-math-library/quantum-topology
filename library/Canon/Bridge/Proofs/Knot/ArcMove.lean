/-
Moves of a knot in a half-space that stand still on a given closed set of the other half-space.
-/
import Canon.Other.Proofs.Lemmas.Knot.Closure.Planar
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Closing arcs, keeping the other half-space still

The isotopies that straighten a closing arc of a knot move it inside the half-space `x ≥ 0`.
Here they are made to fix any closed set of the half-space `x < 0`, so that they carry along a
link whose other components lie there. The steps are those of
`Canon.Knot.exists_isIsotopic_planarClosure`.

## Main results

* `Canon.Knot.exists_isMovedOff_window`
* `Canon.Knot.exists_isMovedOff_planarClosure`
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon.Knot

/-- An ambient isotopy that ends at the identity on `F` carries `K` onto `K'`, parameter by
parameter. -/
def IsMovedOff (F : Set (EuclideanSpace ℝ (Fin 3))) (K K' : Knot) : Prop :=
  ∃ ψ : AmbientIsotopy, (∀ t, ψ.toFun 1 (K.curve t) = K'.curve t) ∧ ∀ x ∈ F, ψ.toFun 1 x = x

/-- Two moves that fix `F` make one. -/
theorem IsMovedOff.trans {F : Set (EuclideanSpace ℝ (Fin 3))} {K K' K'' : Knot}
    (h : IsMovedOff F K K') (h' : IsMovedOff F K' K'') : IsMovedOff F K K'' := by
  obtain ⟨φ, hφ, hφF⟩ := h
  obtain ⟨χ, hχ, hχF⟩ := h'
  refine ⟨φ.trans χ, fun t => ?_, fun x hx => ?_⟩
  · change χ.toFun 1 (φ.toFun 1 _) = _
    rw [hφ, hχ]
  · change χ.toFun 1 (φ.toFun 1 x) = x
    rw [hφF x hx, hχF x hx]

/-- Adding a vector function supported in a window of parameters is done by an ambient isotopy
that fixes a closed set, if the window never enters an open set around it. -/
theorem exists_isMovedOff_window (K : Knot) {b : ℝ} (hb : b < 1 / 2)
    {d : ℝ → EuclideanSpace ℝ (Fin 3)} (hs : ContDiff ℝ ∞ d) (hd : ∀ t, b ≤ |t| → d t = 0)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ b → deriv K.curve t + u • deriv d t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s| < b → |t| ≤ 1 / 2 →
      K.curve s + u • d s = K.curve t + u • d t → s = t)
    {F U : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U)
    (hout : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| < b → K.curve t + u • d t ∉ U) :
    ∃ K' : Knot, IsMovedOff F K K' ∧ ∀ t, |t| ≤ 1 / 2 → K'.curve t = K.curve t + d t := by
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => K.curve t + u • periodize d t with hH
  have hHs : ContDiff ℝ ∞ (uncurry H) :=
    (K.contDiff_curve.comp contDiff_snd).add
      (contDiff_fst.smul ((periodize.contDiff hb hs hd).comp contDiff_snd))
  have hper : ∀ u, Periodic (H u) 1 := fun u t => by
    simp only [hH, K.periodic_curve t, periodize.periodic t]
  have hHd : ∀ u t, |t| ≤ 1 / 2 → H u t = K.curve t + u • d t := fun u t ht => by
    simp only [hH, periodize.eq_of_abs_le hb hd ht]
  have hred : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)), Periodic γ 1 → ∀ t, γ (t - round t) = γ t :=
    fun γ hγ t => by simpa using (hγ.int_mul (round t)).sub_eq t
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∃ J : Knot, J.curve = H u := fun u hu => by
    have hdd : ∀ t, deriv (fun s => u • d s) t = u • deriv d t := fun t =>
      ((hs.differentiable (by simp) t).hasDerivAt.const_smul u).deriv
    have hmul : ∀ v ∈ Icc (0 : ℝ) 1, v * u ∈ Icc (0 : ℝ) 1 := fun v hv =>
      ⟨mul_nonneg hv.1 hu.1, mul_le_one₀ hv.2 hu.1 hu.2⟩
    obtain ⟨J, -, hJ⟩ := K.exists_isIsotopic_window (d := fun s => u • d s) hb
      (hs.const_smul u) (fun t ht => by simp [hd t ht])
      (fun v hv t ht => by rw [hdd, smul_smul]; exact hreg _ (hmul v hv) t ht)
      (fun v hv s t hs' ht e => hinj _ (hmul v hv) s t hs' ht (by simpa [smul_smul] using e))
    refine ⟨J, funext fun t => ?_⟩
    rw [← hred _ J.periodic_curve t, ← hred _ (hper u) t, hJ _ (abs_sub_round t),
      hHd _ _ (abs_sub_round t)]
  obtain ⟨K', hK'⟩ := hmem 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨ψ, hψ, hψF⟩ := Link.exists_ambientIsotopy_of_family_fixing (H := fun _ : Fin 1 => H)
    (fun _ => hHs) (a := 0) (b := 1)
    (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      obtain ⟨J, hJ⟩ := hmem u hu
      exact ⟨J.1, finCongr (J.2 : J.1.numComponents = 1).symm, fun i => by
        rw [curve_apply, hJ]⟩)
    hF hU hFU (fun _ u hu t ht v => by
      rw [uIcc_of_le zero_le_one] at hu
      rw [← hred _ (hper u) t, hHd _ _ (abs_sub_round t)] at ht
      have h0 : d (t - round t) = 0 := by
        rcases lt_or_ge |t - round t| b with h | h
        · exact absurd ht (hout u hu _ h)
        · exact hd _ h
      simp [hH, periodize, h0])
  refine ⟨K', ⟨ψ, fun t => ?_, hψF⟩, fun t ht => ?_⟩
  · have := hψ 0 t
    simp only [hH, zero_smul, add_zero] at this
    rw [this, hK']
  · rw [hK', hHd 1 t ht, one_smul]

/-- Replacing one coordinate on the arc `|t| ≤ 1/4` by a function that agrees with it near the
ends moves the knot, if the arc stays in `x ≥ 0` and stays regular and simple all along
the linear interpolation, and an ambient isotopy that does so fixes a given closed set in
`x < 0`. -/
theorem exists_isMovedOff_coord (K : Knot) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (j : Fin 3)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hband : ∀ t, 1 / 4 - ε ≤ |t| → |t| ≤ 1 / 4 → f t = K.curve t j)
    (hleft : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → K.curve t 0 < 0)
    (hright : ∀ t, |t| ≤ 1 / 4 → 0 ≤ K.curve t 0)
    (hfx : j = 0 → ∀ t, |t| ≤ 1 / 4 → 0 ≤ f t)
    (hreg : ∀ t, |t| ≤ 1 / 4 →
      (∃ k, k ≠ j ∧ deriv K.curve t k ≠ 0) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * deriv K.curve t j + u * deriv f t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s| ≤ 1 / 4 → |t| ≤ 1 / 4 →
      (∀ k, k ≠ j → K.curve s k = K.curve t k) →
      (1 - u) * K.curve s j + u * f s = (1 - u) * K.curve t j + u * f t → s = t)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F) (hF0 : ∀ x ∈ F, x 0 < 0) :
    ∃ K' : Knot, IsMovedOff F K K' ∧
      (∀ t, |t| ≤ 1 / 4 → K'.curve t j = f t ∧ ∀ k, k ≠ j → K'.curve t k = K.curve t k) ∧
      ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 2 → K'.curve t = K.curve t := by
  set ν := plateau (1 / 4 - ε) (1 / 4)
  set g : ℝ → ℝ := fun t => ν t * (f t - K.curve t j) with hg
  set d : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => g t • EuclideanSpace.single j (1 : ℝ) with hd
  have hgd : ContDiff ℝ ∞ g :=
    (contDiff_plateau _ _).mul (hf.sub (K.contDiff_curve_apply j))
  have hds : ContDiff ℝ ∞ d := hgd.smul contDiff_const
  have hd0 : ∀ t, 1 / 4 ≤ |t| → d t = 0 := fun t ht => by
    simp only [hd, hg, ν, plateau_eq_zero (by linarith : (0 : ℝ) ≤ 1 / 4 - ε) (by linarith) ht,
      zero_mul, zero_smul]
  have hgin : ∀ t, |t| ≤ 1 / 4 → g t = f t - K.curve t j := fun t ht => by
    rcases le_or_gt |t| (1 / 4 - ε) with h | h
    · simp only [hg, ν,
        plateau_eq_one (a := 1 / 4 - ε) (b := 1 / 4) (by linarith) (by linarith) h, one_mul]
    · simp only [hg, hband t h.le ht, sub_self, mul_zero]
  have hP : ∀ t, |t| ≤ 1 / 4 → ∀ u : ℝ,
      (K.curve t + u • d t) j = (1 - u) * K.curve t j + u * f t := fun t ht u => by
    simp [hd, hgin t ht]; ring
  have hPk : ∀ t k, k ≠ j → ∀ u : ℝ, (K.curve t + u • d t) k = K.curve t k := fun t k hk u => by
    simp [hd, hk]
  have hPx : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 / 4 → 0 ≤ (K.curve t + u • d t) 0 := by
    intro u hu t ht
    rcases eq_or_ne (0 : Fin 3) j with rfl | h
    · rw [hP t ht]
      have := hfx rfl t ht
      have := hright t ht
      nlinarith [hu.1, hu.2, sub_nonneg.2 hu.2]
    · rw [hPk t 0 h]; exact hright t ht
  -- regularity of the interpolated curves
  have hR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 / 4 → deriv K.curve t + u • deriv d t ≠ 0 := by
    intro u hu t ht e
    have hdd : deriv d t = deriv g t • EuclideanSpace.single j (1 : ℝ) :=
      ((hgd.differentiable (by simp) t).hasDerivAt.smul_const _).deriv
    rcases hreg t ht with ⟨k, hk, hne⟩ | hne
    · exact hne (by simpa [hdd, hk] using congrArg (· k) e)
    · have hgt : deriv g t = deriv f t - deriv K.curve t j := by
        have hf' := (hf.differentiable (by simp) t).hasDerivAt
        have hfg := hf'.sub (K.hasDerivAt_curve_apply t j)
        rcases ht.lt_or_eq with h | h
        · have he : g =ᶠ[𝓝 t] fun s => f s - K.curve s j := by
            filter_upwards [continuous_abs.continuousAt.eventually_lt_const h] with s hs
            exact hgin s hs.le
          rw [he.deriv_eq]; exact hfg.deriv
        · -- at an end both sides are the derivatives from inside
          have hu : UniqueDiffWithinAt ℝ (Icc (-(1 / 4) : ℝ) (1 / 4)) t :=
            uniqueDiffOn_Icc (by norm_num) t (abs_le.1 ht)
          exact hu.eq_deriv (Icc (-(1 / 4) : ℝ) (1 / 4))
            (hgd.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
            (hfg.hasDerivWithinAt.congr (fun s hs => hgin s (abs_le.2 hs)) (hgin t ht))
      have := congrArg (· j) e
      simp [hdd, hgt] at this
      exact hne u hu (by linarith)
  -- simplicity of the interpolated curves
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s| < 1 / 4 → |t| ≤ 1 / 2 →
      K.curve s + u • d s = K.curve t + u • d t → s = t := by
    intro u hu s t hs ht e
    rcases le_or_gt |t| (1 / 4) with h | h
    · exact hinj u hu s t hs.le h
        (fun k hk => by simpa [hPk s k hk, hPk t k hk] using congrArg (· k) e)
        (by simpa [hP s hs.le, hP t h] using congrArg (· j) e)
    · have h0 := congrArg (· 0) e
      rw [hd0 t h.le] at h0
      simp only [smul_zero, add_zero] at h0
      linarith [hPx u hu s hs.le, hleft t h ht]
  obtain ⟨K', hK', hK'c⟩ :=
    K.exists_isMovedOff_window (b := 1 / 4) (by norm_num) hds hd0 hR hI hF
      (isOpen_lt (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)) continuous_const) hF0
      (fun u hu t ht => not_lt.2 (hPx u hu t ht.le))
  refine ⟨K', hK', fun t ht => ⟨?_, fun k hk => ?_⟩, fun t ht ht' => ?_⟩
  · rw [hK'c t (by linarith)]
    simpa using hP t ht 1
  · rw [hK'c t (by linarith)]
    simpa using hPk t k hk 1
  · rw [hK'c t ht', hd0 t ht, add_zero]

/-- A knot that follows the circle near `t = ±1/4`, stays in `x < 0` for `1/4 < |t| ≤ 1/2` and has
embedded projection to the `xy`-plane and `x ≥ 0` for `|t| ≤ 1/4`, is moved to the knot that
follows the circle for `|t| ≤ 1/4` and itself elsewhere, fixing a given closed set in
`x < 0`. -/
theorem exists_isMovedOff_planarClosure (K : Knot) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hC : ∀ t, |(|t| - 1 / 4)| ≤ δ → K.curve t = unknot.curve t)
    (hleft : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → K.curve t 0 < 0)
    (hright : ∀ t, |t| ≤ 1 / 4 → 0 ≤ K.curve t 0)
    (hinj : ∀ s t, |s| ≤ 1 / 4 → |t| ≤ 1 / 4 → K.curve s 0 = K.curve t 0 →
      K.curve s 1 = K.curve t 1 → s = t)
    (hreg : ∀ t, |t| ≤ 1 / 4 → deriv K.curve t 0 ≠ 0 ∨ deriv K.curve t 1 ≠ 0)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F) (hF0 : ∀ x ∈ F, x 0 < 0) :
    ∃ K' : Knot, IsMovedOff F K K' ∧
      (∀ t, |t| ≤ 1 / 4 → K'.curve t = unknot.curve t) ∧
      ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 2 → K'.curve t = K.curve t := by
  -- the projection of the middle of the arc keeps away from the two ends
  set g : ℝ → ℝ := fun t => |K.curve t 0| + |(|K.curve t 1| - 1)| with hg
  have hgc : Continuous g :=
    ((K.contDiff_curve_apply 0).continuous.abs).add
      (((K.contDiff_curve_apply 1).continuous.abs.sub continuous_const).abs)
  have hend : ∀ t, |t| = 1 / 4 → K.curve t 0 = 0 ∧ |K.curve t 1| = 1 := fun t ht => by
    have h1 : 2 * π * (1 / 4) = π / 2 := by ring
    rw [hC t (by rw [ht, sub_self, abs_zero]; exact hδ.le), unknot_curve]
    rcases abs_choice t with h | h <;> rw [ht] at h
    · rw [show t = 1 / 4 by linarith, h1]; simp
    · rw [show t = -(1 / 4) by linarith, show 2 * π * -(1 / 4) = -(π / 2) by ring]; simp
  obtain ⟨r, hr, hrm⟩ : ∃ r, 0 < r ∧ ∀ t, |t| ≤ 1 / 4 - δ → r ≤ g t := by
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith : -(1 / 4 - δ) ≤ 1 / 4 - δ)) hgc.continuousOn
    refine ⟨g m, ?_, fun t ht => hmin (abs_le.1 ht)⟩
    have hg0 : 0 ≤ g m := add_nonneg (abs_nonneg _) (abs_nonneg _)
    refine hg0.lt_of_ne fun h => ?_
    have hm' : |m| ≤ 1 / 4 - δ := abs_le.2 hm
    simp only [hg] at h
    have hx : K.curve m 0 = 0 := by
      rw [← abs_eq_zero]
      linarith [abs_nonneg (K.curve m 0), abs_nonneg (|K.curve m 1| - 1)]
    have hy : |K.curve m 1| = 1 := by
      have : |(|K.curve m 1| - 1)| = 0 := by
        linarith [abs_nonneg (K.curve m 0), abs_nonneg (|K.curve m 1| - 1)]
      linarith [abs_eq_zero.1 this]
    obtain ⟨hp0, hp1⟩ := hend (1 / 4) (abs_of_pos (by norm_num))
    obtain ⟨hq0, hq1⟩ := hend (-(1 / 4)) (by rw [abs_neg]; exact abs_of_pos (by norm_num))
    have hpy : K.curve (1 / 4) 1 = 1 := by
      rw [hC _ (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; simpa using hδ.le),
        unknot_curve]
      rw [show 2 * π * (1 / 4) = π / 2 by ring]; simp
    have hqy : K.curve (-(1 / 4)) 1 = -1 := by
      rw [hC _ (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; simpa using hδ.le),
        unknot_curve]
      rw [show 2 * π * -(1 / 4) = -(π / 2) by ring]; simp
    rcases (abs_eq zero_le_one).1 hy with h1 | h1
    · have := hinj m (1 / 4) (by linarith) (by norm_num) (hx.trans hp0.symm) (h1.trans hpy.symm)
      rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hm'
      linarith
    · have := hinj m (-(1 / 4)) (by linarith) (by norm_num) (hx.trans hq0.symm)
        (h1.trans hqy.symm)
      rw [this, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hm'
      linarith
  set ε := min δ (r / (5 * π)) with hεd
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεr : 4 * π * ε < r := by
    have : ε * (5 * π) ≤ r := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [pi_pos]
  have hCband : ∀ t, 1 / 4 - δ ≤ |t| → |t| ≤ 1 / 4 → K.curve t = unknot.curve t := fun t h h' =>
    hC t (abs_le.2 ⟨by linarith, by linarith⟩)
  -- the circle near its points on `x = 0`
  have hCx : ∀ t, |t| ≤ 1 / 4 → 0 ≤ unknot.curve t 0 := fun t ht => by
    rw [unknot_curve]
    simp only [Matrix.cons_val_zero]
    have := abs_le.1 ht
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hCmono : ∀ s t, 1 / 4 - ε ≤ |s| → |s| ≤ 1 / 4 → |t| < 1 / 4 - ε →
      unknot.curve s 0 < unknot.curve t 0 := fun s t h1 h2 h3 => by
    have e : ∀ x : ℝ, cos (2 * π * x) = cos (2 * π * |x|) := fun x => by
      rw [← cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    simp only [unknot_curve, PiLp.toLp_apply, Matrix.cons_val_zero]
    rw [e s, e t]
    refine cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith [pi_pos]
    · nlinarith [pi_pos]
  have hCband0 : ∀ s, 1 / 4 - ε ≤ |s| → |s| ≤ 1 / 4 →
      unknot.curve s 0 ≤ 2 * π * ε ∧ |(|unknot.curve s 1| - 1)| ≤ 2 * π * ε := fun s h1 h2 => by
    have hs : ∀ x : ℝ, |x - π / 2| ≤ 2 * π * ε → cos x ≤ 2 * π * ε ∧
        |(|sin x| - 1)| ≤ 2 * π * ε := fun x hx => by
      constructor
      · calc cos x = cos x - cos (π / 2) := by simp
          _ ≤ |cos x - cos (π / 2)| := le_abs_self _
          _ ≤ |x - π / 2| := abs_cos_sub_cos_le _ _
          _ ≤ _ := hx
      · calc |(|sin x| - 1)| = |(|sin x| - |sin (π / 2)|)| := by simp
          _ ≤ |sin x - sin (π / 2)| := abs_abs_sub_abs_le_abs_sub _ _
          _ ≤ |x - π / 2| := abs_sin_sub_sin_le _ _
          _ ≤ _ := hx
    obtain ⟨hc, hsn⟩ := hs (2 * π * |s|) (by
      rw [abs_le]; constructor <;> nlinarith [pi_pos])
    simp only [unknot_curve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases abs_choice s with h | h <;> rw [h] at hc hsn
    · exact ⟨hc, hsn⟩
    · simp only [mul_neg, cos_neg, sin_neg, abs_neg] at hc hsn
      exact ⟨hc, hsn⟩
  -- the height: zero at the ends and increasing along the middle
  set μ := plateau (1 / 4 - ε) (1 / 4 - ε / 2)
  set w : ℝ → ℝ := fun t => (2 + t) * μ t with hw
  have hws : ContDiff ℝ ∞ w := (contDiff_const.add contDiff_id).mul (contDiff_plateau _ _)
  have hwmid : ∀ t, |t| ≤ 1 / 4 - ε → w t = 2 + t := fun t ht => by
    simp only [hw, μ,
      plateau_eq_one (a := 1 / 4 - ε) (b := 1 / 4 - ε / 2) (by linarith) (by linarith) ht, mul_one]
  have hwd : ∀ t, |t| < 1 / 4 - ε → deriv w t = 1 := fun t ht => by
    have he : w =ᶠ[𝓝 t] fun s => 2 + s := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const ht] with s hs
      exact hwmid s hs.le
    rw [he.deriv_eq]; simp
  have hsplit : ∀ t : ℝ, |t| ≤ 1 / 4 → |t| < 1 / 4 - ε ∨ 1 / 4 - ε ≤ |t| ∧ |t| ≤ 1 / 4 :=
    fun t ht => (lt_or_ge |t| (1 / 4 - ε)).imp id fun h => ⟨h, ht⟩
  have hCinj : ∀ s t, |s| ≤ 1 / 4 → |t| ≤ 1 / 4 →
      (∀ k, k ≠ 2 → unknot.curve s k = unknot.curve t k) → s = t := fun s t hs ht h => by
    have e : unknot.curve s = unknot.curve t := by
      ext k
      fin_cases k
      · exact h 0 (by decide)
      · exact h 1 (by decide)
      · simp [unknot_curve]
    obtain ⟨-, k, hk⟩ := unknot.1.eq_imp _ _ s t e
    have := abs_le.1 hs
    have := abs_le.1 ht
    have hk0 : k = 0 := by
      have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at h1 h2
      omega
    rw [hk, hk0]; simp
  have hbandreg : ∀ t, 1 / 4 - ε ≤ |t| → |t| ≤ 1 / 4 →
      deriv unknot.curve t 0 ≠ 0 ∨ deriv unknot.curve t 1 ≠ 0 := fun t _ _ => by
    by_contra! h
    refine unknot.deriv_curve_ne_zero t ?_
    ext k
    fin_cases k
    · simpa using h.1
    · simpa using h.2
    · rw [← deriv_coord]; simp [unknot_curve]
  -- first move: the height
  obtain ⟨K₁, hK₁, hK₁in, hK₁out⟩ := K.exists_isMovedOff_coord (hF := hF) (hF0 := hF0)
    (ε := ε / 2) (by linarith)
    (by linarith) 2 hws (fun t h h' => by
      rw [hCband t (by linarith) h', unknot_curve]
      simp only [hw, μ, plateau_eq_zero (a := 1 / 4 - ε) (b := 1 / 4 - ε / 2) (by linarith)
        (by linarith) (show 1 / 4 - ε / 2 ≤ |t| by linarith), mul_zero]
      simp)
    hleft hright (fun h => absurd h (by decide))
    (fun t ht => Or.inl <| (hreg t ht).elim (fun h => ⟨0, by decide, h⟩) fun h => ⟨1, by decide, h⟩)
    (fun u _ s t hs ht h _ => hinj s t hs ht (h 0 (by decide)) (h 1 (by decide)))
  have h10 : ∀ t, |t| ≤ 1 / 4 → K₁.curve t 0 = K.curve t 0 := fun t ht =>
    (hK₁in t ht).2 0 (by decide)
  have h11 : ∀ t, |t| ≤ 1 / 4 → K₁.curve t 1 = K.curve t 1 := fun t ht =>
    (hK₁in t ht).2 1 (by decide)
  -- velocities are read from inside the closed arc
  have hin : ∀ {F G : ℝ → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      ∀ {a b : ℝ}, a < b → (∀ t ∈ Icc a b, F t = G t) →
      ∀ t ∈ Icc a b, deriv F t = deriv G t := by
    intro F G hF hG a b hab h t ht
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv (Icc a b)
      (hF.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
      ((hG.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr h (h t ht))
  have hbandd : ∀ (J : Knot) (k : Fin 3),
      (∀ t, 1 / 4 - ε ≤ |t| → |t| ≤ 1 / 4 → J.curve t k = unknot.curve t k) →
      ∀ t, 1 / 4 - ε ≤ |t| → |t| ≤ 1 / 4 → deriv J.curve t k = deriv unknot.curve t k := by
    intro J k h t h1 h2
    simp only [← deriv_coord]
    rcases abs_choice t with e | e <;> rw [e] at h1 h2
    · refine hin (J.contDiff_curve_apply k) (unknot.contDiff_curve_apply k)
        (by linarith : 1 / 4 - ε < 1 / 4) (fun s hs => h s ?_ ?_) t ⟨h1, h2⟩ <;>
      rw [abs_of_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ s)] <;> linarith [hs.1, hs.2]
    · refine hin (J.contDiff_curve_apply k) (unknot.contDiff_curve_apply k)
        (by linarith : -(1 / 4) < -(1 / 4 - ε)) (fun s hs => h s ?_ ?_) t
        ⟨by linarith, by linarith⟩ <;>
      rw [abs_of_nonpos (by linarith [hs.2] : s ≤ 0)] <;> linarith [hs.1, hs.2]
  have hmidd : ∀ (J : Knot), (∀ t, |t| ≤ 1 / 4 → J.curve t 2 = w t) →
      ∀ t, |t| < 1 / 4 - ε → deriv J.curve t 2 ≠ 0 := fun J h t ht => by
    rw [← deriv_coord, hin (J.contDiff_curve_apply 2) hws (by norm_num : -(1 / 4 : ℝ) < 1 / 4)
      (fun s hs => h s (abs_le.2 hs)) t (abs_le.1 (by linarith)), hwd t ht]
    norm_num
  -- second move: the first coordinate
  obtain ⟨K₂, hK₂, hK₂in, hK₂out⟩ := K₁.exists_isMovedOff_coord (hF := hF) (hF0 := hF0)
    hε (by linarith) 0
    (unknot.contDiff_curve_apply 0) (fun t h h' => by
      rw [h10 t h', hCband t (by linarith) h'])
    (fun t h h' => by rw [hK₁out t h.le h']; exact hleft t h h')
    (fun t ht => by rw [h10 t ht]; exact hright t ht) (fun _ t ht => hCx t ht)
    (fun t ht => by
      rcases hsplit t ht with h | ⟨h, h'⟩
      · exact Or.inl ⟨2, by decide, hmidd K₁ (fun t ht => (hK₁in t ht).1) t h⟩
      · rcases hbandreg t h h' with hb | hb
        · refine Or.inr fun u _ => ?_
          rw [hbandd K₁ 0 (fun s h1 h2 => by rw [h10 s h2, hCband s (by linarith) h2]) t h h',
            deriv_coord]
          rwa [← add_mul, sub_add_cancel, one_mul]
        · refine Or.inl ⟨1, by decide, ?_⟩
          rwa [hbandd K₁ 1 (fun s h1 h2 => by rw [h11 s h2, hCband s (by linarith) h2]) t h h'])
    (fun u hu s t hs ht h e => by
      have hy : K.curve s 1 = K.curve t 1 := by
        rw [← h11 s hs, ← h11 t ht]; exact h 1 (by decide)
      rw [h10 s hs, h10 t ht] at e
      -- a point of the middle against a point near an end
      have mix : ∀ a b, 1 / 4 - ε ≤ |a| → |a| ≤ 1 / 4 → |b| < 1 / 4 - ε →
          K.curve a 1 = K.curve b 1 →
          (1 - u) * K.curve a 0 + u * unknot.curve a 0 =
            (1 - u) * K.curve b 0 + u * unknot.curve b 0 → False := by
        intro a b ha1 ha2 hb hy he
        have hlt := hCmono a b ha1 ha2 hb
        rw [hCband a (by linarith) ha2] at he hy
        rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · linarith
        have hbx : K.curve b 0 ≤ unknot.curve a 0 := by nlinarith [hu.1]
        rcases le_or_gt |b| (1 / 4 - δ) with hbδ | hbδ
        · have hh := hrm b hbδ
          obtain ⟨h1, h2⟩ := hCband0 a ha1 ha2
          simp only [hg, ← hy] at hh
          rw [abs_of_nonneg (hright b (by linarith))] at hh
          linarith
        · rw [hCband b hbδ.le (by linarith)] at hbx
          linarith
      rcases hsplit s hs with h1 | ⟨h1, h1'⟩ <;> rcases hsplit t ht with h2 | ⟨h2, h2'⟩
      · have hz := h 2 (by decide)
        rw [(hK₁in s hs).1, (hK₁in t ht).1, hwmid s h1.le, hwmid t h2.le] at hz
        linarith
      · exact (mix t s h2 h2' h1 hy.symm e.symm).elim
      · exact (mix s t h1 h1' h2 hy e).elim
      · rw [hCband s (by linarith) h1', hCband t (by linarith) h2'] at e hy
        refine hCinj s t hs ht fun k hk => ?_
        fin_cases k
        · exact (by linear_combination e : unknot.curve s 0 = unknot.curve t 0)
        · exact hy
        · exact absurd rfl hk)
  have h20 : ∀ t, |t| ≤ 1 / 4 → K₂.curve t 0 = unknot.curve t 0 := fun t ht => (hK₂in t ht).1
  have h21 : ∀ t, |t| ≤ 1 / 4 → K₂.curve t 1 = K.curve t 1 := fun t ht => by
    rw [(hK₂in t ht).2 1 (by decide), h11 t ht]
  have h22 : ∀ t, |t| ≤ 1 / 4 → K₂.curve t 2 = w t := fun t ht => by
    rw [(hK₂in t ht).2 2 (by decide), (hK₁in t ht).1]
  have hout2 : ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 2 → K₂.curve t = K.curve t := fun t h h' => by
    rw [hK₂out t h h', hK₁out t h h']
  -- third move: the second coordinate
  obtain ⟨K₃, hK₃, hK₃in, hK₃out⟩ := K₂.exists_isMovedOff_coord (hF := hF) (hF0 := hF0)
    hε (by linarith) 1
    (unknot.contDiff_curve_apply 1) (fun t h h' => by
      rw [h21 t h', hCband t (by linarith) h'])
    (fun t h h' => by rw [hout2 t h.le h']; exact hleft t h h')
    (fun t ht => by rw [h20 t ht]; exact hCx t ht) (fun h => absurd h (by decide))
    (fun t ht => by
      rcases hsplit t ht with h | ⟨h, h'⟩
      · exact Or.inl ⟨2, by decide, hmidd K₂ h22 t h⟩
      · rcases hbandreg t h h' with hb | hb
        · refine Or.inl ⟨0, by decide, ?_⟩
          rwa [hbandd K₂ 0 (fun s _ h2 => h20 s h2) t h h']
        · refine Or.inr fun u _ => ?_
          rw [hbandd K₂ 1 (fun s h1 h2 => by rw [h21 s h2, hCband s (by linarith) h2]) t h h',
            deriv_coord]
          rwa [← add_mul, sub_add_cancel, one_mul])
    (fun u hu s t hs ht h e => by
      have hx : unknot.curve s 0 = unknot.curve t 0 := by
        rw [← h20 s hs, ← h20 t ht]; exact h 0 (by decide)
      rcases hsplit s hs with h1 | ⟨h1, h1'⟩ <;> rcases hsplit t ht with h2 | ⟨h2, h2'⟩
      · have hz := h 2 (by decide)
        rw [h22 s hs, h22 t ht, hwmid s h1.le, hwmid t h2.le] at hz
        linarith
      · exact absurd hx (hCmono t s h2 h2' h1).ne'
      · exact absurd hx (hCmono s t h1 h1' h2).ne
      · rw [h21 s hs, h21 t ht, hCband s (by linarith) h1', hCband t (by linarith) h2'] at e
        refine hCinj s t hs ht fun k hk => ?_
        fin_cases k
        · exact hx
        · exact (by linear_combination e : unknot.curve s 1 = unknot.curve t 1)
        · exact absurd rfl hk)
  have hK₃xy : ∀ t, |t| ≤ 1 / 4 → ∀ k, k ≠ 2 → K₃.curve t k = unknot.curve t k :=
    fun t ht k hk => by
      fin_cases k
      · exact ((hK₃in t ht).2 0 (by decide)).trans (h20 t ht)
      · exact (hK₃in t ht).1
      · exact absurd rfl hk
  have hout3 : ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 2 → K₃.curve t = K.curve t := fun t h h' => by
    rw [hK₃out t h h', hout2 t h h']
  -- last move: the height back to zero
  obtain ⟨K₄, hK₄, hK₄in, hK₄out⟩ := K₃.exists_isMovedOff_coord (hF := hF) (hF0 := hF0)
    (ε := ε / 2) (by linarith)
    (by linarith) 2 (unknot.contDiff_curve_apply 2) (fun t h h' => by
      rw [(hK₃in t h').2 2 (by decide), h22 t h', unknot_curve]
      simp only [hw, μ, plateau_eq_zero (a := 1 / 4 - ε) (b := 1 / 4 - ε / 2) (by linarith)
        (by linarith) (show 1 / 4 - ε / 2 ≤ |t| by linarith), mul_zero]
      simp)
    (fun t h h' => by rw [hout3 t h.le h']; exact hleft t h h')
    (fun t ht => by rw [hK₃xy t ht 0 (by decide)]; exact hCx t ht)
    (fun h => absurd h (by decide))
    (fun t ht => Or.inl <| by
      have hc : ∀ k, k ≠ 2 → deriv K₃.curve t k = deriv unknot.curve t k := fun k hk => by
        simp only [← deriv_coord]
        exact hin (K₃.contDiff_curve_apply k) (unknot.contDiff_curve_apply k)
          (by norm_num : -(1 / 4 : ℝ) < 1 / 4) (fun s hs => hK₃xy s (abs_le.2 hs) k hk) t
          (abs_le.1 ht)
      by_contra! h
      refine unknot.deriv_curve_ne_zero t ?_
      ext k
      fin_cases k
      · simpa using (hc 0 (by decide)).symm.trans (h 0 (by decide))
      · simpa using (hc 1 (by decide)).symm.trans (h 1 (by decide))
      · rw [← deriv_coord]; simp [unknot_curve])
    (fun u _ s t hs ht h _ => hCinj s t hs ht fun k hk => by
      rw [← hK₃xy s hs k hk, ← hK₃xy t ht k hk]; exact h k hk)
  refine ⟨K₄, ((hK₁.trans hK₂).trans hK₃).trans hK₄, fun t ht => ?_, fun t h h' => ?_⟩
  · ext k
    rcases eq_or_ne k 2 with rfl | hk
    · exact (hK₄in t ht).1
    · exact ((hK₄in t ht).2 k hk).trans (hK₃xy t ht k hk)
  · rw [hK₄out t h h', hout3 t h h']

end Canon.Knot

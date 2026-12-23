/-
A complex gauge on the strip of a rectangle that straightens four paths of totally real subspaces.
-/
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.EndAngles
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedGauge
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAtlas
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndCoord
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct

/-!
# The gauge of a Cauchy-Riemann operator on the strip of a rectangle

A rotation in the abscissa at `(0, h)`, cut off near it, joins the two parts of the left edge
above the origin into one path, constant near `(0, h)`.  The gauge of the strip without the origin
for it, held constant near `(0, h)` and changed there by a real change of basis, gives a gauge on
the strip of the rectangle that is a fixed basis times rotations in each of the four ends.

## Main definitions

* `FloerAnalysis.middleTime`: the middle part of the left edge read by the whole line.

## Main results

* `FloerAnalysis.exists_rectangle_gauge`: the gauge, with the sum of the floors of the speeds.
-/

open Set Filter Matrix HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Gauge Punctured

variable {d : ℕ} {h : ℝ}

/-- The middle part of the left edge, read by the whole line. -/
def middleTime (h s : ℝ) : ℝ :=
  h * Real.exp s / (1 + Real.exp s)

/-- It lies in `(0, h)`, is undone by a logarithm and tends to the two ends. -/
theorem middleTime_spec (hh : 0 < h) :
    (∀ s, middleTime h s ∈ Ioo 0 h) ∧
      (∀ t ∈ Ioo (0 : ℝ) h, middleTime h (Real.log (t / (h - t))) = t) ∧
      Continuous (middleTime h) ∧ Tendsto (middleTime h) atBot (𝓝 0) ∧
      Tendsto (middleTime h) atTop (𝓝 h) ∧ ∀ s, h - middleTime h (-s) < h * Real.exp s := by
  have hd : ∀ s : ℝ, 0 < 1 + Real.exp s := fun s => add_pos zero_lt_one (Real.exp_pos s)
  refine ⟨fun s => ⟨div_pos (mul_pos hh (Real.exp_pos s)) (hd s), ?_⟩, fun t ht => ?_,
    (continuous_const.mul Real.continuous_exp).div (continuous_const.add Real.continuous_exp)
      fun s => (hd s).ne', ?_, ?_, fun s => ?_⟩
  · rw [middleTime, div_lt_iff₀ (hd s)]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) hh
  · obtain ⟨ht0, hth⟩ := ht
    have h2 : h - t ≠ 0 := (sub_pos.2 hth).ne'
    rw [middleTime, Real.exp_log (div_pos ht0 (sub_pos.2 hth))]
    field_simp
    ring
  · have h1 := (Real.tendsto_exp_atBot.const_mul h).div
      (Real.tendsto_exp_atBot.const_add 1) (by norm_num)
    simp only [mul_zero, zero_div] at h1
    exact h1
  · have h1 : Tendsto (fun s => h / (Real.exp (-s) + 1)) atTop (𝓝 h) := by
      have := (tendsto_const_nhds (x := h)).div
        ((Real.tendsto_exp_neg_atTop_nhds_zero).add_const 1) (by norm_num)
      simp only [zero_add, div_one] at this
      exact this
    refine h1.congr fun s => ?_
    rw [middleTime, Real.exp_neg]
    have := Real.exp_pos s
    field_simp
  · have hs := Real.exp_pos s
    have hd' : 0 < Real.exp s + 1 := add_pos hs zero_lt_one
    rw [middleTime, Real.exp_neg]
    field_simp
    nlinarith [mul_pos hs hs, mul_pos hh hs]

/-- Angles at an end only see the paths near it. -/
theorem hasEndAngles_congr {F₀ F₁ F₀' F₁' : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ}
    {θ : Fin d → ℝ} (hF : HasEndAngles F₀ F₁ l θ) (h₀ : F₀' =ᶠ[l] F₀) (h₁ : F₁' =ᶠ[l] F₁) :
    HasEndAngles F₀' F₁' l θ := by
  obtain ⟨hθ, e, he⟩ := hasEndAngles_iff.1 hF
  refine hasEndAngles_iff.2 ⟨hθ, e, ?_⟩
  filter_upwards [he, h₀, h₁] with t ht e0 e1
  exact ⟨e0.trans ht.1, e1.trans ht.2⟩

/-- The map of a product of matrices. -/
theorem matrixMap_mul (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixMap (A * B) = matrixMap A * matrixMap B :=
  ContinuousLinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

/-- A map commuting with `i` is the map of a matrix. -/
theorem exists_matrix_of_commute {L : RealLinearMaps d} (hL : Commute L (mulI d)) :
    ∃ A : Matrix (Fin d) (Fin d) ℂ, matrixMap A = L := by
  refine ⟨LinearMap.toMatrix' (IndexBridge.toComplex L).toLinearMap,
    ContinuousLinearMap.ext fun v => ?_⟩
  rw [matrixMap_apply, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact IndexBridge.toComplex_apply (fun u => DFunLike.congr_fun hL.eq u) v

/-- The map of a matrix depends smoothly on its entries. -/
theorem contDiffOn_matrixMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {H : E → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) s) :
    ContDiffOn ℝ ∞ (fun p => matrixMap (H p)) s := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
  simp only [matrixMap_apply, Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ => (hH i j).mul contDiffOn_const

/-- The turn at a basis: the rotation conjugated by it. -/
def basisTurn (E : Matrix (Fin d) (Fin d) ℂ) (θ : Fin d → ℝ) (x : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  E * rotation θ x * E⁻¹

/-- Turns at one basis add up, the turn by zero is the identity, and the determinant is the
exponential of the sum of the speeds. -/
theorem basisTurn_spec {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.det ≠ 0) (θ : Fin d → ℝ) :
    (∀ x y, basisTurn E θ x * basisTurn E θ y = basisTurn E θ (x + y)) ∧
      basisTurn E θ 0 = 1 ∧
      (∀ x, (basisTurn E θ x).det = Complex.exp ((x * ∑ k, θ k : ℝ) * Complex.I)) ∧
      ∀ x, (basisTurn E θ x).det ≠ 0 := by
  have hdet : ∀ x, (basisTurn E θ x).det = Complex.exp ((x * ∑ k, θ k : ℝ) * Complex.I) :=
    fun x => by
    rw [basisTurn, det_mul, det_mul, Punctured.det_rotation, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv']
    field_simp
  refine ⟨fun x y => ?_, ?_, hdet, fun x => hdet x ▸ Complex.exp_ne_zero _⟩
  · simp only [basisTurn, mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hE.isUnit, ← mul_assoc (rotation θ x), rotation_mul]
  · simp [basisTurn, Matrix.mul_nonsing_inv _ hE.isUnit]

/-- A turn depends smoothly on its amount. -/
theorem contDiffWithinAt_basisTurn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set F} {x : F} (E : Matrix (Fin d) (Fin d) ℂ) (θ : Fin d → ℝ) {f : F → ℝ}
    (hf : ContDiffWithinAt ℝ ∞ f s x) (i j : Fin d) :
    ContDiffWithinAt ℝ ∞ (fun y => basisTurn E θ (f y) i j) s x :=
  contDiffWithinAt_mul_entry (P := fun y => E * rotation θ (f y)) (Q := fun _ => E⁻¹)
    (fun i j => contDiffWithinAt_mul_entry (P := fun _ => E) (fun _ _ => contDiffWithinAt_const)
      (fun i j => contDiffWithinAt_rotation θ hf i j) i j)
    (fun _ _ => contDiffWithinAt_const) i j

/-- A turn keeps the real span of an image exactly. -/
theorem span_col_congr_mul {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.det ≠ 0)
    {g g' : Matrix (Fin d) (Fin d) ℂ}
    (he : Submodule.span ℝ (range g.col) = Submodule.span ℝ (range g'.col)) :
    Submodule.span ℝ (range (H * g).col) = Submodule.span ℝ (range (H * g').col) := by
  ext w
  have hw : H *ᵥ (H⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hH.isUnit, one_mulVec]
  rw [← hw, mulVec_mem_span_col_mul hH, mulVec_mem_span_col_mul hH, he]

/-- A reflection of one coordinate that makes a positive determinant, with a path to the
product. -/
theorem exists_reflected_path (hd : 1 ≤ d) {r : Matrix (Fin d) (Fin d) ℝ} (hr : r.det ≠ 0) :
    ∃ (N : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, ContDiff ℝ ∞ fun x => γ x i j) ∧ (∀ x, (γ x).det ≠ 0) ∧ γ 0 = 1 ∧
      r * γ 1 = N ∧ N.det ≠ 0 ∧
      ∀ (θ : Fin d → ℝ) x, rotation θ x * Complex.ofRealHom.mapMatrix N =
        Complex.ofRealHom.mapMatrix N * rotation θ x := by
  set k₀ : Fin d := ⟨0, hd⟩
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      0 < (r⁻¹ * Matrix.diagonal (Function.update 1 k₀ ε)).det := by
    simp only [Matrix.det_mul, CR.det_flip]
    rcases lt_or_gt_of_ne (Matrix.isUnit_nonsing_inv_det _ hr.isUnit).ne_zero with h | h
    exacts [⟨-1, by norm_num, mul_pos_of_neg_of_neg h (by norm_num)⟩,
        ⟨1, by norm_num, mul_pos h zero_lt_one⟩]
  obtain ⟨γ, hγs, hγd, hγ0, hγ1⟩ := exists_smooth_path_of_det_pos hpos
  refine ⟨Matrix.diagonal (Function.update 1 k₀ ε), γ, hγs, fun x => (hγd x).ne',
    hγ0 0 le_rfl, ?_, fun h => ?_, fun θ x => ?_⟩
  · rw [hγ1 1 le_rfl, Matrix.mul_nonsing_inv_cancel_left _ _ hr.isUnit]
  · rw [CR.det_flip] at h
    rw [h, zero_mul] at hε
    exact zero_ne_one hε
  · simp only [Punctured.rotation, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _),
      diagonal_mul_diagonal]
    congr 1
    funext k
    exact mul_comm _ _

/-- **The gauge on the strip of a rectangle.** For totally real subspaces `Fa` on the right edge
and `F` on the three parts of the left edge with angles at the four ends, a smooth field of
invertible complex linear maps on the strip of the rectangle that carries `ℝ^d` to them and is
deep in each end a path `P` with `P' = P (i φ)` in the abscissa of that end; the floors of the
speeds over `π` give the changes of argument along the four edges. -/
theorem exists_rectangle_gauge (hd : 1 ≤ d) (hh : 0 < h)
    {Fa F : ℝ → Submodule ℝ (Fin d → ℂ)}
    (ha : IsTotallyRealPath Fa) (hb : IsTotallyRealPath fun s => F (-Real.exp (-s)))
    (hc : IsTotallyRealPath fun s => F (middleTime h s))
    (he : IsTotallyRealPath fun s => F (h + Real.exp s)) {θx θy θz θv : Fin d → ℝ}
    (hθv : HasEndAngles F Fa atTop θv) (hθx : HasEndAngles F Fa atBot θx)
    (hθy : HasEndAngles (fun s => F (Real.exp s)) (fun s => F (-Real.exp s)) atBot θy)
    (hθz : HasEndAngles (fun s => F (h + Real.exp s)) (fun s => F (h - Real.exp s)) atBot θz) :
    ∃ (aa ab ac ae : ℝ) (G : ℝ × ℝ → RealLinearMaps d) (P : Fin 4 → ℝ → RealLinearMaps d)
      (φ : Fin 4 → Fin d → ℝ) (T : ℝ),
      IsArgumentChange Fa aa ∧ IsArgumentChange (fun s => F (-Real.exp (-s))) ab ∧
      IsArgumentChange (fun s => F (middleTime h s)) ac ∧
      IsArgumentChange (fun s => F (h + Real.exp s)) ae ∧
      ContDiffOn ℝ ∞ G (rectangleStrip h) ∧
      (∀ p ∈ rectangleStrip h, IsUnit (G p) ∧ Commute (G p) (mulI d)) ∧
      (∀ t v, G (1, t) v ∈ Fa t ↔ ∀ k, (v k).im = 0) ∧
      (∀ t, t ≠ 0 → t ≠ h → ∀ v, G (0, t) v ∈ F t ↔ ∀ k, (v k).im = 0) ∧
      (∀ k, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 ≤ -T →
        G p = P k (rectangleEndCoord h k p).1) ∧
      (∀ k x, ∃ P', HasDerivAt (P k) P' x ∧
        ∀ v, P' v = P k x fun j => (φ k j * Complex.I) * v j) ∧
      (∀ k j, ∀ n : ℤ, φ k j ≠ n * π) ∧
      ((∑ j, ⌊φ 3 j / π⌋ - ∑ j, ⌊φ 0 j / π⌋ - ∑ j, ⌊φ 1 j / π⌋ - ∑ j, ⌊φ 2 j / π⌋ : ℤ) : ℝ) =
        (aa - ab - ac - ae + ∑ j, θy j + ∑ j, θz j - ∑ j, θv j + ∑ j, θx j) / π := by
  obtain ⟨hmI, hmlog, hmc, hmbot, hmtop, hmclose⟩ := middleTime_spec hh
  obtain ⟨E, hE, hEF⟩ := CR.exists_end_basis he hθz
  obtain ⟨b, hb'⟩ := eventually_atBot.1 hEF
  obtain ⟨gm, hgm, hgmd, hgmF⟩ := CR.exists_frame hc
  obtain ⟨gu, hgu, hgud, hguF⟩ := CR.exists_frame he
  have hW : (E * rotation θz 1).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero hE (det_rotation_ne_zero θz 1)
  set bm := b - Real.log h with hbm
  have hEm : ∀ s ≤ bm, Submodule.span ℝ (range (E * rotation θz 1).col) =
      F (middleTime h (-s)) := fun s hs => by
    have h1 := hmclose s
    have h0 := (hmI (-s)).2
    have hle : Real.log (h - middleTime h (-s)) ≤ b := by
      refine (Real.log_le_log (sub_pos.2 h0) h1.le).trans ?_
      rw [Real.log_mul hh.ne' (Real.exp_ne_zero s), Real.log_exp]
      exact le_sub_iff_add_le'.1 hs
    have := (hb' _ hle).2
    rwa [Real.exp_log (sub_pos.2 h0), sub_sub_cancel, ← rotation_one] at this
  obtain ⟨Ru, hRu, hRud, hRuE, -⟩ := CR.exists_realChange_atBot hgu hgud hE (b := b)
    fun s hs => by
    obtain ⟨r, hr⟩ := CR.exists_real_mul_of_span_le (g := gu s) (h := E)
      (by rw [hguF, (hb' s hs).1])
    exact ⟨r, hr.symm⟩
  obtain ⟨Rm, hRm, hRmd, hRmE, -⟩ := CR.exists_realChange_atBot (g := fun s => gm (-s))
    (fun i j => (hgm i j).comp contDiff_neg) (fun s => hgmd _) hW (b := bm) fun s hs => by
    obtain ⟨r, hr⟩ := CR.exists_real_mul_of_span_le (g := gm (-s)) (h := E * rotation θz 1)
      (by rw [hgmF, hEm s hs])
    exact ⟨r, hr.symm⟩
  obtain ⟨δ, hδ, hδh, hδ4, hδu, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ h / 4 ∧ δ ≤ 1 / 4 ∧
      δ ≤ Real.exp (b - 1) ∧ δ ≤ h * Real.exp (bm - 1) / 2 := by
    refine ⟨min (min (h / 4) (1 / 4)) (min (Real.exp (b - 1)) (h * Real.exp (bm - 1) / 2)),
      lt_min (lt_min (div_pos hh zero_lt_four) (by norm_num))
          (lt_min (Real.exp_pos _) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, hηs, hη0, hη1, hηI⟩ := exists_puncture_cut h (show 0 < δ / 2 from div_pos hδ
      zero_lt_two)
  obtain ⟨η', hη's, hη'0, hη'1, hη'I⟩ := exists_puncture_cut h (show 0 < δ / 8 from div_pos hδ
      (by norm_num))
  obtain ⟨hTadd, hT0, hTdet, hTne⟩ := basisTurn_spec hE θz
  have hEt : ∀ x, basisTurn E θz x * E = E * rotation θz x := fun x => by
    simp [basisTurn, mul_assoc, Matrix.nonsing_inv_mul _ hE.isUnit]
  have hmargin : ∀ t : ℝ, dist ((0, t) : ℝ × ℝ) (0, h) = |t - h| := fun t => by
    simp [Prod.dist_eq, Real.dist_eq]
  -- the joined frame
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Matrix (Fin d) (Fin d) ℂ, ∀ t, g t =
      if t < h then basisTurn E θz (-η (0, t)) * (gm (Real.log (t / (h - t))) *
        Complex.ofRealHom.mapMatrix (Rm (-Real.log (t / (h - t)))))
      else if h < t then
        gu (Real.log (t - h)) * Complex.ofRealHom.mapMatrix (Ru (Real.log (t - h)))
      else E := ⟨_, fun _ => rfl⟩
  have hgE : ∀ t, |t - h| ≤ δ / 4 → g t = E := fun t ht => by
    rw [abs_le] at ht
    rw [hg]
    split_ifs with h1 h2
    · have hlog : -Real.log (t / (h - t)) ≤ bm - 1 := by
        rw [← Real.log_inv, inv_div, Real.log_le_iff_le_exp (div_pos (sub_pos.2 h1) (by linarith)),
          div_le_iff₀ (by linarith)]
        nlinarith [Real.exp_pos (bm - 1)]
      have := hRmE _ hlog
      rw [neg_neg] at this
      rw [this, hη1 (0, t) (by rw [hmargin, abs_of_neg (sub_neg.2 h1)]; linarith), ← mul_assoc,
        hEt, mul_assoc, rotation_mul]
      simp
    · exact hRuE _ ((Real.log_le_iff_le_exp (sub_pos.2 h2)).2 (by linarith))
    · rfl
  have hgd : ∀ t, (g t).det ≠ 0 := fun t => by
    rw [hg]
    split_ifs
    · rw [det_mul, det_mul]
      exact mul_ne_zero (hTne _) (mul_ne_zero (hgmd _) (CR.det_ofReal_ne_zero (hRmd _)))
    · rw [det_mul]
      exact mul_ne_zero (hgud _) (CR.det_ofReal_ne_zero (hRud _))
    · exact hE
  have hgs : ∀ i j, ∀ t, 0 < t → ContDiffAt ℝ ∞ (fun y => g y i j) t := fun i j t ht => by
    rcases lt_trichotomy t h with hth | rfl | hth
    · have hl : ContDiffAt ℝ ∞ (fun y : ℝ => Real.log (y / (h - y))) t :=
        ContDiffAt.log (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id)
          (sub_ne_zero.2 hth.ne')) (div_pos ht (sub_pos.2 hth)).ne'
      refine (contDiffWithinAt_univ.1 (contDiffWithinAt_mul_entry
        (P := fun y => basisTurn E θz (-η (0, y)))
        (Q := fun y => gm (Real.log (y / (h - y))) *
          Complex.ofRealHom.mapMatrix (Rm (-Real.log (y / (h - y)))))
        (fun i j => contDiffWithinAt_basisTurn E θz
          ((hηs.comp (contDiff_const.prodMk contDiff_id)).neg.contDiffWithinAt) i j)
        (fun i j => contDiffWithinAt_mul_entry (P := fun y => gm (Real.log (y / (h - y))))
          (fun i j => ((hgm i j).contDiffAt.comp t hl).contDiffWithinAt)
          (fun i j => ((CR.contDiff_ofReal_matrix hRm i j).contDiffAt.comp t
            hl.neg).contDiffWithinAt) i j)
        i j)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hth] with y hy
      rw [hg, if_pos (mem_Iio.1 hy)]
    · refine (contDiffAt_const (c := E i j)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds t (show 0 < δ / 4 from div_pos hδ zero_lt_four)]
          with y hy
      rw [hgE y (by rwa [Metric.mem_closedBall, Real.dist_eq] at hy)]
    · have hl : ContDiffAt ℝ ∞ (fun y : ℝ => Real.log (y - h)) t :=
        (Real.contDiffAt_log.2 (sub_pos.2 hth).ne').comp t (contDiffAt_id.sub contDiffAt_const)
      refine (contDiffWithinAt_univ.1 (contDiffWithinAt_mul_entry
        (P := fun y => gu (Real.log (y - h)))
        (Q := fun y => Complex.ofRealHom.mapMatrix (Ru (Real.log (y - h))))
        (fun i j => ((hgu i j).contDiffAt.comp t hl).contDiffWithinAt)
        (fun i j => ((CR.contDiff_ofReal_matrix hRu i j).contDiffAt.comp t hl).contDiffWithinAt)
        i j)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hth] with y hy
      rw [hg, if_neg (not_lt.2 (mem_Ioi.1 hy).le), if_pos (mem_Ioi.1 hy)]
  obtain ⟨x, hx⟩ : ∃ x : ℝ × ℝ → ℝ, ∀ p, x p = η p * (cornerCoordAt h p).1 := ⟨_, fun _ => rfl⟩
  have hxlow : ∀ t < h, x (0, t) = η (0, t) := fun t ht => by
    rw [hx, cornerCoordAt, Prod.mk_add_mk, add_zero, cornerCoord_fst_lower (by linarith), mul_one]
  have hxhigh : ∀ t, h < t → x (0, t) = 0 := fun t ht => by
    rw [hx, cornerCoordAt, Prod.mk_add_mk, add_zero, cornerCoord_fst_upper
        (neg_lt_iff_pos_add'.1 (neg_lt_neg ht)), mul_zero]
  -- the joined left edge
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → Submodule ℝ (Fin d → ℂ), ∀ t, F' t =
      if 0 < t then Submodule.span ℝ (range (g t).col) else F t := ⟨_, fun _ => rfl⟩
  have hF'p : ∀ t, 0 < t → F' t = Submodule.span ℝ (range (g t).col) := fun t ht => by
    rw [hF', if_pos ht]
  have hF'n : ∀ t, t ≤ 0 → F' t = F t := fun t ht => by rw [hF', if_neg (not_lt.2 ht)]
  have hspan : ∀ t, 0 < t → t ≠ h →
      Submodule.span ℝ (range (basisTurn E θz (x (0, t)) * g t).col) = F t := fun t ht hth => by
    rw [hg]
    rcases hth.lt_or_gt with h1 | h1
    · rw [if_pos h1, hxlow t h1, ← mul_assoc, hTadd, add_neg_cancel, hT0, one_mul,
        CR.span_col_mul_real _ (hRmd _), hgmF, hmlog t ⟨ht, h1⟩]
    · rw [if_neg (not_lt.2 h1.le), if_pos h1, hxhigh t h1, hT0, one_mul,
        CR.span_col_mul_real _ (hRud _), hguF, Real.exp_log (sub_pos.2 h1), add_sub_cancel]
  have hF'F : ∀ t, t ≠ h → δ / 2 < |t - h| → F' t = F t := fun t hth hfar => by
    rcases le_or_gt t 0 with ht | ht
    · exact hF'n t ht
    · have he0 : η (0, t) = 0 := by
        by_contra hc
        exact (hη0 _ hc).not_gt (hfar.trans_eq (hmargin t).symm)
      have := hspan t ht hth
      rwa [show x (0, t) = 0 by rw [hx, he0, zero_mul], hT0, one_mul, ← hF'p t ht] at this
  have hup : ∀ t, h < t → F' t = F t := fun t ht => by
    have := hspan t (hh.trans ht) ht.ne'
    rwa [hxhigh t ht, hT0, one_mul, ← hF'p t (hh.trans ht)] at this
  have hc' : IsTotallyRealPath fun s => F' (Real.exp s) := by
    simp only [fun s => hF'p (Real.exp s) (Real.exp_pos s)]
    exact isTotallyRealPath_span_col (fun i j => contDiff_iff_contDiffAt.2 fun s =>
      (hgs i j _ (Real.exp_pos s)).comp s Real.contDiff_exp.contDiffAt) fun s => hgd _
  have hbeq : (fun s => F' (-Real.exp (-s))) = fun s => F (-Real.exp (-s)) :=
    funext fun s => hF'n _ (neg_nonpos.2 (Real.exp_pos _).le)
  have hsmall : ∀ᶠ s : ℝ in atBot, Real.exp s < h / 2 :=
    Real.tendsto_exp_atBot.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨aa, ab, a', G', Pv, Px, Py, φv, φx, φy, T₁, hargA, hargB, hargC, hGs, hG, hG1, hG0,
    hGend, hPv, hPx, hPy, hφ, hsum⟩ := exists_punctured_gauge hd ha hc' (hbeq ▸ hb)
      (hasEndAngles_congr hθv ((eventually_gt_atTop h).mono hup) EventuallyEq.rfl)
      (hasEndAngles_congr hθx ((eventually_le_atBot 0).mono hF'n) EventuallyEq.rfl)
      (hasEndAngles_congr hθy
        (hsmall.mono fun s hs => hF'F _ (by linarith) (by rw [abs_of_neg (by linarith)]; linarith))
        (Eventually.of_forall fun s => hF'n _ (neg_nonpos.2 (Real.exp_pos s).le)))
  rw [hbeq] at hargB
  -- the two parts of the joined edge
  obtain ⟨ae, ac, hae, hac, hsplit⟩ : ∃ ae ac, IsArgumentChange (fun s => F (h + Real.exp s)) ae ∧
      IsArgumentChange (fun s => F (middleTime h s)) ac ∧ ac + ae = a' + ∑ j, θz j := by
    obtain ⟨e, ψ, hec, hψc, hef, p, m, hp, hm, rfl⟩ := hargC
    have hu0 : ∀ s, 0 < h + Real.exp s := fun s => by linarith [Real.exp_pos s]
    have hlu : Continuous fun s => Real.log (h + Real.exp s) :=
      (continuous_const.add Real.continuous_exp).log fun s => (hu0 s).ne'
    refine ⟨p - ψ (Real.log h), ψ (Real.log h) + 1 * ∑ j, θz j - (m + 0 * ∑ j, θz j),
      ⟨fun s => e (Real.log (h + Real.exp s)), fun s => ψ (Real.log (h + Real.exp s)),
        hec.comp hlu, hψc.comp hlu, fun s => ?_, p, ψ (Real.log h),
        hp.comp (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _
          Real.tendsto_exp_atTop)), ?_, rfl⟩, ?_, by ring⟩
    · obtain ⟨hs, hr⟩ := hef (Real.log (h + Real.exp s))
      beta_reduce at hs
      rw [Real.exp_log (hu0 s), hup _ (lt_add_of_pos_right _ (Real.exp_pos s))] at hs
      exact ⟨hs, hr⟩
    · have := (Real.continuousAt_log hh.ne').tendsto.comp
        (show Tendsto (fun s => h + Real.exp s) atBot (𝓝 h) by
          simpa using Real.tendsto_exp_atBot.const_add h)
      exact (hψc.tendsto _).comp this
    · have hlm : Continuous fun s => Real.log (middleTime h s) :=
        hmc.log fun s => (hmI s).1.ne'
      have hηc : Continuous fun s => η (0, middleTime h s) :=
        hηs.continuous.comp (continuous_const.prodMk hmc)
      refine ⟨fun s k => basisTurn E θz (η (0, middleTime h s)) *ᵥ e (Real.log (middleTime h s)) k,
        fun s => ψ (Real.log (middleTime h s)) + η (0, middleTime h s) * ∑ j, θz j,
        continuous_pi fun k =>
          Continuous.matrix_mulVec ?_ ((continuous_apply k).comp (hec.comp hlm)),
        (hψc.comp hlm).add (hηc.mul continuous_const), fun s => ?_, _, _, ?_, ?_, rfl⟩
      · exact continuous_matrix fun i j =>
          (continuousOn_univ.1 fun y _ => (contDiffWithinAt_basisTurn E θz
            contDiff_id.contDiffWithinAt i j (s := univ) (x := y)).continuousWithinAt).comp hηc
      · obtain ⟨hm0, hm1⟩ := hmI s
        obtain ⟨hs, r, hr, hrd⟩ := hef (Real.log (middleTime h s))
        beta_reduce at hs
        rw [Real.exp_log hm0, hF'p _ hm0] at hs
        set M := basisTurn E θz (η (0, middleTime h s)) with hM
        refine ⟨?_, r, hr, ?_⟩
        · beta_reduce
          rw [← hspan _ hm0 hm1.ne, hxlow _ hm1]
          have e1 : range (fun k => M *ᵥ e (Real.log (middleTime h s)) k) =
              (M.mulVecLin.restrictScalars ℝ) '' range (e (Real.log (middleTime h s))) :=
            range_comp (M.mulVecLin.restrictScalars ℝ) _
          rw [e1, ← Submodule.map_span, hs, Submodule.map_span, ← range_comp]
          congr 2
        · rw [show Matrix.of (fun k => M *ᵥ e (Real.log (middleTime h s)) k) =
              Matrix.of (e (Real.log (middleTime h s))) * Mᵀ by
              ext k i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm],
            det_mul, det_transpose, hrd, hM, hTdet]
          push_cast
          rw [add_mul, Complex.exp_add]
          exact mul_assoc _ _ _
      · refine (((hψc.tendsto _).comp ((Real.continuousAt_log hh.ne').tendsto.comp hmtop))).add
          (Tendsto.mul_const _ ?_)
        have h1 := (hηs.continuous.tendsto (0, h)).comp
          ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hmtop)
        rwa [hη1 (0, h) (by simp; linarith)] at h1
      · refine (hm.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
          ⟨hmbot, Eventually.of_forall fun s => (hmI s).1⟩))).add (Tendsto.mul_const _ ?_)
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [hmbot.eventually (eventually_lt_nhds (show 0 < h / 2 by linarith))]
          with s hs
        by_contra hc0
        have := hη0 _ hc0
        rw [hmargin, abs_of_neg (by linarith [(hmI s).2])] at this
        linarith
  -- the constant near the second puncture
  have hpz : ((0, h) : ℝ × ℝ) ∈ triangleStrip :=
    ⟨⟨left_mem_Icc.2 zero_le_one, trivial⟩,
      fun e => hh.ne' (congrArg Prod.snd (mem_singleton_iff.1 e))⟩
  obtain ⟨A, hA⟩ := exists_matrix_of_commute (hG _ hpz).2
  have hF'h : F' h = Submodule.span ℝ (range E.col) := by
    rw [hF'p h hh, hgE h (by simp; exact div_nonneg hδ.le (by norm_num))]
  obtain ⟨r, hr⟩ := CR.exists_real_mul_of_span_le (g := E) (h := A) (Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    rw [← Matrix.mulVec_single_one, ← matrixMap_apply, hA, ← hF'h]
    exact (hG0 h hh.ne' _).2 fun j => by rcases eq_or_ne j k with h' | h' <;> simp [h']))
  have hrd : r.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2
      (show A.det = 0 by rw [hr, det_mul, ← RingHom.map_det, h0, map_zero, mul_zero])
    exact hv ((ContinuousLinearMap.isUnit_iff_bijective.1 (hG _ hpz).1).1
      (by rw [← hA, matrixMap_apply, hv0, map_zero]))
  obtain ⟨N, γ, hγs, hγd, hγ0, hrγ, hNd, hNcomm⟩ := exists_reflected_path hd hrd
  set Nc : Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix N with hNc
  obtain ⟨Pz, hPz, hPz'⟩ := exists_end_path (E * Nc) θz
  -- the collapse at the second puncture
  set κ : ℝ × ℝ → ℝ × ℝ := fun p => (1 - η' p) • (p - (0, h)) + (0, h) with hκ
  have hκid : ∀ p, δ / 8 < dist p (0, h) → η' p = 0 ∧ κ p = p := fun p hp => by
    have h0 : η' p = 0 := by
      by_contra hc0
      exact (hη'0 p hc0).not_gt hp
    exact ⟨h0, by simp [hκ, h0]⟩
  have hκm : ∀ p ∈ rectangleStrip h, κ p ∈ triangleStrip := fun p hp => by
    obtain ⟨w0, w1⟩ := hη'I p
    obtain ⟨⟨hs0, hs1⟩, -⟩ := hp.1
    refine ⟨⟨⟨by simp [hκ]; exact mul_nonneg (sub_nonneg.2 w1) hs0, by simp [hκ]; nlinarith⟩,
        trivial⟩, fun e => ?_⟩
    by_cases hfar : δ / 8 < dist p (0, h)
    · rw [(hκid p hfar).2] at e
      exact (mem_triangleStrip_of_rectangleStrip hp).1.2 e
    · have h2 := (abs_le_dist_puncture h p).2
      rw [not_lt] at hfar
      have e2 : (κ p).2 = 0 := by rw [mem_singleton_iff.1 e]; rfl
      simp [hκ] at e2
      rw [abs_le] at h2
      nlinarith
  obtain ⟨G, hG'⟩ : ∃ G : ℝ × ℝ → RealLinearMaps d, ∀ p, G p = matrixMap (basisTurn E θz (x p)) *
      G' (κ p) * matrixMap (Complex.ofRealHom.mapMatrix (γ (η' p))) := ⟨_, fun _ => rfl⟩
  have hfarG : ∀ p, δ / 2 < dist p (0, h) → G p = G' p := fun p hp => by
    have h0 : η p = 0 := by
      by_contra hc0
      exact (hη0 p hc0).not_gt hp
    obtain ⟨h1, h2⟩ := hκid p (by linarith)
    rw [hG', h1, h2, hx, h0, zero_mul, hT0, hγ0, map_one,
      show matrixMap (1 : Matrix (Fin d) (Fin d) ℂ) = 1 from
        ContinuousLinearMap.ext fun v => by simp,
      one_mul, mul_one]
  obtain ⟨R₀, hR₀, -, -, hclose⟩ := exists_rectangleEndPoint hh (ε := δ / 16)
      (div_pos hδ (by norm_num))
  set T := max T₁ (max R₀ (h + 2)) with hT
  have hTle : T₁ ≤ T ∧ R₀ ≤ T ∧ h + 2 ≤ T :=
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hsn : ∀ p : ℝ × ℝ, δ / 2 < |p.2 - h| → δ / 2 < dist p (0, h) := fun p hp =>
    hp.trans_le (abs_le_dist_puncture h p).2
  refine ⟨aa, ab, ac, ae, G, ![Px, Py, Pz, Pv], ![φx, φy, θz, φv], T, hargA, hargB, hac, hae,
    ?_, fun p hp => ?_, fun t v => ?_, fun t ht hth v => ?_, fun k p hp hk => ?_, fun k => ?_,
    fun k j n => ?_, ?_⟩
  · refine ContDiffOn.congr ?_ fun p _ => hG' p
    refine ((contDiffOn_matrixMap fun i j p hp => ?_).clm_comp (hGs.comp ?_ hκm)).clm_comp
      (contDiffOn_matrixMap fun i j => ?_)
    · exact contDiffWithinAt_basisTurn E θz
        (((hηs.contDiffOn.mul contDiffOn_cornerCoord_rectangle.2.fst).congr
          fun q _ => hx q) p hp) i j
    · exact (((contDiff_const.sub hη's).smul (contDiff_id.sub contDiff_const)).add
        contDiff_const).contDiffOn
    · exact (Complex.ofRealCLM.contDiff.comp ((hγs i j).comp hη's)).contDiffOn
  · obtain ⟨u1, c1⟩ := matrixMap_spec (hTne (x p))
    obtain ⟨u2, c2⟩ := hG _ (hκm p hp)
    obtain ⟨u3, c3⟩ := matrixMap_spec (CR.det_ofReal_ne_zero (hγd (η' p)))
    rw [hG']
    exact ⟨(u1.mul u2).mul u3, (c1.mul_left c2).mul_left c3⟩
  · rw [hfarG (1, t) (lt_of_lt_of_le
      ((div_lt_iff₀ zero_lt_two).2 (hδ4.trans_lt (by norm_num)) : δ / 2 < 1)
      (by simpa using (abs_le_dist_puncture h ((1, t) : ℝ × ℝ)).1))]
    exact hG1 t v
  · rcases ht.lt_or_gt with hneg | hpos
    · rw [hfarG _ (hsn _ (by rw [abs_of_neg (by simp only; linarith)]; simp only; linarith)),
        ← hF'n t hneg.le]
      exact hG0 t ht v
    rw [hG', ← hspan t hpos hth]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, matrixMap_apply]
    rw [mulVec_mem_span_col_mul (hTne _)]
    obtain ⟨w0, w1⟩ := hη'I (0, t)
    set t' := (1 - η' (0, t)) * (t - h) + h with ht'
    have hκt : κ ((0, t) : ℝ × ℝ) = (0, t') := by simp [hκ, ht']
    have hg' : g t = g t' := by
      by_cases hd' : η' (0, t) = 0
      · simp [ht', hd']
      · have hd1 := hη'0 _ hd'
        rw [hmargin] at hd1
        have : |t' - h| ≤ |t - h| := by
          rw [ht', add_sub_cancel_right, abs_mul, abs_of_nonneg (sub_nonneg.2 w1)]
          exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ w0)
        rw [hgE t (by linarith), hgE t' (by linarith)]
    have ht'0 : 0 < t' := by
      by_cases hd' : η' (0, t) = 0
      · simp [ht', hd', hpos]
      · have hd1 := hη'0 _ hd'
        rw [hmargin, abs_le] at hd1
        rw [ht']
        nlinarith
    rw [hκt, hg', ← hF'p t' ht'0]
    refine (hG0 t' ht'0.ne' _).trans ?_
    exact real_mulVec_iff (hγd _) v
  · fin_cases k <;> simp [rectangleEndCoord] at hk ⊢
    · rw [hfarG p (hsn p (by rw [abs_of_neg (by linarith)]; linarith))]
      exact (hGend p (mem_triangleStrip_of_rectangleStrip hp).1).2.1 (hk.trans (neg_le_neg hTle.1))
    · have hn := (hclose p hp).1 (show (rectangleEndCoord h 1 p).2 ≤ -R₀ by
        simp [rectangleEndCoord]; exact hk.trans (neg_le_neg hTle.2.1))
      have hn2 := (norm_snd_le p).trans_lt hn
      rw [Real.norm_eq_abs, abs_lt] at hn2
      rw [hfarG p (hsn p (by rw [abs_of_neg (by linarith)]; linarith))]
      exact (hGend p (mem_triangleStrip_of_rectangleStrip hp).1).2.2 (hk.trans (neg_le_neg hTle.1))
    · have hn := (hclose p hp).2 (show (rectangleEndCoord h 2 p).2 ≤ -R₀ by
        simp [rectangleEndCoord]; exact hk.trans (neg_le_neg hTle.2.1))
      have hd1 : dist p (0, h) ≤ δ / 16 := by
        rw [dist_eq_norm, show p - (0, h) = p + (0, -h) by ext <;> simp [sub_eq_add_neg]]
        exact hn.le
      have h1 : η' p = 1 := hη'1 p (by linarith)
      have h2 : κ p = (0, h) := by simp [hκ, h1]
      rw [hPz, hG', h2, h1, ← hA, ← matrixMap_mul, ← matrixMap_mul, hx,
        hη1 p (by linarith), one_mul, hr, mul_assoc, mul_assoc, ← map_mul, hrγ, ← mul_assoc,
        hEt, mul_assoc, mul_assoc, hNcomm]
    · rw [hfarG p (hsn p (by rw [abs_of_pos (by linarith)]; linarith))]
      exact (hGend p (mem_triangleStrip_of_rectangleStrip hp).1).1 (hTle.1.trans hk)
  · fin_cases k
    exacts [hPx, hPy, hPz', hPv]
  · fin_cases k
    · exact (hφ j n).2.1
    · exact (hφ j n).2.2
    · intro e
      obtain ⟨h1, h2⟩ := (hasEndAngles_iff.1 hθz).1 j
      simp at e
      rw [e] at h1 h2
      have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left h1 Real.pi_pos.le
      have hn1 : (n : ℝ) < 1 := by rwa [mul_lt_iff_lt_one_left Real.pi_pos] at h2
      have : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hn0, by exact_mod_cast hn1⟩
      omega
    · exact (hφ j n).1
  · have h0 : ∑ j, ⌊θz j / π⌋ = 0 := Finset.sum_eq_zero fun j _ => Int.floor_eq_iff.2
      ⟨by simpa using div_nonneg ((hasEndAngles_iff.1 hθz).1 j).1.le Real.pi_pos.le,
        by simpa using (div_lt_one Real.pi_pos).2 ((hasEndAngles_iff.1 hθz).1 j).2⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h0, sub_zero, hsum]
    congr 1
    linarith

end FloerAnalysis

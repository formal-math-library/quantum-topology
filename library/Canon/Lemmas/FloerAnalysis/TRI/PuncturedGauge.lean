/-
A complex gauge on the punctured strip that straightens three paths of totally real subspaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.GaugeField
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrame

/-!
# The gauge of a Cauchy-Riemann operator on the punctured strip

Near the puncture a rotation in the abscissa there carries `ℝ^d` to both adjacent paths, so after
this rotation, cut off, the two halves of the left edge are one smooth path, constant near the
origin.  The gauge of the strip for it and the right edge, moved to a constant near the origin and
made the identity there by a real change of basis, gives a gauge on the punctured strip that is a
fixed basis times rotations in each of the three ends.

## Main results

* `FloerAnalysis.Punctured.exists_left_edge_frame`: the left edge after the rotation.
* `FloerAnalysis.Punctured.exists_punctured_gauge`: the gauge, with the sum of the floors of the
  speeds.
-/

open Set Filter Matrix HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

open Gauge

variable {d : ℕ}

/-- The rotation with speeds `θ`, by the amount `x`. -/
def rotation (θ : Fin d → ℝ) (x : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  diagonal fun k => Complex.exp ((x * θ k : ℝ) * Complex.I)

/-- The rotation by zero. -/
@[simp]
theorem rotation_zero (θ : Fin d → ℝ) : rotation θ 0 = 1 := by
  simp [rotation]

/-- The rotations add up. -/
theorem rotation_mul (θ : Fin d → ℝ) (x y : ℝ) :
    rotation θ x * rotation θ y = rotation θ (x + y) := by
  simp only [rotation, diagonal_mul_diagonal, ← Complex.exp_add]
  congr 1
  funext k
  congr 1
  push_cast
  ring

/-- A rotation is invertible. -/
theorem det_rotation_ne_zero (θ : Fin d → ℝ) (x : ℝ) : (rotation θ x).det ≠ 0 := by
  rw [rotation, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun k _ => Complex.exp_ne_zero _

/-- The determinant of a rotation. -/
theorem det_rotation (θ : Fin d → ℝ) (x : ℝ) :
    (rotation θ x).det = Complex.exp ((x * ∑ k, θ k : ℝ) * Complex.I) := by
  rw [rotation, CR.det_diagonal_exp, Finset.mul_sum]

/-- The rotation by one is that of the end angles. -/
theorem rotation_one (θ : Fin d → ℝ) :
    rotation θ 1 = diagonal fun k => Complex.exp (θ k * Complex.I) := by
  simp [rotation]

/-- Entries of a product of matrices depend smoothly on those of the factors. -/
theorem contDiffWithinAt_mul_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {x : E} {P Q : E → Matrix (Fin d) (Fin d) ℂ}
    (hP : ∀ i j, ContDiffWithinAt ℝ ∞ (fun y => P y i j) s x)
    (hQ : ∀ i j, ContDiffWithinAt ℝ ∞ (fun y => Q y i j) s x) (i j : Fin d) :
    ContDiffWithinAt ℝ ∞ (fun y => (P y * Q y) i j) s x := by
  simp only [Matrix.mul_apply]
  exact ContDiffWithinAt.sum fun k _ => (hP i k).mul (hQ k j)

/-- A rotation depends smoothly on its amount. -/
theorem contDiffWithinAt_rotation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {x : E} (θ : Fin d → ℝ) {f : E → ℝ} (hf : ContDiffWithinAt ℝ ∞ f s x) (i j : Fin d) :
    ContDiffWithinAt ℝ ∞ (fun y => rotation θ (f y) i j) s x := by
  simp only [rotation, Matrix.diagonal_apply]
  split_ifs
  · exact ((Complex.ofRealCLM.contDiff.comp_contDiffWithinAt (hf.mul contDiffWithinAt_const)).mul
      contDiffWithinAt_const).cexp
  · exact contDiffWithinAt_const

/-- An invertible matrix carries a vector into the image of a real span exactly when the vector
lies in the span. -/
theorem mulVec_mem_span_col_mul {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.det ≠ 0)
    (g : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    H *ᵥ w ∈ Submodule.span ℝ (range (H * g).col) ↔ w ∈ Submodule.span ℝ (range g.col) := by
  have e : range (H * g).col = (H.mulVecLin.restrictScalars ℝ) '' range g.col := by
    rw [← range_comp]
    congr 1
  rw [e, ← Submodule.map_span, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyw⟩ => (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det H).2 hH.isUnit) hyw) ▸ hy, fun h => ⟨w, h, rfl⟩⟩

/-- A smooth cutoff, zero up to the squared radius `c` and one from `2 c` on. -/
def radialCut (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((p.1 ^ 2 + p.2 ^ 2 - c) / c)

/-- The cutoff is smooth, with values in `[0, 1]`, and takes the values stated. -/
theorem radialCut_spec {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ∞ (radialCut c) ∧ (∀ p, radialCut c p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ c → radialCut c p = 0) ∧
      ∀ p : ℝ × ℝ, 2 * c ≤ p.1 ^ 2 + p.2 ^ 2 → radialCut c p = 1 :=
  ⟨Real.smoothTransition.contDiff.comp
      ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).div_const _),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun _ h => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le),
    fun _ h => Real.smoothTransition.one_of_one_le ((one_le_div hc).2 (by linarith))⟩

/-- The amount of the rotation near the puncture. -/
def twist (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - radialCut (4 * c) p) * (cornerCoord p).1

/-- The amount of the rotation on the upper part of the left edge. -/
theorem twist_upper (c : ℝ) {t : ℝ} (ht : 0 < t) : twist c (0, t) = 0 := by
  rw [twist, cornerCoord_fst_upper ht, mul_zero]

/-- The amount of the rotation on the lower part of the left edge. -/
theorem twist_lower (c : ℝ) {t : ℝ} (ht : t < 0) :
    twist c (0, t) = 1 - radialCut (4 * c) (0, t) := by
  rw [twist, cornerCoord_fst_lower ht, mul_one]

/-- **The left edge after the rotation.** A basis `E`, a scale `c` and a smooth path of frames,
the identity near zero, whose rotated spans are the two halves of the left edge. -/
theorem exists_left_edge_frame {F : ℝ → Submodule ℝ (Fin d → ℂ)} {θ : Fin d → ℝ}
    (hc : IsTotallyRealPath fun s => F (Real.exp s))
    (hb : IsTotallyRealPath fun s => F (-Real.exp (-s)))
    (hθ : HasEndAngles (fun s => F (Real.exp s)) (fun s => F (-Real.exp s)) atBot θ) :
    ∃ (E : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (g : ℝ → Matrix (Fin d) (Fin d) ℂ),
      E.det ≠ 0 ∧ 0 < c ∧ c ≤ 1 / 64 ∧ (∀ i j, ContDiff ℝ ∞ fun t => g t i j) ∧
      (∀ t, (g t).det ≠ 0) ∧ (∀ t, t ^ 2 ≤ 4 * c → g t = 1) ∧
      ∀ t, t ≠ 0 →
        Submodule.span ℝ (range (E * rotation θ (twist c (0, t)) * g t).col) = F t := by
  obtain ⟨E, hE, hEF⟩ := CR.exists_end_basis hc hθ
  obtain ⟨b, hb'⟩ := eventually_atBot.1 hEF
  obtain ⟨gc, hgc, hgcd, hgcF⟩ := CR.exists_frame hc
  obtain ⟨gb, hgb, hgbd, hgbF⟩ := CR.exists_frame hb
  have hW : (E * rotation θ 1).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero hE (det_rotation_ne_zero θ 1)
  -- real changes that make the frames constant near the puncture
  obtain ⟨Rc, hRc, hRcd, hRcE, -⟩ := CR.exists_realChange_atBot hgc hgcd hE (b := b) fun s hs => by
    obtain ⟨r, hr⟩ := CR.exists_real_mul_of_span_le (g := gc s) (h := E)
      (by rw [hgcF, (hb' s hs).1])
    exact ⟨r, hr.symm⟩
  obtain ⟨Rb, hRb, hRbd, hRbE, -⟩ := CR.exists_realChange_atBot (g := fun s => gb (-s))
    (fun i j => (hgb i j).comp contDiff_neg) (fun s => hgbd _) hW (b := b) fun s hs => by
    obtain ⟨r, hr⟩ := CR.exists_real_mul_of_span_le (g := gb (-s)) (h := E * rotation θ 1)
      (by rw [hgbF, neg_neg, rotation_one, (hb' s hs).2])
    exact ⟨r, hr.symm⟩
  set η := Real.exp (b - 1) with hη
  obtain ⟨c, hc0, hc64, hcη⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 64 ∧ 16 * c ≤ η ^ 2 :=
    ⟨min (η ^ 2 / 16) (1 / 64), lt_min (by positivity) (by norm_num), min_le_right _ _,
      by linarith [min_le_left (η ^ 2 / 16) (1 / 64)]⟩
  set g : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t =>
    if 0 < t then E⁻¹ * (gc (Real.log t) * Complex.ofRealHom.mapMatrix (Rc (Real.log t)))
    else if t < 0 then rotation θ (-(1 - radialCut (4 * c) (0, t))) * (E⁻¹ *
      (gb (-Real.log (-t)) * Complex.ofRealHom.mapMatrix (Rb (Real.log (-t)))))
    else 1 with hg
  have hlog : ∀ {t : ℝ}, 0 < t → t ^ 2 ≤ η ^ 2 → Real.log t ≤ b - 1 := fun {t} ht h => by
    rw [← Real.log_exp (b - 1)]
    exact Real.log_le_log ht
      (by nlinarith [Real.exp_pos (b - 1), sq_nonneg (t - η)])
  have hone : ∀ t, t ^ 2 ≤ 4 * c → g t = 1 := fun t ht => by
    rcases lt_trichotomy t 0 with h | rfl | h
    · simp only [hg, if_neg (not_lt.2 h.le), if_pos h]
      rw [hRbE _ (hlog (neg_pos.2 h) (by rw [neg_sq]; linarith)),
        Matrix.nonsing_inv_mul_cancel_left _ _ hE.isUnit, rotation_mul,
        (radialCut_spec (by linarith : 0 < 4 * c)).2.2.1 _ (by simpa using ht)]
      simp
    · simp [hg]
    · simp only [hg, if_pos h, hRcE _ (hlog h (by linarith)),
        Matrix.nonsing_inv_mul _ hE.isUnit]
  have hdet : ∀ t, (g t).det ≠ 0 := fun t => by
    simp only [hg]
    split_ifs
    · rw [det_mul, det_mul]
      exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ hE.isUnit).ne_zero
        (mul_ne_zero (hgcd _) (CR.det_ofReal_ne_zero (hRcd _)))
    · rw [det_mul, det_mul, det_mul]
      exact mul_ne_zero (det_rotation_ne_zero _ _)
        (mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ hE.isUnit).ne_zero
          (mul_ne_zero (hgbd _) (CR.det_ofReal_ne_zero (hRbd _))))
    · simp
  refine ⟨E, c, g, hE, hc0, hc64, fun i j => ?_, hdet, hone, fun t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_trichotomy t 0 with h | rfl | h
    · have hcomp : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
          ContDiffWithinAt ℝ ∞ (fun y => f (Real.log (-y))) univ t := fun hf =>
        (hf.contDiffAt.comp t ((Real.contDiffAt_log.2 (neg_ne_zero.2 h.ne)).comp t
          contDiffAt_id.neg)).contDiffWithinAt
      have hcut : ContDiffWithinAt ℝ ∞ (fun y : ℝ => -(1 - radialCut (4 * c) (0, y))) univ t :=
        (contDiff_const.sub ((radialCut_spec (by linarith : 0 < 4 * c)).1.comp
          (contDiff_const.prodMk contDiff_id))).neg.contDiffWithinAt
      refine (contDiffWithinAt_univ.1 (contDiffWithinAt_mul_entry
        (P := fun y => rotation θ (-(1 - radialCut (4 * c) (0, y))))
        (Q := fun y => E⁻¹ *
          (gb (-Real.log (-y)) * Complex.ofRealHom.mapMatrix (Rb (Real.log (-y)))))
        (fun i j => contDiffWithinAt_rotation θ hcut i j)
        (fun i j => contDiffWithinAt_mul_entry (P := fun _ => E⁻¹)
          (Q := fun y => gb (-Real.log (-y)) * Complex.ofRealHom.mapMatrix (Rb (Real.log (-y))))
          (fun _ _ => contDiffWithinAt_const)
          (fun i j => contDiffWithinAt_mul_entry (P := fun y => gb (-Real.log (-y)))
            (fun i j => hcomp ((hgb i j).comp contDiff_neg))
            (fun i j => hcomp (CR.contDiff_ofReal_matrix hRb i j)) i j) i j)
        i j)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      simp only [hg, if_neg (not_lt.2 (mem_Iio.1 hy).le), if_pos (mem_Iio.1 hy)]
    · refine contDiffAt_const.congr_of_eventuallyEq (f₁ := fun y => g y i j)
        (f := fun _ => (1 : Matrix (Fin d) (Fin d) ℂ) i j) ?_
      have : ∀ᶠ y : ℝ in 𝓝 0, y ^ 2 ≤ 4 * c :=
        ((continuous_pow 2).tendsto' 0 0 (by simp)).eventually (ge_mem_nhds (by linarith))
      filter_upwards [this] with y hy using by rw [hone y hy]
    · have hcomp : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
          ContDiffWithinAt ℝ ∞ (fun y => f (Real.log y)) univ t := fun hf =>
        (hf.contDiffAt.comp t (Real.contDiffAt_log.2 h.ne')).contDiffWithinAt
      refine (contDiffWithinAt_univ.1 (contDiffWithinAt_mul_entry (P := fun _ => E⁻¹)
        (Q := fun y => gc (Real.log y) * Complex.ofRealHom.mapMatrix (Rc (Real.log y)))
        (fun _ _ => contDiffWithinAt_const)
        (fun i j => contDiffWithinAt_mul_entry (P := fun y => gc (Real.log y))
          (fun i j => hcomp (hgc i j))
          (fun i j => hcomp (CR.contDiff_ofReal_matrix hRc i j)) i j) i j)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp only [hg, if_pos (mem_Ioi.1 hy)]
  · rcases ht.lt_or_gt with h | h
    · simp only [hg, if_neg (not_lt.2 h.le), if_pos h, twist_lower c h]
      rw [← mul_assoc, mul_assoc E, rotation_mul, add_neg_cancel, rotation_zero, mul_one,
        Matrix.mul_nonsing_inv_cancel_left _ _ hE.isUnit, CR.span_col_mul_real _ (hRbd _), hgbF,
        neg_neg, Real.exp_log (neg_pos.2 h), neg_neg]
    · simp only [hg, if_pos h, twist_upper c h, rotation_zero, mul_one]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hE.isUnit, CR.span_col_mul_real _ (hRcd _), hgcF,
        Real.exp_log h]


/-- A real matrix that is invertible preserves real vectors and no others. -/
theorem real_mulVec_iff {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.det ≠ 0) (v : Fin d → ℂ) :
    (∀ k, ((Complex.ofRealHom.mapMatrix R *ᵥ v) k).im = 0) ↔ ∀ k, (v k).im = 0 := by
  rw [← CR.mulVec_mem_span_col_iff (g := (1 : Matrix (Fin d) (Fin d) ℂ)) (by simp),
    ← CR.span_col_mul_real 1 hR, one_mul, Matrix.one_mulVec,
    CR.mulVec_mem_span_col_iff (CR.det_ofReal_ne_zero hR)]

/-- The real spans of a smooth family of invertible matrices are a path of totally real
subspaces. -/
theorem isTotallyRealPath_span_col {g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hg : ∀ i j, ContDiff ℝ ∞ fun t => g t i j) (hd : ∀ t, (g t).det ≠ 0) :
    IsTotallyRealPath fun t => Submodule.span ℝ (range (g t).col) := by
  have hinj : ∀ t, Function.Injective (g t *ᵥ ·) := fun t =>
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hd t).isUnit)
  refine ⟨fun t => ⟨?_, fun v hv hIv => ?_⟩, fun t => (g t).col,
    contDiff_pi.2 fun k => contDiff_pi.2 fun i => hg i k, fun t => rfl⟩
  · have hli : LinearIndependent ℝ (g t).col :=
      (Matrix.linearIndependent_cols_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (hd t).isUnit)).restrict_scalars' ℝ
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  · obtain ⟨w, hw⟩ : ∃ w, g t *ᵥ w = v :=
      ⟨(g t)⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (hd t).isUnit, one_mulVec]⟩
    subst hw
    rw [CR.mulVec_mem_span_col_iff (hd t)] at hv
    rw [← mulVec_smul, CR.mulVec_mem_span_col_iff (hd t)] at hIv
    have : w = 0 := funext fun k =>
      Complex.ext (by simpa using hIv k) (hv k)
    simp [this]

/-- End angles move with the two paths under an invertible complex matrix. -/
theorem hasEndAngles_of_mulVec {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    {g₀ g₁ : ℝ → Matrix (Fin d) (Fin d) ℂ} {l : Filter ℝ} {θ : Fin d → ℝ}
    (h : HasEndAngles F₀ F₁ l θ) {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.det ≠ 0)
    (h₀ : ∀ᶠ t in l, Submodule.span ℝ (range (E * g₀ t).col) = F₀ t)
    (h₁ : ∀ᶠ t in l, Submodule.span ℝ (range (E * g₁ t).col) = F₁ t) :
    HasEndAngles (fun t => Submodule.span ℝ (range (g₀ t).col))
      (fun t => Submodule.span ℝ (range (g₁ t).col)) l θ := by
  obtain ⟨hθ, e, he⟩ := hasEndAngles_iff.1 h
  let L : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    LinearEquiv.ofBijective E.mulVecLin
      ⟨Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det E).2 hE.isUnit),
        LinearMap.surjective_of_injective (f := E.mulVecLin)
          (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det E).2 hE.isUnit))⟩
  have hL : ∀ v, E *ᵥ L.symm v = v := L.apply_symm_apply
  have key : ∀ {g : Matrix (Fin d) (Fin d) ℂ} {f f' : Fin d → Fin d → ℂ},
      (∀ k, E *ᵥ f' k = f k) →
      Submodule.span ℝ (range (E * g).col) = Submodule.span ℝ (range f) →
        Submodule.span ℝ (range g.col) = Submodule.span ℝ (range f') := by
    intro g f f' hf hg
    ext w
    rw [← mulVec_mem_span_col_mul hE, hg, show range f = (E.mulVecLin.restrictScalars ℝ) '' range f'
      by rw [← range_comp]; exact congrArg range (funext fun k => (hf k).symm),
      ← Submodule.map_span, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyw⟩ => (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det E).2 hE.isUnit) hyw) ▸ hy, fun h => ⟨w, h, rfl⟩⟩
  refine hasEndAngles_iff.2 ⟨hθ, e.map L.symm, ?_⟩
  filter_upwards [he, h₀, h₁] with t ht ht₀ ht₁
  refine ⟨key (f := e) (fun k => ?_) (ht₀.trans ht.1),
    key (f := fun k => Complex.exp (θ k * Complex.I) • e k) (fun k => ?_) (ht₁.trans ht.2)⟩
  · simp [hL]
  · simp [Matrix.mulVec_smul, hL]

/-- The changes of argument on the two halves of the left edge, from the change of the rotated
edge. -/
theorem exists_argumentChange_halves {F : ℝ → Submodule ℝ (Fin d → ℂ)} {θ : Fin d → ℝ}
    {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.det ≠ 0) {c : ℝ} (hc : 0 < c)
    {g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hgF : ∀ t, t ≠ 0 →
      Submodule.span ℝ (range (E * rotation θ (twist c (0, t)) * g t).col) = F t)
    {a : ℝ} (ha : IsArgumentChange (fun t => Submodule.span ℝ (range (g t).col)) a) :
    ∃ ab ac, IsArgumentChange (fun s => F (-Real.exp (-s))) ab ∧
      IsArgumentChange (fun s => F (Real.exp s)) ac ∧ a = ab + ac - ∑ k, θ k := by
  obtain ⟨e, φ, hec, hφc, hef, p, m, hp, hm, rfl⟩ := ha
  set β := Complex.arg E.det with hβ
  have hdetE : E.det = ‖E.det‖ * Complex.exp (β * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I _).symm
  have hEpos : 0 < ‖E.det‖ := norm_pos_iff.2 hE
  -- one half
  have hhalf : ∀ (τ : ℝ → ℝ) (x : ℝ → ℝ), Continuous τ → Continuous x → (∀ s, τ s ≠ 0) →
      (∀ s, twist c (0, τ s) = x s) → ∀ {bp bm : ℝ},
      Tendsto (fun s => φ (τ s) + x s * (∑ k, θ k) + β) atTop (𝓝 bp) →
      Tendsto (fun s => φ (τ s) + x s * (∑ k, θ k) + β) atBot (𝓝 bm) →
      IsArgumentChange (fun s => F (τ s)) (bp - bm) := by
    intro τ x hτ hx hτ0 hτx bp bm htp htm
    refine ⟨fun s k => (E * rotation θ (x s)) *ᵥ e (τ s) k,
      fun s => φ (τ s) + x s * (∑ k, θ k) + β, ?_, by fun_prop, fun s => ?_, bp, bm, htp, htm, rfl⟩
    · refine continuous_pi fun k => Continuous.matrix_mulVec
        (continuous_const.matrix_mul ?_) ((continuous_apply k).comp (hec.comp hτ))
      exact continuous_matrix fun i j =>
        (continuousOn_univ.1 (fun y _ => ((contDiffWithinAt_rotation θ
          contDiff_id.contDiffWithinAt i j (s := univ) (x := y)).continuousWithinAt))).comp hx
    obtain ⟨hs, r, hr, hrd⟩ := hef (τ s)
    have hM : (E * rotation θ (x s)).det ≠ 0 := by
      rw [det_mul]; exact mul_ne_zero hE (det_rotation_ne_zero _ _)
    refine ⟨?_, r * ‖E.det‖, mul_pos hr hEpos, ?_⟩
    · change _ = F (τ s)
      rw [← hgF _ (hτ0 s), hτx]
      have e1 : range (fun k => (E * rotation θ (x s)) *ᵥ e (τ s) k) =
          ((E * rotation θ (x s)).mulVecLin.restrictScalars ℝ) '' range (e (τ s)) :=
        range_comp ((E * rotation θ (x s)).mulVecLin.restrictScalars ℝ) (e (τ s))
      rw [e1, ← Submodule.map_span, hs, Submodule.map_span, ← range_comp]
      congr 2
    · rw [show Matrix.of (fun k => (E * rotation θ (x s)) *ᵥ e (τ s) k) =
        Matrix.of (e (τ s)) * (E * rotation θ (x s))ᵀ by
          ext k i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm],
        det_mul, det_transpose, det_mul, hrd, det_rotation, hdetE]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add, norm_mul,
        Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
      ring
  have hexp : Continuous fun s : ℝ => Real.exp s := Real.continuous_exp
  have hcut : Continuous fun t : ℝ => radialCut (4 * c) (0, t) :=
    (radialCut_spec (by linarith : 0 < 4 * c)).1.continuous.comp (by fun_prop)
  refine ⟨(φ 0 + 1 * (∑ k, θ k) + β) - (m + 0 * (∑ k, θ k) + β),
    (p + 0 * (∑ k, θ k) + β) - (φ 0 + 0 * (∑ k, θ k) + β), ?_, ?_, by ring⟩
  · have hτtop : Tendsto (fun s : ℝ => -Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    have hτbot : Tendsto (fun s : ℝ => -Real.exp (-s)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    refine hhalf _ (fun s => 1 - radialCut (4 * c) (0, -Real.exp (-s))) (by fun_prop)
      (continuous_const.sub (hcut.comp (by fun_prop)))
      (fun s => (neg_lt_zero.2 (Real.exp_pos _)).ne)
      (fun s => twist_lower c (neg_lt_zero.2 (Real.exp_pos _))) ?_ ?_
    · refine (((hφc.tendsto 0).comp hτtop).add (Tendsto.mul_const _ ?_)).add tendsto_const_nhds
      have h := ((hcut.tendsto 0).comp hτtop).const_sub 1
      rwa [(radialCut_spec (by linarith : 0 < 4 * c)).2.2.1 ((0, 0) : ℝ × ℝ) (by simp; linarith),
        sub_zero] at h
    · refine ((hm.comp hτbot).add (Tendsto.mul_const _ ?_)).add tendsto_const_nhds
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hτbot.eventually (eventually_le_atBot (-(1 + 8 * c)))] with s hs
      rw [(radialCut_spec (by linarith : 0 < 4 * c)).2.2.2 _ (by simp only; nlinarith), sub_self]
  · refine hhalf Real.exp (fun _ => 0) hexp continuous_const (fun s => (Real.exp_pos s).ne')
      (fun s => twist_upper c (Real.exp_pos s)) ?_ ?_
    · exact ((hp.comp Real.tendsto_exp_atTop).add tendsto_const_nhds).add tendsto_const_nhds
    · exact (((hφc.tendsto 0).comp Real.tendsto_exp_atBot).add tendsto_const_nhds).add
        tendsto_const_nhds

/-- A matrix as a real linear map. -/
def matrixMap (M : Matrix (Fin d) (Fin d) ℂ) : RealLinearMaps d :=
  LinearMap.toContinuousLinearMap ((Matrix.mulVecLin M).restrictScalars ℝ)

/-- The value of the map of a matrix. -/
@[simp]
theorem matrixMap_apply (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : matrixMap M v = M *ᵥ v :=
  rfl

/-- The map of an invertible matrix is invertible and commutes with multiplication by `i`. -/
theorem matrixMap_spec {M : Matrix (Fin d) (Fin d) ℂ} (h : M.det ≠ 0) :
    IsUnit (matrixMap M) ∧ Commute (matrixMap M) (mulI d) :=
  ⟨isUnit_of_injective fun _ hv => Matrix.eq_zero_of_mulVec_eq_zero h hv,
    ContinuousLinearMap.ext fun v => by simp [Matrix.mulVec_smul]⟩

/-- **The end of a gauge.** A basis times rotations of speeds `φ` is a path of maps whose
derivative is the path times the multiplication by `i φ`. -/
theorem exists_end_path (E : Matrix (Fin d) (Fin d) ℂ) (φ : Fin d → ℝ) :
    ∃ P : ℝ → RealLinearMaps d, (∀ x, P x = matrixMap (E * rotation φ x)) ∧
      ∀ x, ∃ P', HasDerivAt P P' x ∧ ∀ v, P' v = P x fun k => (φ k * Complex.I) * v k := by
  obtain ⟨G, hG, hGM⟩ := CR.exists_field_of_matrix
    (M := fun p : ℝ × ℝ => E * rotation φ p.1) (fun i j => contDiff_iff_contDiffAt.2 fun p =>
      contDiffWithinAt_univ.1 (contDiffWithinAt_mul_entry (P := fun _ => E)
        (fun _ _ => contDiffWithinAt_const)
        (fun i j => contDiffWithinAt_rotation φ contDiff_fst.contDiffWithinAt i j) i j))
  refine ⟨fun x => G (x, 0), fun x => ContinuousLinearMap.ext fun v => by rw [hGM]; rfl,
    fun x => ⟨fderiv ℝ G (x, 0) (1, 0), (hG.differentiable (by simp) (x, 0)).hasFDerivAt
      |>.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0)), fun v => ?_⟩⟩
  have h := CR.fderiv_field_end hG hGM isOpen_univ
    (E := E) (φ := φ) (fun _ _ _ => rfl) x (mem_univ (0 : ℝ)) v
  have h0 : fderiv ℝ G (x, 0) (0, 1) = 0 := by
    refine ((hG.differentiable (by simp) (x, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id 0))).unique
      ((hasDerivAt_const (0 : ℝ) (G (x, 0))).congr_of_eventuallyEq (Eventually.of_forall fun t =>
        ContinuousLinearMap.ext fun w => by simp only [Function.comp_apply, hGM]))
  simpa [h0] using h

/-- **The gauge on the punctured strip.** For totally real subspaces `Fa` on the right edge and
`F` on the two halves of the left edge with angles at the three ends, a smooth field of invertible
complex linear maps on the punctured strip that carries `ℝ^d` to them and is deep in each end a
path `P` with `P' = P (i φ)` in the abscissa of that end; the floors of the speeds over `π` give
the changes of argument along the three edges. -/
theorem exists_punctured_gauge (hd : 1 ≤ d) {Fa F : ℝ → Submodule ℝ (Fin d → ℂ)}
    (ha : IsTotallyRealPath Fa) (hc : IsTotallyRealPath fun s => F (Real.exp s))
    (hb : IsTotallyRealPath fun s => F (-Real.exp (-s))) {θv θx θy : Fin d → ℝ}
    (hθv : HasEndAngles F Fa atTop θv) (hθx : HasEndAngles F Fa atBot θx)
    (hθy : HasEndAngles (fun s => F (Real.exp s)) (fun s => F (-Real.exp s)) atBot θy) :
    ∃ (aa ab ac : ℝ) (G : ℝ × ℝ → RealLinearMaps d) (Pv Px Py : ℝ → RealLinearMaps d)
      (φv φx φy : Fin d → ℝ) (T : ℝ),
      IsArgumentChange Fa aa ∧ IsArgumentChange (fun s => F (-Real.exp (-s))) ab ∧
      IsArgumentChange (fun s => F (Real.exp s)) ac ∧
      ContDiffOn ℝ ∞ G triangleStrip ∧
      (∀ p ∈ triangleStrip, IsUnit (G p) ∧ Commute (G p) (mulI d)) ∧
      (∀ t v, G (1, t) v ∈ Fa t ↔ ∀ k, (v k).im = 0) ∧
      (∀ t, t ≠ 0 → ∀ v, G (0, t) v ∈ F t ↔ ∀ k, (v k).im = 0) ∧
      (∀ p ∈ triangleStrip, (T ≤ p.2 → G p = Pv p.1) ∧ (p.2 ≤ -T → G p = Px p.1) ∧
        ((cornerCoord p).2 ≤ -T → G p = Py (cornerCoord p).1)) ∧
      (∀ x, ∃ P', HasDerivAt Pv P' x ∧ ∀ v, P' v = Pv x fun k => (φv k * Complex.I) * v k) ∧
      (∀ x, ∃ P', HasDerivAt Px P' x ∧ ∀ v, P' v = Px x fun k => (φx k * Complex.I) * v k) ∧
      (∀ x, ∃ P', HasDerivAt Py P' x ∧ ∀ v, P' v = Py x fun k => (φy k * Complex.I) * v k) ∧
      (∀ k, ∀ n : ℤ, φv k ≠ n * π ∧ φx k ≠ n * π ∧ φy k ≠ n * π) ∧
      ((∑ k, ⌊φv k / π⌋ - ∑ k, ⌊φx k / π⌋ - ∑ k, ⌊φy k / π⌋ : ℤ) : ℝ) =
        (aa - ab - ac + ∑ k, θy k - ∑ k, θv k + ∑ k, θx k) / π := by
  obtain ⟨E, c, g, hE, hc0, hc64, hgs, hgd, hg1, hgF⟩ := exists_left_edge_frame hc hb hθy
  obtain ⟨ga, hga, hgad, hgaF⟩ := CR.exists_frame ha
  set g₁ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => E⁻¹ * ga t with hg₁
  have hg₁s : ∀ i j, ContDiff ℝ ∞ fun t => g₁ t i j := fun i j =>
    contDiff_iff_contDiffAt.2 fun t => contDiffWithinAt_univ.1
      (contDiffWithinAt_mul_entry (P := fun _ => E⁻¹) (fun _ _ => contDiffWithinAt_const)
        (fun i j => (hga i j).contDiffWithinAt) i j)
  have hg₁d : ∀ t, (g₁ t).det ≠ 0 := fun t => by
    rw [det_mul]
    exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ hE.isUnit).ne_zero (hgad t)
  have hg₁F : ∀ t, Submodule.span ℝ (range (E * g₁ t).col) = Fa t := fun t => by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hE.isUnit, hgaF]
  obtain ⟨hus, huI, hu0, hu1⟩ := radialCut_spec hc0
  obtain ⟨hvs, -, hv0, hv1⟩ := radialCut_spec (by linarith : 0 < 4 * c)
  have htw : ∀ p : ℝ × ℝ, 1 / 2 ≤ |p.1| ∨ 1 / 2 ≤ |p.2| → twist c p = 0 ∧ radialCut c p = 1 :=
    fun p h => by
    have : 8 * c ≤ p.1 ^ 2 + p.2 ^ 2 := by
      rcases h with h | h <;> nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]
    exact ⟨by rw [twist, hv1 p (by linarith)]; ring, hu1 p (by linarith)⟩
  have hfar : ∀ t, 1 ≤ |t| →
      Submodule.span ℝ (range (E * g t).col) = F t := fun t ht => by
    have h := hgF t (fun h0 => by rw [h0, abs_zero] at ht; linarith)
    rwa [(htw (0, t) (Or.inr (by simp only; linarith))).1, rotation_zero, mul_one] at h
  have hθv' := hasEndAngles_of_mulVec (g₀ := g) (g₁ := g₁) hθv hE
    ((eventually_ge_atTop 1).mono fun t ht => hfar t (ht.trans (le_abs_self t)))
    (Eventually.of_forall hg₁F)
  have hθx' := hasEndAngles_of_mulVec (g₀ := g) (g₁ := g₁) hθx hE
    ((eventually_le_atBot (-1)).mono fun t ht => hfar t (by linarith [neg_abs_le t]))
    (Eventually.of_forall hg₁F)
  obtain ⟨a₀, a₁, M, Em, Ep, φm, φp, T₁, ha₀, ha₁, hT₁, hMs, hMd, hM0, hM1, hMm, hMp, hφm, hφp,
    hind⟩ := CR.exists_gauge hd (isTotallyRealPath_span_col hgs hgd)
      (isTotallyRealPath_span_col hg₁s hg₁d) hθv' hθx'
  obtain ⟨ab, ac, hab, hac, hsum⟩ := exists_argumentChange_halves hE hc0 hgF ha₀
  have haa : IsArgumentChange Fa a₁ := by
    obtain ⟨e, φ, hec, hφc, hef, p, m, hp, hm, rfl⟩ := ha₁
    refine ⟨fun t k => E *ᵥ e t k, fun t => φ t + Complex.arg E.det,
      continuous_pi fun k => Continuous.matrix_mulVec continuous_const
        ((continuous_apply k).comp hec), hφc.add continuous_const, fun t => ?_,
      p + Complex.arg E.det, m + Complex.arg E.det, hp.add tendsto_const_nhds,
      hm.add tendsto_const_nhds, by ring⟩
    obtain ⟨hs, r, hr, hrd⟩ := hef t
    refine ⟨?_, r * ‖E.det‖, mul_pos hr (norm_pos_iff.2 hE), ?_⟩
    · rw [← hg₁F t]
      have e1 : range (fun k => E *ᵥ e t k) =
          (E.mulVecLin.restrictScalars ℝ) '' range (e t) :=
        range_comp (E.mulVecLin.restrictScalars ℝ) (e t)
      rw [e1, ← Submodule.map_span, hs, Submodule.map_span, ← range_comp]
      congr 2
    · rw [show Matrix.of (fun k => E *ᵥ e t k) = Matrix.of (e t) * Eᵀ by
          ext k i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm],
        det_mul, det_transpose, hrd]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I E.det]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
  -- the constant at the puncture, made the identity
  have hM00 : ∀ v, M (0, 0) *ᵥ v ∈
      Submodule.span ℝ (range (1 : Matrix (Fin d) (Fin d) ℂ).col) ↔ ∀ k, (v k).im = 0 := fun v => by
    have h := hM0 0 v
    rwa [hg1 0 (by linarith)] at h
  obtain ⟨R₀, hR₀⟩ := CR.exists_real_mul_of_span_le (g := (1 : Matrix (Fin d) (Fin d) ℂ))
    (h := M (0, 0)) (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      rw [← Matrix.mulVec_single_one]
      exact (hM00 _).2 fun j => by rcases eq_or_ne j k with h | h <;> simp [h]))
  rw [one_mul] at hR₀
  have hR₀d : R₀.det ≠ 0 := fun h => hMd (0, 0) (by rw [hR₀, ← RingHom.map_det, h, map_zero])
  set k₀ : Fin d := ⟨0, hd⟩
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      0 < (Matrix.diagonal (Function.update 1 k₀ ε) * R₀⁻¹).det := by
    simp only [Matrix.det_mul, CR.det_flip]
    rcases lt_or_gt_of_ne (Matrix.isUnit_nonsing_inv_det _ hR₀d.isUnit).ne_zero with h | h
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  obtain ⟨γ, hγs, hγd, hγ0, hγ1⟩ := exists_smooth_path_of_det_pos hpos
  set N : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update 1 k₀ ε) with hN
  have hNN : N * N = 1 := by
    rw [hN, diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases hk : k = k₀ <;> simp [hk, hε]
  set Rr : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ := fun p => N * γ (1 - radialCut c p) with hRr
  have hRrd : ∀ p, (Rr p).det ≠ 0 := fun p => by
    refine fun h => ?_
    rw [hRr, det_mul, mul_eq_zero] at h
    rcases h with h | h
    · have := congrArg Matrix.det hNN
      rw [det_mul, h, zero_mul, det_one] at this
      exact zero_ne_one this
    · exact (hγd _).ne' h
  set H : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ := fun p =>
    E * rotation θy (twist c p) * (M (radialCut c p • p) * Complex.ofRealHom.mapMatrix (Rr p))
    with hH
  have hHd : ∀ p, (H p).det ≠ 0 := fun p => by
    simp only [hH, det_mul]
    exact mul_ne_zero (mul_ne_zero hE (det_rotation_ne_zero _ _))
      (mul_ne_zero (hMd _) (CR.det_ofReal_ne_zero (hRrd p)))
  have hHs : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) triangleStrip := by
    intro i j p hp
    refine contDiffWithinAt_mul_entry (P := fun p => E * rotation θy (twist c p))
      (fun i j => contDiffWithinAt_mul_entry (P := fun _ => E) (fun _ _ => contDiffWithinAt_const)
        (fun i j => contDiffWithinAt_rotation θy
          ((contDiffWithinAt_const.sub hvs.contDiffWithinAt).mul (contDiffOn_cornerCoord p hp).fst)
          i j) i j)
      (fun i j => contDiffWithinAt_mul_entry (P := fun p => M (radialCut c p • p))
        (fun i j => ((hMs i j).comp (hus.smul contDiff_id)).contDiffWithinAt)
        (fun i j => ?_) i j) i j
    exact (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ fun p => Rr p i j by
      simp only [hRr, Matrix.mul_apply]
      exact ContDiff.sum fun k _ => contDiff_const.mul
        ((hγs k j).comp (contDiff_const.sub hus)))).contDiffWithinAt
  obtain ⟨R₁, -, hsmall⟩ := exists_corner_small (ε := min (Real.sqrt (c / 2)) (1 / 4))
    (lt_min (Real.sqrt_pos.2 (by linarith)) (by norm_num))
  set T := max T₁ (max (R₁ + 1) 1) with hT
  have hT₁' : T₁ ≤ T := le_max_left _ _
  have hTR : R₁ + 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT1 : 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  set Nc : Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix N with hNc
  have hcomm : ∀ (φ : Fin d → ℝ) x, rotation φ x * Nc = Nc * rotation φ x := fun φ x => by
    simp only [hNc, hN, rotation, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _),
      diagonal_mul_diagonal]
    congr 1
    funext k
    exact mul_comm _ _
  obtain ⟨Pv, hPv, hPv'⟩ := exists_end_path (E * Ep * Nc) φp
  obtain ⟨Px, hPx, hPx'⟩ := exists_end_path (E * Em * Nc) φm
  obtain ⟨Py, hPy, hPy'⟩ := exists_end_path E θy
  have hfarH : ∀ p : ℝ × ℝ, 1 / 2 ≤ |p.1| ∨ 1 / 2 ≤ |p.2| → H p = E * (M p * Nc) := fun p h => by
    obtain ⟨h1, h2⟩ := htw p h
    simp only [hH, hRr, h1, h2, rotation_zero, mul_one, one_smul, sub_self, hγ0 0 le_rfl, hNc]
  refine ⟨a₁, ab, ac, fun p => matrixMap (H p), Pv, Px, Py, φp, φm, θy, T, haa, hab, hac,
    contDiffOn_clm_apply.2 fun v => ?_, fun p _ => matrixMap_spec (hHd p), fun t v => ?_,
    fun t ht v => ?_, fun p hp => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, hPv', hPx', hPy',
    fun k n => ⟨hφp k n, hφm k n, fun h => ?_⟩, ?_⟩
  · refine contDiffOn_pi.2 fun i => ?_
    simp only [matrixMap_apply, Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ => (hHs i j).mul contDiffOn_const
  · simp only [matrixMap_apply]
    rw [hfarH _ (Or.inl (by norm_num)), ← mulVec_mulVec, ← hg₁F t, mulVec_mem_span_col_mul hE,
      ← mulVec_mulVec, hM1]
    exact real_mulVec_iff (fun h => by
      have := congrArg Matrix.det hNN
      rw [det_mul, h, zero_mul, det_one] at this
      exact zero_ne_one this) v
  · simp only [matrixMap_apply, hH]
    rw [← mulVec_mulVec, ← hgF t ht, mulVec_mem_span_col_mul
      (by rw [det_mul]; exact mul_ne_zero hE (det_rotation_ne_zero _ _)), ← mulVec_mulVec]
    have e : g t = g (radialCut c (0, t) * t) := by
      by_cases h2 : t ^ 2 ≤ 2 * c
      · have hu := huI ((0, t) : ℝ × ℝ)
        rw [hg1 t (by linarith), hg1 _ (by
          rw [mul_pow]
          linarith [mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ (n := 2) hu.1 hu.2)])]
      · rw [hu1 (0, t) (by simpa using (not_le.1 h2).le), one_mul]
    rw [e, show radialCut c (0, t) • ((0, t) : ℝ × ℝ) = (0, radialCut c (0, t) * t) by simp, hM0]
    exact real_mulVec_iff (hRrd _) v
  · have hp2 : 1 / 2 ≤ |p.2| := by linarith [le_abs_self p.2]
    simp only
    rw [hPv, hfarH p (Or.inr hp2), show M p = Ep * rotation φp p.1 from hMp p.1 p.2 (by linarith),
      mul_assoc Ep, hcomm]
    simp only [mul_assoc]
  · have hp2 : 1 / 2 ≤ |p.2| := by linarith [neg_abs_le p.2]
    simp only
    rw [hPx, hfarH p (Or.inr hp2), show M p = Em * rotation φm p.1 from hMm p.1 p.2 (by linarith),
      mul_assoc Em, hcomm]
    simp only [mul_assoc]
  · have hn := hsmall p hp (by linarith)
    rw [lt_min_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ c := by
      have h2 := Real.sq_sqrt (by linarith : 0 ≤ c / 2)
      nlinarith [sq_abs p.1, sq_abs p.2, hn.1.1, hn.1.2, abs_nonneg p.1, abs_nonneg p.2]
    rw [hPy]
    simp only [hH, hRr, twist, hu0 p hsq, hv0 p (by linarith), sub_zero, one_mul, zero_smul,
      hγ1 1 le_rfl, show M (0 : ℝ × ℝ) = M (0, 0) from rfl, hR₀, ← map_mul, ← mul_assoc N, hNN,
      Matrix.mul_nonsing_inv _ hR₀d.isUnit, map_one, mul_one]
  · have hmem := (hasEndAngles_iff.1 hθy).1 k
    rw [h] at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left h1 Real.pi_pos.le
    have hn1 : (n : ℝ) < 1 := by
      rwa [mul_lt_iff_lt_one_left Real.pi_pos] at h2
    have : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hn0, by exact_mod_cast hn1⟩
    omega
  · have h0 : ∑ k, ⌊θy k / π⌋ = 0 := Finset.sum_eq_zero fun k _ => Int.floor_eq_iff.2
      ⟨by simpa using div_nonneg ((hasEndAngles_iff.1 hθy).1 k).1.le Real.pi_pos.le,
        by simpa using (div_lt_one Real.pi_pos).2 ((hasEndAngles_iff.1 hθy).1 k).2⟩
    rw [h0, sub_zero, hind, hsum]
    ring

end FloerAnalysis.Punctured

/-
A global frame of the push forward of the line of a branched system.
-/
import Canon.Lemmas.Analysis.Calculus.MatrixFrame
import Canon.Lemmas.BorderedFloer.Strips.Index.PushProjection
import Canon.Lemmas.FloerAnalysis.CR.Gauge

/-!
# Frames of the push forward

The ranges of the projections of the push forward have over the strip a frame that is real on both
edges and near each end is a fixed frame times rotations, after the turn by the speed of the frames
of the charts there: a complex frame is corrected by the gauge of the two paths of its real parts.

## Main definitions and results

* `BorderedFloer.Strips.Index.PushFrame`: projections with such a frame.
* `BorderedFloer.Strips.Index.nonempty_pushFrame`: there is one.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function FloerAnalysis HeegaardFloer StripCover RowProjection

noncomputable section

namespace BorderedFloer.Strips.Index

/-- The real span of the columns of an invertible matrix is totally real. -/
theorem isTotallyReal_span_col {d : ℕ} {u : Matrix (Fin d) (Fin d) ℂ} (hu : u.det ≠ 0) :
    IsTotallyReal (Submodule.span ℝ (range u.col)) := by
  have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det u).2 hu.isUnit)
  refine ⟨?_, fun v hv hIv => ?_⟩
  · have hli : LinearIndependent ℝ u.col :=
      (Matrix.mulVec_injective_iff.1 hinj).restrict_scalars
        (fun a b h => Complex.ofReal_injective (by simpa [Complex.real_smul] using h))
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  · obtain ⟨w, rfl⟩ : ∃ w, u *ᵥ w = v := ⟨u⁻¹ *ᵥ v, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu.isUnit, Matrix.one_mulVec]⟩
    rw [← Matrix.mulVec_smul, CR.mulVec_mem_span_col_iff hu] at hIv
    rw [CR.mulVec_mem_span_col_iff hu] at hv
    have hw : w = 0 := funext fun k => Complex.ext (by simpa using hIv k) (hv k)
    rw [hw, Matrix.mulVec_zero]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}
  {S S' : Linear.GluingSystem ι 1}

/-- The projections of the push forward with a frame of their ranges that is real on the edges
and near the ends a fixed frame times rotations, turned by the speed of the end charts. -/
structure PushFrame (D : BranchedSystem X g S S') where
  /-- The projections. -/
  proj : ℝ × ℝ → Matrix D.Column D.Column ℂ
  /-- They are those of the matrices of sheets. -/
  proj_eq : ∀ {W : Set (ℝ × ℝ)} (M : D.toBranchedCharts.Sheets W), ∀ y ∈ W ∩ strip,
    proj y = rowProj (D.sheetMatrix M y)
  /-- The frame. -/
  frame : ℝ × ℝ → Matrix D.Column (Fin g) ℂ
  /-- It is smooth. -/
  smooth : ∀ n j, ContDiffOn ℝ ∞ (fun y => frame y n j) strip
  /-- It lies in the ranges. -/
  proj_frame : ∀ y ∈ strip, proj y * frame y = frame y
  /-- Its columns are independent. -/
  injective : ∀ y ∈ strip, ∀ v, frame y *ᵥ v = 0 → v = 0
  /-- It spans the ranges. -/
  frame_colSolve : ∀ y ∈ strip, frame y * colSolve (frame y) = proj y
  /-- It is real on the edges. -/
  real : ∀ y ∈ strip, y.1 = 0 ∨ y.1 = 1 → ∀ n j, (frame y n j).im = 0
  /-- A height beyond which the coefficients and the frame are those of the ends. -/
  time : ℝ
  /-- It is above the height of the charts. -/
  height_lt : D.height < time
  /-- The frame at the upper end. -/
  top : Matrix D.Column (Fin g) ℂ
  /-- The frame at the lower end. -/
  bot : Matrix D.Column (Fin g) ℂ
  /-- The speeds at the upper end. -/
  speedTop : Fin g → ℝ
  /-- The speeds at the lower end. -/
  speedBot : Fin g → ℝ
  /-- They are no multiples of `π`. -/
  speed_ne : ∀ k (m : ℤ), speedTop k ≠ m * Real.pi ∧ speedBot k ≠ m * Real.pi
  /-- The frame near the upper end. -/
  frame_top : ∀ y ∈ strip, time ≤ y.2 → ∀ n j, frame y n j =
    Complex.exp (((y.1 * (speedTop j - D.angle) : ℝ) : ℂ) * Complex.I) * top n j
  /-- The frame near the lower end. -/
  frame_bot : ∀ y ∈ strip, y.2 ≤ -time → ∀ n j, frame y n j =
    Complex.exp (((y.1 * (speedBot j - D.angle) : ℝ) : ℂ) * Complex.I) * bot n j

variable (D : BranchedSystem X g S S') [CompactSpace X]

/-- **Frames exist.** -/
theorem nonempty_pushFrame (hg : 1 ≤ g) : Nonempty (PushFrame D) := by
  obtain ⟨Q, hQs, hQeq, hQP, hQr, hQt, hQb⟩ := D.exists_pushProjection
  -- a complex frame
  obtain ⟨F, T₀, Fp, Fm, hFs, hF, hFp, hFm⟩ := ProjectionTransport.exists_matrix_frame (𝕜 := ℂ)
    (P := Q) (g := g) (R := D.height) (Pp := D.endTopProj) (Pm := D.endBotProj) hQs
    (fun y hy => (hQP y hy).1) (fun y hy => (hQP y hy).2.2) hQt hQb
  have hedge : ∀ e ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, (e, t) ∈ strip ∧ (e = 0 ∨ e = 1) := by
    rintro e (rfl | rfl) t
    · exact ⟨⟨left_mem_Icc.2 zero_le_one, trivial⟩, .inl rfl⟩
    · exact ⟨⟨right_mem_Icc.2 zero_le_one, trivial⟩, .inr rfl⟩
  have hQre : ∀ e ∈ ({0, 1} : Set ℝ), ∀ t,
      (((Q (e, t)).map Complex.re).map Complex.ofReal) = Q (e, t) := fun e he t => by
    ext m n
    exact Complex.ext rfl (hQr _ (hedge e he t).1 (hedge e he t).2 m n).symm
  have hreal : ∀ e ∈ ({0, 1} : Set ℝ), ∃ (u : ℝ → Matrix (Fin g) (Fin g) ℂ) (T : ℝ),
      (∀ i j, ContDiff ℝ ∞ fun t => u t i j) ∧ (∀ t, (u t).det ≠ 0) ∧
      (∀ t, T ≤ t → u t = u T) ∧ (∀ t, t ≤ -T → u t = u (-T)) ∧
      ∀ t v, v ∈ Submodule.span ℝ (range (u t).col) ↔ ∀ n, ((F (e, t) *ᵥ v) n).im = 0 := by
    intro e he
    have hQi : ∀ y : ℝ × ℝ, (Q (e, y.2)).map Complex.re * (Q (e, y.2)).map Complex.re =
        (Q (e, y.2)).map Complex.re := fun y => by
      refine Matrix.map_injective Complex.ofReal_injective ?_
      rw [show (Complex.ofReal : ℝ → ℂ) = ⇑Complex.ofRealHom from rfl]
      beta_reduce
      rw [Matrix.map_mul,
        show (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal from rfl, hQre e he,
        (hQP _ (hedge e he y.2).1).1]
    have hQtr : ∀ y : ℝ × ℝ, ((Q (e, y.2)).map Complex.re).trace = g := fun y => by
      refine Complex.ofReal_injective ?_
      push_cast
      rw [← (hQP _ (hedge e he y.2).1).2.2]
      conv_rhs => rw [← hQre e he y.2]
      simp [Matrix.trace, Complex.ofReal_sum]
    obtain ⟨U, T₁, Up, Um, hUs, hU, hUp, hUm⟩ := ProjectionTransport.exists_matrix_frame (𝕜 := ℝ)
      (P := fun y : ℝ × ℝ => (Q (e, y.2)).map Complex.re) (g := g) (R := D.height)
      (Pp := D.endTopProj.map Complex.re) (Pm := D.endBotProj.map Complex.re)
      (fun i j => Complex.reCLM.contDiff.comp_contDiffOn ((hQs i j).comp
        (contDiff_const.prodMk contDiff_snd).contDiffOn fun y _ => (hedge e he y.2).1))
      (fun y _ => hQi y) (fun y _ => hQtr y) (fun y _ hy => by rw [hQt _ (hedge e he y.2).1 hy])
      fun y _ hy => by rw [hQb _ (hedge e he y.2).1 hy]
    set u : ℝ → Matrix (Fin g) (Fin g) ℂ := fun t =>
      colSolve (F (e, t)) * (U (0, t)).map Complex.ofReal
    have hstrip : ∀ t : ℝ, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t =>
      ⟨left_mem_Icc.2 zero_le_one, trivial⟩
    have hFu : ∀ t, F (e, t) * u t = (U (0, t)).map Complex.ofReal := fun t => by
      have h := congrArg (fun M : Matrix D.Column (Fin g) ℝ => M.map Complex.ofRealHom)
        (hU _ (hstrip t)).1
      simp only [Matrix.map_mul] at h
      rw [← Matrix.mul_assoc, mul_colSolve_eq (hF _ (hedge e he t).1).2
        (hQP _ (hedge e he t).1).1 (hQP _ (hedge e he t).1).2.1
        ((hQP _ (hedge e he t).1).2.2.trans (by simp)) (hF _ (hedge e he t).1).1,
        ← hQre e he t]
      exact h
    have hUinj : ∀ t (c : Fin g → ℂ),
        (∀ n, (((U (0, t)).map Complex.ofReal *ᵥ c) n).im = 0) → ∀ k, (c k).im = 0 := by
      intro t c hc k
      refine congrFun ((hU _ (hstrip t)).2 (fun k => (c k).im) (funext fun n => ?_)) k
      refine Eq.trans ?_ (hc n)
      simp [Matrix.mulVec, dotProduct]
    have hdet : ∀ t, (u t).det ≠ 0 := fun t h0 => by
      obtain ⟨c, hc, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 : (U (0, t)).map Complex.ofReal *ᵥ c = 0 := by
        rw [← hFu, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      have him := hUinj t c fun n => by rw [h1]; rfl
      refine hc (funext fun k => Complex.ext ?_ (him k))
      refine congrFun ((hU _ (hstrip t)).2 (fun k => (c k).re) (funext fun n => ?_)) k
      refine Eq.trans ?_ (congrArg Complex.re (congrFun h1 n))
      simp [Matrix.mulVec, dotProduct]
    refine ⟨u, max T₀ T₁, fun i j => ?_, hdet, fun t ht => ?_, fun t ht => ?_, fun t v => ?_⟩
    · refine contDiffOn_univ.1 (contDiffOn_mul (fun a b => (contDiffOn_colSolve hFs
        (fun y hy => (hF y hy).2) a b).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun t _ => (hedge e he t).1) (fun a b => Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((hUs a b).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ => hstrip t)) i j)
    · simp [u, hFp (e, t) (le_of_max_le_left ht), hUp (0, t) (le_of_max_le_right ht),
        hFp (e, max T₀ T₁) (le_max_left _ _), hUp (0, max T₀ T₁) (le_max_right _ _)]
    · simp only [u]
      rw [hFm (e, t) (by linarith [le_max_left T₀ T₁]),
          hUm (0, t) (by linarith [le_max_right T₀ T₁]),
        hFm (e, -max T₀ T₁) (by simp), hUm (0, -max T₀ T₁) (by simp)]
    · obtain ⟨c, rfl⟩ : ∃ c, u t *ᵥ c = v := ⟨(u t)⁻¹ *ᵥ v, by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet t).isUnit, Matrix.one_mulVec]⟩
      rw [CR.mulVec_mem_span_col_iff (hdet t), Matrix.mulVec_mulVec, hFu]
      exact ⟨fun h n => by simp [Matrix.mulVec, dotProduct, h], hUinj t c⟩
  obtain ⟨u₀, S₀, hu₀s, hu₀d, hu₀p, hu₀m, hu₀⟩ := hreal 0 (by simp)
  obtain ⟨u₁, S₁, hu₁s, hu₁d, hu₁p, hu₁m, hu₁⟩ := hreal 1 (by simp)
  -- the two paths and their angles
  set κ := D.angle
  set z : ℂ := Complex.exp ((κ : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  set F₀ : ℝ → Submodule ℝ (Fin g → ℂ) := fun t => Submodule.span ℝ (range (u₀ t).col)
  set F₁ : ℝ → Submodule ℝ (Fin g → ℂ) := fun t => Submodule.span ℝ (range (z • u₁ t).col)
  have hzdet : ∀ (w : ℂ), w ≠ 0 → ∀ {u : Matrix (Fin g) (Fin g) ℂ}, u.det ≠ 0 → (w • u).det ≠ 0 :=
    fun w hw u hu => by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hw) hu
  have hspan : ∀ (w : ℂ), w ≠ 0 → ∀ {u : Matrix (Fin g) (Fin g) ℂ}, u.det ≠ 0 → ∀ v,
      v ∈ Submodule.span ℝ (range (w • u).col) ↔ w⁻¹ • v ∈ Submodule.span ℝ (range u.col) := by
    intro w hw u hu v
    obtain ⟨c, rfl⟩ : ∃ c, (w • u) *ᵥ c = v := ⟨(w • u)⁻¹ *ᵥ v, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hzdet w hw hu).isUnit,
        Matrix.one_mulVec]⟩
    rw [CR.mulVec_mem_span_col_iff (hzdet w hw hu), Matrix.smul_mulVec, inv_smul_smul₀ hw,
      CR.mulVec_mem_span_col_iff hu]
  have hF₁ : ∀ t v, v ∈ F₁ t ↔ ∀ n, (z⁻¹ * (F (1, t) *ᵥ v) n).im = 0 := fun t v => by
    rw [hspan z hz (hu₁d t), hu₁, Matrix.mulVec_smul]
    rfl
  have htr : ∀ {u : ℝ → Matrix (Fin g) (Fin g) ℂ}, (∀ i j, ContDiff ℝ ∞ fun t => u t i j) →
      (∀ t, (u t).det ≠ 0) → IsTotallyRealPath fun t => Submodule.span ℝ (range (u t).col) :=
    fun hs hd => ⟨fun t => isTotallyReal_span_col (hd t), _,
      contDiff_pi.2 fun k => contDiff_pi.2 fun i => hs i k, fun t => rfl⟩
  set θ : ℝ := κ - ⌊κ / Real.pi⌋ * Real.pi with hθdef
  have hθ : θ ∈ Ioo 0 Real.pi := by
    have h1 := Int.floor_le (κ / Real.pi)
    have h2 := Int.lt_floor_add_one (κ / Real.pi)
    rw [le_div_iff₀ Real.pi_pos] at h1
    rw [div_lt_iff₀ Real.pi_pos] at h2
    exact ⟨sub_pos.2 (h1.lt_of_ne fun h => D.angle_ne _ h.symm), by linarith⟩
  set T := max (max T₀ (max S₀ S₁)) (D.height + 1)
  have hT : T₀ ≤ T ∧ S₀ ≤ T ∧ S₁ ≤ T ∧ D.height < T :=
    ⟨(le_max_left _ _).trans' (le_max_left _ _), (le_max_left _ _).trans' ((le_max_right _ _).trans'
      (le_max_left _ _)), (le_max_left _ _).trans' ((le_max_right _ _).trans' (le_max_right _ _)),
      (lt_add_one _).trans_le (le_max_right _ _)⟩
  have hangles : ∀ (l : Filter ℝ) (t₀ : ℝ),
      (∀ᶠ t in l, u₀ t = u₀ t₀ ∧ u₁ t = u₁ t₀ ∧ F (1, t) = F (0, t₀) ∧ F (1, t₀) = F (0, t₀)) →
      HasEndAngles F₀ F₁ l fun _ => θ := by
    intro l t₀ hev
    have hli : LinearIndependent ℂ (u₀ t₀).col := Matrix.mulVec_injective_iff.1
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hu₀d t₀).isUnit))
    set b := basisOfLinearIndependentOfCardEqFinrank' (u₀ t₀).col hli (by simp)
    refine hasEndAngles_iff.2 ⟨fun _ => hθ, b, ?_⟩
    filter_upwards [hev] with t ⟨h0, h1, h2, h3⟩
    have hb : ⇑b = (u₀ t₀).col := coe_basisOfLinearIndependentOfCardEqFinrank' _ hli _
    rw [hb]
    refine ⟨by simp only [F₀, h0], SetLike.ext fun v => ?_⟩
    rw [show (fun k => Complex.exp (θ * Complex.I) • (u₀ t₀).col k) =
      (Complex.exp (θ * Complex.I) • u₀ t₀).col from rfl,
      hspan _ (Complex.exp_ne_zero _) (hu₀d t₀), hu₀, hF₁, h2, Matrix.mulVec_smul]
    have hsign : ∃ r : ℝ, r ≠ 0 ∧ (Complex.exp (θ * Complex.I))⁻¹ = r * z⁻¹ := by
      refine ⟨(-1 : ℝ) ^ ⌊κ / Real.pi⌋, zpow_ne_zero _ (by norm_num), ?_⟩
      rw [← Complex.exp_neg, ← Complex.exp_neg, Complex.ofReal_zpow, Complex.ofReal_neg,
        Complex.ofReal_one, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add,
        hθdef]
      congr 1
      push_cast
      ring
    obtain ⟨r, hr, hrz⟩ := hsign
    refine forall_congr' fun n => ?_
    rw [Pi.smul_apply, smul_eq_mul, hrz, mul_assoc, Complex.im_ofReal_mul, mul_eq_zero,
      or_iff_right hr]
  obtain ⟨-, -, G, Em, Ep, φm, φp, TG, -, -, -, hGs, hGd, hG0, hG1, hGm, hGp, hφm, hφp, -⟩ :=
    CR.exists_gauge hg (htr hu₀s hu₀d) (htr (fun i j => contDiff_const.mul (hu₁s i j))
      fun t => hzdet z hz (hu₁d t))
      (hangles atTop T ((eventually_ge_atTop T).mono fun t ht =>
        ⟨(hu₀p t (hT.2.1.trans ht)).trans (hu₀p T hT.2.1).symm,
          (hu₁p t (hT.2.2.1.trans ht)).trans (hu₁p T hT.2.2.1).symm,
          (hFp (1, t) (hT.1.trans ht)).trans (hFp (0, T) hT.1).symm,
          (hFp (1, T) hT.1).trans (hFp (0, T) hT.1).symm⟩))
      (hangles atBot (-T) ((eventually_le_atBot (-T)).mono fun t ht =>
        ⟨(hu₀m t (by linarith)).trans (hu₀m (-T) (by linarith)).symm,
          (hu₁m t (by linarith)).trans (hu₁m (-T) (by linarith)).symm,
          (hFm (1, t) (by linarith : t ≤ -T₀)).trans (hFm (0, -T) (by linarith : -T ≤ -T₀)).symm,
          (hFm (1, -T) (by linarith : -T ≤ -T₀)).trans
            (hFm (0, -T) (by linarith : -T ≤ -T₀)).symm⟩))
  let Z : ℝ × ℝ → Matrix D.Column (Fin g) ℂ := fun y =>
    Complex.exp ((-(κ * y.1) : ℝ) * Complex.I) • (F y * G y)
  have hGu : ∀ y v, G y *ᵥ v = 0 → v = 0 := fun y v h => Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (hGd y).isUnit) (h.trans (Matrix.mulVec_zero _).symm)
  have hinj : ∀ y ∈ strip, ∀ v, Z y *ᵥ v = 0 → v = 0 := fun y hy v h => by
    rw [Matrix.smul_mulVec, smul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
      ← Matrix.mulVec_mulVec] at h
    exact hGu y v ((hF y hy).2 _ h)
  have hZQ : ∀ y ∈ strip, Q y * Z y = Z y := fun y hy => by
    simp only [Z, Matrix.mul_smul, ← Matrix.mul_assoc, (hF y hy).1]
  have hend : ∀ {E : Matrix (Fin g) (Fin g) ℂ} {Fe : Matrix D.Column (Fin g) ℂ} {φ : Fin g → ℝ}
      (y : ℝ × ℝ), F y = Fe →
      G y = E * Matrix.diagonal (fun k => Complex.exp ((y.1 * φ k : ℝ) * Complex.I)) → ∀ n j,
      Z y n j = Complex.exp (((y.1 * (φ j - κ) : ℝ) : ℂ) * Complex.I) * (Fe * E) n j := by
    intro E Fe φ y hFy hGy n j
    simp only [Z, hFy, hGy, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc,
      Matrix.mul_diagonal]
    rw [mul_comm ((Fe * E) n j), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine ⟨{
    proj := Q
    proj_eq := fun M y hy => hQeq M y hy
    frame := Z
    smooth := fun n j => ?_
    proj_frame := hZQ
    injective := hinj
    frame_colSolve := fun y hy => mul_colSolve_eq (hinj y hy) (hQP y hy).1 (hQP y hy).2.1
      ((hQP y hy).2.2.trans (by simp)) (hZQ y hy)
    real := fun y hy he n j => ?_
    time := max T TG
    height_lt := hT.2.2.2.trans_le (le_max_left _ _)
    top := Fp * Ep
    bot := Fm * Em
    speedTop := φp
    speedBot := φm
    speed_ne := fun k m => ⟨hφp k m, hφm k m⟩
    frame_top := fun y _ ht => hend y (hFp y (hT.1.trans ((le_max_left _ _).trans ht)))
      (hGp y.1 y.2 ((le_max_right _ _).trans ht))
    frame_bot := fun y _ ht => hend y (hFm y (by linarith [le_max_left T TG]))
      (hGm y.1 y.2 (by linarith [le_max_right T TG])) }⟩
  · exact (Complex.contDiff_exp.comp (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_fst).neg)).mul contDiff_const)).contDiffOn.mul
      (contDiffOn_mul hFs (fun a b => (hGs a b).contDiffOn) n j)
  · have hj : ∀ k, ((Pi.single j 1 : Fin g → ℂ) k).im = 0 := fun k => by
      by_cases h : k = j <;> simp [h]
    have hcol : Z y n j = Complex.exp ((-(κ * y.1) : ℝ) * Complex.I) *
        (F y *ᵥ (G y *ᵥ Pi.single j 1)) n := by
      simp [Z, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨y₁, y₂⟩ := y
    rcases he with rfl | rfl
    · rw [hcol]
      simpa using (hu₀ y₂ _).1 ((hG0 y₂ (Pi.single j 1)).2 hj) n
    · rw [hcol]
      have h := (hF₁ y₂ _).1 ((hG1 y₂ (Pi.single j 1)).2 hj) n
      rw [show z⁻¹ = Complex.exp ((-(κ * 1) : ℝ) * Complex.I) by
        rw [← Complex.exp_neg]; congr 1; push_cast; ring] at h
      exact h

end BorderedFloer.Strips.Index

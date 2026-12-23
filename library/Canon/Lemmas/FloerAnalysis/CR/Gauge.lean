/-
A global complex frame of the strip that straightens two paths of totally real subspaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.Frames
import Canon.Lemmas.FloerAnalysis.CR.RealFrame
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The gauge of a Cauchy-Riemann operator on the strip

For two paths of totally real subspaces `F₀`, `F₁` of `ℂ^d` with angles at both ends there is a
smooth field `G` of complex invertible matrices on the plane that carries `ℝ^d` to `F₀ t` at
`(0, t)` and to `F₁ t` at `(1, t)` and is, near each end, a fixed basis times the rotation with
speeds `φ` in the variable `s`.  The speeds are the angles, one of them shifted by `m π`, and `m`
is the expression for the index in the changes of the arguments.

## Main results

* `FloerAnalysis.CR.exists_gauge`.
-/

open Complex Matrix Module Set Filter
open scoped ContDiff Topology

namespace FloerAnalysis.CR

variable {d : ℕ}

/-- Near an end the two paths are the real spans of `E` and of `E` rotated by the angles. -/
theorem exists_end_basis {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} (h₀ : IsTotallyRealPath F₀)
    {l : Filter ℝ} [l.NeBot] {θ : Fin d → ℝ} (h : HasEndAngles F₀ F₁ l θ) :
    ∃ E : Matrix (Fin d) (Fin d) ℂ, E.det ≠ 0 ∧ ∀ᶠ t in l,
      Submodule.span ℝ (range E.col) = F₀ t ∧
      Submodule.span ℝ (range (E * diagonal fun k => exp (θ k * I)).col) = F₁ t := by
  obtain ⟨-, e, he⟩ := hasEndAngles_iff.1 h
  have h1 : ((Matrix.of fun k i => e k i)ᵀ).col = e := rfl
  have h2 : ((Matrix.of fun k i => e k i)ᵀ * diagonal fun k => exp (θ k * I)).col =
      fun k => exp (θ k * I) • e k := by
    ext k i
    simp [Matrix.col_apply, mul_comm]
  obtain ⟨t, ht, -⟩ := he.exists
  refine ⟨(Matrix.of fun k i => e k i)ᵀ,
    det_of_span_ne_zero (h₀.1 t) (by rw [h1, ht]), ?_⟩
  filter_upwards [he] with s hs
  rw [h1, h2, hs.1, hs.2]
  exact ⟨rfl, rfl⟩

/-- A smooth frame of a totally real path, as a matrix with these columns. -/
theorem exists_frame {F : ℝ → Submodule ℝ (Fin d → ℂ)} (h : IsTotallyRealPath F) :
    ∃ g : ℝ → Matrix (Fin d) (Fin d) ℂ, (∀ i j, ContDiff ℝ ∞ fun t => g t i j) ∧
      (∀ t, (g t).det ≠ 0) ∧ ∀ t, Submodule.span ℝ (range (g t).col) = F t := by
  obtain ⟨hF, e, he, hspan⟩ := h
  have hcol : ∀ t, ((Matrix.of (e t))ᵀ).col = e t := fun t => rfl
  exact ⟨fun t => (Matrix.of (e t))ᵀ, fun i j => contDiff_pi.1 (contDiff_pi.1 he j) i,
    fun t => det_of_span_ne_zero (hF t) (by rw [hcol, hspan]), fun t => by rw [hcol, hspan]⟩

/-- An argument of the determinant of a frame is constant where the real span of the frame is. -/
theorem argument_eq_of_span_eq {g : ℝ → Matrix (Fin d) (Fin d) ℂ} (hg : ∀ t, (g t).det ≠ 0)
    {α : ℝ → ℝ} (hα : Continuous α) (hd : ∀ t, (g t).det = ‖(g t).det‖ * exp (α t * I))
    {s : Set ℝ} (hs : IsPreconnected s) {x : ℝ} (hx : x ∈ s)
    (h : ∀ y ∈ s, Submodule.span ℝ (range (g y).col) = Submodule.span ℝ (range (g x).col))
    {y : ℝ} (hy : y ∈ s) : α y = α x := by
  refine argument_eq_of_real_mul_on hs hα hx (fun z hz => ?_) hy
  obtain ⟨r, hr⟩ := exists_real_mul_of_span_le (h z hz).le
  refine ⟨‖(g x).det‖ * r.det / ‖(g z).det‖, ?_⟩
  have hne : ((‖(g z).det‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg z))
  have e1 : (g z).det = (g x).det * (r.det : ℂ) := by
    rw [hr, Matrix.det_mul, ← RingHom.map_det]
    rfl
  rw [hd z, hd x] at e1
  rw [Complex.ofReal_div, Complex.ofReal_mul, div_mul_eq_mul_div, eq_div_iff hne]
  linear_combination e1

/-- The change of an argument of the determinant of a frame is the change along the path. -/
theorem isArgumentChange_of_frame {F : ℝ → Submodule ℝ (Fin d → ℂ)}
    {g : ℝ → Matrix (Fin d) (Fin d) ℂ} (hgc : ∀ i j, ContDiff ℝ ∞ fun t => g t i j)
    (hg : ∀ t, (g t).det ≠ 0) (hspan : ∀ t, Submodule.span ℝ (range (g t).col) = F t)
    {α : ℝ → ℝ} (hα : Continuous α) (hd : ∀ t, (g t).det = ‖(g t).det‖ * exp (α t * I))
    {T : ℝ} (hp : ∀ t, T ≤ t → α t = α T) (hm : ∀ t, t ≤ -T → α t = α (-T)) :
    IsArgumentChange F (α T - α (-T)) := by
  refine ⟨fun t => (g t).col, α, continuous_pi fun k => continuous_pi fun i =>
    (hgc i k).continuous, hα, fun t => ⟨hspan t, ‖(g t).det‖, norm_pos_iff.2 (hg t), ?_⟩,
    α T, α (-T), ?_, ?_, rfl⟩
  · exact (Matrix.det_transpose (g t)).trans (hd t)
  · exact tendsto_nhds_of_eventually_eq ((eventually_ge_atTop T).mono hp)
  · exact tendsto_nhds_of_eventually_eq ((eventually_le_atBot (-T)).mono hm)

/-- The determinant of a diagonal matrix of rotations. -/
theorem det_diagonal_exp (θ : Fin d → ℝ) :
    (diagonal fun k => exp (θ k * I)).det = exp ((∑ k, θ k : ℝ) * I) := by
  rw [Matrix.det_diagonal, ← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]

/-- The real diagonal sign matrix is a matrix of rotations. -/
theorem diagonal_exp_mul_flip (θ : Fin d → ℝ) (k₀ : Fin d) {ε x : ℝ} (hx : exp (x * I) = ε) :
    (diagonal fun k => exp (θ k * I)) *
        Complex.ofRealHom.mapMatrix (diagonal (Function.update 1 k₀ ε)) =
      diagonal fun k => exp ((θ k + if k = k₀ then x else 0 : ℝ) * I) := by
  rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = k₀
  · subst hk
    simp [← hx, ← Complex.exp_add, add_mul]
  · simp [hk]

/-- **The gauge.** A smooth field of complex invertible matrices carrying `ℝ^d` to `F₀` and `F₁`
on the two edges, a fixed basis times rotations of speeds `φm`, `φp` near the ends; the numbers
of multiples of `π` below the speeds differ by the index. -/
theorem exists_gauge (hd : 1 ≤ d) {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₀ : IsTotallyRealPath F₀) (h₁ : IsTotallyRealPath F₁) {θp θm : Fin d → ℝ}
    (hθp : HasEndAngles F₀ F₁ atTop θp) (hθm : HasEndAngles F₀ F₁ atBot θm) :
    ∃ (a₀ a₁ : ℝ) (G : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ) (Em Ep : Matrix (Fin d) (Fin d) ℂ)
      (φm φp : Fin d → ℝ) (T : ℝ),
      IsArgumentChange F₀ a₀ ∧ IsArgumentChange F₁ a₁ ∧ 0 < T ∧
      (∀ i j, ContDiff ℝ ∞ fun x => G x i j) ∧ (∀ x, (G x).det ≠ 0) ∧
      (∀ t v, G (0, t) *ᵥ v ∈ F₀ t ↔ ∀ k, (v k).im = 0) ∧
      (∀ t v, G (1, t) *ᵥ v ∈ F₁ t ↔ ∀ k, (v k).im = 0) ∧
      (∀ s t, t ≤ -T → G (s, t) = Em * diagonal fun k => exp ((s * φm k : ℝ) * I)) ∧
      (∀ s t, T ≤ t → G (s, t) = Ep * diagonal fun k => exp ((s * φp k : ℝ) * I)) ∧
      (∀ k, ∀ n : ℤ, φm k ≠ n * Real.pi) ∧ (∀ k, ∀ n : ℤ, φp k ≠ n * Real.pi) ∧
      ((∑ k, ⌊φp k / Real.pi⌋ - ∑ k, ⌊φm k / Real.pi⌋ : ℤ) : ℝ) =
        (a₁ - a₀ - ∑ k, θp k + ∑ k, θm k) / Real.pi := by
  set k₀ : Fin d := ⟨0, hd⟩
  obtain ⟨g₀, hg₀, hg₀d, hg₀F⟩ := exists_frame h₀
  obtain ⟨g₁, hg₁, hg₁d, hg₁F⟩ := exists_frame h₁
  obtain ⟨Ep, hEp, hEpF⟩ := exists_end_basis h₀ hθp
  obtain ⟨Em, hEm, hEmF⟩ := exists_end_basis h₀ hθm
  obtain ⟨Tp, hTp⟩ := eventually_atTop.1 hEpF
  obtain ⟨Tm, hTm⟩ := eventually_atBot.1 hEmF
  obtain ⟨S, hSp, hSm⟩ : ∃ S, Tp ≤ S ∧ -Tm ≤ S := ⟨max Tp (-Tm), le_max_left _ _, le_max_right _ _⟩
  -- the first edge: a frame equal to the end bases near the ends
  obtain ⟨ε₀, R₀, T₀, hε₀, hT₀, hST₀, hR₀, hR₀d, hR₀m, hR₀p⟩ :=
    exists_normalised_frame k₀ hg₀ hg₀d hEm hEp (T := S)
      (fun t ht => (exists_real_mul_of_span_le
        (by rw [hg₀F, (hTm t (by linarith)).1])).imp fun r hr => hr.symm)
      (fun t ht => (exists_real_mul_of_span_le
        (by rw [hg₀F, (hTp t (by linarith)).1])).imp fun r hr => hr.symm)
  set D₀ : Matrix (Fin d) (Fin d) ℝ := diagonal (Function.update 1 k₀ ε₀) with hD₀
  set G₀ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => g₀ t * Complex.ofRealHom.mapMatrix (R₀ t)
    with hG₀
  have hG₀s : ∀ i j, ContDiff ℝ ∞ fun t => G₀ t i j :=
    contDiff_matrix_mul_entry hg₀ (contDiff_ofReal_matrix hR₀)
  have hG₀d : ∀ t, (G₀ t).det ≠ 0 := fun t => by
    rw [hG₀, Matrix.det_mul]
    exact mul_ne_zero (hg₀d t) (det_ofReal_ne_zero (hR₀d t))
  have hD₀d : D₀.det ≠ 0 := by
    rw [hD₀, det_flip]
    rcases hε₀ with h | h <;> simp [h]
  -- the second edge, read in the first frame
  set h : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => (G₀ t)⁻¹ * g₁ t with hh
  have hhd : ∀ t, (h t).det ≠ 0 := fun t => by
    rw [hh, Matrix.det_mul]
    exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ (hG₀d t).isUnit).ne_zero (hg₁d t)
  have hD : ∀ θ : Fin d → ℝ, (diagonal fun k => exp (θ k * I)).det ≠ 0 := fun θ => by
    rw [det_diagonal_exp]
    exact exp_ne_zero _
  obtain ⟨ε₁, R₁, T₁, hε₁, hT₁, hST₁, hR₁, hR₁d, hR₁m, hR₁p⟩ :=
    exists_normalised_frame k₀ (g := h) (T := T₀)
      (contDiff_matrix_mul_entry (contDiff_matrix_inv hG₀s hG₀d) hg₁) hhd
      (hD θm) (hD θp)
      (fun t ht => by
        obtain ⟨r, hr⟩ := exists_real_mul_of_span_le (g := g₁ t)
          (h := Em * diagonal fun k => exp (θm k * I))
          (by rw [hg₁F, (hTm t (by linarith)).2])
        refine ⟨r, ?_⟩
        simp only [hh, hG₀, hR₀m t ht, mul_assoc, ← hr]
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hEm.isUnit])
      (fun t ht => by
        obtain ⟨r, hr⟩ := exists_real_mul_of_span_le (g := g₁ t)
          (h := Ep * diagonal fun k => exp (θp k * I))
          (by rw [hg₁F, (hTp t (by linarith)).2])
        refine ⟨r * D₀, ?_⟩
        have hc : (diagonal fun k => exp (θp k * I)) * Complex.ofRealHom.mapMatrix D₀ =
            Complex.ofRealHom.mapMatrix D₀ * diagonal fun k => exp (θp k * I) := by
          rw [hD₀, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _),
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          simp [mul_comm]
        simp only [hh, hG₀, hR₀p t ht, map_mul, mul_assoc]
        rw [← mul_assoc (g₁ t), ← hr, mul_assoc Ep, hc, ← mul_assoc Ep,
          Matrix.nonsing_inv_mul_cancel_left]
        rw [Matrix.det_mul]
        exact (mul_ne_zero hEp (det_ofReal_ne_zero hD₀d)).isUnit)
  set M : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => h t * Complex.ofRealHom.mapMatrix (R₁ t)
    with hM
  have hMs : ∀ i j, ContDiff ℝ ∞ fun t => M t i j :=
    contDiff_matrix_mul_entry (contDiff_matrix_mul_entry (contDiff_matrix_inv hG₀s hG₀d) hg₁)
      (contDiff_ofReal_matrix hR₁)
  have hMd : ∀ t, (M t).det ≠ 0 := fun t => by
    rw [hM, Matrix.det_mul]
    exact mul_ne_zero (hhd t) (det_ofReal_ne_zero (hR₁d t))
  -- arguments
  obtain ⟨α₀, hα₀, hα₀d⟩ := exists_argument (continuous_iff_continuousAt.2 fun t =>
    (contDiff_matrix_det hg₀).continuous.continuousAt) hg₀d
  obtain ⟨α₁, hα₁, hα₁d⟩ := exists_argument (contDiff_matrix_det hg₁).continuous hg₁d
  obtain ⟨β, hβ, hβd⟩ := exists_argument (contDiff_matrix_det hMs).continuous hMd
  obtain ⟨U, hU0, hUT₁⟩ : ∃ U : ℝ, 0 < U ∧ T₁ ≤ U :=
    ⟨max T₁ 1, by positivity, le_max_left _ _⟩
  have hβα : ∀ t, ∃ c : ℝ, exp (β t * I) = c * exp ((α₁ t - α₀ t : ℝ) * I) := fun t => by
    refine ⟨‖(g₁ t).det‖ * (R₁ t).det / (‖(g₀ t).det‖ * (R₀ t).det * ‖(M t).det‖), ?_⟩
    have e : (G₀ t).det * (M t).det = (g₁ t).det * ((R₁ t).det : ℂ) := by
      rw [← Matrix.det_mul, hM, hh]
      dsimp only
      rw [← mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (hG₀d t).isUnit, Matrix.det_mul,
        ← RingHom.map_det]
      rfl
    rw [hG₀, Matrix.det_mul, ← RingHom.map_det, hβd t, hα₀d t, hα₁d t] at e
    have n0 : (‖(g₀ t).det‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg₀d t))
    have nM : (‖(M t).det‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hMd t))
    have nR : ((R₀ t).det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hR₀d t)
    simp only [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div,
      Complex.ofReal_mul]
    simp only [Complex.ofRealHom_eq_coe] at e
    have := exp_ne_zero (α₀ t * I)
    generalize exp (β t * I) = b, exp (α₀ t * I) = a₀, exp (α₁ t * I) = a₁ at e this ⊢
    field_simp
    linear_combination e
  have hchange : β U - β (-U) = (α₁ U - α₀ U) - (α₁ (-U) - α₀ (-U)) :=
    sub_eq_sub_of_real_mul hβ (hα₁.sub hα₀) hβα U (-U)
  -- the determinant at the two ends
  have hMm : ∀ t, t ≤ -U → M t = diagonal fun k => exp (θm k * I) := fun t ht =>
    hR₁m t (by linarith)
  have hMp : ∀ t, U ≤ t → M t = (diagonal fun k => exp (θp k * I)) *
      Complex.ofRealHom.mapMatrix (diagonal (Function.update 1 k₀ ε₁)) := fun t ht =>
    hR₁p t (by linarith)
  have hβm : exp (β (-U) * I) = exp ((∑ k, θm k : ℝ) * I) := by
    have := hβd (-U)
    rw [hMm _ le_rfl, det_diagonal_exp, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one,
      one_mul] at this
    exact this.symm
  have hβp : exp (β U * I) = exp ((∑ k, θp k : ℝ) * I) * ε₁ := by
    have := hβd U
    rw [hMp _ le_rfl, Matrix.det_mul, det_diagonal_exp, ← RingHom.map_det, det_flip, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.ofRealHom_eq_coe, Complex.norm_real] at this
    rw [this]
    rcases hε₁ with h | h <;> simp [h]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) * Real.pi = β U - β (-U) - ∑ k, θp k + ∑ k, θm k := by
    refine Real.sin_eq_zero_iff.1 ?_
    have : exp ((β U - β (-U) - ∑ k, θp k + ∑ k, θm k : ℝ) * I) = (ε₁ : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul, Complex.exp_add,
        Complex.exp_sub, hβm, hβp]
      field_simp
    have h2 := congrArg Complex.im this
    rwa [Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h2
  set φp : Fin d → ℝ := fun k => θp k + if k = k₀ then (m : ℝ) * Real.pi else 0 with hφp
  have hε : exp (((m : ℝ) * Real.pi : ℝ) * I) = (ε₁ : ℂ) := by
    rw [hm]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul, Complex.exp_add,
      Complex.exp_sub, hβm, hβp]
    field_simp
  have hsum : ∑ k, φp k = ∑ k, θp k + m * Real.pi := by
    simp [hφp, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hMp' : ∀ t, U ≤ t → M t = diagonal fun k => exp (φp k * I) := fun t ht => by
    rw [hMp t ht, diagonal_exp_mul_flip θp k₀ hε]
  -- the speeds along the line, and the loop
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t + U) / (2 * U)) with hχ
  have hχm : ∀ t, t ≤ -U → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχp : ∀ t, U ≤ t → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  set φ : ℝ → Fin d → ℝ := fun t k => θm k + χ t * (φp k - θm k) with hφ
  have hφm : ∀ t, t ≤ -U → φ t = θm := fun t ht => by simp [hφ, hχm t ht]
  have hφU : ∀ t, U ≤ t → φ t = φp := fun t ht => by simp [hφ, hχp t ht]
  have hφs : ∀ k, ContDiff ℝ ∞ fun t => φ t k := fun k =>
    contDiff_const.add (hχs.mul contDiff_const)
  set L : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t =>
    M t * diagonal fun k => exp ((-φ t k : ℝ) * I) with hL
  have hexps : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => exp (f x * I) := fun hf =>
    ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const).cexp
  have hdiag : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Fin d → ℝ},
      (∀ k, ContDiff ℝ ∞ fun x => f x k) →
      ∀ i j, ContDiff ℝ ∞ fun x => diagonal (fun k => exp (f x k * I)) i j := fun hf i j => by
    by_cases hij : i = j
    · subst hij
      simpa using hexps (hf i)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact contDiff_const
  have hinv : ∀ θ : Fin d → ℝ, (diagonal fun k => exp (θ k * I)) *
      (diagonal fun k => exp ((-θ k : ℝ) * I)) = 1 := fun θ => by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    simp [← Complex.exp_add]
  have hL1 : ∀ t, U ≤ |t| → L t = 1 := fun t ht => by
    rcases le_abs.1 ht with h | h
    · simp only [hL, hφU t h, hMp' t h, hinv]
    · simp only [hL, hφm t (by linarith), hMm t (by linarith), hinv]
  have hLd : ∀ t, (L t).det = (M t).det * exp ((-∑ k, φ t k : ℝ) * I) := fun t => by
    rw [hL, Matrix.det_mul, det_diagonal_exp, Finset.sum_neg_distrib]
  obtain ⟨P, hPs, hPd, hP0, hP1, hPe⟩ := exists_smooth_nullhomotopy (L := L) (T := U)
    (contDiff_matrix_mul_entry hMs (hdiag fun k => (hφs k).neg))
    (fun t => by rw [hLd]; exact mul_ne_zero (hMd t) (exp_ne_zero _)) hL1
    (θ := fun t => β t - ∑ k, φ t k)
    (hβ.sub (continuous_finsetSum _ fun k _ => (hφs k).continuous))
    (fun t => by
      rw [hLd, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      conv_lhs => rw [hβd t]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring)
    (by rw [hφm _ le_rfl, hφU _ le_rfl, hsum]; linarith)
  set G : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ := fun x =>
    G₀ x.2 * P x * diagonal fun k => exp ((x.1 * φ x.2 k : ℝ) * I) with hG
  have hG0 : ∀ t, G (0, t) = G₀ t := fun t => by simp [hG, hP0]
  have hG1 : ∀ t, G (1, t) = g₁ t * Complex.ofRealHom.mapMatrix (R₁ t) := fun t => by
    simp only [hG, hP1, hL, one_mul, mul_assoc]
    have : (diagonal fun k => exp ((-φ t k : ℝ) * I)) * diagonal (fun k => exp (φ t k * I)) =
        1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext k
      simp [← Complex.exp_add]
    rw [this, mul_one, hM, hh]
    simp only [← mul_assoc]
    rw [Matrix.mul_nonsing_inv _ (hG₀d t).isUnit, one_mul]
  have hUtrans : T₀ ≤ U := by linarith
  have hθmπ : ∀ k, ⌊θm k / Real.pi⌋ = 0 := fun k => by
    rw [Int.floor_eq_iff]
    obtain ⟨a, b⟩ := (hasEndAngles_iff.1 hθm).1 k
    exact ⟨by simpa using div_nonneg a.le Real.pi_pos.le,
      by simpa using (div_lt_one Real.pi_pos).2 b⟩
  have hφpπ : ∀ k, ⌊φp k / Real.pi⌋ = if k = k₀ then m else 0 := fun k => by
    rw [Int.floor_eq_iff]
    obtain ⟨a, b⟩ := (hasEndAngles_iff.1 hθp).1 k
    have ha := div_pos a Real.pi_pos
    have hb := (div_lt_one Real.pi_pos).2 b
    split_ifs with hk
    · have : φp k / Real.pi = θp k / Real.pi + m := by
        simp [hφp, hk, add_div, Real.pi_ne_zero]
      constructor <;> linarith
    · simp [hφp, hk]
      constructor <;> linarith
  have hnot : ∀ {θ : ℝ}, θ ∈ Ioo 0 Real.pi → ∀ n : ℤ, θ ≠ n * Real.pi := by
    rintro θ ⟨a, b⟩ n rfl
    have h1 : (0 : ℤ) < n := by
      exact_mod_cast pos_of_mul_pos_left a Real.pi_pos.le
    have h2 : n < 1 := by
      exact_mod_cast (mul_lt_iff_lt_one_left Real.pi_pos).1 b
    omega
  refine ⟨α₀ U - α₀ (-U), α₁ U - α₁ (-U), G, Em,
    Ep * Complex.ofRealHom.mapMatrix D₀, θm, φp, U, ?_, ?_, hU0, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k n => hnot ((hasEndAngles_iff.1 hθm).1 k) n, ?_, ?_⟩
  · refine isArgumentChange_of_frame hg₀ hg₀d hg₀F hα₀ hα₀d (fun t ht => ?_) fun t ht => ?_
    · exact argument_eq_of_span_eq hg₀d hα₀ hα₀d isPreconnected_Ici self_mem_Ici
        (fun y hy => by
          rw [hg₀F, hg₀F, ← (hTp y (by linarith [mem_Ici.1 hy])).1, (hTp U (by linarith)).1])
        (mem_Ici.2 ht)
    · exact argument_eq_of_span_eq hg₀d hα₀ hα₀d isPreconnected_Iic self_mem_Iic
        (fun y hy => by
          rw [hg₀F, hg₀F, ← (hTm y (by linarith [mem_Iic.1 hy])).1,
            (hTm (-U) (by linarith)).1])
        (mem_Iic.2 ht)
  · refine isArgumentChange_of_frame hg₁ hg₁d hg₁F hα₁ hα₁d (fun t ht => ?_) fun t ht => ?_
    · exact argument_eq_of_span_eq hg₁d hα₁ hα₁d isPreconnected_Ici self_mem_Ici
        (fun y hy => by
          rw [hg₁F, hg₁F, ← (hTp y (by linarith [mem_Ici.1 hy])).2, (hTp U (by linarith)).2])
        (mem_Ici.2 ht)
    · exact argument_eq_of_span_eq hg₁d hα₁ hα₁d isPreconnected_Iic self_mem_Iic
        (fun y hy => by
          rw [hg₁F, hg₁F, ← (hTm y (by linarith [mem_Iic.1 hy])).2,
            (hTm (-U) (by linarith)).2])
        (mem_Iic.2 ht)
  · exact contDiff_matrix_mul_entry
      (contDiff_matrix_mul_entry (fun i j => (hG₀s i j).comp contDiff_snd) hPs)
      (hdiag fun k => contDiff_fst.mul ((hφs k).comp contDiff_snd))
  · intro x
    rw [hG, Matrix.det_mul, Matrix.det_mul, det_diagonal_exp]
    exact mul_ne_zero (mul_ne_zero (hG₀d _) (hPd x)) (exp_ne_zero _)
  · intro t v
    rw [hG0, ← hg₀F, ← span_col_mul_real (g₀ t) (hR₀d t)]
    exact mulVec_mem_span_col_iff (hG₀d t) v
  · intro t v
    rw [hG1, ← hg₁F, ← span_col_mul_real (g₁ t) (hR₁d t)]
    refine mulVec_mem_span_col_iff ?_ v
    rw [Matrix.det_mul]
    exact mul_ne_zero (hg₁d t) (det_ofReal_ne_zero (hR₁d t))
  · intro s t ht
    simp only [hG, hPe s t (by rw [abs_of_nonpos (by linarith)]; linarith), hφm t ht, mul_one]
    rw [hG₀]
    dsimp only
    rw [hR₀m t (by linarith)]
  · intro s t ht
    simp only [hG, hPe s t (by rw [abs_of_nonneg (by linarith)]; linarith), hφU t ht, mul_one]
    rw [hG₀]
    dsimp only
    rw [hR₀p t (by linarith)]
  · intro k n hn
    by_cases hk : k = k₀
    · refine hnot ((hasEndAngles_iff.1 hθp).1 k) (n - m) ?_
      simp [hφp, hk] at hn ⊢
      linarith
    · exact hnot ((hasEndAngles_iff.1 hθp).1 k) n (by simpa [hφp, hk] using hn)
  · simp only [hθmπ, hφpπ, Finset.sum_const_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rw [eq_div_iff Real.pi_ne_zero]
    linarith

end FloerAnalysis.CR

/-
Balls around a piece and around two spliced pieces on which the equation is controlled.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedPieces
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge

/-!
# Balls on which a glued equation is controlled

Where a quasilinear equation, completed by functionals, has at `ξ` a linearisation with inverse
bounded by `M`, there is a ball around `ξ`, whose radius depends only on the bounds of the
equation, on which the completed linearisation is bijective at every point and distances are
bounded by `2 M` times the distances of the values of the completed equation; and a zero with
values uniformly near those of `ξ` is near `ξ` in the norm when the defect at `ξ` and the
functionals of the difference are small.  This holds around a piece and, uniformly in the length
of the neck, around two spliced pieces.  The functionals of a piece may be exchanged for any
others that see a bounded window and complete the linearisation to a bijection, and a section is
the limit in the norm of its cut-offs over longer and longer times.

## Main results

* `FloerAnalysis.GLUA.exists_isControlledBall`: one equation, uniform constants.
* `FloerAnalysis.GLUA.Piece.exists_isControlledBall_sol`: one piece.
* `FloerAnalysis.GLUA.exists_isControlledBall_splicedSection`: two joined pieces, long necks.
* `FloerAnalysis.GLUA.Piece.withFunctional`: exchange of the functionals.
* `FloerAnalysis.GLUA.IsJetSpace.tendsto_cut`: cut-offs converge in the norm.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace FloerAnalysis.GLUA

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- On the closed ball of radius `δ` around `ξ` the equation of `c`, completed by `ℓ`, is
controlled by `M`: it is differentiable with bijective completed derivative close to the one at
`ξ` and expands distances by at least `1 / (2 M)`; a zero whose values are within `m` of those of
`ξ` is at most `2 M` times the defect and the functionals away from `ξ`. -/
structure IsControlledBall (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V)
    (ℓ : W →L[ℝ] G) (ξ : W) (δ m M : ℝ) : Prop where
  inBall : ∀ y ∈ closedBall ξ δ, c.InBall J y
  hasFDerivAt : ∀ y (hy : y ∈ closedBall ξ δ), HasFDerivAt (c.op J) (c.deriv J (inBall y hy)) y
  norm_deriv_sub_le : ∀ y (hy : y ∈ closedBall ξ δ) (h : c.InBall J ξ),
    M * ‖c.deriv J (inBall y hy) - c.deriv J h‖ ≤ 1 / 2
  bijective : ∀ y (hy : y ∈ closedBall ξ δ),
    Function.Bijective fun w => (c.deriv J (inBall y hy) w, ℓ w)
  norm_sub_le : ∀ y ∈ closedBall ξ δ, ∀ y' ∈ closedBall ξ δ,
    ‖y - y'‖ ≤ 2 * M * (‖c.op J y - c.op J y'‖ + ‖ℓ (y - y')‖)
  norm_sub_le_of_op_eq_zero : ∀ y, (∀ᵐ ω ∂μ, ‖J.val (y - ξ) ω‖ ≤ m) → c.op J y = 0 →
    ‖y - ξ‖ ≤ 2 * M * (‖c.op J ξ‖ + ‖ℓ (y - ξ)‖)

/-- In a controlled ball the values of the equation and of the functionals determine the
point. -/
theorem IsControlledBall.eq_of_op_eq {J : GLUB.Jets μ p V W} {c : GLUB.Coefficients μ p V}
    {ℓ : W →L[ℝ] G} {ξ y y' : W} {δ m M : ℝ} (h : IsControlledBall J c ℓ ξ δ m M)
    (hy : y ∈ closedBall ξ δ) (hy' : y' ∈ closedBall ξ δ) (hop : c.op J y = c.op J y')
    (hℓ : ℓ y = ℓ y') : y = y' := by
  have := h.norm_sub_le y hy y' hy'
  simpa [hop, hℓ, map_sub, sub_eq_zero] using this

/-- Uniform bounds on the equation, on the derivative of `ξ` and on the inverse of the completed
linearisation at `ξ` give the radii of a controlled ball. -/
theorem exists_isControlledBall [CompleteSpace W] [CompleteSpace V] [CompleteSpace G]
    (J : GLUB.Jets μ p V W) {r₀ C A M : ℝ} (hr₀ : 0 < r₀) :
    ∃ δ > 0, ∃ m > 0, ∀ (c : GLUB.Coefficients μ p V) (ξ : W) (ℓ : W →L[ℝ] G),
      c.bound ≤ C → (∀ᵐ ω ∂μ, ‖J.val ξ ω‖ + r₀ ≤ c.radius) → ‖J.dt ξ‖ ≤ A →
      (∃ (h : c.InBall J ξ) (e : W ≃L[ℝ] Lp V p μ × G),
        (∀ w, e w = (c.deriv J h w, ℓ w)) ∧ ‖(e.symm : Lp V p μ × G →L[ℝ] W)‖ ≤ M) →
      IsControlledBall J c ℓ ξ δ m M := by
  set B₁ : ℝ := |C| * (‖J.dt‖ + (J.supConst * |A| + ‖J.val‖)) with hB₁d
  set B₂ : ℝ := |C| * J.supConst * (‖J.dt‖ + (J.supConst * |A| + ‖J.val‖) + ‖J.dt‖) with hB₂d
  have hK := J.supConst_nonneg
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  set ρ : ℝ := min (r₀ / (J.supConst + 1)) (1 / (2 * (|M| * B₂ + 1))) with hρd
  set m : ℝ := min r₀ (1 / (2 * (|M| * B₁ + 1))) with hmd
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hm : 0 < m := lt_min hr₀ (by positivity)
  have hρr : J.supConst * ρ < r₀ := by
    have h₁ : (J.supConst + 1) * ρ ≤ r₀ := by
      rw [← le_div_iff₀' (by positivity)]
      exact min_le_left _ _
    linarith
  have hρM : |M| * (B₂ * ρ) ≤ 1 / 2 := by
    have h₁ : (2 * (|M| * B₂ + 1)) * ρ ≤ 1 := by
      rw [← le_div_iff₀' (by positivity)]
      exact min_le_right _ _
    linarith
  have hmM : |M| * (B₁ * m) ≤ 1 / 2 := by
    have h₁ : (2 * (|M| * B₁ + 1)) * m ≤ 1 := by
      rw [← le_div_iff₀' (by positivity)]
      exact min_le_right _ _
    linarith
  refine ⟨ρ / 2, half_pos hρ, m, hm, fun c ξ ℓ hC hball hA ⟨hξ, e, he, hM⟩ => ?_⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  rw [abs_of_nonneg hM₀] at hρM hmM
  have hlin : c.bound * (‖J.dt‖ + (J.supConst * ‖J.dt ξ‖ + ‖J.val‖)) ≤ B₁ := by
    have := c.bound_nonneg
    rw [hB₁d]
    gcongr
    · exact hC.trans (le_abs_self C)
    · exact hA.trans (le_abs_self A)
  have hv : ∀ x : W, ‖x‖ ≤ ρ → ∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ J.supConst * ρ := fun x hx =>
    (J.ae_norm_val_le x).mono fun ω h => h.trans (mul_le_mul_of_nonneg_left hx hK)
  have hin : ∀ x : W, (∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ r₀) → c.InBall J (ξ + x) := fun x hx => by
    filter_upwards [hball, hx, (J.val.map_add ξ x) ▸ Lp.coeFn_add (J.val ξ) (J.val x)]
      with ω h₁ h₂ h₃
    rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith)
  have hinρ : ∀ x : W, ‖x‖ ≤ ρ → c.InBall J (ξ + x) := fun x hx =>
    hin x ((hv x hx).mono fun ω h => h.trans hρr.le)
  have hapx : ApproximatesLinearOn (fun x => c.op J (ξ + x)) (c.deriv J hξ) (closedBall 0 ρ)
      (B₂ * ρ).toNNReal := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (c.norm_op_sub_sub_deriv_le J (mul_nonneg hK hρ.le) hξ (hinρ x hx) (hinρ y hy)
      (hv x hx) (hv y hy)).trans ?_
    gcongr ?_ * _
    calc c.bound * (J.supConst * ρ * ‖J.dt‖ +
          J.supConst * ρ * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) + J.supConst * ‖J.dt y‖)
        ≤ |C| * (J.supConst * ρ * ‖J.dt‖ +
          J.supConst * ρ * (J.supConst * |A| + ‖J.val‖) + J.supConst * (‖J.dt‖ * ρ)) := by
          have := c.bound_nonneg
          gcongr
          · exact hC.trans (le_abs_self C)
          · exact hA.trans (le_abs_self A)
          · exact (J.dt.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      _ = B₂ * ρ := by rw [hB₂d]; ring
  have hball' : ∀ y ∈ closedBall ξ (ρ / 2), c.InBall J y := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    simpa using hinρ (y - ξ) (by linarith)
  have hder : ∀ y (hy : y ∈ closedBall ξ (ρ / 2)),
      HasFDerivAt (c.op J) (c.deriv J (hball' y hy)) y := fun y hy => by
    have hy' : ‖y - ξ‖ ≤ ρ / 2 := by rwa [← dist_eq_norm, ← mem_closedBall]
    refine hasFDerivAt_op J c (hball' y hy) (sub_pos.2 hρr) ?_
    filter_upwards [hball, hv (y - ξ) (by linarith),
      (J.val.map_sub y ξ) ▸ Lp.coeFn_sub (J.val y) (J.val ξ)] with ω h₁ h₂ h₃
    rw [h₃, Pi.sub_apply] at h₂
    linarith [norm_le_norm_add_norm_sub' (J.val y ω) (J.val ξ ω)]
  have hdiff : ∀ y (hy : y ∈ closedBall ξ (ρ / 2)),
      ‖c.deriv J (hball' y hy) - c.deriv J hξ‖ ≤ B₂ * ρ := fun y hy => by
    have hy' : ‖y - ξ‖ ≤ ρ / 2 := by rwa [← dist_eq_norm, ← mem_closedBall]
    have h₁ : HasFDerivAt (fun x => c.op J (ξ + x)) (c.deriv J (hball' y hy)) (y - ξ) := by
      have h : HasFDerivAt (c.op J) (c.deriv J (hball' y hy)) (ξ + (y - ξ)) := by
        rw [add_sub_cancel]
        exact hder y hy
      exact h.comp (y - ξ) ((hasFDerivAt_id (y - ξ)).const_add ξ)
    have h₂ := (h₁.sub (c.deriv J hξ).hasFDerivAt).le_of_lipschitzOn
      (closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith) :
        closedBall (0 : W) ρ ∈ 𝓝 (y - ξ)) hapx.lipschitzOnWith
    rwa [Real.coe_toNNReal _ (by positivity)] at h₂
  refine ⟨hball', hder, fun y hy h => ?_, fun y hy => ?_, fun y hy y' hy' => ?_,
    fun y hy hop => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hdiff y hy) hM₀).trans hρM
  · set D := (c.deriv J (hball' y hy)).prod ℓ
    have hsub : ‖D - (e : W →L[ℝ] Lp V p μ × G)‖ ≤ B₂ * ρ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      simp only [D, sub_apply, ContinuousLinearEquiv.coe_coe, he,
        ContinuousLinearMap.prod_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
      exact max_le (((c.deriv J (hball' y hy) - c.deriv J hξ).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hdiff y hy) (norm_nonneg w))) (by positivity)
    set P := (e.symm : Lp V p μ × G →L[ℝ] W)
    have hP : ‖P‖ * ‖D - (e : W →L[ℝ] Lp V p μ × G)‖ ≤ 1 / 2 :=
      (mul_le_mul hM hsub (norm_nonneg _) hM₀).trans hρM
    obtain ⟨f, hf, -⟩ := GLUB.exists_inverse_of_norm_comp_sub_id D P
      (by
        rw [show P.comp D - ContinuousLinearMap.id ℝ W =
          P.comp (D - (e : W →L[ℝ] Lp V p μ × G)) by ext w; simp [P]]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans hP)
      (by
        rw [show D.comp P - ContinuousLinearMap.id ℝ (Lp V p μ × G) =
          (D - (e : W →L[ℝ] Lp V p μ × G)).comp P by ext w <;> simp [P]]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rwa [mul_comm]))
    have hDf : (fun w => (c.deriv J (hball' y hy) w, ℓ w)) = f :=
      funext fun w => (congrArg (fun g : W →L[ℝ] Lp V p μ × G => g w) hf).symm
    rw [hDf]
    exact f.bijective
  · rw [mem_closedBall, dist_eq_norm] at hy hy'
    have hN : ApproximatesLinearOn (fun x => (c.op J (ξ + x), ℓ x))
        (e : W →L[ℝ] Lp V p μ × G) (closedBall 0 ρ) (B₂ * ρ).toNNReal := by
      intro x hx x' hx'
      simp only [ContinuousLinearEquiv.coe_coe, he, Prod.mk_sub_mk, map_sub ℓ, sub_self,
        Prod.norm_mk, norm_zero]
      exact max_le (hapx x hx x' hx') (by positivity)
    have h₁ := GLUB.norm_sub_le_of_approximatesLinearOn hN hM
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact hρM)
      (x := y - ξ) (y := y' - ξ) (mem_closedBall_zero_iff.2 (by linarith))
      (mem_closedBall_zero_iff.2 (by linarith))
    rw [sub_sub_sub_cancel_right] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp only [add_sub_cancel, Prod.mk_sub_mk, ← map_sub, sub_sub_sub_cancel_right]
    exact norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
      le_add_of_nonneg_left (norm_nonneg _)⟩
  · set N := fun x => (c.op J (ξ + x), ℓ x - ℓ (y - ξ))
    have h₀ : ‖N 0‖ ≤ ‖c.op J ξ‖ + ‖ℓ (y - ξ)‖ := by
      simp only [N, add_zero, map_zero, zero_sub, Prod.norm_mk, norm_neg]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    refine (GLUB.norm_le_of_absorption (N := N) (δ := B₁ * m) hM
      (by simp [N, hop]) ?_ hmM).trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
    simp only [N, he, add_zero, Prod.mk_sub_mk, map_zero, sub_self, zero_sub, sub_neg_eq_add,
      zero_add, Prod.norm_mk, norm_zero]
    refine max_le ((c.norm_op_add_sub_deriv_le J hm.le hξ
      (hin _ (hy.mono fun ω h => h.trans (min_le_left _ _))) hy).trans ?_) (by positivity)
    gcongr ?_ * _
    calc c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖))
        = c.bound * (‖J.dt‖ + (J.supConst * ‖J.dt ξ‖ + ‖J.val‖)) * m := by ring
      _ ≤ B₁ * m := mul_le_mul_of_nonneg_right hlin hm.le

end Abstract

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {hμ : IsTimeInvariant μ}
  {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ} {hW : IsJetSpace W hμ K}

/-- Around the zero of a piece there is a ball on which its equation with its functionals is
controlled. -/
theorem Piece.exists_isControlledBall_sol [CompleteSpace V] (P : Piece hW) :
    ∃ δ > 0, ∃ m > 0, ∃ M,
      IsControlledBall hW.jets P.coeff P.functional P.sol δ m M := by
  have := P.completeSpace
  obtain ⟨e, he⟩ := P.exists_equiv
  obtain ⟨δ, hδ, m, hm, h⟩ := exists_isControlledBall (G := Fin P.rank → ℝ) hW.jets
    (C := P.coeff.bound) (A := ‖hW.jets.dt P.sol‖)
    (M := ‖(e.symm : Lp V p μ × (Fin P.rank → ℝ) →L[ℝ] W)‖) (half_pos P.coeff.radius_pos)
  refine ⟨δ, hδ, m, hm, _, h P.coeff P.sol P.functional le_rfl ?_ le_rfl
    ⟨P.inBall, e, he, le_rfl⟩⟩
  filter_upwards [P.ae_norm_sol_le, hW.coeFn_jets P.sol] with q h₁ h₂
  rw [h₂.1]
  linarith

/-- The functionals of two pieces at their places in the spliced equation. -/
def splicedFunctional (P₁ P₂ : Piece hW) (T : ℝ) :
    W →L[ℝ] (Fin P₁.rank → ℝ) × (Fin P₂.rank → ℝ) :=
  (P₁.functional.comp (hW.shift (-T))).prod (P₂.functional.comp (hW.shift T))

/-- For long necks there is a ball of fixed radius around two spliced pieces on which the
spliced equation with both functionals is controlled by a fixed bound. -/
theorem exists_isControlledBall_splicedSection [CompleteSpace V] (hp : p ≠ ∞) {P₁ P₂ : Piece hW}
    {R : ℝ} (hJ : IsJoined P₁ P₂ R) :
    ∃ δ > 0, ∃ m > 0, ∃ M, ∀ᶠ T in atTop,
      IsControlledBall hW.jets (spliceCoefficients hμ P₁.coeff P₂.coeff T)
        (splicedFunctional P₁ P₂ T) (splicedSection P₁ P₂ T) δ m M := by
  have := P₁.completeSpace
  obtain ⟨M, hM⟩ := eventually_exists_inverse_pieces hp hJ
  obtain ⟨A, hA⟩ := exists_norm_dt_splicedSection_le P₁ P₂
  let L : (∀ k, Fin (piece P₁ P₂ k).rank → ℝ) ≃L[ℝ] (Fin P₁.rank → ℝ) × (Fin P₂.rank → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.proj false).prod (ContinuousLinearMap.proj true))
      (ContinuousLinearMap.pi fun k => match k with
        | false => ContinuousLinearMap.fst ℝ (Fin P₁.rank → ℝ) (Fin P₂.rank → ℝ)
        | true => ContinuousLinearMap.snd ℝ (Fin P₁.rank → ℝ) (Fin P₂.rank → ℝ))
      (fun x => funext fun k => by cases k <;> rfl) fun x => rfl
  let L' := (ContinuousLinearEquiv.refl ℝ (Lp V p μ)).prodCongr L
  obtain ⟨δ, hδ, m, hm, h⟩ := exists_isControlledBall
    (G := (Fin P₁.rank → ℝ) × (Fin P₂.rank → ℝ)) hW.jets
    (C := max P₁.coeff.bound P₂.coeff.bound) (A := A) (M := M * ‖L'.symm.toContinuousLinearMap‖)
    (half_pos P₁.coeff.radius_pos)
  refine ⟨δ, hδ, m, hm, _, hM.mono fun T ⟨hin, E, hE, hEn⟩ => h _ _ _ le_rfl
    (norm_val_splicedSection_add_le hJ T) (hA T) ⟨hin, E.trans L', fun w => ?_, ?_⟩⟩
  · simp only [ContinuousLinearEquiv.trans_apply, hE]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (piece P₁ P₂ true).functional (hW.shift (-pieceShift T true) w) =
      P₂.functional (hW.shift T w)
    rw [show -pieceShift T true = T from neg_neg T]
    rfl
  · refine (ContinuousLinearMap.opNorm_comp_le
      (E.symm : Lp V p μ × (∀ k, Fin (piece P₁ P₂ k).rank → ℝ) →L[ℝ] W)
      L'.symm.toContinuousLinearMap).trans ?_
    exact mul_le_mul_of_nonneg_right hEn (norm_nonneg _)

/-- A piece with other functionals, which see a bounded window and complete its linearisation to
a bijection. -/
def Piece.withFunctional [CompleteSpace V] (P : Piece hW) {n : ℕ} (f : W →L[ℝ] (Fin n → ℝ))
    (w : ℝ) (hf : ∀ ξ : W,
      (∀ᵐ q ∂μ, |q.2| ≤ w → (ξ : Lp (V × V × V) p μ) q = 0) → f ξ = 0)
    (hbij : Function.Bijective fun ξ => (P.coeff.deriv hW.jets P.inBall ξ, f ξ)) : Piece hW where
  coeff := P.coeff
  sol := P.sol
  ae_norm_sol_le := P.ae_norm_sol_le
  exists_jet_bound := P.exists_jet_bound
  inBall := P.inBall
  op_sol := P.op_sol
  rank := n
  functional := f
  window := w
  functional_eq_zero := hf
  exists_equiv :=
    have := P.completeSpace
    ⟨ContinuousLinearEquiv.ofBijective ((P.coeff.deriv hW.jets P.inBall).prod f)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), fun _ => rfl⟩

/-- Being joined does not depend on the functionals. -/
theorem IsJoined.congr {P₁ P₂ Q₁ Q₂ : Piece hW} {R : ℝ} (h : IsJoined P₁ P₂ R)
    (hc₁ : Q₁.coeff = P₁.coeff) (hc₂ : Q₂.coeff = P₂.coeff) (hs₁ : Q₁.sol = P₁.sol)
    (hs₂ : Q₂.sol = P₂.sol) : IsJoined Q₁ Q₂ R where
  radius_eq := by rw [hc₁, hc₂]; exact h.radius_eq
  agree := by rw [hc₁, hc₂]; exact h.agree
  zero_end := by rw [hc₁]; exact h.zero_end
  small₁ := by rw [hs₁]; exact h.small₁
  small₂ := by rw [hs₂]; exact h.small₂

/-- Cut-offs with bounded slopes that become one near every time tend to the identity on each
section. -/
theorem IsJetSpace.tendsto_cut (hW : IsJetSpace W hμ K) (hp : p ≠ ∞) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {χ : ι → ℝ → ℝ} (hχ : ∀ i, IsCutoff (χ i)) {C : ℝ}
    (hC : ∀ i t, |deriv (χ i) t| ≤ C) (hone : ∀ t, ∀ᶠ i in l, χ i t = 1 ∧ deriv (χ i) t = 0)
    (ξ : W) : Tendsto (fun i => hW.cut (hχ i) ξ) l (𝓝 ξ) := by
  refine tendsto_subtype_rng.2 ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine Tendsto.congr (fun i => eLpNorm_congr_ae
    ((hW.coeFn_cut (hχ i) ξ).sub EventuallyEq.rfl).symm) ?_
  refine tendsto_eLpNorm_zero_of_dominated hp0 hp
    ((Lp.memLp (ξ : Lp (V × V × V) p μ)).norm.const_mul (2 + C))
    (.of_forall fun i => ?_) (.of_forall fun i => .of_forall fun q => ?_)
    (.of_forall fun q => ?_)
  · exact ((Lp.aestronglyMeasurable (hW.cut (hχ i) ξ : Lp (V × V × V) p μ)).congr
      (hW.coeFn_cut (hχ i) ξ)).sub (Lp.aestronglyMeasurable _)
  · simp only [Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have h := ContinuousLinearMap.le_of_opNorm_le (cutField (V := V) (χ i) q)
      ((hχ i).norm_cutField_le (V := V) (hC i) q) ((ξ : Lp (V × V × V) p μ) q)
    exact (add_le_add_left h _).trans_eq (by ring)
  · refine tendsto_const_nhds.congr' ((hone q.2).mono fun i hi => ?_)
    simp only [Pi.sub_apply]
    simp [cutField, hi.1, hi.2]

end FloerAnalysis.GLUA

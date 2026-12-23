/-
Lemmas only: the cuts of the pieces at the middle vertex with their signs and small equations.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalDiscPiece
import Canon.Lemmas.FloerApplications.Signs.FallingForm
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerDefect
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.DiscCut
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TopSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BottomPieces
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerChartExists
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest

/-!
# The cuts of the pieces at the middle vertex

A rigid triangle and an evaluated disc that meet at the middle vertex have, as near as wished,
smooth cuts that vanish late, with small equations.  The empty border frames the one with the sign
of the triangle, and the opposite of the form of the disc frames the other, read at the nearest
point of a longer part of the strip, with minus the sign of the disc.

## Main results

* `FarFloer.Signs.exists_norm_op_le_of_near`: the equation of a piece is small near its zero.
* `FarFloer.Signs.exists_discEquation_cut_le`: the equation of a late cut of a disc is small.
* `FarFloer.Signs.exists_cut_triangle_piece`: the cuts of a rigid triangle.
* `FarFloer.Signs.exists_cut_disc_piece`: the cuts of an evaluated disc, for the falling form.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis
open FloerAnalysis.Punctured (PuncturedPiece PuncturedSections rep isSpaced_empty)
open FloerAnalysis.Continuation (evalBorder memberRep)
open FloerAnalysis.Orientation (noBorder)
open FarFloer.ContactIndependence (TriangleOrientation triangleSections IsOverTriangle
  triangleOperator triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

section Piece

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C} {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The equation of a piece is small near its zero.** -/
theorem exists_norm_op_le_of_near (hp : 2 < p) (hp' : p ≠ ⊤)
    (Q : PuncturedPiece (CR.realSubspace d) hC p G) {m : ℝ} (hm : 0 < m) :
    ∃ δ > 0, ∀ η : PuncturedSections d hC p, (∀ x, ‖rep η x‖ ≤ Q.coeff.radius) →
      ‖η - Q.sol‖ ≤ δ → Q.coeff.InBall Q.jets η ∧ ‖Q.coeff.op Q.jets η‖ ≤ m := by
  obtain ⟨S, hS, hsup⟩ := Punctured.exists_norm_rep_le (d := d) (hC := hC) hp hp'
  set D := ‖Q.coeff.deriv Q.jets Q.inBall‖
  set A := Q.coeff.bound *
    (S * ‖Q.jets.dt‖ + S * (Q.jets.supConst * ‖Q.jets.dt Q.sol‖ + ‖Q.jets.val‖))
  have hA : 0 ≤ A := by
    have := Q.coeff.bound_nonneg
    have := Q.jets.supConst_nonneg
    positivity
  refine ⟨min 1 (m / (A + D + 1)), lt_min one_pos (div_pos hm (by positivity)),
    fun η hη hd => ?_⟩
  have hval : ∀ ζ : PuncturedSections d hC p,
      ∀ᵐ x ∂puncturedMeasure C, Q.jets.val ζ x = rep ζ x := fun ζ => by
    filter_upwards [Q.isStoredJets ζ, Punctured.rep_ae_eq ζ] with x h₁ h₂
    exact h₁.1.trans h₂
  have hin : Q.coeff.InBall Q.jets η := by
    filter_upwards [hval η] with x hx
    exact mem_closedBall_zero_iff.2 (hx ▸ hη x)
  refine ⟨hin, ?_⟩
  set e := η - Q.sol
  have heη : Q.sol + e = η := add_sub_cancel _ _
  have hem : ∀ᵐ x ∂puncturedMeasure C, ‖Q.jets.val e x‖ ≤ S * ‖e‖ := by
    filter_upwards [hval e] with x hx
    exact hx ▸ hsup e x
  have h := Q.coeff.norm_op_add_sub_deriv_le Q.jets (mul_nonneg hS (norm_nonneg e)) Q.inBall
    (heη.symm ▸ hin) hem
  rw [heη, Q.op_sol, sub_zero] at h
  have h1 : ‖e‖ ≤ 1 := hd.trans (min_le_left _ _)
  have h2 : (A + D + 1) * ‖e‖ ≤ m := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact hd.trans (min_le_right _ _)
  refine (norm_le_norm_add_norm_sub' _ (Q.coeff.deriv Q.jets Q.inBall e)).trans ?_
  refine (add_le_add ((Q.coeff.deriv Q.jets Q.inBall).le_opNorm e) h).trans ?_
  have e₁ : Q.coeff.bound * (S * ‖e‖ * ‖Q.jets.dt‖ + S * ‖e‖ *
      (Q.jets.supConst * ‖Q.jets.dt Q.sol‖ + ‖Q.jets.val‖)) * ‖e‖ = A * ‖e‖ * ‖e‖ := by ring
  rw [e₁]
  linarith [mul_le_of_le_one_right (mul_nonneg hA (norm_nonneg e)) h1, norm_nonneg e]

end Piece

section Disc

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tβ Tγ : Set X} {y' y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (h : TR.IsDiscChart Tβ Tγ y' y Φ Ψ V W ρ R) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
include h hJ

/-- The equation of a smooth small section of the disc family is continuous on the strip. -/
theorem continuousOn_discEquation {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ContDiffOn ℝ ∞ f HeegaardFloer.strip) (hr : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ < ρ) :
    ContinuousOn (discEquation Φ J f) HeegaardFloer.strip := by
  obtain ⟨hA, hB⟩ := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn
    h.isInvertible hJ
  have hpair : ContinuousOn (fun q => (q, f q)) HeegaardFloer.strip :=
    continuousOn_id.prodMk hf.continuousOn
  have hmem : MapsTo (fun q => (q, f q)) HeegaardFloer.strip
      (V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1}) := fun q hq =>
    ⟨h.subset_source ⟨hq, mem_ball_zero_iff.2 (hr q hq)⟩, hq.1⟩
  have hD : ∀ e : ℝ × ℝ, ContinuousOn (fun q => fderivWithin ℝ f HeegaardFloer.strip q e)
      HeegaardFloer.strip := fun e =>
    (hf.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)).clm_apply continuousOn_const
  exact ((hD (1, 0)).add ((hA.continuousOn.comp hpair hmem).clm_apply (hD (0, 1)))).add
    (hB.continuousOn.comp hpair hmem)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p G}
  (hr : r < ρ) (hQr : Q.coeff.radius = r)
  (hQa : ∀ q w, Q.coeff.a q w = TR.chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
  (hQb : ∀ q w, Q.coeff.b q w = Punctured.scaledZero ∅
    (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
include hr hQr hQa hQb

/-- The bound of a piece bounds the coefficients of its disc family on the whole strip. -/
theorem norm_chartA_chartB_le_of_piece {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) {w : Fin d → ℂ}
    (hw : ‖w‖ ≤ r) : ‖GLUB.chartA Φ J (q, w)‖ ≤ Q.coeff.bound ∧
      ‖GLUB.chartB Φ J (q, w) - GLUB.chartB Φ J (q, 0)‖ ≤ Q.coeff.bound * ‖w‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hw
  obtain ⟨hA, hB⟩ := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn
    h.isInvertible hJ
  have hmem : ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      MapsTo (fun x : ℝ × ℝ => (x, v)) HeegaardFloer.strip (V ∩ {a | a.1.1 ∈ Icc (0 : ℝ) 1}) :=
    fun v hv x hx => ⟨h.subset_source ⟨hx, mem_ball_zero_iff.2 (hv.trans_lt hr)⟩, hx.1⟩
  have hpair : ∀ v : Fin d → ℂ, ContinuousOn (fun x : ℝ × ℝ => (x, v)) HeegaardFloer.strip :=
    fun v => (continuous_id.prodMk continuous_const).continuousOn
  set F : ℝ × ℝ → ℝ × ℝ := fun x =>
    (max ‖GLUB.chartA Φ J (x, w)‖ Q.coeff.bound,
      max ‖GLUB.chartB Φ J (x, w) - GLUB.chartB Φ J (x, 0)‖ (Q.coeff.bound * ‖w‖))
  have hF : ContinuousOn F HeegaardFloer.strip :=
    (ContinuousOn.sup ((hA.continuousOn.comp (hpair w) (hmem w hw)).norm) continuousOn_const).prodMk
      (ContinuousOn.sup (((hB.continuousOn.comp (hpair w) (hmem w hw)).sub
        (hB.continuousOn.comp (hpair 0) (hmem 0 (by simpa using hr0)))).norm) continuousOn_const)
  have hsub : Punctured.puncturedStrip (∅ : Finset ℝ) = HeegaardFloer.strip := by
    simp [Punctured.puncturedStrip]
  have heq := Punctured.eqOn_puncturedStrip_of_ae (C := ∅) (f := F)
    (g := fun _ => (Q.coeff.bound, Q.coeff.bound * ‖w‖)) ?_ (hsub.symm ▸ hF) continuousOn_const
    (hsub.symm ▸ hq)
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    exact ⟨max_eq_right_iff.1 h₁, max_eq_right_iff.1 h₂⟩
  · filter_upwards [Q.coeff.ae_bound, Q.coeff.ae_hasFDeriv_b] with x hb hd
    have hball : w ∈ closedBall (0 : Fin d → ℂ) Q.coeff.radius := by
      rw [hQr]; exact mem_closedBall_zero_iff.2 hw
    have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) Q.coeff.radius :=
      mem_closedBall_self Q.coeff.radius_pos.le
    have ea : ∀ v, Q.coeff.a x v = GLUB.chartA Φ J (x, v) := fun v => hQa x v
    have eb : ∀ v, Q.coeff.b x v = GLUB.chartB Φ J (x, v) := fun v => (hQb x v).trans (by
      simp [Punctured.scaledZero, Punctured.scale_empty, TR.chartZero])
    have hlip := (convex_closedBall (0 : Fin d → ℂ)
      Q.coeff.radius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hd (fun z hz => (hb z hz).2.2) h0 hball
    rw [eb, eb, sub_zero] at hlip
    exact Prod.ext (max_eq_right (ea w ▸ (hb w hball).1)) (max_eq_right hlip)

/-- **The equation of a late cut of a disc is small**, uniformly on the strip. -/
theorem exists_discEquation_cut_le {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : Continuation.IsDecayingSection ρ ξ) (hsol : EqOn (rep Q.sol) ξ HeegaardFloer.strip)
    (hle : ∀ q ∈ HeegaardFloer.strip, ‖ξ q‖ ≤ r) {m : ℝ} (hm : 0 < m) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ f : ℝ × ℝ → Fin d → ℂ,
      EqOn f (fun q => middleCutoff N q.2 • ξ q) HeegaardFloer.strip →
      ∀ q ∈ HeegaardFloer.strip, ‖discEquation Φ J f q‖ ≤ m := by
  have hsub : Punctured.puncturedStrip (∅ : Finset ℝ) = HeegaardFloer.strip := by
    simp [Punctured.puncturedStrip]
  -- the disc solves its equation everywhere
  have hzero : ∀ q ∈ HeegaardFloer.strip, discEquation Φ J ξ q = 0 := by
    refine hsub ▸ Punctured.eqOn_puncturedStrip_of_ae ?_ (hsub.symm ▸
      continuousOn_discEquation h hJ hξ.contDiffOn fun q hq => hξ.norm_lt hq) continuousOn_const
    have hint : interior HeegaardFloer.strip = openStrip := Punctured.interior_strip_eq_openStrip
    have hos : openStrip ⊆ HeegaardFloer.strip := hint ▸ interior_subset
    have hs1 : ContDiffOn ℝ 1 (rep Q.sol) openStrip :=
      ((hξ.contDiffOn.congr hsol).mono hos).of_le (WithTop.coe_le_coe.2 le_top)
    have h0 := Q.coeff.coeFn_op Q.jets Q.inBall
    rw [Q.op_sol] at h0
    filter_upwards [h0, Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)),
      Q.isStoredJets Q.sol, Punctured.jet_ae_eq_fderiv Q.sol hs1,
      Punctured.ae_mem_interior (∅ : Finset ℝ)] with x h₁ h₂ hj hjet hi
    rw [h₂] at h₁
    obtain ⟨j₀, j₁, j₂⟩ := hj
    rw [hint] at hi
    have hx : x ∈ HeegaardFloer.strip := hos hi
    have hd : fderiv ℝ (rep Q.sol) x = fderivWithin ℝ ξ HeegaardFloer.strip x := by
      rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hi) hos)]
      exact EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_openStrip.mem_nhds hi)
        fun a ha => hsol (hos ha))
    rw [hjet] at j₀ j₁ j₂
    simp only [Punctured.scale_empty, one_smul, hd] at j₁ j₂
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, hQa, hQb, j₀, j₁, j₂, hsol hx,
      Punctured.scaledZero, Punctured.scale_empty, one_smul, Pi.zero_apply] at h₁
    exact h₁.symm
  have hb0 := Q.coeff.bound_nonneg
  obtain ⟨C₀, hC₀⟩ := exists_slope_middleCutoff
  have hC₀' : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0 0)
  set L := Q.coeff.bound * (4 + C₀) + 1
  have hL : 0 < L := by positivity
  obtain ⟨T₀, hT₀⟩ := hξ.exists_norm_le (div_pos hm hL)
  set T := max T₀ (R + 1)
  refine ⟨T, fun N hN f hf q hq => ?_⟩
  have hχ : HasFDerivAt (fun a : ℝ × ℝ => middleCutoff N a.2)
      (deriv (middleCutoff N) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((contDiff_middleCutoff N).differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      hasFDerivAt_snd
  have hD := (hχ.hasFDerivWithinAt.smul
    (hξ.contDiffOn.differentiableOn (by simp) q hq).hasFDerivWithinAt).congr hf (hf hq)
  have hfd := hD.fderivWithin (TR.uniqueDiffOn_strip q hq)
  set χ := middleCutoff N q.2
  set χ' := deriv (middleCutoff N) q.2
  set D := fderivWithin ℝ ξ HeegaardFloer.strip q
  have e : discEquation Φ J f q = χ • D (1, 0) +
      GLUB.chartA Φ J (q, χ • ξ q) (χ • D (0, 1) + χ' • ξ q) +
      GLUB.chartB Φ J (q, χ • ξ q) := by
    simp [discEquation, hfd, hf hq, χ, χ', D]
  have hzq : D (1, 0) + GLUB.chartA Φ J (q, ξ q) (D (0, 1)) + GLUB.chartB Φ J (q, ξ q) = 0 :=
    hzero q hq
  rw [e]
  by_cases hlt : |q.2| < T
  · have h1 : χ = 1 := middleCutoff_eq_one (by linarith)
    have h2 : χ' = 0 := by
      have hev : middleCutoff N =ᶠ[𝓝 q.2] fun _ => (1 : ℝ) := by
        filter_upwards [(continuous_abs.tendsto q.2).eventually (gt_mem_nhds (hlt.trans_le hN))]
          with t ht using middleCutoff_eq_one ht.le
      simp [χ', hev.deriv_eq]
    simp [h1, h2, hzq, hm.le]
  rw [not_lt] at hlt
  obtain ⟨hξq, hξd⟩ := hT₀ q hq ((le_max_left _ _).trans hlt)
  set ε := m / L
  have hε : 0 ≤ ε := (norm_nonneg _).trans hξq
  have hB0 : GLUB.chartB Φ J (q, 0) = 0 :=
    Persistence.chartB_zero_of_large h J hq (by linarith [le_max_right T₀ (R + 1)])
  have hχ1 : |χ| ≤ 1 := (isCutoff_middleCutoff N).abs_le_one _
  have hχξ : ‖χ • ξ q‖ ≤ ‖ξ q‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hχ1
  obtain ⟨hA₁, hB₁⟩ := norm_chartA_chartB_le_of_piece h hJ hr hQr hQa hQb hq (hle q hq)
  obtain ⟨hA₂, hB₂⟩ := norm_chartA_chartB_le_of_piece h hJ hr hQr hQa hQb hq
    (hχξ.trans (hle q hq))
  rw [hB0, sub_zero] at hB₁ hB₂
  set b := Q.coeff.bound
  have hds : ‖D (1, 0)‖ ≤ b * ε + b * ε := by
    rw [show D (1, 0) = -(GLUB.chartA Φ J (q, ξ q) (D (0, 1)) + GLUB.chartB Φ J (q, ξ q)) from
      eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans hzq), norm_neg]
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA₁ hξd (norm_nonneg _) hb0))
      (hB₁.trans (mul_le_mul_of_nonneg_left hξq hb0)))
  have hin : ‖χ • D (0, 1) + χ' • ξ q‖ ≤ ε + C₀ * ε := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hξd
    · exact mul_le_mul (hC₀ N _) hξq (norm_nonneg _) hC₀'
  refine (norm_add₃_le).trans ((add_le_add (add_le_add ?_
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA₂ hin (norm_nonneg _) hb0)))
    (hB₂.trans (mul_le_mul_of_nonneg_left (hχξ.trans hξq) hb0))).trans
      (show (b * ε + b * ε) + b * (ε + C₀ * ε) + b * ε ≤ m from ?_))
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hds
  · have : ε * L = m := div_mul_cancel₀ _ hL.ne'
    rw [← this]
    simp only [L]
    nlinarith [hε, hb0]

end Disc


variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The cuts of a rigid triangle.**  As near as wished, in norm and in the values, are good
sections that vanish late, with small equation, framed by the empty border with the sign of the
triangle. -/
theorem exists_cut_triangle_piece {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R) (hr : r < ρ)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ (x : X) y v u) (hψ : Quot.mk _ ⟨u, hu⟩ = ψ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : PuncturedPiece (CR.realSubspace d) isSpaced_zero p E}
    (hQ : IsRigidPiece o K ψ u Φ ρ r Q) {m : ℝ} (hm : 0 < m) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ η : PuncturedSections d isSpaced_zero p,
      rep η ∈ triangleSections d ∧ (∀ q, ‖rep η q‖ ≤ r / 2) ∧
      (∀ q : ℝ × ℝ, N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N → rep η q = 0) ∧
      ‖η - Q.sol‖ ≤ m ∧ (∀ q, ‖rep η q - rep Q.sol q‖ ≤ m) ∧
      ‖triangleEquation (p := p) Φ K η‖ ≤ m ∧
      IsOverTriangle (triangleRep Φ K (rep η)) K ψ ∧
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (rep η)) K) (triangleSections d)
        (triangleTargets d) (triangleForms d) ∧
      o.sign ψ K (triangleRep Φ K (rep η)) (noBorder d) = o.triangleSign K ψ u := by
  have hr0 : 0 < r := hQ.radius_eq ▸ Q.coeff.radius_pos
  obtain ⟨δ₀, hδ₀, heq⟩ := exists_norm_op_le_of_near hp hp' Q hm
  obtain ⟨S, hS0, hsup⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨N₀, hN₀⟩ := exists_cut_rigid o.toTriangleDeterminantOrientation hS hK hp hp' hc hu
    hQ.isTriangleSection (r := r / 2) (by linarith) rfl hQ.good
    (fun q => by linarith [hQ.norm_le q]) hQ.bijective
    (lt_min (lt_min hm hδ₀) (div_pos hm (show 0 < S + 1 by linarith)))
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  obtain ⟨η, hη, hηr, hη0, hηd, hfr, hsign⟩ := hN₀ (N - 1) (by linarith)
  have hd₁ : ‖η - Q.sol‖ ≤ min m δ₀ := hηd.trans (min_le_left _ _)
  obtain ⟨hin, hop⟩ := heq η (fun q => (hηr q).trans (by linarith [hQ.radius_eq]))
    (hd₁.trans (min_le_right _ _))
  refine ⟨η, hη, hηr, fun q hq => hη0 q (by simpa using hq), hd₁.trans (min_le_left _ _),
    fun q => ?_, ?_, hψ ▸ isOverTriangle_of_section hS hp hp' hc hu hQ.isTriangleSection hη
      (show r / 2 < ρ by linarith) (fun q _ => hηr q), hfr, hψ ▸ hsign.trans (hψ ▸ hQ.sign_eq)⟩
  · rw [← Pi.sub_apply (rep η) (rep Q.sol) q, ← map_sub]
    have h : ‖η - Q.sol‖ ≤ m / (S + 1) := hηd.trans (min_le_right _ _)
    calc ‖rep (η - Q.sol) q‖ ≤ S * ‖η - Q.sol‖ := hsup _ q
      _ ≤ (S + 1) * (m / (S + 1)) := mul_le_mul (by linarith) h (norm_nonneg _) (by linarith)
      _ = m := mul_div_cancel₀ _ (by linarith)
  · rw [show triangleEquation (p := p) Φ K η = Q.coeff.op Q.jets η from
      (Punctured.op_eq_puncturedMap (fun ξ => ?_) hQ.lead_eq hQ.zero_eq hin).symm]
    · exact hop
    · filter_upwards [Q.isStoredJets ξ, Punctured.rep_ae_eq ξ] with z h₁ h₂
      exact ⟨h₁.1.trans h₂, h₁.2⟩

omit o in
/-- **The cuts of an evaluated disc.**  As near as wished, in norm and in the values, are smooth
sections that vanish late, with small equation, whose representatives standing still late are
framed by the opposite of the form with minus the sign of the disc. -/
theorem exists_cut_disc_piece [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    {F : Orientation.FramedTori (d := d) Tβ Tγ} {S : ℝ} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hI : Orientation.complexPath d X ∈ 𝒥bc) (hF : F.ExtendsLocally)
    (hL : Continuation.IsStraightJoining Tβ Tγ (fun _ => Jbc) S) (hJbc : Jbc ∈ 𝒥bc)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) Jbc ∈ 𝒥bc)
    {y' y : ↥(Tβ ∩ Tγ)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
    (hc : TR.IsDiscChart Tβ Tγ (y' : X) y Φ Ψ V W ρ R) (hr : r < ρ)
    {φ : WhitneyClass Tβ Tγ (y' : X) y}
    {O : Set C(closedBall (0 : ℂ) 1, X)} {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tβ Tγ (y' : X) y w) (hφ : Quot.mk _ ⟨w, hw⟩ = φ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : PuncturedPiece (CR.realSubspace d) isSpaced_empty p E} {p₀ : ℝ × ℝ}
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {π : PuncturedSections d isSpaced_empty p →L[ℝ] ℝ}
    {xD : PuncturedSections d isSpaced_empty p}
    (hQ : IsEvaluatedDisc obc φ O Jbc w Φ Ψ ρ r Q p₀ ℓ π xD) {m : ℝ} (hm : 0 < m) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ (η : PuncturedSections d isSpaced_empty p) (f : ℝ × ℝ → Fin d → ℂ),
      EqOn (rep η) f HeegaardFloer.strip ∧ ContDiffOn ℝ ∞ f HeegaardFloer.strip ∧
      (∀ q ∈ HeegaardFloer.strip, N - 1 ≤ |q.2| → f q = 0) ∧
      (∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2) ∧
      ‖η - Q.sol‖ ≤ m ∧ (∀ q, ‖rep η q - rep Q.sol q‖ ≤ m) ∧
      ‖Q.coeff.op Q.jets η‖ ≤ m ∧
      (∀ q ∈ HeegaardFloer.strip, ‖discEquation Φ Jbc f q‖ ≤ m) ∧
      ∀ R' > N - 1, R + 1 ≤ R' →
        (stillRep (memberRep Φ (fun _ => Jbc) f) R').IsOver φ ∧
        (stillRep (memberRep Φ (fun _ => Jbc) f) R').IsStaticBeyond R' ∧
        (∀ q ∈ HeegaardFloer.strip,
          AgreeAt (stillRep (memberRep Φ (fun _ => Jbc) f) R') (memberRep Φ (fun _ => Jbc) f) q q) ∧
        (evalBorder p₀ (-ℓ)).IsFraming ((stillRep (memberRep Φ (fun _ => Jbc) f) R').operator Jbc)
          (stripSections d) (stripTargets d) (stripForms d) ∧
        obc.sign φ Jbc (stillRep (memberRep Φ (fun _ => Jbc) f) R') (evalBorder p₀ (-ℓ)) =
          -obc.diskSign Jbc φ O := by
  have hr0 : 0 < r := hQ.radius_eq ▸ Q.coeff.radius_pos
  have hp₀ : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hQ.point.1, mem_univ _⟩
  obtain ⟨ξD, hsol, hξD, hDsol, hbD, hsgn⟩ := hQ.sign
  obtain ⟨hbD', hneg⟩ := familySign_neg_of_bijective (o := obc) (φ := φ) hI hF hp hp' hL hc hw hφ
    hξD hDsol hp₀ hbD
  obtain ⟨δ₀, hδ₀, heq⟩ := exists_norm_op_le_of_near hp hp' Q hm
  obtain ⟨S', hS0, hsup⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_empty) hp hp'
  obtain ⟨N₀, hN₀⟩ := exists_cut_disc (o := obc) hI hF hp hp' hL hc hξD ⟨w, hw⟩ hDsol hφ hp₀ hbD'
    (η := Q.sol) (hC := isSpaced_empty) rfl hsol
    (lt_min (lt_min hm hδ₀) (div_pos hm (show 0 < S' + 1 by linarith)))
  obtain ⟨N₁, hN₁⟩ := exists_discEquation_cut_le hc hJ hr hQ.radius_eq hQ.lead_eq hQ.zero_eq hξD
    hsol (fun q hq => hsol hq ▸ (hQ.map_sol q hq).2.trans (half_le_self hr0.le)) hm
  refine ⟨max N₀ N₁ + 2, fun N hN => ?_⟩
  obtain ⟨η, f, hη, hfd, hf0, hfle, hηd, hfo, hffr, hfs, hfχ⟩ :=
    hN₀ (N - 2) (by linarith [le_max_left N₀ N₁])
  have hfr : ∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2 := fun q hq =>
    (hfle q hq).trans (hsol hq ▸ (hQ.map_sol q hq).2)
  have hd₁ : ‖η - Q.sol‖ ≤ min m δ₀ := hηd.trans (min_le_left _ _)
  refine ⟨η, f, hη, hfd.contDiffOn, fun q hq h => hf0 q hq (by linarith), hfr,
    hd₁.trans (min_le_left _ _), fun q => ?_,
    (heq η (fun q => ?_) (hd₁.trans (min_le_right _ _))).2,
    hN₁ (N - 2) (by linarith [le_max_right N₀ N₁]) f hfχ, fun R' h₁ h₂ => ?_⟩
  · rw [← Pi.sub_apply (rep η) (rep Q.sol) q, ← map_sub]
    have h : ‖η - Q.sol‖ ≤ m / (S' + 1) := hηd.trans (min_le_right _ _)
    calc ‖rep (η - Q.sol) q‖ ≤ S' * ‖η - Q.sol‖ := hsup _ q
      _ ≤ (S' + 1) * (m / (S' + 1)) := mul_le_mul (by linarith) h (norm_nonneg _) (by linarith)
      _ = m := mul_div_cancel₀ _ (by linarith)
  · rw [hQ.radius_eq]
    by_cases hq : q ∈ HeegaardFloer.strip
    · rw [hη hq]
      linarith [hfr q hq]
    · rw [Punctured.rep_of_notMem _ fun h => hq h.1, norm_zero]
      exact hr0.le
  · obtain ⟨hst, hstat, hag, hbst, hsst⟩ := sign_stillRep_memberRep (o := obc) hI hF hL hJbc hs hc
      hf0 hfo (R' := R') (by linarith) h₂ (g := evalBorder p₀ (-ℓ)) rfl
      (fun _ _ h => funext fun _ => congrArg (-ℓ) (h hp₀)) hffr
    exact ⟨hst, hstat, hag, hbst, hsst.trans (hfs.trans (hneg.trans (congrArg (-·) hsgn)))⟩

end FarFloer.Signs

end

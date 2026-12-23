/-
A zero of the equation in the chart glued from two triangle charts is a holomorphic rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedMap
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieces

/-!
# Zeros in the glued chart are rectangles

For a family whose coefficients in the glued chart are smooth over the open strip and square to
`-1` there, a small zero of the glued equation is smooth there and solves it classically.  So the
rectangle of that section is smooth inside and holomorphic for the family.  For a neck longer
than twice the times of two joined triangle charts the coefficients of the plumbed family are
locally those of one of the triangles, so they are such.

## Main definitions

* `FloerAnalysis.HasSmoothGluedCoefficients`: the property of the coefficients.

## Main results

* `FloerAnalysis.IsJoinedPair.contMDiffAt_glue`, `FloerAnalysis.IsJoinedPair.isInvertible_glue`:
  the glued chart at a point of the glued set.
* `FloerAnalysis.IsJoinedPair.contDiffOn_rep_of_glued_zero`: interior regularity of a zero.
* `FloerAnalysis.IsJoinedPair.exists_rectangle_of_zero`: the rectangle.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- Over the open strip the coefficients of the family `K` in the glued chart are smooth and the
leading one squares to `-1`. -/
def HasSmoothGluedCoefficients {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] (T ρ : ℝ) (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => triangleLead (glueTop T Φ₁ Φ₂)
      (fun _ : EuclideanSpace ℝ (Fin 0) => K) q.1 (0, q.2))
    (openStrip ×ˢ ball (0 : Fin d → ℂ) ρ) ∧
  ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => triangleZero (glueTop T Φ₁ Φ₂)
      (fun _ : EuclideanSpace ℝ (Fin 0) => K) q.1 (0, q.2))
    (openStrip ×ˢ ball (0 : Fin d → ℂ) ρ) ∧
  ∀ q ∈ openStrip ×ˢ ball (0 : Fin d → ℂ) ρ, ∀ z, triangleLead (glueTop T Φ₁ Φ₂)
    (fun _ : EuclideanSpace ℝ (Fin 0) => K) q.1 (0, q.2) (triangleLead (glueTop T Φ₁ Φ₂)
      (fun _ : EuclideanSpace ℝ (Fin 0) => K) q.1 (0, q.2) z) = -z

namespace IsJoinedPair

open Punctured
open GLUB (Coefficients Jets)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R r T : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)

include h

/-- The glued chart family is smooth at the points of the glued set. -/
theorem contMDiffAt_glue {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ glueTopSet T R V₁ V₂) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (glueTop T Φ₁ Φ₂) q := by
  rcases le_or_gt q.1.2 T with h0 | h0
  · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
    exact (h.fst.contMDiffOn.contMDiffAt (h.fst.isOpen_source.mem_nhds hm)).congr_of_eventuallyEq
      (glueTop_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm)
  · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
    exact ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).comp q
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffAt
      ).congr_of_eventuallyEq (glueTop_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm)

/-- Its fibre derivative is invertible there. -/
theorem isInvertible_glue {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ glueTopSet T R V₁ V₂) :
    (GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) q).IsInvertible := by
  rcases le_or_gt q.1.2 T with h0 | h0
  · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
    have hev := glueTop_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm
    have hf : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) q = GLUB.fibreDeriv Φ₁ q := by
      simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
      rw [hev.mfderiv_eq]
    exact hf ▸ h.fst.isInvertible _ hm
  · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
    have hf : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) q =
        GLUB.fibreDeriv Φ₂ (q.1 + (0, -(2 * T)), q.2) :=
      ContinuousLinearMap.ext fun w => GLUB.mfderiv_congr_translate
        ((h.snd.contMDiffOn.contMDiffAt
          (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
        (glueTop_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm) _
    exact hf ▸ h.snd.isInvertible _ hm

variable {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  (hplumb : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ J)
  {R₁ R₂ : ℝ}
  (hab₁ : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
    (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => F₁)
    (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => F₁))
  (hab₂ : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₂
    (triangleLead Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => F₂)
    (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => F₂))

include hplumb hab₁ hab₂

/-- Over the open strip the glued coefficients are smooth and square to `-1`. -/
theorem contDiffOn_glue_coefficients (hRT : R < T) :
    HasSmoothGluedCoefficients T ρ Φ₁ Φ₂ (rectangleFamily T F₁ F₂) := by
  set S : Set ((ℝ × ℝ) × (Fin d → ℂ)) := openStrip ×ˢ ball (0 : Fin d → ℂ) ρ
  set τ : ℝ × ℝ := (0, -(2 * T))
  have hS : IsOpen S := isOpen_openStrip.prod isOpen_ball
  have hoff : ∀ {x : ℝ × ℝ}, x ∈ openStrip → x ∈ strip ∧ x ≠ 0 ∧ x ≠ (0, 2 * T) := fun hx =>
    ⟨⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩, fun e => by simp [e, openStrip] at hx,
      fun e => by simp [e, openStrip] at hx⟩
  have hmove : ∀ {x : ℝ × ℝ}, x ∈ openStrip → x + τ ∈ puncturedStrip ({0} : Finset ℝ) :=
    fun hx => openStrip_subset_puncturedStrip ⟨by simpa [τ] using hx.1, mem_univ _⟩
  set O₁ := S ∩ {q | q.1.2 < 2 * T - R}
  set O₂ := S ∩ {q | R < q.1.2}
  have hO₁ : IsOpen O₁ := hS.inter (isOpen_lt (by fun_prop) continuous_const)
  have hO₂ : IsOpen O₂ := hS.inter (isOpen_lt continuous_const (by fun_prop))
  have hcover : ∀ q ∈ S, q ∈ O₁ ∨ q ∈ O₂ := fun q hq => by
    rcases le_or_gt q.1.2 T with ht | ht
    · exact Or.inl ⟨hq, show q.1.2 < 2 * T - R by linarith⟩
    · exact Or.inr ⟨hq, show R < q.1.2 by linarith⟩
  have e₁ : ∀ q ∈ O₁, _ := fun q hq => h.lead_zero_left hRT hplumb (hoff hq.1.1).1
    (hoff hq.1.1).2.1 (hoff hq.1.1).2.2 hq.2
    (h.fst.subset_source ⟨⟨(hoff hq.1.1).1, by simpa using (hoff hq.1.1).2.1⟩, hq.1.2⟩)
    (0 : EuclideanSpace ℝ (Fin 0))
  have e₂ : ∀ q ∈ O₂, _ := fun q hq => h.lead_zero_right hRT hplumb (hoff hq.1.1).1
    (hoff hq.1.1).2.1 (hoff hq.1.1).2.2 hq.2
    (h.snd.subset_source ⟨move_mem_triangleStrip (hoff hq.1.1).1 (hoff hq.1.1).2.2, hq.1.2⟩)
    (0 : EuclideanSpace ℝ (Fin 0))
  have hι₁ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, (0 : EuclideanSpace ℝ (Fin 0)), q.2)) O₁ :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hm₁ : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, (0 : EuclideanSpace ℝ (Fin 0)), q.2)) O₁
      (puncturedStrip ({0} : Finset ℝ) ×ˢ univ ×ˢ ball 0 ρ) := fun q hq =>
    ⟨openStrip_subset_puncturedStrip hq.1.1, mem_univ _, hq.1.2⟩
  have hι₂ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1 + τ, (0 : EuclideanSpace ℝ (Fin 0)), q.2)) O₂ :=
    ((contDiff_fst.add contDiff_const).prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hm₂ : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1 + τ, (0 : EuclideanSpace ℝ (Fin 0)), q.2)) O₂
      (puncturedStrip ({0} : Finset ℝ) ×ˢ univ ×ˢ ball 0 ρ) := fun q hq =>
    ⟨hmove hq.1.1, mem_univ _, hq.1.2⟩
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq z => ?_⟩ <;> rcases hcover q hq with hO | hO
  · exact ((((hab₁.contDiffOn_lead.comp hι₁ hm₁).congr fun q' hq' => (e₁ q' hq').1)
      ).contDiffAt (hO₁.mem_nhds hO)).contDiffWithinAt
  · exact ((((hab₂.contDiffOn_lead.comp hι₂ hm₂).congr fun q' hq' => (e₂ q' hq').1)
      ).contDiffAt (hO₂.mem_nhds hO)).contDiffWithinAt
  · exact ((((hab₁.contDiffOn_zero.comp hι₁ hm₁).congr fun q' hq' => (e₁ q' hq').2)
      ).contDiffAt (hO₁.mem_nhds hO)).contDiffWithinAt
  · exact ((((hab₂.contDiffOn_zero.comp hι₂ hm₂).congr fun q' hq' => (e₂ q' hq').2)
      ).contDiffAt (hO₂.mem_nhds hO)).contDiffWithinAt
  · rw [(e₁ q hO).1]
    exact hab₁.sq_lead _ (hm₁ hO).1 _ (hm₁ hO).2 z
  · rw [(e₂ q hO).1]
    exact hab₂.sq_lead _ (hm₂ hO).1 _ (hm₂ hO).2 z

omit hplumb hab₁ hab₂

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hK : HasSmoothGluedCoefficients T ρ Φ₁ Φ₂ K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T) (hr : r < ρ)
  {c : Coefficients (puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T))
    p (Fin d → ℂ)}
  (hcr : c.radius = r)
  (hca : ∀ x z, c.a x z =
    triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) x (0, z))
  (hcb : ∀ x z, c.b x z = scaledZero (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)
    (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) x (0, z))
  {ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p}
  (hξ : ∀ q, ‖rep ξ q‖ ≤ r) (h0 : gluedEquation Φ₁ Φ₂ K T ξ = 0)

include hK hp hp' hr hcr hca hcb hξ h0

omit h in
/-- **A zero of the glued equation is smooth inside** and solves it classically there. -/
theorem contDiffOn_rep_of_glued_zero :
    ContDiffOn ℝ ∞ (rep ξ) openStrip ∧ ∀ x ∈ openStrip, fderiv ℝ (rep ξ) x (1, 0) +
      triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K)
        x (0, rep ξ x) (fderiv ℝ (rep ξ) x (0, 1)) +
      triangleZero (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K)
        x (0, rep ξ x) = 0 := by
  obtain ⟨hA, hB, hA2⟩ := hK
  refine contDiffOn_rep_of_ae_zero hp hp' hA hB hA2 ⟨r, hr, hξ⟩ ?_
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced fun _ => isSpaced_zero) hp hp'
  have hball : c.InBall Jt ξ := by
    filter_upwards [hJt ξ] with x hx
    rw [mem_closedBall_zero_iff, hx.1, hcr]
    exact hξ x
  have hop : c.op Jt ξ = 0 := (op_eq_puncturedMap hJt hca hcb hball).trans h0
  have hval := c.coeFn_op Jt hball
  rw [hop] at hval
  filter_upwards [hval, hJt ξ, rep_ae_eq ξ, Lp.coeFn_zero (Fin d → ℂ) p
    (puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T))]
    with x h₁ hx hre h₂
  obtain ⟨hx₀, hx₁, hx₂⟩ := hx
  have h₃ := h₂.symm.trans h₁
  simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, hca, hcb, hx₀, hx₁, hx₂, ← hre,
    Pi.zero_apply] at h₃
  simp only [TR.jetExpr]
  exact h₃.symm

/-- **A zero of the glued equation is a rectangle** that is smooth inside and holomorphic for the
family. -/
theorem exists_rectangle_of_zero [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hT : R + 1 ≤ T)
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (ζ : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K z q (K z q ζ) = -ζ) :
    ∃ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (2 * T))) Tα Tβ Tγ Tδ x₁ y₁ y₂ v) u ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
          K z (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ))) ∧
      ∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
        stripForm u q = glueTop T Φ₁ Φ₂ (q, rep ξ q) := by
  obtain ⟨hsm, heq⟩ := contDiffOn_rep_of_glued_zero hK hp hp' hN hr hcr hca hcb hξ h0
  obtain ⟨u, hu, hform⟩ := h.exists_rectangle_of_section hp hp' hT ξ hr hξ
  have hpunct : openStrip ⊆ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T) :=
    openStrip_subset_puncturedStrip
  have hV : ∀ q ∈ openStrip, (q, rep ξ q) ∈ glueTopSet T R V₁ V₂ := fun q hq => by
    obtain ⟨hxs, hx₀, hx₁⟩ := mem_puncturedStrip_pair.1 (hpunct hq)
    exact h.mem_glueTopSet (show R < T by linarith [h.fst.time_nonneg]) hxs hx₀ hx₁
      (mem_ball_zero_iff.2 ((hξ q).trans_lt hr))
  have hS : openStrip ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) = openStrip :=
    inter_eq_left.2 (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hev : ∀ q ∈ openStrip, stripForm u =ᶠ[𝓝 q] fun q => glueTop T Φ₁ Φ₂ (q, rep ξ q) :=
    fun q hq => eventually_of_mem (isOpen_openStrip.mem_nhds hq) fun q' hq' =>
      hform q' (hpunct hq')
  have hsol : IsStripSolution Tβ Tα
      (fun q : ℝ × ℝ => K (discChart 1 (q.1 + q.2 * Complex.I)))
      openStrip (cornerForm 1 (diskExtension u)) := by
    rw [← stripForm_eq_cornerForm]
    refine ⟨isOpen_openStrip, ?_, fun q hq => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hS]
      intro q hq
      exact (((h.contMDiffAt_glue (hV q hq)).comp q (contMDiffAt_id.prodMk_space
        (hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).contMDiffAt)).congr_of_eventuallyEq
        (hev q hq)).contMDiffWithinAt
    · have hq' : q ∈ openStrip := hq.1
      have he : fderiv ℝ (rep ξ) q (1, 0) +
          GLUB.chartA (glueTop T Φ₁ Φ₂) (fun _ => K (trianglePoint q))
            (q, rep ξ q) (fderiv ℝ (rep ξ) q (0, 1)) +
          GLUB.chartB (glueTop T Φ₁ Φ₂) (fun _ => K (trianglePoint q))
            (q, rep ξ q) = 0 := heq q hq'
      have hflat := (GLUB.equation_iff_chart_equation
        (J := fun _ => K (trianglePoint q))
        ((h.contMDiffAt_glue (hV q hq')).mdifferentiableAt (by simp))
        ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq')).differentiableAt (by simp))
        (h.isInvertible_glue (hV q hq'))).2 he
      simp only [GLUB.flatDeriv] at hflat
      rw [← (hev q hq').mfderiv_eq, ← hform q (hpunct hq')] at hflat
      simp only [discChart, one_mul]
      exact hflat
    · exact absurd ht.1.1 (lt_irrefl _)
    · exact absurd ht.1.2 (lt_irrefl _)
  have hin : ∀ z ∈ ball (0 : ℂ) 1, ((stripInv z).re, (stripInv z).im) ∈ openStrip := fun z hz =>
    ⟨⟨re_stripInv_pos (mem_ball_zero_iff.1 hz), re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩,
      mem_univ _⟩
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ {-Complex.I, Complex.I} := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h' => by rcases h' with rfl | rfl <;> simp at hz⟩
  exact ⟨u, hu, fun z hz =>
    (contMDiffWithinAt_of_cornerForm hsol (hsub hz) (hin z hz)).mono hsub,
    fun z hz => mfderiv_I_eq_of_isStripSolution hsq hsol hz (hin z hz), hform⟩

end IsJoinedPair

end FloerAnalysis

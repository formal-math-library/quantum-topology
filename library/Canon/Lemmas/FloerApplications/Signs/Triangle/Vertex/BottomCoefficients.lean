/-
The coefficients in a chart family along a disc glued with a triangle at its first vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomChart
import Canon.Lemmas.FloerAnalysis.TRI.GlueCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame

/-!
# The coefficients glued at the first vertex

A disc and a triangle in chart families joined at the first vertex, the disc piece first, are
joined pieces.  A family over the triangle that beyond a time at that vertex is the path of the
disc gives, in the glued chart family read at the place `2 T` of the puncture, exactly the moved
coefficients of the two pieces, so glued coefficients with one bound for all necks.

## Main results

* `FarFloer.Signs.IsJoinedBottom.triangle_coefficients_left`,
  `FarFloer.Signs.IsJoinedBottom.triangle_coefficients_right`: the coefficients.
* `FarFloer.Signs.IsJoinedBottom.isJoinedPieces`: the pieces are joined.
* `FarFloer.Signs.IsJoinedBottom.exists_glued_coefficients`: the glued coefficients.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Coefficients)

noncomputable section

namespace FarFloer.Signs.IsJoinedBottom

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x x' y v : X} {ρ R : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  (h : IsJoinedBottom Tα Tβ Tγ x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

include h

/-- After the time `R - 2 T` the coefficients are those of the triangle. -/
theorem triangle_coefficients_right {T : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ FloerAnalysis.triangleStrip) (ht : R - 2 * T < q.2)
    {a : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ)} (ha : a.2 ∈ ball 0 ρ) :
    triangleLead (glueBottom T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a ∧
      triangleZero (glueBottom T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        triangleZero Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a :=
  h.coefficients_right (fun _ => K (trianglePoint q)) (q := (q, a.2)) ht
    (h.snd.subset_source ⟨hq, ha⟩)

/-- Before the time `-R` they are those of the disc, moved. -/
theorem triangle_coefficients_left {T : ℝ} {q : ℝ × ℝ} (hKab : K (trianglePoint q) = Jab q.1)
    (hq : q ∈ FloerAnalysis.triangleStrip) (ht : q.2 < -R)
    {a : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ)} (ha : a.2 ∈ ball 0 ρ) :
    triangleLead (glueBottom T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        TR.chartLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => Jab) (q + (0, 2 * T)) a ∧
      triangleZero (glueBottom T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q a =
        TR.chartZero Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => Jab) (q + (0, 2 * T)) a := by
  have hm : (q + (0, 2 * T), a.2) ∈ V₁ :=
    h.fst.subset_source ⟨⟨by simpa using hq.1.1, mem_univ _⟩, ha⟩
  obtain ⟨h₁, h₂⟩ := h.coefficients_left (fun _ => K (trianglePoint q)) (q := (q, a.2)) ht hm
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · simp [TR.chartLead, GLUB.chartA, GLUB.flatPath, hKab]
  · simp [TR.chartZero, GLUB.chartB, GLUB.flatPath, hKab]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r R₀ : ℝ} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  (hR₀ : R < R₀) (hC₁ : C false = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
  (hb₁ : ∀ q w, (P false).coeff.b q w =
    scaledZero (C false) (TR.chartZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))

include hrad hb₁

include hR₀ in
/-- **The disc and the triangle are joined pieces.** -/
theorem isJoinedPieces (hp : 2 < p) (hp' : p ≠ ⊤) : IsJoinedPieces P R₀ where
  radius_eq := by rw [hrad, hrad]
  zero_end := by
    filter_upwards [ae_mem_puncturedStrip (C false)] with q hq ht
    have hq' : q ∈ HeegaardFloer.strip := hq.1
    have hV : (q, (0 : Fin d → ℂ)) ∈ V₁ :=
      h.fst.subset_source ⟨hq', mem_ball_self h.fst.radius_pos⟩
    rw [hb₁]
    refine smul_eq_zero_of_right _ (GLUB.chartB_eq_zero (y := x')
      ((h.fst.contMDiffOn.contMDiffAt (h.fst.isOpen_source.mem_nhds hV)).mdifferentiableAt
        (by simp)) ?_)
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (h.fst.isOpen_source.mem_nhds hV),
      (isOpen_lt continuous_const continuous_snd).mem_nhds (hR₀.trans_le ht)] with q' h₁ h₂
    exact h.fst.zero_pos q' h₁ h₂
  small k ε hε := by
    obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' (P k).sol hε
    refine ⟨T, ?_⟩
    filter_upwards [ae_mem_puncturedStrip (C k), (P k).isStoredJets (P k).sol,
      rep_ae_eq (P k).sol] with q hq hs hr' ht
    rw [hs.1, hr']
    refine hT q hq (Or.inl (ht.trans ?_))
    cases k <;> simp [endHeight, le_abs_self, neg_le_abs]

variable {T₀ : ℝ} (hC₂ : C true = {0}) (hr : r < ρ)
  (hKab : ∀ q ∈ FloerAnalysis.triangleStrip, q.2 < -T₀ → K (trianglePoint q) = Jab q.1)
  (ha₁ : ∀ q w, (P false).coeff.a q w =
    TR.chartLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
  (ha₂ : ∀ q w, (P true).coeff.a q w =
    triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
  (hb₂ : ∀ q w, (P true).coeff.b q w =
    scaledZero (C true) (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))

include hC₁ hC₂ hr hKab ha₁ ha₂ hb₂

/-- **The glued coefficients** of the family in the glued chart, read at the place of the
puncture, are those of the pieces, moved, within one bound for all late necks. -/
theorem exists_glued_coefficients :
    ∃ B, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B 0 ∧
        (∀ q w, c.a q w = triangleLead (glueBottom T Φ₁ Φ₂)
          (fun _ : EuclideanSpace ℝ (Fin 0) => K) (moveTime (2 * T) q) (0, w)) ∧
        ∀ q w, c.b q w = scale (gluePunctures C T) q • triangleZero (glueBottom T Φ₁ Φ₂)
          (fun _ : EuclideanSpace ℝ (Fin 0) => K) (moveTime (2 * T) q) (0, w) := by
  refine ⟨max (P false).coeff.bound (P true).coeff.bound, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * R), eventually_gt_atTop (2 * T₀)] with T hTR hTT hN
  obtain ⟨c, hca, hcb, hc⟩ := exists_gluedCoefficients P hN R₀ (by rw [hrad, hrad])
    (fun q w => triangleLead (glueBottom T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (moveTime (2 * T) q) (0, w))
    (fun q w => scale (gluePunctures C T) q • triangleZero (glueBottom T Φ₁ Φ₂)
      (fun _ : EuclideanSpace ℝ (Fin 0) => K) (moveTime (2 * T) q) (0, w))
    (fun k => by
      filter_upwards [ae_mem_puncturedStrip (gluePunctures C T)] with q hq hside w hw
      have hq₀ : moveTime (2 * T) q ∈ FloerAnalysis.triangleStrip := by
        have := (moveTime_mem_puncturedStrip_iff (τ := glueShift T true)
          (gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁) q).2 hq
        rwa [hC₂, puncturedStrip_zero] at this
      rw [hrad] at hw
      have hball : w ∈ ball (0 : Fin d → ℂ) ρ :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hr)
      have hs : scaleRatio (C k) (gluePunctures C T) (glueShift T k) q *
          scale (C k) (moveTime (glueShift T k) q) = scale (gluePunctures C T) q := by
        rw [scaleRatio, mul_assoc, mul_comm (unscale _ _), (scale_spec _ _).2.2, mul_one]
      cases k
      · simp only [neckSide, cond_false, mem_Iic] at hside
        have hlt : (moveTime (2 * T) q).2 < -R ∧ (moveTime (2 * T) q).2 < -T₀ := by
          simp only [moveTime]
          constructor <;> linarith
        have hm : moveTime (glueShift T false) q = moveTime (2 * T) q + (0, 2 * T) := by
          ext <;> simp [moveTime, glueShift]
        obtain ⟨e₁, e₂⟩ := h.triangle_coefficients_left (hKab _ hq₀ hlt.2) hq₀ hlt.1
          (a := (0, w)) hball
        rw [ha₁, hb₁, ← hs, e₁, e₂, hm]
        exact ⟨rfl, (smul_smul ..).symm⟩
      · simp only [neckSide, cond_true, mem_Ici] at hside
        have ht : R - 2 * T < (moveTime (2 * T) q).2 := by simp only [moveTime]; linarith
        obtain ⟨e₁, e₂⟩ := h.triangle_coefficients_right (K := K) hq₀ ht (a := (0, w)) hball
        rw [ha₂, hb₂, ← hs, e₁, e₂]
        exact ⟨rfl, (smul_smul ..).symm⟩)
  exact ⟨c, hc, fun q w => by rw [hca], fun q w => by rw [hcb]⟩

end FarFloer.Signs.IsJoinedBottom

end

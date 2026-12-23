/-
The evaluation at the disc completes the linearisation near the spliced section at the first
vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexZeros

/-!
# The slice at the first vertex

For long necks the glued linearisation of a disc and a rigid triangle at the first vertex has a
kernel vector near the inserted one of the disc, so a form that does not vanish there at a point
completes it.  In the frame of the triangle the point is moved back by twice the neck.

## Main results

* `FarFloer.Signs.exists_bijective_eval_bottom`: the completed glued linearisation.
* `FarFloer.Signs.IsJoinedBottom.exists_bottom_slice`: the completed linearisation in the frame.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- A derivative that becomes a given one after a bijective change of the variable and an injective
change of the values is completed to a bijection with it. -/
theorem bijective_fderiv_of_comp {E E' Y Y' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {A : E' →L[ℝ] E} (hA : Function.Bijective A)
    {S : Y →L[ℝ] Y'} (hS : ∀ y, S y = 0 → y = 0) {F : E → Y} {f : E' → Y'} {u : E'}
    (hev : f =ᶠ[𝓝 u] fun z => S (F (A z))) (hF : DifferentiableAt ℝ F (A u)) {D : E' →L[ℝ] Y'}
    (hf : HasFDerivAt f D u) {g : E → ℝ} (h : Function.Bijective fun z => (D z, g (A z))) :
    Function.Bijective fun w => (fderiv ℝ F (A u) w, g w) := by
  have hD : D = S.comp ((fderiv ℝ F (A u)).comp A) := hf.unique
    ((S.hasFDerivAt.comp u (hF.hasFDerivAt.comp u A.hasFDerivAt)).congr_of_eventuallyEq hev)
  have hS' : Function.Injective S := (injective_iff_map_eq_zero S).2 hS
  subst hD
  refine ⟨fun w w' hww => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := hA.2 w
    obtain ⟨z', rfl⟩ := hA.2 w'
    exact congrArg A (h.1 (congrArg (fun y : Y × ℝ => (S y.1, y.2)) hww))
  · obtain ⟨z, hz⟩ := h.2 (S y.1, y.2)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hz
    exact ⟨A z, Prod.ext (hS' h₁) h₂⟩

/-- With a margin in the values the sections near a section of the ball lie in it. -/
theorem eventually_inBall_of_margin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (J : Jets μ p V W) (c : Coefficients μ p V) {u : W}
    {m : ℝ} (hm : 0 < m) (hmargin : ∀ᵐ x ∂μ, ‖J.val u x‖ + m ≤ c.radius) :
    ∀ᶠ z in 𝓝 u, c.InBall J z := by
  have hcont : Tendsto (fun z => J.supConst * ‖z - u‖) (𝓝 u) (𝓝 0) :=
    ((continuous_id.sub continuous_const).norm.const_mul J.supConst).tendsto' u 0 (by simp)
  filter_upwards [hcont.eventually_le_const hm] with z hz
  filter_upwards [hmargin, J.ae_norm_val_le (z - u),
    (J.val.map_add u (z - u)) ▸ Lp.coeFn_add (J.val u) (J.val (z - u))] with y h₁ h₂ h₃
  rw [add_sub_cancel] at h₃
  rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
  exact (norm_add_le _ _).trans (by linarith)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]

variable (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))

/-- **The glued linearisation completed by an evaluation.**  When the normalisation of the disc
vanishes with a pairing that is one on its kernel vector and the triangle has none, a form that
does not vanish on that vector at a point completes the linearisation near the spliced section. -/
theorem exists_bijective_eval_bottom [∀ k, CompleteSpace (G k)] [Subsingleton (G true)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hR : IsClosed (chartSpace (CR.realSubspace d) p :
      Set (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))))
    (hC₁ : C false = ∅) (hC₂ : C true = {0}) {R₀ : ℝ} (hP : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) {π : PuncturedSections d (hC false) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π ξ = 0) {x : PuncturedSections d (hC false) p}
    (hx : (P false).coeff.deriv (P false).jets (P false).inBall x = 0) (hπ : π x = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hne : ℓ (rep x p₀) ≠ 0) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets J →
      ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : PuncturedSections d (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ h : c.InBall J (gluedSection P hN + η),
        Function.Bijective fun w => (c.deriv J h w, ℓ (rep w p₀)) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨M, δ, hδ, hev⟩ := exists_glued_bottom_inverse P hC₁ hC₂ hp hp' hR hP hreg B hfun hx hπ
      hp₀ (ℓ := -ℓ) (neg_pos.2 hneg)
    refine ⟨δ, hδ, hev.mono fun T hT hN J hJ c hc η hη h => ?_⟩
    obtain ⟨E, hE, -⟩ := hT hN J hJ c hc η hη h p₀ hp₀ (by simpa using hδ.le)
    have hb := (Equiv.prodCongr (Equiv.refl _) (Equiv.neg ℝ)).bijective.comp E.bijective
    simpa [Function.comp_def, hE] using hb
  · obtain ⟨M, δ, hδ, hev⟩ := exists_glued_bottom_inverse P hC₁ hC₂ hp hp' hR hP hreg B hfun hx hπ
      hp₀ hpos
    refine ⟨δ, hδ, hev.mono fun T hT hN J hJ c hc η hη h => ?_⟩
    obtain ⟨E, hE, -⟩ := hT hN J hJ c hc η hη h p₀ hp₀ (by simpa using hδ.le)
    simpa only [← hE] using E.bijective

variable {P}
  {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ : Set X} {x x' y v : X}
  {Jab Jbc Jac : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}

/-- Where glued coefficients are the translated ones of an equation, a section at which their
linearisation is completed by an evaluation gives one in the frame at which the derivative of the
equation is completed by the evaluation at the moved point. -/
theorem bijective_eval_frame (hp : 2 < p) (hp' : p ≠ ⊤) (hC₁ : C false = ∅) {T : ℝ}
    (hN : IsLongNeck C T) {a : TR.LeadCoeff d (EuclideanSpace ℝ (Fin 0))}
    {b : TR.ZeroCoeff d (EuclideanSpace ℝ (Fin 0))} {ρ R r : ℝ}
    (hab : IsPuncturedCoeff (C true) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R a b)
    {Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
      (PuncturedSections d (hN.isSpaced hC) p)} (hst : IsStoredJets Jt)
    {c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)} (hr : r < ρ)
    (hr' : r < c.radius)
    (hop : ∀ η, c.InBall Jt η → c.op Jt η = shiftValue
      (isShiftCut_translate (gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁))
      (puncturedMap a b (0, frameSections (j := true) hC hC₁ hN η)))
    {u : PuncturedSections d (hN.isSpaced hC) p}
    (hub : ∀ q, ‖rep (frameSections (j := true) hC hC₁ hN u) q‖ ≤ r) (hin : c.InBall Jt u)
    {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hbij : Function.Bijective fun z => (c.deriv Jt hin z, ℓ (rep z p₀))) :
    Function.Bijective fun w : PuncturedSections d (hC true) p =>
      (fderiv ℝ (fun η : PuncturedSections d (hC true) p => puncturedMap a b (0, η))
          (frameSections (j := true) hC hC₁ hN u) w,
        ℓ (rep w (p₀.1, p₀.2 - 2 * T))) := by
  have hmargin : ∀ᵐ y ∂puncturedMeasure (gluePunctures C T),
      ‖Jt.val u y‖ + (c.radius - r) ≤ c.radius := by
    filter_upwards [hst u, rep_ae_eq u] with y hy hy'
    have e := hub (y + (0, -glueShift T true))
    rw [rep_frameSections,
      show y + (0, -glueShift T true) + (0, glueShift T true) = y by ext <;> simp, ← hy',
      ← hy.1] at e
    linarith
  have himg := gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁
  have hdiff : DifferentiableAt ℝ
      (fun η : PuncturedSections d (hC true) p => puncturedMap a b (0, η))
      (frameSections (j := true) hC hC₁ hN u) :=
    (((contDiffOn_puncturedMap (hC := hC true) hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (show ((0 : EuclideanSpace ℝ (Fin 0)), _) ∈ puncturedDomain univ ρ from
          ⟨mem_univ _, r, hr, hub⟩))).comp _
      (contDiff_prodMk_right _).contDiffAt).differentiableAt (by simp)
  have hev : c.op Jt =ᶠ[𝓝 u] fun z => shiftValue (isShiftCut_translate himg)
      (puncturedMap a b (0, frameSections (j := true) hC hC₁ hN z)) :=
    (eventually_inBall_of_margin Jt c (sub_pos.2 hr') hmargin).mono fun z hz => hop z hz
  have hg : ∀ z : PuncturedSections d (hN.isSpaced hC) p,
      ℓ (rep (frameSections (j := true) hC hC₁ hN z) (p₀.1, p₀.2 - 2 * T)) =
        ℓ (rep z p₀) := fun z => by
    rw [rep_frameSections, show ((p₀.1, p₀.2 - 2 * T) : ℝ × ℝ) + (0, glueShift T true) = p₀ by
      ext <;> simp [glueShift]]
  have hbij' : Function.Bijective fun z : PuncturedSections d (hN.isSpaced hC) p =>
      (c.deriv Jt hin z, ℓ (rep (frameSections (j := true) hC hC₁ hN z) (p₀.1, p₀.2 - 2 * T))) := by
    simpa only [hg] using hbij
  exact bijective_fderiv_of_comp (E := PuncturedSections d (hC true) p)
    (E' := PuncturedSections d (hN.isSpaced hC) p)
    (F := fun η : PuncturedSections d (hC true) p => puncturedMap a b (0, η))
    (g := fun w : PuncturedSections d (hC true) p => ℓ (rep w (p₀.1, p₀.2 - 2 * T)))
    (bijective_frameSections hC₁ hN) (fun f hf => eq_zero_of_shiftValue_translate himg hf) hev
    hdiff (hasFDerivAt_op Jt c hin (sub_pos.2 hr') hmargin) hbij'

/-- **The slice at the first vertex.**  Near the spliced section, read in the frame of the
triangle, the form at the point of the disc moved back completes the linearisation of the glued
family. -/
theorem IsJoinedBottom.exists_bottom_slice [∀ k, CompleteSpace (G k)] [Subsingleton (G true)]
    (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K)
    (hJ : IsJoinedBottom Tα Tβ Tγ x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₁ : C false = ∅) (hC₂ : C true = {0})
    (hr : r < ρ) (hrad : ∀ k, (P k).coeff.radius = r) (hreg : ∀ k, (P k).IsNondegenerate)
    (ha₁ : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (hb₁ : ∀ q w, (P false).coeff.b q w =
      scaledZero (C false) (TR.chartZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => Jab) q (0, w))
    (ha₂ : ∀ q w, (P true).coeff.a q w =
      triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hb₂ : ∀ q w, (P true).coeff.b q w =
      scaledZero (C true) (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    {π : PuncturedSections d (hC false) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π ξ = 0) {xD : PuncturedSections d (hC false) p}
    (hxD : (P false).coeff.deriv (P false).jets (P false).inBall xD = 0) (hπ1 : π xD = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hne : ℓ (rep xD p₀) ≠ 0) :
    ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T)
      (ξ : PuncturedSections d (hC true) p), (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) →
      ‖ξ - frameSections (j := true) hC hC₁ hN (gluedSection P hN)‖ ≤ δ →
      Function.Bijective fun w : PuncturedSections d (hC true) p =>
        (fderiv ℝ (fun η : PuncturedSections d (hC true) p => puncturedMap
            (triangleLead (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (triangleZero (glueBottom T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ w,
          ℓ (rep w (p₀.1, p₀.2 - 2 * T))) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hclosed := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  obtain ⟨B, hB⟩ := hJ.exists_frame_coefficients hS hp hp' hC₁ hC₂ hr hrad ha₁ hb₁ ha₂ hb₂ (R + 1)
  obtain ⟨δ₁, hδ₁, hlin⟩ := exists_bijective_eval_bottom P hp hp' hclosed hC₁ hC₂
    (hJ.isJoinedPieces (lt_add_one R) hrad hb₁ hp hp') hreg B hfun hxD hπ1 hp₀ hne
  obtain ⟨Kf, hKf, hfr⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) (j := true) hC₁
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (((hlin.and (hB δ₁ hδ₁))).and
    (eventually_ge_atTop (R + 1)))
  refine ⟨δ₁ / (Kf + 1), by positivity, T₀, fun T hT hN ξ hξb hξδ => ?_⟩
  obtain ⟨⟨hlinT, hcT⟩, hTR⟩ := hT₀ T hT.le
  obtain ⟨c, hc, hop⟩ := hcT hN
  obtain ⟨u, rfl⟩ := (bijective_frameSections hC₁ hN).2 ξ
  obtain ⟨η, rfl⟩ : ∃ η, u = gluedSection P hN + η := ⟨u - gluedSection P hN, by abel⟩
  have hη : ‖η‖ ≤ δ₁ := by
    refine ((hfr T hN η).2.trans (mul_le_mul_of_nonneg_left
      (?_ : _ ≤ δ₁ / (Kf + 1)) hKf)).trans ?_
    · rwa [map_add, add_sub_cancel_left] at hξδ
    · rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  have hcr : c.radius = r := (hc.radius_eq false).trans (hrad false)
  have hin : c.InBall Jt (gluedSection P hN + η) := by
    filter_upwards [hJt (gluedSection P hN + η)] with y hy
    have e := hξb (y + (0, -glueShift T true))
    rw [rep_frameSections,
      show y + (0, -glueShift T true) + (0, glueShift T true) = y by ext <;> simp, ← hy.1] at e
    rw [mem_closedBall_zero_iff, hcr]
    linarith
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ (hJ.isTriangleChart_glue (T := T) hTR)
  rw [← hC₂] at hab
  exact bijective_eval_frame hp hp' hC₁ hN hab hst (r := 3 * r / 4) (by linarith) (by linarith)
    (hop Jt hst) hξb hin (hlinT hN Jt hst c hc η hη hin)

end FarFloer.Signs

end

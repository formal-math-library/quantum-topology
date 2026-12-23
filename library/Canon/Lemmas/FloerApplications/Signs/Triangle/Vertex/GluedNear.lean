/-
Small zeros of the glued equation are near the spliced section.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.APriori
import Canon.Lemmas.FloerAnalysis.TRI.GluePieces
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Small glued zeros

The linearisation at the spliced section, completed by the normalisations, has an inverse bounded
in the neck, the defect is small and the Taylor remainder is at most the values of the increment
times its norm.  So a zero whose increment has small values is near the spliced section, whatever
its normalisations are, as soon as these are bounded by the values.

## Main results

* `FarFloer.Signs.exists_norm_glued_op_zero_le`: small zeros of glued coefficients are near.
* `FarFloer.Signs.exists_norm_glued_zero_le`: small zeros of the glued equation at the vertex at
  infinity are near in the space of sections.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- A bound of the values and one of the defect that keep the increment below `δ`. -/
theorem exists_small_constants {M Q L K r δ : ℝ} (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ m > 0, ∃ t > 0, m ≤ r / 2 ∧ Q * m ≤ 1 ∧ 2 * M * (K * (t + t) + L * m) ≤ δ := by
  have h₁ : 0 < 1 + Q := by positivity
  have h₂ : 0 < 1 + 4 * (M * L) := by positivity
  have h₃ : 0 < 1 + 8 * (M * K) := by positivity
  set m := min (r / 2) (min (1 / (1 + Q)) (δ / (1 + 4 * (M * L))))
  set t := δ / (1 + 8 * (M * K))
  have hm : 0 < m := by positivity
  have e₁ : m * (1 + Q) ≤ 1 := (le_div_iff₀ h₁).1 ((min_le_right _ _).trans (min_le_left _ _))
  have e₂ : m * (1 + 4 * (M * L)) ≤ δ :=
    (le_div_iff₀ h₂).1 ((min_le_right _ _).trans (min_le_right _ _))
  have e₃ : t * (1 + 8 * (M * K)) = δ := div_mul_cancel₀ δ h₃.ne'
  have ht : 0 < t := by positivity
  exact ⟨m, hm, t, ht, min_le_left _ _, by linarith, by linarith⟩

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}

/-- A normalisation with the kernel of an evaluation is bounded by the values. -/
theorem exists_functional_le_eval {C₀ : Finset ℝ} {hC₀ : IsSpaced C₀} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : PuncturedSections d hC₀ p →L[ℝ] G) {π : PuncturedSections d hC₀ p →L[ℝ] ℝ}
    {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hπ : ∀ ξ, π ξ = ℓ (rep ξ p₀))
    (hfun : ∀ ξ, F ξ = 0 ↔ π ξ = 0) {x : PuncturedSections d hC₀ p} (hx : π x = 1) :
    ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d hC₀ p, ∀ m : ℝ, (∀ q, ‖rep ξ q‖ ≤ m) →
      ‖F ξ‖ ≤ L * m := by
  refine ⟨‖ℓ‖ * ‖F x‖, by positivity, fun ξ m hm => ?_⟩
  have hF : F ξ = π ξ • F x := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, hfun, map_sub, map_smul, hx, smul_eq_mul, mul_one,
      sub_self]
  rw [hF, norm_smul, hπ]
  exact (mul_le_mul_of_nonneg_right (ℓ.le_of_opNorm_le_of_le le_rfl (hm p₀))
    (norm_nonneg _)).trans_eq (by ring)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)} {r : ℝ}

/-- The normalisations of an increment with values at most `m` are bounded by `m`. -/
theorem norm_gluedFunctional_le {T : ℝ} (hN : IsLongNeck C T)
    (ζ : PuncturedSections d (hN.isSpaced hC) p) {m : ℝ} (hm : 0 ≤ m) {L : Bool → ℝ}
    (hL₀ : ∀ k, 0 ≤ L k) (hL : ∀ k, ∀ ξ : PuncturedSections d (hC k) p, ∀ m : ℝ,
      (∀ q, ‖rep ξ q‖ ≤ m) → ‖(P k).functional ξ‖ ≤ L k * m)
    (hζ : ∀ q, ‖rep ζ q‖ ≤ m) :
    ‖fun k => gluedFunctional P hN k ζ‖ ≤ (L false + L true) * m := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg (hL₀ _) (hL₀ _)) hm)).2 fun k => ?_
  refine (hL k _ m fun q => norm_rep_le_of_ae_norm_le _ hm ?_ q).trans
    (mul_le_mul_of_nonneg_right (by cases k <;> linarith [hL₀ false, hL₀ true]) hm)
  filter_upwards [rep_shiftSections_ae (hC' := hC k) (hN.isShiftCut_res k) ζ,
    rep_ae_eq (shiftSections (hC' := hC k) (hN.isShiftCut_res k) ζ)] with x hx he
  refine (congrArg norm (he.trans hx)).trans_le ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul ((hN.isShiftCut_res k).isCutoff.abs_le_one _) (hζ _) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul m)

/-- Small values moved by at most half the radius stay in the ball. -/
theorem inBall_and_inBall_add {C' : Finset ℝ} {hC' : IsSpaced C'}
    {Jt : Jets (puncturedMeasure C') p (Fin d → ℂ) (PuncturedSections d hC' p)}
    {c : Coefficients (puncturedMeasure C') p (Fin d → ℂ)}
    (hJt : ∀ ξ : PuncturedSections d hC' p,
      ∀ᵐ x ∂puncturedMeasure C', Jt.val ξ x = rep ξ x)
    {ξ ζ : PuncturedSections d hC' p} {m : ℝ} (hr : 0 ≤ r) (hcr : c.radius = r) (hmr : m ≤ r / 2)
    (hξ : ∀ᵐ x ∂puncturedMeasure C', ‖Jt.val ξ x‖ ≤ r / 2) (hζ : ∀ q, ‖rep ζ q‖ ≤ m) :
    c.InBall Jt ξ ∧ c.InBall Jt (ξ + ζ) := by
  constructor
  · filter_upwards [hξ] with x hx
    rw [mem_closedBall_zero_iff]
    linarith
  · filter_upwards [hJt (ξ + ζ), hJt ξ, hξ] with x h₁ h₂ h₃
    rw [mem_closedBall_zero_iff, h₁, hcr, map_add, Pi.add_apply, ← h₂]
    exact (norm_add_le _ _).trans (by linarith [hζ x])

/-- **Zeros with small values are near the spliced section** in the space of sections, for any
equation `Z` whose solutions in the ball are zeros of glued coefficients. -/
theorem exists_norm_glued_op_zero_le [∀ k, CompleteSpace (G k)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hrad : ∀ k, (P k).coeff.radius = r) {R₀ B : ℝ} (hPj : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate)
    {Z : ∀ T : ℝ, ∀ hN : IsLongNeck C T, PuncturedSections d (hN.isSpaced hC) p → Prop}
    (hcoef : ∀ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        ∀ Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
          (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets Jt →
          ∀ η, c.InBall Jt η → Z T hN η → c.op Jt η = 0)
    (hfun : ∀ k, ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d (hC k) p, ∀ m : ℝ,
      (∀ q, ‖rep ξ q‖ ≤ m) → ‖(P k).functional ξ‖ ≤ L * m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T) (ζ : PuncturedSections d (hN.isSpaced hC) p),
      Z T hN (gluedSection P hN + ζ) → (∀ q, ‖rep ζ q‖ ≤ m) → ‖ζ‖ ≤ δ := by
  have hR := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  obtain ⟨S, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨M, δ₀, hδ₀, hinv⟩ := exists_inverse_glued P hp' hR hPj hreg B S
  obtain ⟨K, hK₀, hdef⟩ := exists_norm_op_gluedSection_le P hp' hPj (B := B)
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p (CR.realSubspace d) hC (G := G)
  choose L hL₀ hL using hfun
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  set M' : ℝ := |M| + 1
  set A : ℝ := cA * (‖(P false).sol‖ + ‖(P true).sol‖)
  have hA : 0 ≤ A := by positivity
  set Q : ℝ := 2 * M' * (|B| + 1) * (2 + A) * (1 + S) * (1 + (1 + S))
  have hQ : 0 ≤ Q := by positivity
  set L' : ℝ := L false + L true
  have hL' : 0 ≤ L' := add_nonneg (hL₀ _) (hL₀ _)
  obtain ⟨m, hm, t, ht, hmr, hmQ, hend⟩ :=
    exists_small_constants (show (0 : ℝ) ≤ M' by positivity) hQ hL' hK₀ hr0 hδ
  refine ⟨m, hm, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv, hdef t ht,
    hcoef (min δ₀ t) (lt_min hδ₀ ht)] with T hT hinv hdef hcoefT hN ζ hζ hζm
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  obtain ⟨c, hc, hzero⟩ := hcoefT hN
  have hval := ae_norm_val_gluedSection_le P hN hrad hst
  have hcr : c.radius = r := (hc.radius_eq false).trans (hrad false)
  obtain ⟨hin, hin'⟩ := inBall_and_inBall_add (fun ξ => (hJt ξ).mono fun x hx => hx.1) hr0.le hcr
    hmr hval hζm
  -- the same jets with the uniform constant
  set J' : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
      (PuncturedSections d (hN.isSpaced hC) p) :=
    { Jt with supConst := S, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT hN Jt hst }
  obtain ⟨E, hE, hEn⟩ := hinv hN J' hst le_rfl c _ (min_le_left _ _) hc hin
  have hem : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J'.val ζ x‖ ≤ m :=
    (hJt ζ).mono fun x hx => hx.1 ▸ hζm x
  have hl := norm_gluedFunctional_le hN ζ hm.le hL₀ hL hζm
  refine (norm_le_two_mul_of_zero J' c (ContinuousLinearMap.pi (gluedFunctional P hN))
    (C := |B| + 1) (A := A) (L := 1 + S) (M := M') (hc.bound_le.trans
      ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) (hdt P T hT hN Jt hst).1
    ⟨hst.norm_le.2.2.trans (le_add_of_nonneg_right hS₀),
      hst.norm_le.1.trans (le_add_of_nonneg_right hS₀), le_add_of_nonneg_left zero_le_one⟩
    hin hin' E hE (hEn.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) hm.le
    hmQ (hzero J' hst _ hin' hζ) hem).trans (hend.trans' ?_)
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)
  · exact ((hdef hN J' hst c _ (lt_min hδ₀ ht).le hc hin).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (min_le_right _ _)) hK₀)).trans (le_add_of_nonneg_right (by positivity))
  · exact hl.trans (le_add_of_nonneg_left (by positivity))

/-- **Zeros with small values of the glued equation are near the spliced section** in the space
of sections. -/
theorem exists_norm_glued_zero_le [∀ k, CompleteSpace (G k)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hrad : ∀ k, (P k).coeff.radius = r) {R₀ B : ℝ} (hPj : IsJoinedPieces P R₀)
    (hreg : ∀ k, (P k).IsNondegenerate)
    (hcoef : ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck C T,
      ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
        IsGluedCoefficients P c R₀ B δ ∧
        (∀ q w, c.a q w =
          triangleLead (glueTop T Φ₁ Φ₂) (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w)) ∧
        ∀ q w, c.b q w = scaledZero (gluePunctures C T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, w))
    (hfun : ∀ k, ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d (hC k) p, ∀ m : ℝ,
      (∀ q, ‖rep ξ q‖ ≤ m) → ‖(P k).functional ξ‖ ≤ L * m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T) (ζ : PuncturedSections d (hN.isSpaced hC) p),
      gluedEquation Φ₁ Φ₂ J T (gluedSection P hN + ζ) = 0 → (∀ q, ‖rep ζ q‖ ≤ m) → ‖ζ‖ ≤ δ := by
  refine exists_norm_glued_op_zero_le (B := B) (Z := fun T _ η =>
    gluedEquation Φ₁ Φ₂ J T η = 0) hp hp' hrad
    hPj hreg (fun δ hδ => (hcoef δ hδ).mono fun T h hN => ?_) hfun hδ
  obtain ⟨c, hc, hca, hcb⟩ := h hN
  refine ⟨c, hc, fun Jt hst η hin hη => (op_eq_puncturedMap (fun ξ => ?_) hca hcb hin).trans hη⟩
  filter_upwards [hst ξ, rep_ae_eq ξ] with x hx hr
  exact ⟨hx.1.trans hr, hx.2⟩

end FarFloer.Signs

end

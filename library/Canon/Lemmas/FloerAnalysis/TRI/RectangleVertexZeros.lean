/-
The zeros of the equation of nearby heights on a rectangle glued with a disc at an infinite end.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGlueColumn
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexCoeff
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexNear
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexZeros.Basic

/-!
# Glued band zeros

A rectangle that is a piece nondegenerate with the derivative in the height as column and a
nondegenerate disc at one of its infinite ends give, on every long neck, exactly one small height
and section that solve the equation of nearby heights in the glued chart family.  The equation at
the height of the rectangle is generic gluing of two pieces; the change with the height is near
that of the rectangle cut off to a band, so gluing with a column applies (Ozsváth and Szabó,
proof of Theorem 8.16).

## Main results

* `FloerAnalysis.IsJoinedRectangleVertex.isJoinedPieces`: the pieces are joined.
* `FloerAnalysis.IsJoinedRectangleVertex.hasGluedBandZeros`: the glued zeros.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

namespace Punctured

open GLUB (Coefficients Jets)

/-- A map with a column stays one after bounded changes of the variable and of the value. -/
theorem norm_comp_sub_column_le {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S : F →L[ℝ] F'} {A : E' →L[ℝ] E}
    {Ks K' θ ρ₁ : ℝ} (hK' : 1 ≤ K') (hθ : 0 ≤ θ) (hS : ‖S‖ ≤ Ks)
    (hA : ∀ z, ‖A z‖ ≤ K' * ‖z‖) {f : E × ℝ → F} {col : F}
    (hf : ∀ z ∈ closedBall (0 : E × ℝ) ρ₁, ∀ z' ∈ closedBall (0 : E × ℝ) ρ₁,
      ‖f z - f z' - (z.2 - z'.2) • col‖ ≤ θ / ((Ks + 1) * K') * ‖z - z'‖)
    {z z' : E' × ℝ} (hz : z ∈ closedBall 0 (ρ₁ / K')) (hz' : z' ∈ closedBall 0 (ρ₁ / K')) :
    ‖S (f (A z.1, z.2)) - S (f (A z'.1, z'.2)) - (z.2 - z'.2) • S col‖ ≤ θ * ‖z - z'‖ := by
  have hK0 : 0 < K' := one_pos.trans_le hK'
  have hKs : 0 ≤ Ks := (norm_nonneg S).trans hS
  have hpair : ∀ w : E' × ℝ, ‖((A w.1, w.2) : E × ℝ)‖ ≤ K' * ‖w‖ := fun w =>
    max_le ((hA w.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le w) hK0.le))
      ((norm_snd_le w).trans (le_mul_of_one_le_left (norm_nonneg w) hK'))
  have hmem : ∀ w ∈ closedBall (0 : E' × ℝ) (ρ₁ / K'),
      ((A w.1, w.2) : E × ℝ) ∈ closedBall 0 ρ₁ := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    exact (hpair w).trans ((le_div_iff₀' hK0).1 hw)
  rw [← map_smul S, ← map_sub S, ← map_sub S]
  refine (S.le_opNorm _).trans ((mul_le_mul hS (hf _ (hmem z hz) _ (hmem z' hz')) (norm_nonneg _)
    hKs).trans ?_)
  have hd := hpair (z - z')
  rw [Prod.fst_sub, Prod.snd_sub, map_sub, ← Prod.mk_sub_mk] at hd
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (div_nonneg hθ (mul_nonneg (by linarith) hK0.le))) hKs).trans ?_
  rw [show Ks * (θ / ((Ks + 1) * K') * (K' * ‖z - z'‖)) = Ks / (Ks + 1) * θ * ‖z - z'‖ by
    field_simp]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hθ ?_) (norm_nonneg _)
  rw [div_le_one (by linarith)]
  linarith

/-- A bound linear in the last variable stays one after bounded changes. -/
theorem norm_comp_le_column {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S : F →L[ℝ] F'} {A : E' →L[ℝ] E}
    {Ks K' Kt t : ℝ} (hK' : 1 ≤ K') (hKt : 0 ≤ Kt) (hS : ‖S‖ ≤ Ks)
    (hA : ∀ z, ‖A z‖ ≤ K' * ‖z‖) {v : F} {z : E'} (hv : ‖v‖ ≤ Kt * |t| * (1 + ‖A z‖)) :
    ‖S v‖ ≤ Ks * Kt * K' * |t| * (1 + ‖z‖) := by
  have hKs : 0 ≤ Ks := (norm_nonneg S).trans hS
  have h1 : 1 + ‖A z‖ ≤ K' * (1 + ‖z‖) := by
    rw [mul_add, mul_one]
    exact add_le_add hK' (hA z)
  refine (S.le_opNorm _).trans ((mul_le_mul hS (hv.trans (mul_le_mul_of_nonneg_left h1
    (mul_nonneg hKt (abs_nonneg t)))) (norm_nonneg _) hKs).trans_eq ?_)
  ring

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C C' : Finset ℝ} {hC : IsSpaced C}
  {hC' : IsSpaced C'} {τ : ℝ}

/-- The division of the values by a speed that vanishes nowhere. -/
theorem exists_speedDivision {w : ℝ → ℝ} {c : ℝ} (hw : Continuous w)
    (hlow : ∀ s, 1 / 2 ≤ 1 + c * w s) :
    ∃ M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C),
      (∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x) ∧
        ∀ f, M f = 0 → f = 0 := by
  have hne : ∀ s, 1 + c * w s ≠ 0 := fun s => by linarith [hlow s]
  obtain ⟨M, hM⟩ := exists_timeMultiplier (d := d) (p := p) (C := C)
    (m := fun s => (1 + c * w s)⁻¹)
    ((continuous_const.add (continuous_const.mul hw)).inv₀ hne) (B := 2) fun s => by
      rw [abs_inv, abs_of_pos (by linarith [hlow s])]
      exact inv_le_of_inv_le₀ two_pos (by linarith [hlow s])
  refine ⟨M, hM, fun f hf => Lp.ext ?_⟩
  filter_upwards [hM f, Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C)] with q h₁ h₂
  rw [hf, h₂] at h₁
  rw [h₂]
  exact (smul_eq_zero.1 h₁.symm).resolve_left (inv_ne_zero (hne _))

/-- Values near one piece are inserted in the neck by translation. -/
theorem shiftValue_ins_eq_translate {C : Bool → Finset ℝ} {j : Bool} {T w : ℝ}
    (hN : IsLongNeck C T) (hg : gluePunctures C T = (C j).image (· + glueShift T j))
    (hw : 4 * w ≤ T) {f : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hf : ∀ᵐ x ∂puncturedMeasure (C j), w < |x.2| → f x = 0) :
    shiftValue (hN.isShiftCut_ins j) f = shiftValue (isShiftCut_translate hg) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue_smul (hN.isShiftCut_ins j) f,
    coeFn_shiftValue_translate hg f,
    ae_moveTime hf (gluePunctures C T) (glueShift T j)] with q h₁ h₂ h₀
  rw [h₁, h₂, scaleRatio_translate hg, one_smul]
  by_cases hb : w < |(moveTime (glueShift T j) q).2|
  · rw [h₀ hb, smul_zero]
  · obtain ⟨c₁, -, -, -⟩ := cuts_eq_of_abs_le hN.four_le hw (j := j) (t := q.2)
      (by simpa [moveTime] using not_lt.1 hb) j
    rw [c₁, if_pos rfl, one_smul]

variable {U : Set ℝ} {ρ R c : ℝ} {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ} {w : ℝ → ℝ}

/-- Translated coefficients give the translated equation with a band term, divided. -/
theorem op_eq_shiftValue_heightMap (h : C' = C.image (· + τ)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hw : Continuous w) {Bw : ℝ}
    (hBw : ∀ s, |w s| ≤ Bw) (hne : ∀ s, 1 + c * w s ≠ 0)
    {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x)
    {Jt : Jets (puncturedMeasure C') p (Fin d → ℂ) (PuncturedSections d hC' p)}
    (hJt : IsStoredJets Jt) {K : Coefficients (puncturedMeasure C') p (Fin d → ℂ)}
    (hKa : ∀ q e, K.a q e = (1 + c * w (moveTime τ q).2)⁻¹ • a (moveTime τ q) (c, e))
    (hKb : ∀ q e, K.b q e =
      (1 + c * w (moveTime τ q).2)⁻¹ • scaledZero C b (moveTime τ q) (c, e))
    {ζ : PuncturedSections d hC' p} (hin : K.InBall Jt ζ) {r : ℝ} (hr : r < ρ)
    (hζ : ∀ x, ‖rep (shiftSections (hC' := hC)
      (isShiftCut_translate (image_translate_symm h)) ζ) x‖ ≤ r) :
    K.op Jt ζ = shiftValue (isShiftCut_translate h) (M (heightMap a b w
      (c, shiftSections (hC' := hC) (isShiftCut_translate (image_translate_symm h)) ζ))) := by
  have hjets := coeFn_shiftJets_translate (image_translate_symm h)
    (ζ : Lp (TR.Jet d) p (puncturedMeasure C'))
  rw [← coe_shiftSections (hC' := hC) (isShiftCut_translate (image_translate_symm h)) ζ] at hjets
  set ξ := shiftSections (hC' := hC) (isShiftCut_translate (image_translate_symm h)) ζ
  have hmem : (c, ξ) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ := ⟨hc, r, hr, hζ⟩
  refine Lp.ext ((K.coeFn_op Jt hin).trans ?_)
  filter_upwards [coeFn_shiftValue_translate h (M (heightMap a b w (c, ξ))),
    ae_moveTime (hM (heightMap a b w (c, ξ))) C' τ,
    ae_moveTime (Lp.coeFn_add (puncturedMap a b (c, ξ)) (c • FloerAnalysis.bandTerm w ξ)) C' τ,
    ae_moveTime (puncturedMap_ae hp hp' hab hmem) C' τ,
    ae_moveTime (Lp.coeFn_smul c (FloerAnalysis.bandTerm w ξ)) C' τ,
    ae_moveTime (coeFn_bandTerm (hC := hC) (p := p) (d := d) hw hBw ξ) C' τ,
    ae_moveTime hjets C' τ,
    hJt ζ] with q e₁ e₂ e₃ e₄ e₅ e₆ e₇ hj
  rw [e₁, e₂, show heightMap a b w (c, ξ) =
    puncturedMap a b (c, ξ) + c • FloerAnalysis.bandTerm w ξ from rfl, e₃, Pi.add_apply, e₄, e₅,
    Pi.smul_apply, e₆]
  have hback : moveTime (-τ) (moveTime τ q) = q := moveTime_neg_moveTime _ _
  simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, TR.jetExpr, hKa, hKb, e₇, hback, hj.1,
    hj.2.1, hj.2.2, smul_apply]
  match_scalars <;> field_simp [hne]

end Punctured

namespace IsJoinedRectangleVertex

open Punctured
open GLUB (Coefficients Jets)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X} {j : Bool} {h c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {ρ R R₀ R₁ R₂ r : ℝ}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}

/-- **The rectangle and the disc are joined pieces.** -/
theorem isJoinedPieces (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hR₀ : R < R₀) (hR₁ : R₁ ≤ R₀) (hrad : ∀ k, (P k).coeff.radius = r)
    {U : Set ℝ} (hab : IsPuncturedCoeff (C j) U ρ R₁ (heightLead h (Φ j) J) (heightZero h (Φ j) J))
    (hc : c₀ ∈ U)
    (hb₁ : ∀ q e, (P j).coeff.b q e = (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
      scaledZero (C j) (heightZero h (Φ j) J) q (c₀, e))
    (hb₂ : ∀ q e, (P !j).coeff.b q e =
      scaledZero (C !j) (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e)) :
    IsJoinedPieces P R₀ where
  radius_eq := by rw [hrad, hrad]
  zero_end := by
    cases j
    · filter_upwards [ae_mem_puncturedStrip (C false)] with q hq ht
      rw [hb₁, scaledZero, hab.end_zero q hq (hR₁.trans (ht.trans (le_abs_self _))) c₀ hc,
        smul_zero, smul_zero]
    · filter_upwards [ae_mem_puncturedStrip (C false)] with q hq ht
      have hV : (q, (0 : Fin d → ℂ)) ∈ V false :=
        H.disc.subset_source ⟨puncturedStrip_subset hq, mem_ball_self H.rectangle.radius_pos⟩
      have hb₂' : ∀ q e, (P false).coeff.b q e = scaledZero (C false)
          (TR.chartZero (Φ false) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e) := hb₂
      rw [hb₂', scaledZero]
      refine smul_eq_zero_of_right _ (GLUB.chartB_eq_zero (Φ := Φ false) (y := x)
        ((H.disc.contMDiffOn.contMDiffAt (H.disc.isOpen_source.mem_nhds hV)).mdifferentiableAt
          (by simp)) ?_)
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (H.disc.isOpen_source.mem_nhds hV),
        (isOpen_lt continuous_const continuous_snd).mem_nhds (hR₀.trans_le ht)] with q' h₁ h₂
      exact H.disc.zero_pos q' h₁ h₂
  small k ε hε := by
    obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' (P k).sol hε
    refine ⟨T, ?_⟩
    filter_upwards [ae_mem_puncturedStrip (C k), (P k).isStoredJets (P k).sol,
      rep_ae_eq (P k).sol] with q hq hs hr' ht
    rw [hs.1, hr']
    refine hT q hq (Or.inl (ht.trans ?_))
    cases k <;> simp [endHeight, le_abs_self, neg_le_abs]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [∀ k, CompleteSpace (G k)]
  {Jc₁ Jc₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {η₁ η₂ M₁ M₂ L₁ L₂ : ℝ} {σ₁ σ₂ : ℝ → ℝ}
  {U₁ U₂ : Set ℝ}

/-- **Glued band zeros.**  A rectangle that is a piece nondegenerate with the derivative in the
height as column and a nondegenerate disc at an infinite end of it, in joined charts, have glued
band zeros, for families that are moved paths at the two infinite ends. -/
theorem hasGluedBandZeros (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₀ : C (!j) = ∅) (hCj : C j = {0, h}) (hr : r < ρ)
    (hrad : ∀ k, (P k).coeff.radius = r) (hc : |c₀| < bandRadius h)
    (hab : IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R₁
      (heightLead h (Φ j) J) (heightZero h (Φ j) J))
    (habT : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J))
    (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (h₂ : HasEndPath (!j) J h c₀ Jc₂ η₂ M₂ L₂ σ₂)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hU₂ : IsOpen U₂)
    (hU₂' : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₂)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc₂ b.1) x₀ b.2)
      (U₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, Jc₁ 0 s = K s)
    (ha₁ : ∀ q e, (P j).coeff.a q e =
      (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ • heightLead h (Φ j) J q (c₀, e))
    (hb₁ : ∀ q e, (P j).coeff.b q e = (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
      scaledZero (C j) (heightZero h (Φ j) J) q (c₀, e))
    (ha₂ : ∀ q e, (P !j).coeff.a q e =
      TR.chartLead (Φ !j) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    (hb₂ : ∀ q e, (P !j).coeff.b q e =
      scaledZero (C !j) (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    {col : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hreg₁ : (P j).IsNondegenerateWith col) (hreg₂ : (P !j).IsNondegenerate)
    {Kb δ₀ : ℝ} (hKb : 0 ≤ Kb) (hδ₀ : 0 < δ₀) (hδ₀r : δ₀ ≤ r / 2)
    (hδ₀U : closedBall c₀ δ₀ ⊆ Ioo (-bandRadius h) (bandRadius h))
    {F₀ : PuncturedSections d (hC j) p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hF₀ : HasStrictFDerivAt F₀
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d (hC j) p) ℝ).smulRight col) 0)
    (hF₀v : ∀ z, |z.2| ≤ δ₀ → (∀ q, ‖rep z.1 q‖ ≤ δ₀) →
      ‖F₀ z‖ ≤ Kb * |z.2| * (1 + ‖z.1‖) ∧
      F₀ z =ᵐ[puncturedMeasure (C j)] fun q => (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
        bandChange (C j) (heightLead h (Φ j) J) (heightZero h (Φ j) J) (deriv (rectangleBandWeight h)) c₀
          z.2 q ((((P j).sol + z.1 : PuncturedSections d (hC j) p) :
            Lp (TR.Jet d) p (puncturedMeasure (C j))) q)) :
    HasGluedBandZeros P hC₀ h Φ J c₀ := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  let wf := deriv (rectangleBandWeight h)
  have hwf : wf = deriv (rectangleBandWeight h) := rfl
  have hw : Continuous wf := contDiff_bandWeight.continuous_deriv (by simp)
  obtain ⟨Bw, -, hBw⟩ := exists_bound_deriv_bandWeight hh
  have hcU : c₀ ∈ Ioo (-bandRadius h) (bandRadius h) := ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2⟩
  have hlow : ∀ s, 1 / 2 ≤ 1 + c₀ * wf s := fun s => half_le_bandSpeed hh hc s
  have hne : ∀ s, 1 + c₀ * wf s ≠ 0 := fun s => by linarith [hlow s]
  obtain ⟨M, hM, hM0⟩ := exists_speedDivision (d := d) (p := p) (C := C j) hw hlow
  -- the pieces and the coefficients at the height of the rectangle
  let R₀' := max (max (R + 1) R₁) (max R₂ 0)
  have hP := H.isJoinedPieces hp hp' (R₀ := R₀')
    ((lt_add_one R).trans_le ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_left _ _)) hrad hab hcU hb₁ hb₂
  obtain ⟨B, hB⟩ := H.eventually_glued_coefficients (R₀ := R₀') (le_max_right _ _) hC₀ hCj hrad hr
    h₁ hpar hU₁ hK ha₁ hb₁ ha₂ hb₂
  -- bounds independent of the neck
  obtain ⟨Bn, hBn, E₁, hE₁, hnear⟩ := H.exists_isBandNear (p := p) hCj h₁ h₂ hpar hU₁ hU₂ hU₂' hsm
    hr0 hr
  obtain ⟨Kf, hKf, hfr⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) hC₀
  obtain ⟨cN, hcN, hcNb⟩ := exists_glue_norm_le p (CR.realSubspace d) hC
  obtain ⟨Ks, hKs, hKsd⟩ : ∃ Ks ≥ (0 : ℝ),
      (3 + 0 + 18 * ((C j).card : ℝ)) * (1 + 9 * (C j).card) = Ks :=
    ⟨_, mul_nonneg (by linarith [(C j).card.cast_nonneg (α := ℝ)])
      (by linarith [(C j).card.cast_nonneg (α := ℝ)]), rfl⟩
  obtain ⟨K', hK', hKfK'⟩ : ∃ K' ≥ (1 : ℝ), Kf ≤ K' := ⟨_, le_max_right Kf 1, le_max_left _ _⟩
  have hK'0 : 0 < K' := one_pos.trans_le hK'
  let E := max E₁ (K' * (cN * (‖(P false).sol‖ + ‖(P true).sol‖)))
  let δ₁ := min δ₀ (min η₁ η₂)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (lt_min h₁.radius_pos h₂.radius_pos)
  obtain ⟨Kt, hKt, hterm⟩ := exists_band_term_near (C := C j) (hC := hC j) (c := c₀)
    (a₀ := heightLead h (Φ j) J) (b₀ := heightZero h (Φ j) J) hp hp' hr hδ₁ hw hBw hM
    (ξ₀ := (P j).sol) ((min_le_left _ _).trans hδ₀r) hKb hF₀
    (fun z ht hz => hF₀v z (ht.trans (min_le_left _ _)) fun q => (hz q).trans (min_le_left _ _))
    (B := Bn) (E := E) hBn (hE₁.trans (le_max_left _ _))
  obtain ⟨θ, hθ, η, hη, hzero⟩ := exists_glued_zero_column P col hp'
    (isClosed_stripBoundarySpace hp hp' (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
    hP hreg₁ hreg₂ B (Kg := Ks * Kt * K')
    (mul_nonneg (mul_nonneg hKs hKt) hK'0.le)
  obtain ⟨ε₁, hε₁, ρ₁, hρ₁, hterm⟩ := hterm (θ / ((Ks + 1) * K'))
    (div_pos hθ (mul_pos (by linarith) hK'0))
  obtain ⟨ν, hν, hνδ, hzero⟩ := hzero (ρ₁ / K') (div_pos hρ₁ hK'0) δ₁ hδ₁
  -- the band
  obtain ⟨Rb, hRbN, hRbη, hRbh, hRb0⟩ := ((hnear ε₁ hε₁).and
    ((eventually_norm_cut_sub_le hp' col hη).and
      ((eventually_ge_atTop (3 * h)).and (eventually_ge_atTop (0 : ℝ))))).exists
  obtain ⟨Mc, hMc⟩ := exists_timeMultiplier (d := d) (p := p) (C := C j) (m := bandCut Rb)
    (continuous_bandCut Rb) (B := 1) fun s =>
      abs_le.2 ⟨by linarith [(bandCut_mem_Icc Rb s).1], (bandCut_mem_Icc Rb s).2⟩
  let col' := Mc col
  have hcol'def : col' = Mc col := rfl
  have hcol'0 : ∀ᵐ q ∂puncturedMeasure (C j), Rb + 1 < |q.2| → col' q = 0 := by
    filter_upwards [hMc col] with q hq hlt
    rw [hcol'def, hq, bandCut_of_ge hlt.le, zero_smul]
  refine ⟨ν, hν, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hev⟩ := hzero ε hε
  filter_upwards [hev, hB δ hδ, hRbN, habT, eventually_gt_atTop (Rb + 3),
    eventually_ge_atTop (4 * (Rb + 1)), eventually_ge_atTop (1 : ℝ)]
    with T hT hcT ⟨gJ, g, hgJ, hg0, hgle, hbn⟩ ⟨R', habG⟩ hTRb hT4 hT1 hN
  let C' := gluePunctures C T
  have hg : C' = (C j).image (· + glueShift T j) := gluePunctures_eq_image hC₀
  let aG := heightLead h (glueVertex j T Φ) J
  let bG := heightZero h (glueVertex j T Φ) J
  let fr := frameSections (d := d) (p := p) hC hC₀ hN
  have hfrdef : fr = frameSections (d := d) (p := p) hC hC₀ hN := rfl
  let S : Lp (Fin d → ℂ) p (puncturedMeasure (C j)) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C') :=
    shiftValue (isShiftCut_translate hg)
  have hSdef : S = shiftValue (isShiftCut_translate hg) := rfl
  have hSn : ‖S‖ ≤ Ks :=
    (norm_shiftValue_translate_le (hC j) (hN.isSpaced hC) hg).trans_eq hKsd
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with q hq he
    exact ⟨hq.1.trans he.symm, hq.2⟩
  obtain ⟨c, hcg, hca, hcb⟩ := hcT hN
  have hrep : ∀ (ζ : PuncturedSections d (hN.isSpaced hC) p) (m : ℝ), 0 ≤ m →
      (∀ᵐ q ∂puncturedMeasure C', ‖Jt.val ζ q‖ ≤ m) → ∀ q, ‖rep ζ q‖ ≤ m := fun ζ m hm hζ =>
    norm_rep_le_of_ae_norm_le ζ hm (by
      filter_upwards [hζ, hst ζ] with q h₁ h₂
      rwa [← h₂.1])
  have hbase : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2 :=
    hrep _ _ (half_pos hr0).le (ae_norm_val_gluedSection_le P hN hrad hst)
  let ξT := fr (gluedSection P hN)
  have hξTdef : ξT = fr (gluedSection P hN) := rfl
  have hξT : ∀ q, 2 * ‖rep ξT q‖ ≤ r := fun q => by
    rw [hξTdef, hfrdef, rep_frameSections]
    linarith [hbase (q + (0, glueShift T j))]
  have hξTE : ‖ξT‖ ≤ E := by
    refine ((hfr T hN _).1.trans ?_).trans (le_max_right _ _)
    refine mul_le_mul hKfK' ?_ (norm_nonneg _) hK'0.le
    rw [gluedSection, Fintype.sum_bool, mul_add, add_comm]
    exact norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ (hcNb T hT1 hN false).2.2.1 _)
      (ContinuousLinearMap.le_of_opNorm_le _ (hcNb T hT1 hN true).2.2.1 _)
  obtain ⟨hlip, hbound⟩ := hterm Rb R' (Ioo (-bandRadius h) (bandRadius h)) aG bG habG
    ((closedBall_subset_closedBall (min_le_left _ _)).trans hδ₀U)
    (fun s hs => deriv_bandWeight_eq_zero hh (by
      rcases lt_abs.1 hs with hs | hs
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)))
    gJ (hgJ.trans (le_max_left _ _)) g hg0 hgle
    (hbn δ₁ ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)))
    ξT hξT hξTE (ae_frameSections_gluedSection_eq_sol P hC₀ hN (by linarith)) col'
    (hMc col)
  -- the term on the glued strip
  let F : PuncturedSections d (hN.isSpaced hC) p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure C') :=
    fun z => S (M (heightMap aG bG wf (c₀ + z.2, ξT + fr z.1) -
      heightMap aG bG wf (c₀, ξT + fr z.1)))
  have hFdef : ∀ z, F z = S (M (heightMap aG bG wf (c₀ + z.2, ξT + fr z.1) -
      heightMap aG bG wf (c₀, ξT + fr z.1))) := fun z => rfl
  have hcolS : shiftValue (hN.isShiftCut_ins j) col' = S col' :=
    shiftValue_ins_eq_translate hN hg hT4 hcol'0
  have hA : ∀ ζ, ‖fr ζ‖ ≤ K' * ‖ζ‖ := fun ζ =>
    (hfr T hN ζ).1.trans (mul_le_mul_of_nonneg_right hKfK' (norm_nonneg _))
  have hrepfr : ∀ ζ : PuncturedSections d (hN.isSpaced hC) p, ∀ m : ℝ, (∀ q, ‖rep ζ q‖ ≤ m) →
      ∀ q, ‖rep (fr ζ) q‖ ≤ m := fun ζ m hm q => by
    rw [hfrdef, rep_frameSections]
    exact hm _
  obtain ⟨z, hz, ⟨hz₁, hz₂, hz₃, hz₄⟩, huniq⟩ := hT (Rb + 1) hT4 col' hcol'0
    (hRbη col' (hMc col)) hN Jt hst c hcg F (by
      show S (M _) = 0
      rw [Prod.snd_zero, add_zero, sub_self, map_zero, map_zero])
    (fun z hz z' hz' => by
      rw [hcolS, hFdef, hFdef]
      exact norm_comp_sub_column_le (f := fun w : PuncturedSections d (hC j) p × ℝ =>
        M (heightMap aG bG wf (c₀ + w.2, ξT + w.1) - heightMap aG bG wf (c₀, ξT + w.1)))
        hK' hθ.le hSn hA hlip hz hz')
    (fun z ht hzv => by
      rw [hFdef]
      exact norm_comp_le_column hK' hKt hSn hA (hbound (fr z.1, z.2) (ht.trans hνδ)
        (hrepfr z.1 δ₁ fun q => (hrep z.1 ν hν.le hzv q).trans hνδ)))
  -- the glued equation is that of the frame
  have hiff : ∀ (t : ℝ) (ζ : PuncturedSections d (hN.isSpaced hC) p), (∀ q, ‖rep ζ q‖ ≤ ν) →
      (rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, c₀ + t), fr (gluedSection P hN + ζ)) = 0 ↔
        c.op Jt (gluedSection P hN + ζ) + F (ζ, t) = 0) := fun t ζ hζ => by
    have hsum : ∀ q, ‖rep (gluedSection P hN + ζ) q‖ ≤ r := fun q => by
      rw [map_add, Pi.add_apply]
      linarith [norm_add_le (rep (gluedSection P hN) q) (rep ζ q), hbase q, hζ q,
        hνδ.trans ((min_le_left _ _).trans hδ₀r)]
    have hin : c.InBall Jt (gluedSection P hN + ζ) := by
      filter_upwards [hJt (gluedSection P hN + ζ)] with q hq
      rw [mem_closedBall_zero_iff, (hcg.radius_eq j).trans (hrad j), hq.1]
      exact hsum q
    have hop : c.op Jt (gluedSection P hN + ζ) =
        S (M (heightMap aG bG wf (c₀, fr (gluedSection P hN + ζ)))) :=
      op_eq_shiftValue_heightMap hg hp hp' habG hcU hw hBw hne hM hst hca hcb hin hr
        (hrepfr _ r hsum)
    rw [rectangleEquation_eq_heightMap, hop]
    have hadd : fr (gluedSection P hN + ζ) = ξT + fr ζ := map_add fr _ _
    rw [hFdef, hadd]
    exact eq_zero_iff_map_add_sub (fun f => eq_zero_of_shiftValue_translate hg) hM0 _ _
  refine ⟨c₀ + z.2, z.1, ?_, (norm_fst_le z).trans hz, (hiff z.2 z.1 (hrep _ _ hν.le hz₃)).2 hz₁,
    hz₂, fun t' ζ ht' h0 hl hsmall => ?_⟩
  · rw [add_sub_cancel_left, ← Real.norm_eq_abs]
    exact (norm_snd_le z).trans hz
  · have h0' : c.op Jt (gluedSection P hN + ζ) + F (ζ, t' - c₀) = 0 := by
      refine (hiff (t' - c₀) ζ hsmall).1 ?_
      rwa [add_sub_cancel]
    have hζν : ∀ᵐ q ∂puncturedMeasure C', ‖Jt.val ζ q‖ ≤ ν := by
      filter_upwards [hJt ζ] with q hq
      rw [hq.1]
      exact hsmall q
    rw [← huniq (ζ, t' - c₀) h0' hl hζν ht']
    exact ⟨(add_sub_cancel c₀ t').symm, rfl⟩

end IsJoinedRectangleVertex

end FloerAnalysis

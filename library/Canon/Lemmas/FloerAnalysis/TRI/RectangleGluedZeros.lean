/-
The zeros of the equation of a rectangle with a long neck from generic gluing.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChart
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# The zeros of the equation of a rectangle with a long neck

Two triangles in joined charts are two joined pieces on punctured strips.  For a family over
rectangles of growing height whose coefficients in the glued chart tend on the side of each piece
to the moved coefficients of the piece, as those of the plumbed family, which are equal to them,
generic gluing gives for every long neck exactly one small section near the spliced one that
solves the equation of the rectangle.

## Main definitions

* `FloerAnalysis.HasNeckCoefficients`: the coefficients tend to those of the pieces.

## Main results

* `FloerAnalysis.IsJoinedPair.isJoinedPieces`: the pieces are joined.
* `FloerAnalysis.IsJoinedPair.exists_glued_coefficients`: the glued coefficients.
* `FloerAnalysis.IsJoinedPair.hasNeckCoefficients`: those of the plumbed family.
* `FloerAnalysis.HasNeckCoefficients.exists_glued_zero`: the zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (Jets Coefficients)

/-- For long necks the coefficients of the families `K T` in the glued chart are glued
coefficients of the pieces `P` with the bound `B`, as near to them as desired. -/
def HasNeckCoefficients {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedSpace ℝ (G k)] (P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k))
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (R₀ B : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ T in atTop, ∀ _hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
    ∃ c : Coefficients (puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T))
        p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ B δ ∧
      (∀ x z, c.a x z = triangleLead (glueTop T Φ₁ Φ₂)
        (fun _ : EuclideanSpace ℝ (Fin 0) => K T) x (0, z)) ∧
      ∀ x z, c.b x z = scaledZero (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)
        (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T) x (0, z)

namespace IsJoinedPair

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R r R₀ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k)}
  (hrad : ∀ k, (P k).coeff.radius = r)
  (hb₁ : ∀ x z, (P false).coeff.b x z =
    scaledZero {0} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => F₁) x (0, z))

include hrad hb₁ in
/-- **The two triangles are joined pieces** when the term of order zero of the first vanishes at
the zero section high up. -/
theorem isJoinedPieces (hp : 2 < p) (hp' : p ≠ ⊤)
    (hz : ∀ x ∈ triangleStrip, R₀ ≤ x.2 →
      triangleZero Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => F₁) x (0, 0) = 0) :
    IsJoinedPieces P R₀ where
  radius_eq := by rw [hrad, hrad]
  zero_end := by
    filter_upwards [ae_mem_puncturedStrip ({0} : Finset ℝ)] with x hx ht
    rw [puncturedStrip_zero] at hx
    rw [hb₁, scaledZero, hz x hx ht, smul_zero]
  small k ε hε := by
    obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' (P k).sol hε
    refine ⟨T, ?_⟩
    filter_upwards [ae_mem_puncturedStrip ({0} : Finset ℝ), (P k).isStoredJets (P k).sol,
      rep_ae_eq (P k).sol] with x hx hs hr' ht
    rw [hs.1, hr']
    refine hT x hx (Or.inl (ht.trans ?_))
    cases k <;> simp [endHeight, le_abs_self, neg_le_abs]

/-- The two punctures of a glued rectangle. -/
theorem mem_puncturedStrip_pair {T : ℝ} {x : ℝ × ℝ} :
    x ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T) ↔
      x ∈ strip ∧ x ≠ 0 ∧ x ≠ (0, 2 * T) := by
  have hkey : x ∈ strip → ∀ c : ℝ,
      (cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0 ↔ x ≠ (0, c)) := fun hx c => by
    rw [Ne, cornerSize_eq_zero_iff (z := Complex.equivRealProdCLM.symm x)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1),
      ContinuousLinearEquiv.symm_apply_eq]
    simp [Complex.equivRealProdCLM_apply]
  simp only [puncturedStrip, gluePunctures, Finset.image_singleton, Finset.mem_union,
    Finset.mem_singleton, mem_ofPred_eq, forall_eq_or_imp, forall_eq, zero_add]
  exact and_congr_right fun hx => and_congr (hkey hx 0) (hkey hx (2 * T))

variable (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  (hplumb : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ J)
  (hr : r < ρ) (hRR₀ : R < R₀)
  (ha₁ : ∀ x z, (P false).coeff.a x z =
    triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => F₁) x (0, z))
  (ha₂ : ∀ x z, (P true).coeff.a x z =
    triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => F₂) x (0, z))
  (hb₂ : ∀ x z, (P true).coeff.b x z =
    scaledZero {0} (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => F₂) x (0, z))

include h hplumb hr hRR₀ hrad ha₁ ha₂ hb₁ hb₂

/-- **The glued coefficients** of the plumbed family in the glued chart. -/
theorem exists_glued_coefficients {T : ℝ}
    (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T) (hR₀ : 2 * R₀ ≤ T) :
    ∃ c : Coefficients (puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T))
        p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ (max (P false).coeff.bound (P true).coeff.bound) 0 ∧
      (∀ x z, c.a x z = triangleLead (glueTop T Φ₁ Φ₂)
        (fun _ : EuclideanSpace ℝ (Fin 0) => rectangleFamily T F₁ F₂) x (0, z)) ∧
      ∀ x z, c.b x z = scaledZero (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)
        (triangleZero (glueTop T Φ₁ Φ₂)
          fun _ : EuclideanSpace ℝ (Fin 0) => rectangleFamily T F₁ F₂) x (0, z) := by
  have hRT : R < T := by linarith [h.fst.time_nonneg]
  set C' := gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T
  have hs : ∀ τ x, scaleRatio ({0} : Finset ℝ) C' τ x * scale {0} (moveTime τ x) = scale C' x :=
    fun τ x => by
      rw [scaleRatio, mul_assoc, mul_comm (unscale _ _), (scale_spec _ _).2.2, mul_one]
  obtain ⟨c, hca, hcb, hc⟩ := exists_gluedCoefficients P hN R₀ (by rw [hrad, hrad])
    (fun x z => triangleLead (glueTop T Φ₁ Φ₂)
      (fun _ : EuclideanSpace ℝ (Fin 0) => rectangleFamily T F₁ F₂) x (0, z))
    (fun x z => scaledZero C' (triangleZero (glueTop T Φ₁ Φ₂)
      fun _ : EuclideanSpace ℝ (Fin 0) => rectangleFamily T F₁ F₂) x (0, z)) fun k => by
    filter_upwards [ae_mem_puncturedStrip C'] with x hx hside z hz
    obtain ⟨hxs, hx₀, hx₁⟩ := mem_puncturedStrip_pair.1 hx
    rw [hrad] at hz
    have hball : z ∈ ball (0 : Fin d → ℂ) ρ :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hr)
    cases k
    · have ht : x.2 < 2 * T - R := by
        simp only [neckSide, cond_false, mem_Iic] at hside
        linarith
      obtain ⟨e₁, e₂⟩ := h.lead_zero_left hRT hplumb hxs hx₀ hx₁ ht
        (h.fst.subset_source ⟨⟨hxs, by simpa using hx₀⟩, hball⟩) (0 : EuclideanSpace ℝ (Fin 0))
      have hm : moveTime (glueShift T false) x = x := by simp [moveTime, glueShift]
      simp only [scaledZero]
      rw [ha₁, hb₁, hm, e₁, e₂, scaledZero, smul_smul, ← hs (glueShift T false) x, hm]
      exact ⟨rfl, rfl⟩
    · have ht : R < x.2 := by
        simp only [neckSide, cond_true, mem_Ici] at hside
        linarith
      have hm : moveTime (glueShift T true) x = x + (0, -(2 * T)) := by
        ext <;> simp [moveTime, glueShift, sub_eq_add_neg]
      have hx' : x + (0, -(2 * T)) ∈ triangleStrip := by
        refine ⟨⟨by simpa using hxs.1, mem_univ _⟩, fun he => hx₁ ?_⟩
        simp only [mem_singleton_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
          Prod.snd_zero, add_zero] at he
        exact Prod.ext he.1 (by simp only; linarith [he.2])
      obtain ⟨e₁, e₂⟩ := h.lead_zero_right hRT hplumb hxs hx₀ hx₁ ht
        (h.snd.subset_source ⟨hx', hball⟩) (0 : EuclideanSpace ℝ (Fin 0))
      simp only [scaledZero]
      rw [ha₂, hb₂, hm, e₁, e₂, scaledZero, smul_smul, ← hs (glueShift T true) x, hm]
      exact ⟨rfl, rfl⟩
  exact ⟨c, hc, fun x z => by rw [hca], fun x z => by rw [hcb]⟩

/-- **The plumbed family** has the coefficients of the pieces on their sides. -/
theorem hasNeckCoefficients :
    HasNeckCoefficients P Φ₁ Φ₂ (fun T => rectangleFamily T F₁ F₂) R₀
      (max (P false).coeff.bound (P true).coeff.bound) := fun δ hδ => by
  filter_upwards [eventually_ge_atTop (2 * R₀)] with T hR₀ hN
  obtain ⟨c, hc, ha, hb⟩ :=
    h.exists_glued_coefficients hrad hb₁ hplumb hr hRR₀ ha₁ ha₂ hb₂ hN hR₀
  exact ⟨c, ⟨hc.radius_eq, hc.bound_le, fun k => (hc.near k).mono fun x hx hk z hz => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hx hk z hz
    exact ⟨h₁.trans hδ.le, h₂.trans hδ.le, h₃.trans hδ.le,
      (h₄.trans_eq (zero_mul _)).trans (mul_nonneg hδ.le
        (add_nonneg (norm_nonneg z) (indicator_nonneg (fun _ _ => zero_le_one) _)))⟩⟩, ha, hb⟩

end IsJoinedPair

namespace HasNeckCoefficients

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {r R₀ B : ℝ} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k)}
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The zero of a long neck.**  If the gluing of the pieces has, for glued coefficients, one
small zero, then for long necks the equation of the family in the glued chart has exactly
one small solution near the spliced section, and it tends to zero with the length of the neck. -/
theorem exists_glued_zero (hK : HasNeckCoefficients P Φ₁ Φ₂ K R₀ B)
    (hrad : ∀ k, (P k).coeff.radius = r) (hp : 2 < p) (hp' : p ≠ ⊤) [∀ k, Subsingleton (G k)]
    (hzero : ∃ m > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop,
      ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∀ Jt : Jets (puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)) p
        (Fin d → ℂ) (PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p),
        IsStoredJets Jt → ∀ c, IsGluedCoefficients P c R₀ B δ →
      ∃ η, ‖η‖ ≤ ε ∧ (c.op Jt (gluedSection P hN + η) = 0 ∧
          (∀ k, gluedFunctional P hN k η = 0) ∧
          ∀ᵐ x ∂puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
            ‖Jt.val η x‖ ≤ m) ∧
        ∀ ζ, c.op Jt (gluedSection P hN + ζ) = 0 → (∀ k, gluedFunctional P hN k ζ = 0) →
          (∀ᵐ x ∂puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
            ‖Jt.val ζ x‖ ≤ m) → ζ = η) :
    ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop,
      ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∃ η : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
        (∀ q, ‖rep η q‖ ≤ ε) ∧ (∀ q, ‖rep (gluedSection P hN + η) q‖ ≤ r) ∧
        gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + η) = 0 ∧
        ∀ ζ, gluedEquation Φ₁ Φ₂ (K T) T (gluedSection P hN + ζ) = 0 →
          (∀ q, ‖rep ζ q‖ ≤ m) → ζ = η := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨m, hm, hz⟩ := hzero
  obtain ⟨S, hS, hSb⟩ := exists_sup_bound_glued (fun k => (P k).jets) fun k => (P k).isStoredJets
  refine ⟨min m (r / 2), lt_min hm (half_pos hr0), fun ε hε => ?_⟩
  set ε₁ := min ε (min m (r / 2)) / (S + 1)
  have hε₁ : 0 < ε₁ := div_pos (lt_min hε (lt_min hm (half_pos hr0))) (by linarith)
  obtain ⟨δ, hδ, hev⟩ := hz ε₁ hε₁
  filter_upwards [hev, hK δ hδ, eventually_ge_atTop (1 : ℝ)] with T hT hKT hT₁ hN
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced fun _ => isSpaced_zero) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with x hx he
    exact ⟨hx.1.trans he.symm, hx.2⟩
  obtain ⟨c, hcg, ha, hb⟩ := hKT hN
  obtain ⟨η, hη, ⟨hop, -, -⟩, huniq⟩ := hT hN Jt hst c hcg
  have hrad' : c.radius = r := (hcg.radius_eq false).trans (hrad false)
  have hbound : ∀ ζ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
      ∀ q, ‖rep ζ q‖ ≤ S * ‖ζ‖ := fun ζ => by
    refine norm_rep_le_of_ae_norm_le ζ (mul_nonneg hS (norm_nonneg ζ)) ?_
    filter_upwards [hSb T hT₁ hN Jt hst ζ, hst ζ] with x hx he
    rwa [← he.1]
  have hηq : ∀ q, ‖rep η q‖ ≤ min ε (min m (r / 2)) := fun q => by
    refine (hbound η q).trans ((mul_le_mul_of_nonneg_left hη hS).trans ?_)
    have h0 : 0 ≤ min ε (min m (r / 2)) := (lt_min hε (lt_min hm (half_pos hr0))).le
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hsol : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2 :=
    norm_rep_le_of_ae_norm_le _ (half_pos hr0).le (by
      filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst, hst (gluedSection P hN)]
        with x hx he
      rwa [← he.1])
  have hsum : ∀ ζ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
      (∀ q, ‖rep ζ q‖ ≤ r / 2) → ∀ q, ‖rep (gluedSection P hN + ζ) q‖ ≤ r := fun ζ hζ q => by
    rw [map_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith [hsol q, hζ q])
  have hball : ∀ ζ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
      (∀ q, ‖rep ζ q‖ ≤ r / 2) → c.InBall Jt (gluedSection P hN + ζ) := fun ζ hζ => by
    filter_upwards [hJt (gluedSection P hN + ζ)] with x h₁
    rw [mem_closedBall_zero_iff, h₁.1, hrad']
    exact hsum ζ hζ x
  have hη₂ : ∀ q, ‖rep η q‖ ≤ r / 2 := fun q =>
    (hηq q).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, fun q => (hηq q).trans (min_le_left _ _), hsum η hη₂,
    (op_eq_puncturedMap hJt ha hb (hball η hη₂)).symm.trans hop, fun ζ hζ hζm => ?_⟩
  refine huniq ζ ((op_eq_puncturedMap hJt ha hb
    (hball ζ fun q => (hζm q).trans (min_le_right _ _))).trans hζ)
    (fun k => Subsingleton.elim _ _) ?_
  filter_upwards [hJt ζ] with x hx
  rw [hx.1]
  exact (hζm x).trans (min_le_left _ _)

end HasNeckCoefficients

end FloerAnalysis

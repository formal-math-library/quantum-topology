/-
The coefficients of a small rectangle, turned, with a long neck.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CoefficientsClose
import Canon.Lemmas.FloerAnalysis.TRI.HalfPlaneParameter
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeffAlong
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedPairs
import Canon.Lemmas.FloerAnalysis.TRI.RectangleZero
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily

/-!
# Coefficients of turned flipped models

At the large height `2T` the flipped model of two triangle families, turned, is above a fixed time
the second family rotated twice and moved up, exactly, and below `2T` minus that time the first
family read through an automorphism that tends to the identity uniformly relative to the distance
to the vertices.  In joined charts its coefficients are thus, on the side of the second triangle,
those of its piece and, on that of the first, those of the piece read at a parameter that tends
uniformly to the constant one (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.eventually_flippedFamily_turn`: the turned model.
* `FloerAnalysis.IsJoinedPair.hasNeckCoefficients_turned`: its coefficients tend to those of the
  pieces.
* `FloerAnalysis.IsJoinedPair.eventually_hasSmoothGluedCoefficients_turned`: they are smooth.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory Complex HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (Coefficients)

/-- The points of the glued strip off its two punctures are points of the rectangle. -/
theorem trianglePoint_mem_rectangleDomain {L : ℝ} (hL : 0 < L) {x : ℝ × ℝ} (hx : x ∈ strip)
    (h₀ : x ≠ 0) (h₁ : x ≠ (0, L)) : (L, trianglePoint x) ∈ rectangleDomain :=
  ⟨hL, StripDisc.stripMap_mem_closedBall (by simpa using hx.1),
    stripMap_notMem_rectangleCorners hx.1 fun hs =>
      ⟨fun ht => h₀ (Prod.ext hs ht), fun ht => h₁ (Prod.ext hs ht)⟩⟩

/-- The point of the half plane of a point of the strip. -/
theorem halfPlanePoint_trianglePoint_eq {x : ℝ × ℝ} (hx : x ∈ strip) :
    halfPlanePoint (trianglePoint x) = cexp (π * I * (x.1 + x.2 * I)) :=
  halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero (by simpa using hx.1.1)
    (by simpa using hx.1.2))

/-- A time moved back past a time keeps off the origin. -/
theorem clamp_mem_triangleStrip {M : ℝ} (hM : 0 < M) {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    (x.1, min x.2 M) ∈ triangleStrip :=
  ⟨⟨hx.1.1, mem_univ _⟩, fun h => hx.2 (by
    simp only [mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rcases le_total x.2 M with hle | hle
    · exact ⟨h1, (min_eq_left hle).symm.trans h2⟩
    · rw [min_eq_right hle] at h2
      exact absurd h2 hM.ne')⟩

variable {α : Type*}

/-- **The turned flipped model**: above a time the upper family rotated twice, moved, and below
the height minus that time the lower one at the point below the neck. -/
theorem eventually_flippedFamily_turn {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {F₃ F₄ : ℂ → α} {P : ℝ → α}
    (hp : IsPlumbable T₀ puncturedTriangle ((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) F₃
      (fun ζ => F₄ (-I * ζ)) P) :
    ∀ᶠ T in atTop, ∀ x ∈ strip, x ≠ 0 → x ≠ (0, 2 * T) →
      (T₀ + 1 < x.2 → flippedFamily (dualHeight (2 * T)) F₃ F₄
          (rectangleTurn (2 * T) (trianglePoint x)) =
        F₄ (vertexShiftFun (vertexShiftFun (trianglePoint (x + (0, -(2 * T))))))) ∧
      (x.2 < 2 * T - (T₀ + 1) → flippedFamily (dualHeight (2 * T)) F₃ F₄
          (rectangleTurn (2 * T) (trianglePoint x)) =
        F₃ (turnedLowerPoint (2 * T) (trianglePoint x)) ∧
        turnedLowerPoint (2 * T) (trianglePoint x) ∈ puncturedTriangle) := by
  filter_upwards [eventually_gt_atTop T₀] with T hT x hx h₀ h₁
  have hk : 0 < 2 * T := by linarith
  have hdual : T₀ < dualModulus (dualHeight (2 * T) / 2) := by
    linarith [(abs_dualModulus_dualHeight_sub_le hk).2.1]
  have hdom := trianglePoint_mem_rectangleDomain hk hx h₀ h₁
  have hre : ((x.1 : ℂ) + x.2 * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hx.1
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rw [(flippedFamily_turn_upper hT₀ hdual hp hdom
      ((stripMap_mem_outgoingEnd_iff hre).2 (by simpa using ht))).1, rectangleTurn,
      stripShift_trianglePoint _ hx]
  · exact flippedFamily_turn_lower hT₀ hdual hp hdom
      ((stripMap_mem_incomingEnd_iff hre).2 (by simp; linarith))

/-- The point below the neck depends continuously on the point of the disc. -/
theorem continuousOn_turnedLowerPoint (k : ℝ) :
    ContinuousOn (turnedLowerPoint k) (closedBall 0 1) := by
  have hrt : ContinuousOn (rectangleTurn k) (closedBall 0 1) :=
    ContinuousOn.comp (g := fun p : ℝ × ℂ => rectangleTurn p.1 p.2) (f := fun z : ℂ => (k, z))
      contDiffOn_rectangleTurn.continuousOn (Continuous.prodMk_right k).continuousOn
      fun z hz => ⟨mem_univ _, hz⟩
  have hss : ContinuousOn (stripShift (2 * dualModulus (dualHeight k / 2))) (closedBall 0 1) :=
    ContinuousOn.comp (g := fun p : ℝ × ℂ => stripShift p.1 p.2)
      (f := fun z : ℂ => (2 * dualModulus (dualHeight k / 2), z))
      contDiffOn_stripShift_prod.continuousOn (Continuous.prodMk_right _).continuousOn
      fun z hz => ⟨mem_univ _, hz⟩
  refine hss.comp (continuousOn_const.mul hrt) fun z hz => mem_closedBall_zero_iff.2 ?_
  rw [norm_mul, norm_I, one_mul]
  exact norm_rectangleTurn_le _ (mem_closedBall_zero_iff.1 hz)

/-- **The parameters below the neck.**  A family that is a path on each end takes its values at
the points of the strip and at those below the neck along two parameters in one compact set, which
are uniformly near for long necks. -/
theorem exists_neck_parameters (T₀ : ℝ) {α : Type*} {F : ℂ → α} {Pab Pbc Pac : ℝ → α}
    (hab : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T₀ → F z = Pab (stripCoordinate z))
    (hbc : ∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd T₀ →
      F z = Pbc (stripCoordinate (I * z)))
    (hac : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T₀ → F z = Pac (stripCoordinate z)) :
    ∃ S : Set (ℝ × ℝ), IsCompact S ∧ S ⊆ planeParameterSet ∧ ∀ η > 0, ∀ᶠ T in atTop,
      (∀ x ∈ triangleStrip, x.2 ≤ 3 * T / 2 →
        turnedLowerPoint (2 * T) (trianglePoint x) ∈ puncturedTriangle) →
      ∃ σ₁ σ₀ : ℝ × ℝ → ℝ × ℝ,
        ContinuousOn σ₁ triangleStrip ∧ ContinuousOn σ₀ triangleStrip ∧
        MapsTo σ₁ triangleStrip S ∧ MapsTo σ₀ triangleStrip S ∧
        ∀ x ∈ triangleStrip, ‖σ₁ x - σ₀ x‖ ≤ η ∧
          F (planeParameterPoint (σ₀ x)) = F (trianglePoint x) ∧
          (x.2 ≤ 3 * T / 2 → F (planeParameterPoint (σ₁ x)) =
            F (turnedLowerPoint (2 * T) (trianglePoint x))) := by
  obtain ⟨θ, S, hS, hSU, hθS, hθc, hfold, hmove⟩ := exists_foldedParameter T₀
  have hfold := hfold _ F Pab Pbc Pac hab hbc hac
  refine ⟨S, hS, hSU, fun η hη => ?_⟩
  obtain ⟨ε, hε, hεm⟩ := hmove η hη
  have hsmallT : ∀ᶠ T : ℝ in atTop, Real.exp (-(π * T / 2)) < ε :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const two_pos)).eventually
        (gt_mem_nhds hε))
  filter_upwards [hsmallT, eventually_gt_atTop T₀, eventually_gt_atTop 0] with T hεT hT₀T hT hmem
  have hk : 0 < 2 * T := by linarith
  set cl : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, min x.2 (3 * T / 2)) with hcl
  have hclm : MapsTo cl triangleStrip triangleStrip := fun x hx =>
    clamp_mem_triangleStrip (by linarith) hx
  have hclc : Continuous cl := continuous_fst.prodMk (continuous_snd.min continuous_const)
  have htp : ContinuousOn (fun x => trianglePoint (cl x)) triangleStrip :=
    (contDiffOn_trianglePoint.continuousOn.mono inter_subset_left).comp hclc.continuousOn hclm
  have hptm : MapsTo (fun x => trianglePoint (cl x)) triangleStrip puncturedTriangle :=
    fun x hx => trianglePoint_mem (hclm hx)
  have hlowm : MapsTo (fun x => turnedLowerPoint (2 * T) (trianglePoint (cl x))) triangleStrip
      puncturedTriangle := fun x hx => hmem _ (hclm hx) (min_le_right _ _)
  refine ⟨fun x => θ (turnedLowerPoint (2 * T) (trianglePoint (cl x))),
    fun x => θ (trianglePoint (cl x)),
    hθc.comp ((continuousOn_turnedLowerPoint _).comp htp fun x hx => (hptm hx).1) hlowm,
    hθc.comp htp hptm, fun x hx => hθS (hlowm hx), fun x hx => hθS (hptm hx),
    fun x hx => ⟨?_, ?_, fun ht => ?_⟩⟩
  · obtain ⟨hτ, -, -⟩ := abs_dualModulus_dualHeight_sub_le hk
    obtain ⟨-, -, -, hnI⟩ := halfPlanePoint_ne_of_mem (hptm hx)
    have hH : Real.exp (-(π * (3 * T / 2))) ≤ ‖halfPlanePoint (trianglePoint (cl x))‖ := by
      rw [halfPlanePoint_trianglePoint_eq (hclm hx).1, Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      simp only [hcl, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
      nlinarith [min_le_right x.2 (3 * T / 2), Real.pi_pos]
    have hsplit : Real.exp (-(π * (2 * T))) =
        Real.exp (-(π * T / 2)) * Real.exp (-(π * (3 * T / 2))) := by
      rw [← Real.exp_add]; ring_nf
    refine hεm _ (hptm hx) _ (hlowm hx) _ (halfPlanePoint_turnedLowerPoint hk
      (mem_closedBall_zero_iff.1 (hptm hx).1) hnI).2 (Real.exp_pos _).le
      (hτ.trans ((Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans hεT.le)) (hτ.trans ?_)
    rw [hsplit]
    exact mul_le_mul hεT.le hH (Real.exp_pos _).le hε.le
  · rw [← hfold _ (hptm hx)]
    rcases le_or_gt x.2 (3 * T / 2) with ht | ht
    · simp only [hcl, min_eq_left ht, Prod.mk.eta]
    have hre : ∀ u : ℝ, ((x.1 : ℂ) + u * I).re ∈ Icc (0 : ℝ) 1 := fun u => by simpa using hx.1.1
    have hout : ∀ u : ℝ, T₀ < u → (x.1, u) ∈ triangleStrip →
        F (trianglePoint (x.1, u)) = Pac x.1 := fun u hu hxu => by
      rw [hac _ (trianglePoint_mem hxu) ((stripMap_mem_outgoingEnd_iff (hre u)).2 (by simpa))]
      congr 1
      simpa [trianglePoint, discChart] using
        stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre u)
    have e := hclm hx
    simp only [hcl, min_eq_right ht.le] at e ⊢
    rw [hout _ (by linarith) e, ← hout x.2 (by linarith) hx]
  · have hcx : cl x = x := by simp only [hcl, min_eq_left ht, Prod.mk.eta]
    show F (planeParameterPoint (θ (turnedLowerPoint (2 * T) (trianglePoint (cl x))))) = _
    rw [hcx]
    exact (hfold _ (hmem x hx ht)).symm

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R r R₀ R₁ R' T₀ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Pab Pbc Pac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

namespace IsJoinedPair

variable (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  (hpar : IsPuncturedCoeff {0} planeParameterSet ρ R'
    (triangleLead Φ₁ fun c _ => F₁ (planeParameterPoint c))
    (triangleZero Φ₁ fun c _ => F₁ (planeParameterPoint c)))
  (hup : ∀ᶠ T in atTop, ∀ x ∈ strip, x ≠ 0 → x ≠ (0, 2 * T) → R₁ < x.2 →
    K T (trianglePoint x) = F₂ (trianglePoint (x + (0, -(2 * T)))))
  (hlow : ∀ᶠ T in atTop, ∀ x ∈ strip, x ≠ 0 → x ≠ (0, 2 * T) → x.2 < 2 * T - R₁ →
    K T (trianglePoint x) = F₁ (turnedLowerPoint (2 * T) (trianglePoint x)) ∧
      turnedLowerPoint (2 * T) (trianglePoint x) ∈ puncturedTriangle)
include h hpar hup hlow

/-- **The coefficients of the turned model tend to those of the pieces.**

Route: on the side of the first piece the coefficients along the folded parameters of the points
below the neck, which tend to those of the points. -/
theorem hasNeckCoefficients_turned {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedSpace ℝ (G k)] {P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k)}
    (hrad : ∀ k, (P k).coeff.radius = r) (hr : r < ρ) (hR'R₀ : max R' 0 ≤ R₀)
    (ha₁ : ∀ x z, (P false).coeff.a x z =
      triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => F₁) x (0, z))
    (hb₁ : ∀ x z, (P false).coeff.b x z =
      scaledZero {0} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => F₁) x (0, z))
    (ha₂ : ∀ x z, (P true).coeff.a x z =
      triangleLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => F₂) x (0, z))
    (hb₂ : ∀ x z, (P true).coeff.b x z =
      scaledZero {0} (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => F₂) x (0, z))
    (hab : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T₀ → F₁ z = Pab (stripCoordinate z))
    (hbc : ∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd T₀ →
      F₁ z = Pbc (stripCoordinate (I * z)))
    (hac : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T₀ → F₁ z = Pac (stripCoordinate z)) :
    ∃ B, HasNeckCoefficients P Φ₁ Φ₂ K R₀ B := by
  obtain ⟨S, hS, hSU, hσ⟩ := exists_neck_parameters T₀ hab hbc hac
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨B, hB, hmk, hdist⟩ := exists_punctured_coefficients_along p hpar hS hSU hr0 hr
  refine ⟨max B (P true).coeff.bound, fun δ hδ => ?_⟩
  filter_upwards [hup, hlow, hσ (δ / (B + 1)) (by positivity), eventually_gt_atTop (2 * R),
    eventually_gt_atTop (2 * R₁), eventually_gt_atTop 0]
    with T hupT hlowT hσT hRT hR₁T hT hN
  set C' := gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T
  obtain ⟨σ₁, σ₀, hσ₁c, hσ₀c, hσ₁S, hσ₀S, hσ⟩ := hσT fun x hx ht =>
    (hlowT x hx.1 (by simpa using hx.2) (fun e => by rw [e] at ht; simp only at ht; linarith)
      (by linarith)).2
  obtain ⟨K₁, hK₁r, hK₁B, hK₁a, hK₁b, hK₁Da, hK₁Db⟩ := hmk σ₁
    (by rw [puncturedStrip_zero]; exact hσ₁c) (by rw [puncturedStrip_zero]; exact hσ₁S)
  obtain ⟨K₀, hK₀r, -, hK₀a, hK₀b, hK₀Da, hK₀Db⟩ := hmk σ₀
    (by rw [puncturedStrip_zero]; exact hσ₀c) (by rw [puncturedStrip_zero]; exact hσ₀S)
  have hs : ∀ τ q, scaleRatio ({0} : Finset ℝ) C' τ q * scale {0} (moveTime τ q) = scale C' q :=
    fun τ q => by rw [scaleRatio, mul_assoc, mul_comm (unscale _ _), (scale_spec _ _).2.2, mul_one]
  have hclose : AreClose K₁ (P false).coeff R₀ r δ := by
    refine AreClose.of_eq (K' := K₀) ?_ hr0 hK₀r (hrad false) ?_
    · filter_upwards [ae_mem_puncturedStrip ({0} : Finset ℝ)] with x hx z hz
      have hxt : x ∈ triangleStrip := puncturedStrip_zero ▸ hx
      have hle : B * ‖σ₁ x - σ₀ x‖ ≤ δ := by
        refine (mul_le_mul_of_nonneg_left (hσ x hxt).1 hB).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hdist x hx _ (hσ₁S hxt) _ (hσ₀S hxt) z hz
      rw [hK₁a, hK₁b, hK₁Da, hK₁Db, hK₀a, hK₀b, hK₀Da, hK₀Db]
      refine ⟨h₁.trans hle, h₂.trans hle, h₃.trans hle,
        h₄.trans (mul_le_mul hle (add_le_add le_rfl ?_) (add_nonneg (norm_nonneg z)
          (indicator_nonneg (fun _ _ => zero_le_one) _)) hδ.le)⟩
      refine indicator_le_indicator_of_subset (f := (1 : ℝ × ℝ → ℝ)) (fun y hy => ?_)
        (fun _ => zero_le_one) x
      exact ⟨⟨hy.1.1, abs_le.1 ((abs_le.2 hy.1.2).trans ((le_max_left _ _).trans hR'R₀))⟩,
        fun c hc => (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
          ((le_max_left _ _).trans hR'R₀) (by positivity)))).trans (hy.2 c hc)⟩
    · filter_upwards [ae_mem_puncturedStrip ({0} : Finset ℝ)] with x hx
      have hst := (hσ x (puncturedStrip_zero ▸ hx)).2.1
      exact ⟨fun u => by rw [ha₁, hK₀a]; simp only [triangleLead, hst],
        fun u => by rw [hb₁, hK₀b]; simp only [scaledZero, triangleZero, hst]⟩
  obtain ⟨c, hca, hcb, hc⟩ := exists_gluedCoefficients_near P hN R₀ δ
    (fun k => match k with | false => K₁ | true => (P true).coeff)
    (fun k => by cases k; exacts [hK₁r.trans (hrad false).symm, rfl]) (by rw [hrad, hrad])
    (fun x z => triangleLead (glueTop T Φ₁ Φ₂)
      (fun _ : EuclideanSpace ℝ (Fin 0) => K T) x (0, z))
    (fun x z => scaledZero C' (triangleZero (glueTop T Φ₁ Φ₂)
      fun _ : EuclideanSpace ℝ (Fin 0) => K T) x (0, z))
    (fun k => by
      filter_upwards [ae_mem_puncturedStrip C'] with x hx hside z hz
      obtain ⟨hxs, hx₀, hx₁⟩ := mem_puncturedStrip_pair.1 hx
      rw [hrad] at hz
      have hball : z ∈ ball (0 : Fin d → ℂ) ρ :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hr)
      cases k
      · simp only [neckSide, cond_false, mem_Iic] at hside
        have hxt : x ∈ triangleStrip := ⟨hxs, by simpa using hx₀⟩
        obtain ⟨e₁, e₂⟩ := h.lead_zero_left_of_eq (T := T) (c := (0 : EuclideanSpace ℝ (Fin 0)))
          (K := fun _ => K T) (G := fun c _ => F₁ (planeParameterPoint c)) (c' := σ₁ x)
          (show x.2 < 2 * T - R by linarith) (h.fst.subset_source ⟨hxt, hball⟩)
          ((hlowT x hxs hx₀ hx₁ (by linarith)).1.trans ((hσ x hxt).2.2 hside).symm)
        have hm : moveTime (glueShift T false) x = x := by simp [moveTime, glueShift]
        simp only [scaledZero]
        rw [hm, hK₁a, hK₁b, e₁, e₂, scaledZero, smul_smul, ← hs (glueShift T false) x, hm]
        exact ⟨rfl, rfl⟩
      · simp only [neckSide, cond_true, mem_Ici] at hside
        have hm : moveTime (glueShift T true) x = x + (0, -(2 * T)) := by
          ext <;> simp [moveTime, glueShift, sub_eq_add_neg]
        obtain ⟨e₁, e₂⟩ := h.lead_zero_right_of_eq (T := T)
          (c := (0 : EuclideanSpace ℝ (Fin 0))) (c' := (0 : EuclideanSpace ℝ (Fin 0)))
          (K := fun _ => K T) (G := fun _ => F₂) (show R < x.2 by linarith)
          (h.snd.subset_source ⟨move_mem_triangleStrip hxs hx₁, hball⟩)
          (hupT x hxs hx₀ hx₁ (by linarith))
        simp only [scaledZero]
        rw [ha₂, hb₂, hm, e₁, e₂, scaledZero, smul_smul, ← hs (glueShift T true) x, hm]
        exact ⟨rfl, rfl⟩)
    (fun k => by
      cases k
      · rw [hrad]; exact hclose
      · exact AreClose.refl (P true).coeff hδ.le)
  exact ⟨c, ⟨hc.radius_eq, hc.bound_le.trans (by rw [hK₁B]), hc.near⟩,
    fun x z => by rw [hca], fun x z => by rw [hcb]⟩

/-- **The coefficients of the turned model are smooth** over the open strip and square to `-1`. -/
theorem eventually_hasSmoothGluedCoefficients_turned {R₂ : ℝ}
    (hab₂ : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₂
      (triangleLead Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => F₂)
      (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => F₂)) :
    ∀ᶠ T in atTop, HasSmoothGluedCoefficients T ρ Φ₁ Φ₂ (K T) := by
  filter_upwards [hup, hlow, eventually_gt_atTop R, eventually_gt_atTop R₁,
    eventually_gt_atTop 0] with T hupT hlowT hRT hR₁T hT
  have hk : 0 < 2 * T := by linarith
  set S : Set ((ℝ × ℝ) × (Fin d → ℂ)) := openStrip ×ˢ ball (0 : Fin d → ℂ) ρ
  set M := max R R₁
  set σ : ℝ × ℝ := (0, -(2 * T))
  have hS : IsOpen S := isOpen_openStrip.prod isOpen_ball
  have hoff : ∀ {x : ℝ × ℝ}, x ∈ openStrip → x ∈ strip ∧ x ≠ 0 ∧ x ≠ (0, 2 * T) := fun hx =>
    ⟨⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩, fun e => by simp [e, openStrip] at hx,
      fun e => by simp [e, openStrip] at hx⟩
  set τ := Real.exp (-(2 * π * dualModulus (dualHeight (2 * T) / 2)))
  set H : ℝ × ℝ → ℂ := fun x =>
    cexp (π * I * (x.1 + x.2 * I)) + (τ : ℂ) * (cexp (π * I * (x.1 + x.2 * I)) - 1) with hHdef
  set c : ℝ × ℝ → ℝ × ℝ := fun x => ((H x).re, Real.sqrt (H x).im) with hcdef
  have hHim : ∀ x ∈ openStrip, 0 < (H x).im := fun x hx => by
    have hpos : 0 < (cexp (π * I * (x.1 + x.2 * I))).im := by
      rw [Complex.exp_im]
      refine mul_pos (Real.exp_pos _) ?_
      simp only [mul_im, mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
      ring_nf
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1.1)
        (by nlinarith [Real.pi_pos, hx.1.2])
    simp only [hHdef, add_im, mul_im, sub_im, ofReal_im, zero_mul, add_zero, one_im, sub_zero,
      ofReal_re]
    nlinarith [Real.exp_pos (-(2 * π * dualModulus (dualHeight (2 * T) / 2)))]
  have hcs : ContDiffOn ℝ ∞ c openStrip := by
    have hH : ContDiff ℝ ∞ H := by
      have he : ContDiff ℝ ∞ fun x : ℝ × ℝ => cexp (π * I * (x.1 + x.2 * I)) :=
        ((contDiff_const.mul ((ofRealCLM.contDiff.comp contDiff_fst).add
          ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))).cexp
      exact he.add (contDiff_const.mul (he.sub contDiff_const))
    exact ((reCLM.contDiff.comp hH).contDiffOn).prodMk
      (((imCLM.contDiff.comp hH).contDiffOn).sqrt fun x hx => (hHim x hx).ne')
  have hce : ∀ x ∈ openStrip, c x ∈ planeParameterSet ∧
      planeParameterPoint (c x) = -I * (H x - I) / (H x + I) := fun x hx => by
    have hpos := hHim x hx
    have e : ((c x).1 : ℂ) + (((c x).2 ^ 2 : ℝ) : ℂ) * I = H x := by
      simp only [hcdef]
      rw [Real.sq_sqrt hpos.le]
      exact re_add_im _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e]; intro h0; simp [h0] at hpos
    · rw [e]; intro h0; simp [h0] at hpos
    · rw [planeParameterPoint, e]
  set O₁ := S ∩ {q | q.1.2 < 2 * T - M}
  set O₂ := S ∩ {q | M < q.1.2}
  have hO₁ : IsOpen O₁ := hS.inter (isOpen_lt (by fun_prop) continuous_const)
  have hO₂ : IsOpen O₂ := hS.inter (isOpen_lt continuous_const (by fun_prop))
  have hcover : ∀ q ∈ S, q ∈ O₁ ∨ q ∈ O₂ := fun q hq => by
    rcases le_or_gt q.1.2 T with ht | ht
    · exact Or.inl ⟨hq, show q.1.2 < 2 * T - M by
        linarith [(max_lt hRT hR₁T : M < T)]⟩
    · exact Or.inr ⟨hq, show M < q.1.2 by linarith [(max_lt hRT hR₁T : M < T)]⟩
  have e₁ : ∀ q ∈ O₁, _ := fun q hq => by
    obtain ⟨hxs, hx₀, hx₁⟩ := hoff hq.1.1
    have ht : q.1.2 < 2 * T - M := hq.2
    have hn : ‖trianglePoint q.1‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (StripDisc.stripMap_mem_closedBall (by simpa using hxs.1))
    have hnI := (halfPlanePoint_ne_of_mem
      (trianglePoint_mem ⟨hxs, by simpa using hx₀⟩)).2.2.2
    obtain ⟨hl, hlH⟩ := halfPlanePoint_turnedLowerPoint hk hn hnI
    have e := (hlowT _ hxs hx₀ hx₁ (by linarith [le_max_right R R₁])).1
    rw [eq_of_halfPlanePoint hl, hlH, halfPlanePoint_trianglePoint_eq hxs,
      ← (hce _ hq.1.1).2] at e
    exact h.lead_zero_left_of_eq (c := (0 : EuclideanSpace ℝ (Fin 0))) (K := fun _ => K T)
      (G := fun c _ => F₁ (planeParameterPoint c)) (c' := c q.1)
      (show q.1.2 < 2 * T - R by linarith [le_max_left R R₁])
      (h.fst.subset_source ⟨⟨hxs, by simpa using hx₀⟩, hq.1.2⟩) e
  have e₂ : ∀ q ∈ O₂, _ := fun q hq => by
    obtain ⟨hxs, hx₀, hx₁⟩ := hoff hq.1.1
    have ht : M < q.1.2 := hq.2
    exact h.lead_zero_right_of_eq (T := T) (c := (0 : EuclideanSpace ℝ (Fin 0)))
      (c' := (0 : EuclideanSpace ℝ (Fin 0))) (K := fun _ => K T) (G := fun _ => F₂)
      (show R < q.1.2 by linarith [le_max_left R R₁])
      (h.snd.subset_source ⟨move_mem_triangleStrip hxs hx₁, hq.1.2⟩)
      (hupT _ hxs hx₀ hx₁ (by linarith [le_max_right R R₁]))
  have hι₁ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c q.1, q.2)) O₁ :=
    contDiff_fst.contDiffOn.prodMk ((hcs.comp contDiff_fst.contDiffOn
      fun q hq => hq.1.1).prodMk contDiff_snd.contDiffOn)
  have hm₁ : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c q.1, q.2)) O₁
      (puncturedStrip ({0} : Finset ℝ) ×ˢ planeParameterSet ×ˢ ball 0 ρ) := fun q hq =>
    ⟨openStrip_subset_puncturedStrip hq.1.1, (hce _ hq.1.1).1, hq.1.2⟩
  have hι₂ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1 + σ, (0 : EuclideanSpace ℝ (Fin 0)), q.2)) O₂ :=
    ((contDiff_fst.add contDiff_const).prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hm₂ : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1 + σ, (0 : EuclideanSpace ℝ (Fin 0)), q.2)) O₂
      (puncturedStrip ({0} : Finset ℝ) ×ˢ univ ×ˢ ball 0 ρ) := fun q hq =>
    ⟨openStrip_subset_puncturedStrip ⟨by simpa [σ] using hq.1.1.1, mem_univ _⟩, mem_univ _,
      hq.1.2⟩
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq z => ?_⟩ <;> rcases hcover q hq with hO | hO
  · exact (((hpar.contDiffOn_lead.comp hι₁ hm₁).congr fun q' hq' => (e₁ q' hq').1).contDiffAt
      (hO₁.mem_nhds hO)).contDiffWithinAt
  · exact (((hab₂.contDiffOn_lead.comp hι₂ hm₂).congr fun q' hq' => (e₂ q' hq').1).contDiffAt
      (hO₂.mem_nhds hO)).contDiffWithinAt
  · exact (((hpar.contDiffOn_zero.comp hι₁ hm₁).congr fun q' hq' => (e₁ q' hq').2).contDiffAt
      (hO₁.mem_nhds hO)).contDiffWithinAt
  · exact (((hab₂.contDiffOn_zero.comp hι₂ hm₂).congr fun q' hq' => (e₂ q' hq').2).contDiffAt
      (hO₂.mem_nhds hO)).contDiffWithinAt
  · rw [(e₁ q hO).1]
    exact hpar.sq_lead _ (hm₁ hO).1 _ (hm₁ hO).2 z
  · rw [(e₂ q hO).1]
    exact hab₂.sq_lead _ (hm₂ hO).1 _ (hm₂ hO).2 z

end IsJoinedPair

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- The values of a family over the triangle, as constant families with the point as parameter,
give coefficients. -/
theorem exists_isPuncturedCoeff_planeParameter (hij : i ≠ j) (hjl : j ≠ l)
    (F : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T)
    {x y v : SymmetricProductSpace D.Surface D.d} {ρ R : ℝ}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ R) :
    ∃ R', IsPuncturedCoeff ({0} : Finset ℝ) planeParameterSet ρ R'
      (triangleLead Φ fun c _ => F.1 (planeParameterPoint c))
      (triangleZero Φ fun c _ => F.1 (planeParameterPoint c)) := by
  have h0 : (0 : ℂ) ∈ puncturedTriangle :=
    ⟨mem_closedBall_self zero_le_one, by simp [Complex.ext_iff]⟩
  refine h.exists_isPuncturedCoeff_of_compact (J := fun c _ => F.1 (planeParameterPoint c))
    isOpen_planeParameterSet (fun x₀ => ?_) (fun c hc z _ q u => ?_) (L := 0)
    (isCompact_singleton (x := (0 : ℂ))) (singleton_subset_iff.2 h0)
    (fun _ _ _ => ⟨0, rfl, fun _ _ => rfl⟩) fun Tk hTk c hc z _ q hq => ?_
  · exact (contDiffOn_coefficients_family F.2.1 x₀).comp
      ((contDiff_planeParameterPoint.comp contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun q hq => ⟨planeParameterPoint_mem hq.1, hq.2.2⟩
  · exact (F.2.2.1 _ (planeParameterPoint_mem hc)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q u
  · exact Δ.exists_straightening hij hjl (F.2.2.1 _ (planeParameterPoint_mem hc)).1.2 hTk hq

end MultiAnalyticData

end FloerAnalysis

end

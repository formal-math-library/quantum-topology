/-
The coefficients glued at the middle vertex near turned glued coefficients.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerTurnedCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.GlueCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame

/-!
# Turned coefficients at the middle vertex are glued

The coefficients of the family glued at the middle vertex, turned twice and moved to the place
`2 T - log 2 / π` of the puncture, are glued coefficients of the disc and of the triangle turned
twice: above the deep level they are those of the triangle, and below it they are those of the
disc after a map that, once the level is deep, is with its derivative uniformly near the
translation.  All their bounds are independent of the level and of the neck.

## Main results

* `FarFloer.Signs.IsJoinedCorner.exists_corner_coefficients`: the coefficients and their bounds.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric MeasureTheory FloerAnalysis
open FloerAnalysis.Punctured
open GLUB (Coefficients)
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (cornerCoordinate)

noncomputable section

namespace FarFloer.Signs

section Derivatives

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Functions that agree on a closed ball have the same derivative in it. -/
theorem fderivWithin_closedBall_unique {f F : V → W} {f' F' : V →L[ℝ] W} {r : ℝ} (hr : 0 < r)
    {z : V} (hz : z ∈ closedBall (0 : V) r) (hf : HasFDerivWithinAt f f' (closedBall 0 r) z)
    (hF : HasFDerivWithinAt F F' (closedBall 0 r) z) (e : EqOn f F (closedBall 0 r)) : f' = F' :=
  (uniqueDiffOn_convex (convex_closedBall _ _)
    ((nonempty_ball.2 hr).mono ball_subset_interior_closedBall) z hz).eq hf
      (hF.congr e (e hz))

/-- Coefficients that are on the ball turned ones of bounded ones with the value scaled have
bounds made of theirs. -/
theorem turned_scaled_bounds {d : ℕ} {κ : ℂ} (hκ : ‖κ‖ ≤ 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) {A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b : (Fin d → ℂ) → Fin d → ℂ}
    (hd : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, DifferentiableAt ℝ A w ∧ DifferentiableAt ℝ b w)
    (hle : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, ‖A w‖ ≤ B ∧ ‖fderiv ℝ A w‖ ≤ B ∧ ‖b w‖ ≤ B ∧
      ‖fderiv ℝ b w‖ ≤ B ∧ ∀ w' ∈ closedBall (0 : Fin d → ℂ) r,
        ‖fderiv ℝ A w - fderiv ℝ A w'‖ ≤ B * ‖w - w'‖ ∧
          ‖fderiv ℝ b w - fderiv ℝ b w'‖ ≤ B * ‖w - w'‖)
    {a' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b' : (Fin d → ℂ) → Fin d → ℂ}
    {Da : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Db : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hda : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, HasFDerivWithinAt a' (Da w) (closedBall 0 r) w)
    (hdb : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, HasFDerivWithinAt b' (Db w) (closedBall 0 r) w)
    (ha : EqOn a' A (closedBall 0 r))
    (hb : EqOn b' (fun w => cornerFactor (A w) κ (s • b w)) (closedBall 0 r)) {z : Fin d → ℂ}
    (hz : z ∈ closedBall (0 : Fin d → ℂ) r) :
    (‖a' z‖ ≤ B ∧ ‖Da z‖ ≤ B ∧
        ‖Db z‖ ≤ 2 * B + 2 * (B * B + B * B + (B * (B + B * r) + B * B))) ∧
      ‖b' 0‖ ≤ 2 * (1 + B) * B ∧ ∀ z' ∈ closedBall (0 : Fin d → ℂ) r,
        ‖Da z - Da z'‖ ≤ B * ‖z - z'‖ ∧ ‖Db z - Db z'‖ ≤
          (2 * B + 2 * (B * B + B * B + (B * (B + B * r) + B * B))) * ‖z - z'‖ := by
  have hsc : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) {M : ℝ},
      ‖e‖ ≤ M → ‖s • e‖ ≤ M := fun e M he => by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans he
  have hv : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, ‖s • b w‖ ≤ B + B * r := fun w hw =>
    (hsc _ (hle w hw).2.2.1).trans (le_add_of_nonneg_right (mul_nonneg hB hr.le))
  have hDa : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, Da w = fderiv ℝ A w := fun w hw =>
    fderivWithin_closedBall_unique hr hw (hda w hw) (hd w hw).1.hasFDerivAt.hasFDerivWithinAt ha
  have hDb : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, Db w = κ.re • (s • fderiv ℝ b w) -
      κ.im • ((A w).comp (s • fderiv ℝ b w) + (fderiv ℝ A w).flip (s • b w)) := by
    intro w hw
    have hA' := (hd w hw).1.hasFDerivAt.hasFDerivWithinAt (s := closedBall (0 : Fin d → ℂ) r)
    have hb' := ((hd w hw).2.hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (0 : Fin d → ℂ) r)).const_smul s
    exact fderivWithin_closedBall_unique hr hw (hdb w hw)
      ((hb'.const_smul κ.re).sub ((hA'.clm_apply hb').const_smul κ.im))
      fun u hu => (hb hu).trans (by simp only [cornerFactor_apply]; rfl)
  obtain ⟨k₁, k₂, -, k₄, klip⟩ := hle z hz
  have hz0 := mem_closedBall_self (x := (0 : Fin d → ℂ)) hr.le
  refine ⟨⟨by rwa [ha hz], by rwa [hDa z hz], ?_⟩, ?_, fun z' hz' => ?_⟩
  · rw [hDb z hz]
    refine (norm_turned_le hκ k₁ k₂ (hsc _ k₄) (hv z hz)).trans ?_
    nlinarith [mul_nonneg hB hB]
  · obtain ⟨l₁, -, l₃, -, -⟩ := hle 0 hz0
    rw [hb hz0]
    refine ((cornerFactor (A 0) κ).le_opNorm _).trans (mul_le_mul ?_ (hsc _ l₃) (norm_nonneg _)
      (mul_nonneg zero_le_two (by linarith)))
    exact (norm_cornerFactor_le _ _).trans (mul_le_mul hκ (add_le_add le_rfl l₁)
      (add_nonneg zero_le_one (norm_nonneg _)) zero_le_two)
  · obtain ⟨l₁, l₂⟩ := klip z' hz'
    obtain ⟨-, k₂', -, k₄', -⟩ := hle z' hz'
    rw [hDa z hz, hDa z' hz', hDb z hz, hDb z' hz']
    refine ⟨l₁, norm_turned_sub_le hκ (norm_nonneg _) k₁ k₂' (hsc _ k₄') (hv z hz) ?_ l₁ ?_ ?_⟩
    · exact (convex_closedBall (0 : Fin d → ℂ) r).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hd w hw).1) (fun w hw => (hle w hw).2.1) hz' hz
    · exact le_of_eq_of_le (congrArg norm (smul_sub s _ _).symm) (hsc _ l₂)
    · refine le_of_eq_of_le (congrArg norm (smul_sub s _ _).symm) (hsc _ ?_)
      exact (convex_closedBall (0 : Fin d → ℂ) r).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hd w hw).2) (fun w hw => (hle w hw).2.2.2.1) hz' hz

/-- Coefficients that are on the ball scaled close ones are close, the terms of order zero by
their values at the zero section and the size of the value. -/
theorem scaled_close_bounds {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r δ e s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {f g f₀ g₀ : V → W} {F G F₀ G₀ : V → V}
    (hd : ∀ w ∈ closedBall (0 : V) r, (DifferentiableAt ℝ f₀ w ∧ DifferentiableAt ℝ F₀ w) ∧
      DifferentiableAt ℝ g₀ w ∧ DifferentiableAt ℝ G₀ w)
    (hclose : ∀ w ∈ closedBall (0 : V) r, ‖f₀ w - g₀ w‖ ≤ δ ∧
      ‖fderiv ℝ f₀ w - fderiv ℝ g₀ w‖ ≤ δ ∧ ‖fderiv ℝ F₀ w - fderiv ℝ G₀ w‖ ≤ δ)
    (hzero : ‖F₀ 0 - G₀ 0‖ ≤ e) (hf : EqOn f f₀ (closedBall 0 r))
    (hg : EqOn g g₀ (closedBall 0 r)) (hF : EqOn F (fun w => s • F₀ w) (closedBall 0 r))
    (hG : EqOn G (fun w => s • G₀ w) (closedBall 0 r)) {z : V} (hz : z ∈ closedBall (0 : V) r)
    {f' g' : V →L[ℝ] W} {F' G' : V →L[ℝ] V} (hf' : HasFDerivWithinAt f f' (closedBall 0 r) z)
    (hg' : HasFDerivWithinAt g g' (closedBall 0 r) z)
    (hF' : HasFDerivWithinAt F F' (closedBall 0 r) z)
    (hG' : HasFDerivWithinAt G G' (closedBall 0 r) z) :
    ‖f z - g z‖ ≤ δ ∧ ‖f' - g'‖ ≤ δ ∧ ‖F' - G'‖ ≤ δ ∧ ‖F z - G z‖ ≤ δ * ‖z‖ + e := by
  obtain ⟨k₁, k₂, k₃⟩ := hclose z hz
  obtain ⟨⟨d₁, d₂⟩, d₃, d₄⟩ := hd z hz
  rw [hf hz, hg hz, hF hz, hG hz,
    fderivWithin_closedBall_unique hr hz hf' d₁.hasFDerivAt.hasFDerivWithinAt hf,
    fderivWithin_closedBall_unique hr hz hg' d₃.hasFDerivAt.hasFDerivWithinAt hg,
    fderivWithin_closedBall_unique hr hz hF' (d₂.hasFDerivAt.hasFDerivWithinAt.const_smul s) hF,
    fderivWithin_closedBall_unique hr hz hG' (d₄.hasFDerivAt.hasFDerivWithinAt.const_smul s) hG,
    ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hs0]
  refine ⟨k₁, k₂, (mul_le_of_le_one_left (norm_nonneg _) hs1).trans k₃,
    (mul_le_of_le_one_left (norm_nonneg _) hs1).trans ?_⟩
  have hmv := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => F₀ w - G₀ w) (fun w hw =>
      ((hd w hw).1.2.hasFDerivAt.sub (hd w hw).2.2.hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => (hclose w hw).2.2) (mem_closedBall_self hr.le) hz
  rw [sub_zero] at hmv
  linarith [norm_le_norm_add_norm_sub' (F₀ z - G₀ z) (F₀ 0 - G₀ 0)]

end Derivatives

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- After a map whose value is late or early a disc family has no term of order zero at the zero
section. -/
theorem chartB_comp_zero_eq_zero {Tα Tβ : Set X} {x y : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {Θ : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ}
    (hΘ : DifferentiableAt ℝ Θ u) (hu : Θ u ∈ strip) (ht : R < |(Θ u).2|)
    (J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    GLUB.chartB (fun a => Φ (Θ a.1, a.2)) J (u, 0) = 0 := by
  have hm : (Θ u, (0 : Fin d → ℂ)) ∈ V :=
    h.subset_source ⟨hu, mem_ball_self h.radius_pos⟩
  have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Φ (Θ a.1, a.2)) (u, 0) :=
    MDifferentiableAt.comp (g := Φ) (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (Θ a.1, a.2)) (u, 0)
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
      ((hΘ.hasFDerivAt.comp ((u, (0 : Fin d → ℂ))) hasFDerivAt_fst).prodMk
        hasFDerivAt_snd).differentiableAt.mdifferentiableAt
  have hin : ∀ᶠ u' in 𝓝 u, (Θ u', (0 : Fin d → ℂ)) ∈ V :=
    (hΘ.continuousAt.prodMk continuousAt_const).preimage_mem_nhds (h.isOpen_source.mem_nhds hm)
  rcases lt_abs.1 ht with ht | ht
  · refine GLUB.chartB_eq_zero (y := y) hd ?_
    filter_upwards [hin, hΘ.continuousAt.snd.preimage_mem_nhds (Ioi_mem_nhds ht)] with u' h₁ h₂
    exact h.zero_pos _ h₁ h₂
  · refine GLUB.chartB_eq_zero (y := x) hd ?_
    filter_upwards [hin, hΘ.continuousAt.snd.preimage_mem_nhds
      (Iio_mem_nhds (show (Θ u).2 < -R by linarith))] with u' h₁ h₂
    exact h.zero_neg _ h₁ h₂

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y' y v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Jbc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- After a map of the strip the coefficients along a disc are differentiable in the value. -/
theorem differentiableAt_disc_comp {Tα Tβ : Set X} {x y : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    {Θ : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hΘ : HasFDerivAt Θ L u)
    (hu : Θ u ∈ strip) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : Fin d → ℂ} (hz : z ∈ ball 0 ρ) :
    DifferentiableAt ℝ
        (fun w => GLUB.chartA (fun a => Φ (Θ a.1, a.2)) (fun _ => Jbc s) (u, w)) z ∧
      DifferentiableAt ℝ
        (fun w => GLUB.chartB (fun a => Φ (Θ a.1, a.2)) (fun _ => Jbc s) (u, w)) z := by
  obtain ⟨a, b, ha, hb, hread⟩ := exists_readings_disc h hJ
  have hl := hread Θ u L s hΘ hu hs
  have hp : ((GLUB.clampTime (R + 1) (Θ u), s, L) : (ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) ∈
      strip ×ˢ Icc (0 : ℝ) 1 ×ˢ univ :=
    ⟨⟨(GLUB.clampTime_mem (by linarith [h.time_nonneg]) hu.1).1, mem_univ _⟩, hs, mem_univ _⟩
  have hn := isOpen_ball.mem_nhds hz
  refine ⟨?_, ?_⟩
  · refine DifferentiableAt.congr_of_eventuallyEq ?_
      (eventuallyEq_of_mem hn fun w hw => (hl w hw).1)
    exact ((ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw => ⟨hp, hw⟩).contDiffAt
      hn).differentiableAt (by simp)
  · refine DifferentiableAt.congr_of_eventuallyEq ?_
      (eventuallyEq_of_mem hn fun w hw => (hl w hw).2)
    exact ((hb.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw => ⟨hp, hw⟩).contDiffAt
      hn).differentiableAt (by simp)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R₀ T₀ B₀ : ℝ} {C : Bool → Finset ℝ}
  {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
  [∀ k, NormedSpace ℝ (G k)] {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {c₁ c₂ : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)}

/-- **The turned coefficients of the glued family are glued**, with one bound for all levels and
necks. -/
theorem IsJoinedCorner.exists_corner_coefficients
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    (hcoeff : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ x y' v Φ Ψ V W ρ R → ∃ R', IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hK : ∀ q ∈ FloerAnalysis.triangleStrip, (cornerCoord q).2 < -T₀ →
      K (trianglePoint q) = Jbc (cornerCoordinate q).1)
    (hC₁ : C false = ∅) (hC₂ : C true = {0}) (hrad : ∀ k, (P k).coeff.radius = r) (hr : r < ρ)
    (hR₀ : R + 1 < R₀)
    (ha₁ : ∀ q w, (P false).coeff.a q w =
      TR.chartLead Φ₂ (fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    (hb₁ : ∀ q w, (P false).coeff.b q w =
      scaledZero (C false) (TR.chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => Jbc) q (0, w))
    (hturn : IsTurnedCoeff c₂ c₁) (hc₁r : c₁.radius = r)
    (hc₁a : ∀ q w, c₁.a q w = triangleLead Φ₁ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hc₁b : ∀ q w, c₁.b q w =
      scaledZero {(0 : ℝ)} (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w))
    (hc₁0 : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), ‖c₁.b q 0‖ ≤ B₀)
    (haP : ∀ q w, (P true).coeff.a q w = c₂.a q w)
    (hbP : ∀ q w, (P true).coeff.b q w = c₂.b q w) :
    ∃ B, ∀ δ > 0, ∃ N₁ : ℝ, ∀ N ≥ N₁, ∀ᶠ T in atTop,
      ∀ _hN : IsLongNeck C (T - Real.log 2 / (2 * π)),
      ∃ (c c' : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ))
        (cg : Coefficients (puncturedMeasure (gluePunctures C (T - Real.log 2 / (2 * π)))) p
          (Fin d → ℂ)),
        (c.radius = r ∧ c.bound ≤ B ∧
          (∀ q w, c.a q w = triangleLead (glueCornerChart N T g Φ₁ Φ₂)
            (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
          ∀ q w, c.b q w = scaledZero {(0 : ℝ)} (triangleZero (glueCornerChart N T g Φ₁ Φ₂)
            fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w)) ∧
        (IsTurnedCoeff c' c ∧ c'.bound ≤ B) ∧
        (cg.radius = c'.radius ∧ ∀ q,
          cg.a q = c'.a (moveTime (2 * (T - Real.log 2 / (2 * π))) q) ∧
          cg.b q = c'.b (moveTime (2 * (T - Real.log 2 / (2 * π))) q) ∧
          cg.Da q = c'.Da (moveTime (2 * (T - Real.log 2 / (2 * π))) q) ∧
          cg.Db q = c'.Db (moveTime (2 * (T - Real.log 2 / (2 * π))) q)) ∧
        IsGluedCoefficients P cg R₀ B δ := by
  have hR := h.fst.time_nonneg
  have hr0 : 0 < r := hc₁r ▸ c₁.radius_pos
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_bound_disc h.snd hJ hr
  set Bc := max (max c₁.bound B₂)
    (2 * B₂ + 2 * (B₂ * B₂ + B₂ * B₂ + (B₂ * (B₂ + B₂ * r) + B₂ * B₂))) with hBc
  set Bz := max (max Bc B₀) (2 * (1 + B₂) * B₂)
  obtain ⟨B', hB'⟩ := exists_turned_coefficients (d := d) (p := p) Bz r
  obtain ⟨B'', hB''⟩ := exists_turned_coefficients (d := d) (p := p) B' r
  refine ⟨max Bz B'', fun δ hδ => ?_⟩
  obtain ⟨η, hη, hmod⟩ := exists_modulus_disc h.snd hJ hr (half_pos hδ)
  obtain ⟨L, hL1, hdeep⟩ := exists_deep_map (lt_min hη one_pos)
  obtain ⟨L', hL'1, hshift⟩ := exists_level_cornerShift_fst_le hη
  refine ⟨L + L' + R + |T₀| + 1, fun N hN => ?_⟩
  have hT₀ := le_abs_self T₀
  have hT₀' := abs_nonneg T₀
  have hRN : R < N := by linarith
  filter_upwards [eventually_gt_atTop (2 * (N + 2) + 2 * R₀ + Real.log 2 / (2 * π)),
    eventually_gt_atTop (N + R + 2)] with T hT₁ hT₂ hLN
  set T₂ := T - Real.log 2 / (2 * π) with hT₂d
  set τ := 2 * T₂ with hτd
  have hτ : τ = 2 * T - Real.log 2 / π := by rw [hτd, hT₂d]; ring
  have hNT : N + 2 + R ≤ 2 * T := by linarith
  obtain ⟨Θ, hΘd, hΘ⟩ := hdeep N T
  have hint : ∀ a ∈ interior strip, a ∈ FloerAnalysis.triangleStrip := fun a ha =>
    ⟨interior_subset ha, fun e => by
      rw [show a = 0 from e, mem_interior_strip_iff] at ha
      simp [complexStrip] at ha⟩
  -- the glued coefficients
  obtain ⟨R', hR'⟩ := hcoeff _ _ _ _ _ _ (h.isTriangleChart_glue hRN hNT)
  obtain ⟨c₀, hc₀r, hc₀a, hc₀b, -, -⟩ :=
    exists_coefficients p hR' (c := (0 : EuclideanSpace ℝ (Fin 0))) (mem_univ _) hr0 hr
  -- the outer points
  have houter : ∀ q ∈ interior strip, -(N + 1) < (cornerCoord q).2 →
      ∀ z ∈ closedBall (0 : Fin d → ℂ) r, c₀.a q z = c₁.a q z ∧ c₀.b q z = c₁.b q z := by
    intro q hq hlev z hz
    obtain ⟨e₁, e₂⟩ := h.triangle_coefficients_outer (K := K) hRN hNT (hint q hq) (a := (0, z))
      (closedBall_subset_ball hr hz) hlev
    exact ⟨by rw [hc₀a, hc₁a, e₁], by rw [hc₀b, hc₁b]; simp only [scaledZero, e₂]⟩
  -- the deep points
  set A := fun (σ : ℝ) (u : ℝ × ℝ) (w : Fin d → ℂ) =>
    GLUB.chartA (fun a => Φ₂ (Θ a.1, a.2)) (fun _ => Jbc σ) (u, w) with hAd
  set b := fun (σ : ℝ) (u : ℝ × ℝ) (w : Fin d → ℂ) =>
    GLUB.chartB (fun a => Φ₂ (Θ a.1, a.2)) (fun _ => Jbc σ) (u, w) with hbd
  have hpoint : ∀ q ∈ interior strip, (cornerCoord q).2 ≤ -(N + 1) → ∃ D σ,
      HasFDerivAt Θ D (cornerCoord q) ∧ Θ (cornerCoord q) ∈ strip ∧
      ‖Θ (cornerCoord q) - (cornerCoord q + (0, τ))‖ ≤ min η 1 ∧
      ‖D - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ min η 1 ∧ ‖D‖ ≤ 2 ∧
      cornerCoord q + (0, τ) ∈ strip ∧ σ ∈ Icc (0 : ℝ) 1 ∧ |σ - (cornerCoord q).1| ≤ η ∧
      ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ u, A σ (cornerCoord q) z (A σ (cornerCoord q) z u) = -u) ∧
        (c₀.a q z = A σ (cornerCoord q) z ∧ c₀.b q z = cornerFactor (A σ (cornerCoord q) z)
          (turnFactor q) (scale {(0 : ℝ)} (cornerCoord q) • b σ (cornerCoord q) z)) ∧
        (R < (cornerCoord q).2 + τ →
          c₁.a q z = GLUB.chartA Φ₂ (fun _ => Jbc σ) (cornerCoord q + (0, τ), z) ∧
          c₁.b q z = cornerFactor (GLUB.chartA Φ₂ (fun _ => Jbc σ) (cornerCoord q + (0, τ), z))
            (turnFactor q) (scale {(0 : ℝ)} (cornerCoord q) •
              GLUB.chartB Φ₂ (fun _ => Jbc σ) (cornerCoord q + (0, τ), z))) := by
    intro q hq hlev
    have hy : (cornerCoord q).1 ∈ Icc (0 : ℝ) 1 :=
      (interior_subset (turn_mem_interior hq)).1
    obtain ⟨D, hD, hd₁, hd₂⟩ := hΘ (cornerCoord q) (by linarith)
    rw [← hτ] at hd₁
    have hKq : K (trianglePoint q) = Jbc (cornerCoordinate q).1 := hK q (hint q hq) (by linarith)
    have h1 : (cornerCoord q).2 < -1 := by linarith
    have hσ : (cornerCoordinate q).1 ∈ Icc (0 : ℝ) 1 := (cornerCoordinate_mem (hint q hq)
      (cornerZone_subset le_rfl (show q ∈ cornerZone 1 from ⟨hint q hq, h1⟩)).1).1.1
    have hσy : |(cornerCoordinate q).1 - (cornerCoord q).1| ≤ η := by
      rw [cornerCoordinate_eq_add_cornerShift (hint q hq) h1, Prod.fst_add, add_sub_cancel_left]
      exact hshift q (by linarith)
    have hall := fun (z : Fin d → ℂ) (hz : z ∈ ball (0 : Fin d → ℂ) ρ) =>
      h.deep_turned_coefficients (K := K) (Jbc := Jbc) (fun s hs => hJ.1 s hs) hRN hNT hq
        (by linarith) h1 hσ hKq hz hD
        fun a ha => hΘd g a (hint a ha) (h.eq_coordinate (hint a ha))
    have hmem : Θ (cornerCoord q) ∈ strip := (hall 0 (mem_ball_self h.fst.radius_pos)).1.1
    have hD2 : ‖D‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' D (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ × ℝ), min_le_right η 1]
    refine ⟨D, _, hD, hmem, hd₁, hd₂, hD2, ⟨by simpa using hy, mem_univ _⟩, hσ, hσy,
      fun z hz => ?_⟩
    obtain ⟨⟨-, e₁, e₂⟩, e₃⟩ := hall z (closedBall_subset_ball hr hz)
    refine ⟨fun u => ?_, ⟨by rw [hc₀a, e₁], by rw [hc₀b, e₂]⟩, fun hlate => ?_⟩
    · have hsq := hR'.sq_lead q
        (by rw [puncturedStrip_zero]; exact hint q hq) (0, z)
        ⟨mem_univ _, closedBall_subset_ball hr hz⟩ u
      rw [e₁] at hsq
      exact hsq
    · obtain ⟨f₁, f₂⟩ := e₃ τ hlate
      exact ⟨by rw [hc₁a, f₁], by rw [hc₁b, f₂]⟩
  -- the bound of the glued coefficients
  have hcb : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
      (‖c₀.a q z‖ ≤ Bc ∧ ‖c₀.Da q z‖ ≤ Bc ∧ ‖c₀.Db q z‖ ≤ Bc) ∧
      ‖c₀.b q 0‖ ≤ Bz ∧ ∀ z' ∈ closedBall (0 : Fin d → ℂ) r,
        ‖c₀.Da q z - c₀.Da q z'‖ ≤ Bc * ‖z - z'‖ ∧
          ‖c₀.Db q z - c₀.Db q z'‖ ≤ Bc * ‖z - z'‖ := by
    filter_upwards [ae_mem_interior {0}, c₀.ae_hasFDeriv_a, c₀.ae_hasFDeriv_b,
      c₁.ae_hasFDeriv_a, c₁.ae_hasFDeriv_b, c₁.ae_bound, c₁.ae_lipschitz, hc₁0]
      with q hq da db da₁ db₁ hb₁' hl₁ h0 z hz
    rw [hc₀r] at da db
    rw [hc₁r] at da₁ db₁ hb₁' hl₁
    have hk₁ : c₁.bound ≤ Bc := (le_max_left _ _).trans (le_max_left _ _)
    by_cases hlev : -(N + 1) < (cornerCoord q).2
    · have e := houter q hq hlev
      have hDa : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, c₀.Da q w = c₁.Da q w := fun w hw =>
        fderivWithin_closedBall_unique hr0 hw (da w hw) (da₁ w hw) fun u hu => (e u hu).1
      have hDb : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, c₀.Db q w = c₁.Db q w := fun w hw =>
        fderivWithin_closedBall_unique hr0 hw (db w hw) (db₁ w hw) fun u hu => (e u hu).2
      refine ⟨?_, ?_, fun z' hz' => ?_⟩
      · rw [(e z hz).1, hDa z hz, hDb z hz]
        obtain ⟨k₁, k₂, k₃⟩ := hb₁' z hz
        exact ⟨k₁.trans hk₁, k₂.trans hk₁, k₃.trans hk₁⟩
      · rw [(e 0 (mem_closedBall_self hr0.le)).2]
        exact h0.trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hDa z hz, hDa z' hz', hDb z hz, hDb z' hz']
        obtain ⟨k₁, k₂⟩ := hl₁ z hz z' hz'
        exact ⟨k₁.trans (mul_le_mul_of_nonneg_right hk₁ (norm_nonneg _)),
          k₂.trans (mul_le_mul_of_nonneg_right hk₁ (norm_nonneg _))⟩
    obtain ⟨D, σ, hD, hmem, -, -, hD2, -, hσ, -, hall⟩ := hpoint q hq (not_lt.1 hlev)
    have hkey := turned_scaled_bounds (norm_turnFactor_le hq).1 (scale_spec {0} _).1.le
      (scale_spec {0} (cornerCoord q)).2.1 hB₂0 hr0
      (fun w hw => differentiableAt_disc_comp h.snd hJ hD hmem hσ (closedBall_subset_ball hr hw))
      (hB₂ Θ _ D σ hD hmem hσ hD2) da db (fun w hw => (hall w hw).2.1.1)
      (fun w hw => (hall w hw).2.1.2) hz
    have hk₂ : B₂ ≤ Bc := (le_max_right _ _).trans (le_max_left _ _)
    obtain ⟨⟨k₁, k₂, k₃⟩, k₀, klip⟩ := hkey
    refine ⟨⟨k₁.trans hk₂, k₂.trans hk₂, k₃.trans (le_max_right _ _)⟩,
      k₀.trans (le_max_right _ _), fun z' hz' => ?_⟩
    exact ⟨(klip z' hz').1.trans (mul_le_mul_of_nonneg_right hk₂ (norm_nonneg _)),
      (klip z' hz').2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  have hBz : Bc ≤ Bz := (le_max_left _ _).trans (le_max_left _ _)
  let c : Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ) :=
    { c₀ with
      bound := Bc
      bound_nonneg := hB₂0.trans ((le_max_right _ _).trans (le_max_left _ _))
      ae_bound := hcb.mono fun q hq z hz => (hq z (hc₀r ▸ hz)).1
      ae_lipschitz := hcb.mono fun q hq z hz z' hz' =>
        (hq z (hc₀r ▸ hz)).2.2 z' (hc₀r ▸ hz') }
  have hsq : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ),
      ∀ z ∈ closedBall (0 : Fin d → ℂ) c.radius, ∀ u, c.a q z (c.a q z u) = -u := by
    filter_upwards [ae_mem_puncturedStrip {0}] with q hq z hz u
    show c₀.a q z (c₀.a q z u) = -u
    rw [hc₀a]
    exact hR'.sq_lead q hq (0, z)
      ⟨mem_univ _, closedBall_subset_ball hr (show z ∈ closedBall (0 : Fin d → ℂ) r from
        hc₀r ▸ hz)⟩ u
  obtain ⟨cm, hcm, hcmB, hcm0⟩ := hB' c hBz hc₀r
    (hcb.mono fun q hq => (hq 0 (mem_closedBall_self hr0.le)).2.1) hsq
  have hsqm : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ),
      ∀ z ∈ closedBall (0 : Fin d → ℂ) cm.radius, ∀ u, cm.a q z (cm.a q z u) = -u := by
    filter_upwards [hcm.ae_eq, ae_turn hcm.ae_sq] with q he hq z hz u
    rw [hcm.radius] at hz
    rw [(he z hz).1]
    exact hq z hz u
  obtain ⟨c', hc', hc'B, -⟩ := hB'' cm hcmB (hcm.radius.trans hc₀r) hcm0 hsqm
  have htwice : IsTurnedCoeff c' c := isTurnedCoeff_of_twice hcm hc'
  have hc'r : c'.radius = r := hc'.radius.trans (hcm.radius.trans hc₀r)
  have himg : gluePunctures C T₂ = ({0} : Finset ℝ).image (· + τ) := by
    rw [← hC₂]
    exact gluePunctures_eq_image (T := T₂) (j := true) hC₁
  obtain ⟨cg, hcgr, hcgB, hcg⟩ := exists_translated_coefficients himg c'
  refine ⟨c, c', cg, ⟨hc₀r, hBz.trans (le_max_left _ _), fun q w => hc₀a q w,
    fun q w => hc₀b q w⟩, ⟨htwice, hc'B.trans (le_max_right _ _)⟩, ⟨hcgr, fun q => hcg q⟩,
    fun k => by rw [hcgr, hc'r, hrad], by rw [hcgB]; exact hc'B.trans (le_max_right _ _),
    fun k => ?_⟩
  -- the coefficients on the side of each piece
  filter_upwards [ae_mem_puncturedStrip (gluePunctures C T₂),
    ae_moveTime (ae_turned_back htwice) (gluePunctures C T₂) τ,
    ae_moveTime (ae_turned_back hturn) (gluePunctures C T₂) τ,
    ae_moveTime c'.ae_hasFDeriv_a (gluePunctures C T₂) τ,
    ae_moveTime c'.ae_hasFDeriv_b (gluePunctures C T₂) τ,
    ae_moveTime (P k).coeff.ae_hasFDeriv_a (gluePunctures C T₂) (glueShift T₂ k),
    ae_moveTime (P k).coeff.ae_hasFDeriv_b (gluePunctures C T₂) (glueShift T₂ k)]
    with q hqs hback hback₂ da db dPa dPb hside z hz
  rw [hrad] at hz dPa dPb
  rw [hc'r] at da db
  rw [(hcg q).1, (hcg q).2.1, (hcg q).2.2.1, (hcg q).2.2.2]
  set u := moveTime τ q with hu
  obtain ⟨hx, hxu, hbk⟩ := hback
  obtain ⟨-, -, hbk₂⟩ := hback₂
  rw [show c.radius = r from hc₀r] at hbk
  rw [hc₁r] at hbk₂
  set x' := cornerCoord (cornerCoord u)
  have hu2 : u.2 = q.2 - τ := rfl
  by_cases hlev : -(N + 1) < u.2
  · cases k
    · simp only [neckSide, cond_false, mem_Iic] at hside
      exfalso
      linarith
    have hout := houter x' hx (by rw [hxu]; exact hlev)
    have hone : scaleRatio (C true) (gluePunctures C T₂) (glueShift T₂ true) q = 1 :=
      scaleRatio_translate (gluePunctures_eq_image (T := T₂) (j := true) hC₁) q
    have hmv : moveTime (glueShift T₂ true) q = u := by simp [hu, hτd, glueShift]
    rw [hmv] at dPa dPb
    rw [hmv, hone]
    simp only [one_smul]
    have ea : EqOn (c'.a u) ((P true).coeff.a u) (closedBall 0 r) := fun w hw => by
      rw [haP, (hbk w hw).2.1, (hbk₂ w hw).2.1]
      exact (hout w hw).1
    have eb : EqOn (c'.b u) ((P true).coeff.b u) (closedBall 0 r) := fun w hw => by
      rw [hbP, (hbk w hw).2.2, (hbk₂ w hw).2.2]
      show cornerFactor (c₀.a x' w) _ (c₀.b x' w) = _
      rw [(hout w hw).1, (hout w hw).2]
    rw [ea hz, eb hz, fderivWithin_closedBall_unique hr0 hz (da z hz) (dPa z hz) ea,
      fderivWithin_closedBall_unique hr0 hz (db z hz) (dPb z hz) eb]
    simp only [sub_self]
    refine ⟨le_of_eq_of_le norm_zero hδ.le, le_of_eq_of_le ContinuousLinearMap.opNorm_zero hδ.le,
      le_of_eq_of_le ContinuousLinearMap.opNorm_zero hδ.le,
      le_of_eq_of_le norm_zero (mul_nonneg hδ.le (add_nonneg (norm_nonneg _) ?_))⟩
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨D, σ, hD, hmem, hd₁, hd₂, hD2, hqm, hσ, hσy, hall⟩ :=
    hpoint x' hx (by rw [hxu]; exact not_lt.1 hlev)
  rw [hxu] at hD hmem hd₁ hqm hσy hall
  set s := scale {(0 : ℝ)} u with hs
  have hs0 : 0 ≤ s := (scale_spec {0} u).1.le
  have hs1 : s ≤ 1 := (scale_spec {0} u).2.1
  have hq' : u + (0, τ) = q := by ext <;> simp [hu, moveTime]
  rw [hq'] at hd₁ hqm hall
  rw [show u.1 = q.1 by rw [← hq']; simp] at hσy
  have hdiff := fun (w : Fin d → ℂ) (hw : w ∈ closedBall (0 : Fin d → ℂ) r) =>
    differentiableAt_disc_comp h.snd hJ hD hmem hσ (closedBall_subset_ball hr hw)
  have hne : turnFactor x' ≠ 0 := fun e => by
    have := (norm_turnFactor_le hx).2
    rw [e, norm_zero] at this
    norm_num at this
  have ea : EqOn (c'.a u) (A σ u) (closedBall 0 r) := fun w hw =>
    (hbk w hw).2.1.trans (hall w hw).2.1.1
  have eb : EqOn (c'.b u) (fun w => s • b σ u w) (closedBall 0 r) := fun w hw => by
    obtain ⟨hsqA, ⟨e₁, e₂⟩, -⟩ := hall w hw
    rw [(hbk w hw).2.2]
    show cornerFactor (c₀.a x' w) _ (c₀.b x' w) = _
    rw [e₁, e₂, cornerFactor_cornerFactor hsqA, inv_mul_cancel₀ hne, cornerFactor_apply]
    simp
  -- the piece read at the same point
  obtain ⟨σ', hσ', hσq, hP, hcore⟩ : ∃ σ' ∈ Icc (0 : ℝ) 1, |σ' - q.1| ≤ η ∧
      (∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      (P k).coeff.a (moveTime (glueShift T₂ k) q) w = GLUB.chartA Φ₂ (fun _ => Jbc σ') (q, w) ∧
      scaleRatio (C k) (gluePunctures C T₂) (glueShift T₂ k) q •
          (P k).coeff.b (moveTime (glueShift T₂ k) q) w =
        s • GLUB.chartB Φ₂ (fun _ => Jbc σ') (q, w)) ∧
      (R + 1 < |q.2| ∨
        (1 : ℝ) ≤ (core (C k) R₀).indicator 1 (moveTime (glueShift T₂ k) q)) := by
    cases k
    · have hmv : moveTime (glueShift T₂ false) q = q := by simp [moveTime, glueShift]
      have hsc : scaleRatio (C false) (gluePunctures C T₂) (glueShift T₂ false) q *
          scale (C false) q = s := by
        rw [scaleRatio, hmv, mul_assoc, mul_comm (unscale _ _), (scale_spec _ _).2.2, mul_one,
          hs, scale, scale, unscale_translate himg]
      rw [hmv]
      refine ⟨q.1, hqm.1, by simpa using hη.le, fun w hw => ⟨by rw [ha₁]; rfl, ?_⟩, ?_⟩
      · rw [hb₁]
        show _ • (scale (C false) q • _) = _
        rw [smul_smul, hsc]
        rfl
      · rcases le_or_gt |q.2| R₀ with hle | hlt
        · refine Or.inr ?_
          rw [indicator_of_mem]
          · simp
          · exact ⟨⟨hqs.1.1, abs_le.1 hle⟩, fun c hc => by simp [hC₁] at hc⟩
        · exact Or.inl (by linarith)
    · simp only [neckSide, cond_true, mem_Ici] at hside
      have hlate : R + 1 < q.2 := by linarith
      have hone : scaleRatio (C true) (gluePunctures C T₂) (glueShift T₂ true) q = 1 :=
        scaleRatio_translate (gluePunctures_eq_image (T := T₂) (j := true) hC₁) q
      have hmv : moveTime (glueShift T₂ true) q = u := by simp [hu, hτd, glueShift]
      rw [hmv, hone]
      refine ⟨σ, hσ, hσy, fun w hw => ?_, Or.inl (hlate.trans_le (le_abs_self _))⟩
      obtain ⟨e₁, e₂⟩ := (hall w hw).2.2 (by
        rw [show u.2 + τ = q.2 by rw [hu2]; ring]
        linarith)
      have hsq₀ := (hbk₂ w hw).1
      rw [e₁] at hsq₀
      rw [one_smul, haP, hbP, (hbk₂ w hw).2.1, (hbk₂ w hw).2.2, e₁, e₂,
        cornerFactor_cornerFactor hsq₀, inv_mul_cancel₀ hne, cornerFactor_apply]
      simp
  have hclose : ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      ‖A σ u w - GLUB.chartA Φ₂ (fun _ => Jbc σ') (q, w)‖ ≤ δ ∧
      ‖fderiv ℝ (A σ u) w - fderiv ℝ (fun w => GLUB.chartA Φ₂ (fun _ => Jbc σ') (q, w)) w‖ ≤ δ ∧
      ‖b σ u w - GLUB.chartB Φ₂ (fun _ => Jbc σ') (q, w)‖ ≤ δ ∧
      ‖fderiv ℝ (b σ u) w - fderiv ℝ (fun w => GLUB.chartB Φ₂ (fun _ => Jbc σ') (q, w)) w‖ ≤ δ := by
    intro w hw
    obtain ⟨k₁, k₂, k₃, k₄⟩ := hmod Θ u q D σ hD hmem hqm hσ hσy
      (hd₁.trans (min_le_left _ _)) (hd₂.trans (min_le_left _ _)) w hw
    obtain ⟨l₁, l₂, l₃, l₄⟩ := hmod id q q (ContinuousLinearMap.id ℝ (ℝ × ℝ)) σ' (hasFDerivAt_id q)
      hqm hqm hσ' hσq (by simpa using hη.le) (by simpa using hη.le) w hw
    have htri : ∀ {E : Type} [SeminormedAddCommGroup E] (a b c : E),
        ‖a - b‖ ≤ δ / 2 → ‖c - b‖ ≤ δ / 2 → ‖a - c‖ ≤ δ := fun a b c h₁ h₂ =>
      ((norm_sub_le_norm_sub_add_norm_sub a b c).trans
        (add_le_add h₁ ((norm_sub_rev b c).trans_le h₂))).trans_eq (add_halves δ)
    exact ⟨htri _ _ _ k₁ l₁,
      htri (E := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) _ _ _ k₂ l₂,
      htri _ _ _ k₃ l₃, htri (E := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) _ _ _ k₄ l₄⟩
  have href : ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      DifferentiableAt ℝ (fun w => GLUB.chartA Φ₂ (fun _ => Jbc σ') (q, w)) w ∧
      DifferentiableAt ℝ (fun w => GLUB.chartB Φ₂ (fun _ => Jbc σ') (q, w)) w := fun w hw =>
    differentiableAt_disc_comp h.snd hJ (hasFDerivAt_id q) hqm hσ'
      (closedBall_subset_ball hr hw)
  have hz0 := mem_closedBall_self (x := (0 : Fin d → ℂ)) hr0.le
  have hzero : ‖b σ u 0 - GLUB.chartB Φ₂ (fun _ => Jbc σ') (q, 0)‖ ≤
      δ * (core (C k) R₀).indicator 1 (moveTime (glueShift T₂ k) q) := by
    rcases hcore with hc | hc
    · have hd' : |(Θ u).2 - q.2| ≤ 1 := by
        have := (norm_snd_le (Θ u - q)).trans (hd₁.trans (min_le_right _ _))
        rwa [Real.norm_eq_abs, Prod.snd_sub] at this
      have hlate : R < |(Θ u).2| := by
        have := abs_sub_abs_le_abs_sub q.2 (Θ u).2
        rw [abs_sub_comm] at this
        linarith
      have e₁ : b σ u 0 = 0 :=
        chartB_comp_zero_eq_zero h.snd hD.differentiableAt hmem hlate _
      have e₂ : GLUB.chartB Φ₂ (fun _ => Jbc σ') (q, 0) = 0 :=
        chartB_comp_zero_eq_zero (Θ := id) h.snd differentiableAt_id hqm (by
          show R < |q.2|
          linarith) _
      rw [e₁, e₂, sub_self, norm_zero]
      exact mul_nonneg hδ.le (indicator_nonneg (fun _ _ => zero_le_one) _)
    · exact (hclose 0 hz0).2.2.1.trans (le_mul_of_one_le_right hδ.le hc)
  rw [mul_add]
  exact scaled_close_bounds hr0 hs0 hs1 (fun w hw => ⟨hdiff w hw, href w hw⟩)
    (fun w hw => ⟨(hclose w hw).1, (hclose w hw).2.1, (hclose w hw).2.2.2⟩) hzero ea
    (fun w hw => (hP w hw).1) eb (fun w hw => (hP w hw).2) hz (da z hz) (dPa z hz) (db z hz)
    ((dPb z hz).const_smul (scaleRatio (C k) (gluePunctures C T₂) (glueShift T₂ k) q))

end FarFloer.Signs

end

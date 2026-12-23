/-
Primitives near infinity of the symplectic forms of the resolved conifold.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Lemmas.BareCurves.EndTorus
import Canon.Lemmas.BareCurves.Primitive
import Canon.Lemmas.BareCurves.PrimitiveNear
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# Primitives near infinity

Near infinity the resolved conifold looks, at the scale of the distance, like a compact part of a
cone, and so do the Lagrangians of knots.  So the symplectic forms have there primitives that vanish
on the Lagrangian, with bounds that do not depend on the point.

## Main definitions and results

* `BareCurves.IsConicalOn η S`: families of two-forms with uniform bounds near infinity.
* `BareCurves.exists_forall_hasPrimitiveNear_end`: the primitives, for deformations.
* `BareCurves.exists_forall_hasPrimitiveNear_conifold`: the case of one Kähler form.
-/

open ConifoldTransition Manifold Metric Set SkeinCount Topology
open Supplements (IsTorusDeformation)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The two-forms `η s`, for `s` in `S`, are **conical near infinity**: there they are closed, and
at the scale of the distance they and their first derivatives are bounded, with the same
constants. -/
def IsConicalOn (η : ℝ → Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (S : Set ℝ) : Prop :=
  ∃ r > 0, ∃ B R, 0 < R ∧ ∀ s ∈ S, ∀ x ∈ resolvedConifold, R ≤ ‖x.2‖ → ∀ W ∈ ball x.2 (r * ‖x.2‖),
    ContDiffAt ℝ ∞ (endForm (η s)) W ∧ _root_.extDeriv (endForm (η s)) W = 0 ∧
      ‖endForm (η s) W‖ ≤ B ∧ ‖fderiv ℝ (endForm (η s)) W‖ * ‖x.2‖ ≤ B

variable {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

/-- The form near infinity at another scale. -/
theorem endForm_scale {r B : ℝ} {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : 0 < ‖x.2‖)
    (h : ∀ W ∈ Metric.ball x.2 (r * ‖x.2‖), ContDiffAt ℝ ∞ (endForm β) W ∧
      _root_.extDeriv (endForm β) W = 0 ∧ ‖endForm β W‖ ≤ B ∧
        ‖fderiv ℝ (endForm β) W‖ * ‖x.2‖ ≤ B) {W : Fin 2 → Fin 2 → ℂ}
    (hW : W ∈ ball (‖x.2‖⁻¹ • x.2) r) :
    ContDiffAt ℝ ∞ (fun W => endForm β (‖x.2‖ • W)) W ∧
      _root_.extDeriv (fun W => endForm β (‖x.2‖ • W)) W = 0 ∧ ‖endForm β (‖x.2‖ • W)‖ ≤ B ∧
        ‖fderiv ℝ (fun W => endForm β (‖x.2‖ • W)) W‖ ≤ B := by
  obtain ⟨h1, h2, h3, h4⟩ := h (‖x.2‖ • W) (by
    rw [mem_ball_iff_norm] at hW ⊢
    have h5 : ‖x.2‖ • W - x.2 = ‖x.2‖ • (W - ‖x.2‖⁻¹ • x.2) := by
      rw [smul_sub, smul_inv_smul₀ hx.ne']
    rw [h5, norm_smul, norm_norm, mul_comm]
    gcongr)
  have h5 : fderiv ℝ (fun W => endForm β (‖x.2‖ • W)) W =
      ‖x.2‖ • fderiv ℝ (endForm β) (‖x.2‖ • W) := fderiv_comp_smul _
  refine ⟨h1.comp W (contDiffAt_id.const_smul ‖x.2‖), ?_, h3, ?_⟩
  · rw [_root_.extDeriv, h5, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_smul]
    exact (congrArg _ h2).trans (smul_zero _)
  · rw [h5]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rwa [norm_norm, mul_comm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {e : ℝ → X → Coord} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- **Primitives near infinity**, at the scale of the distance, for a deformation of Lagrangians of
knots together with the forms. -/
theorem exists_forall_hasPrimitiveNear_end {η : ℝ → Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
    {F : ℝ → ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s))
    (he : ∀ s, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e s) ∧ range (e s) = resolvedConifold)
    (hσ : ∀ s x v w, (σ s).toFun x ![v, w] = η s (e s x)
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) (e s) x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) (e s) x w])
    {j : thickening Homfly.Annulus.region → X}
    (hj : ∀ s x, conifoldMap (F s 1 x) = e s (j (torusPoint x))) {s₀ s₁ : ℝ}
    (hη : IsConicalOn η (Icc s₀ s₁)) : ∃ c > 0, ∃ C R, 0 < R ∧ ∀ s ∈ Icc s₀ s₁, ∀ x, R ≤ ‖e s x‖ →
      HasPrimitiveNear (σ s) (range j) (e s) C (c * ‖e s x‖) x := by
  obtain ⟨r₁, hr₁, B₁, R₁, hR₁, hF⟩ := hη
  obtain ⟨B₂, hP⟩ := exists_forall_parametrization hF' h hj s₀ s₁
  obtain ⟨r, hr, r', hr', C, hC⟩ :=
    exists_primitive_eq_zero (Fin 2 → Fin 2 → ℂ) 3 (max B₁ B₂) hr₁
  obtain ⟨ρ, hρ, _, _, D, hD⟩ :=
    exists_primitive_eq_zero (Fin 2 → Fin 2 → ℂ) 0 (max B₁ 0) hr₁
  obtain ⟨c, hc, R₂, hR₂, hG⟩ := hP (min r' 1) (lt_min hr' one_pos)
  obtain ⟨δ, hδ, hδr, hδc, hδρ, hδ1⟩ : ∃ δ > 0, δ ≤ r / 8 ∧ δ ≤ c / 4 ∧ δ ≤ ρ / 2 ∧ δ ≤ 1 / 2 :=
    ⟨min (min (r / 8) (c / 4)) (min (ρ / 2) (1 / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, hδ, max (max C D) 0, max 2 (2 * max R₁ R₂), by positivity, fun s hs x hx => ?_⟩
  have hC0 : 0 ≤ max (max C D) 0 := le_max_right _ _
  have hCC : C ≤ max (max C D) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hDC : D ≤ max (max C D) 0 := (le_max_right _ _).trans (le_max_left _ _)
  have hm (y : X) : e s y ∈ resolvedConifold := (he s).2.le (mem_range_self y)
  obtain ⟨hx2, hxR⟩ := max_le_iff.1 hx
  -- the norm is that of the matrix
  have hxn : ‖e s x‖ = ‖(e s x).2‖ := by
    have h1 := norm_fst_le_one (hm x)
    rcases max_cases ‖(e s x).1‖ ‖(e s x).2‖ with h | h
    · have h2 : ‖e s x‖ = ‖(e s x).1‖ := h.1
      linarith
    · exact h.1
  have hT : ‖ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.norm_snd_le ..
  -- the form in the scaled coordinates
  have hσ' {t : ℝ} (ht : 0 < t) {κ : (Fin 2 → Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ} {y : X}
      (hy : (e s y).2 ≠ 0) (h : ∀ v v', endForm (η s) (t • t⁻¹ • (e s y).2) ![v, v'] =
        fderiv ℝ κ (t⁻¹ • (e s y).2) v v' - fderiv ℝ κ (t⁻¹ • (e s y).2) v' v)
      (v v' : TangentSpace 𝓘(ℝ, E) y) : (σ s).toFun y ![v, v'] =
      fderiv ℝ κ (t⁻¹ • (e s y).2)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (e s) y v).2
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (e s) y v').2 -
        fderiv ℝ κ (t⁻¹ • (e s y).2)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (e s) y v').2
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (e s) y v).2 := by
    have h1 (v : TangentSpace 𝓘(ℝ, E) y) :=
      (range_mfderiv_eq (he s).1 (he s).2 y).le (mem_range_self v)
    rw [← h, smul_inv_smul₀ ht.ne', endForm_apply (hm y) hy (h1 v) (h1 v')]
    exact hσ s y v v'
  have hx0 : 0 < ‖(e s x).2‖ := by linarith
  rw [hxn] at hxR ⊢
  -- the matrix part of a point near `x`
  have hz {z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (h : z ∈ ball (e s x) (δ * ‖(e s x).2‖)) :
      ‖z.2 - (e s x).2‖ < δ * ‖(e s x).2‖ :=
    (norm_snd_le (z - e s x)).trans_lt (mem_ball_iff_norm.1 h)
  have hz0 {z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (h : z ∈ ball (e s x) (δ * ‖(e s x).2‖)) :
      z.2 ≠ 0 := fun h0 => by
    have h1 := hz h
    rw [h0, zero_sub, norm_neg] at h1
    nlinarith
  by_cases hLx : ∃ y ∈ range j, ‖(e s y).2 - (e s x).2‖ < δ * ‖(e s x).2‖
  · obtain ⟨y, hyL, hy⟩ := hLx
    set t := ‖(e s y).2‖ with ht
    have hxt : ‖(e s x).2‖ ≤ 2 * t := by
      have h1 := norm_sub_norm_le (e s x).2 (e s y).2
      rw [norm_sub_rev] at h1
      nlinarith
    have ht0 : 0 < t := by linarith
    have htR : max R₁ R₂ ≤ t := by linarith
    obtain ⟨G, P, hGs, hGB, hPG, hPB, hG0, hGL, hGy⟩ := hG s hs y hyL ((le_max_right _ _).trans htR)
    have hG0' : t⁻¹ • (e s y).2 = G 0 := by rw [hG0, inv_smul_smul₀ ht0.ne']
    have hτ {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ ball (G 0) r₁) :=
      endForm_scale ht0 (hF s hs (e s y) (hm y) ((le_max_left _ _).trans htR)) (hG0' ▸ hW)
    obtain ⟨κ, hκ, hκd, hκC, hκ0⟩ := hC (fun W => endForm (η s) (t • W)) G P
      (fun W hW => (hτ hW).1.contDiffWithinAt)
      (fun W hW => ⟨(hτ hW).2.1, (hτ hW).2.2.1.trans (le_max_left _ _),
        (hτ hW).2.2.2.trans (le_max_left _ _)⟩) hGs
      (fun v hv => ⟨(hGB v hv).1.trans (le_max_right _ _), (hGB v hv).2.trans (le_max_right _ _)⟩)
      hPG (hPB.trans (le_max_right _ _)) hGL
    have hzt {z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (h : z ∈ ball (e s x) (δ * ‖(e s x).2‖)) :
        ‖z.2 - (e s y).2‖ < 4 * δ * t := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub z.2 (e s x).2 (e s y).2
      rw [norm_sub_rev (e s x).2] at h1
      nlinarith [hz h]
    have hzr {z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (h : z ∈ ball (e s x) (δ * ‖(e s x).2‖)) :
        t⁻¹ • z.2 ∈ ball (G 0) (r / 2) := by
      rw [mem_ball_iff_norm, ← hG0', ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le,
        inv_mul_lt_iff₀ ht0]
      nlinarith [hzt h]
    have hsub : ball (G 0) (r / 2) ⊆ ball (G 0) r := ball_subset_ball (by linarith)
    refine hasPrimitiveNear_of_scale (he s).1.contMDiff hT ht0 hr hC0 hκ
      (fun z hz z' hz' => (hκC z hz z' hz').trans (by gcongr)) (fun z h => hzr h)
      (fun y' hy' => hσ' ht0 (hz0 (mem_ball_iff_norm.2 hy'))
        (hκd _ (hsub (hzr (mem_ball_iff_norm.2 hy'))))) fun y' hy'L hy' => ?_
    obtain ⟨v, hv, hv'⟩ :=
      hGy y' hy'L ((hzt (mem_ball_iff_norm.2 hy')).trans_le (by gcongr; linarith))
    have h1 : t⁻¹ • (e s y').2 = G v := by rw [hv', inv_smul_smul₀ ht0.ne']
    have h2 := hsub (hzr (mem_ball_iff_norm.2 hy'))
    show κ (t⁻¹ • (e s y').2) = 0
    rw [h1] at h2 ⊢
    exact hκ0 v (ball_subset_ball (min_le_left _ _) hv) h2
  · push Not at hLx
    set t := ‖(e s x).2‖ with ht
    have htR : max R₁ R₂ ≤ t := by linarith [le_max_left R₁ R₂]
    have hτ {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ ball (t⁻¹ • (e s x).2) r₁) :=
      endForm_scale hx0 (hF s hs (e s x) (hm x) ((le_max_left _ _).trans htR)) hW
    obtain ⟨κ, hκ, hκd, hκC, -⟩ := hD (fun W => endForm (η s) (t • W)) (fun _ => t⁻¹ • (e s x).2) 0
      (fun W hW => (hτ hW).1.contDiffWithinAt)
      (fun W hW => ⟨(hτ hW).2.1, (hτ hW).2.2.1.trans (le_max_left _ _),
        (hτ hW).2.2.2.trans (le_max_left _ _)⟩) contDiffOn_const
      (fun v hv => by simp) (fun v => Subsingleton.elim _ _) (by simp) (fun v _ w w' => by
        simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
        exact (endForm (η s) _).map_coord_zero 0 rfl)
    have hzr {z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (h : z ∈ ball (e s x) (δ * t)) :
        t⁻¹ • z.2 ∈ ball (t⁻¹ • (e s x).2) (ρ / 2) := by
      rw [mem_ball_iff_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hx0.le,
        inv_mul_lt_iff₀ hx0]
      nlinarith [hz h]
    have hsub : ball (t⁻¹ • (e s x).2) (ρ / 2) ⊆ ball (t⁻¹ • (e s x).2) ρ :=
      ball_subset_ball (by linarith)
    refine hasPrimitiveNear_of_scale (he s).1.contMDiff hT hx0 hρ hC0 hκ
      (fun z hz z' hz' => (hκC z hz z' hz').trans (by gcongr)) (fun z h => hzr h)
      (fun y' hy' => hσ' hx0 (hz0 (mem_ball_iff_norm.2 hy'))
        (hκd _ (hsub (hzr (mem_ball_iff_norm.2 hy'))))) fun y' hy'L hy' => ?_
    exact absurd (hz (mem_ball_iff_norm.2 hy')) (hLx y' hy'L).not_gt

/-- A Kähler form that is asymptotic to the form of the cone is conical near infinity. -/
theorem isConicalOn_const (hβ : IsKahlerForm β) (hβ' : IsAsymptoticToConeForm β) (S : Set ℝ) :
    IsConicalOn (fun _ => β) S := by
  obtain ⟨r, hr, B, R, hR, h⟩ := exists_forall_endForm hβ hβ'
  exact ⟨r, hr, B, R, hR, fun _ _ => h⟩

/-- **Primitives near infinity** for a Kähler form and the Lagrangian of a knot. -/
theorem exists_forall_hasPrimitiveNear_conifold {e : X → Coord} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (he : IsResolvedConifold β e σ) {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    {i : thickening Homfly.Annulus.region → X} (hi : IsKnotLagrangian β γ w (e ∘ i)) :
    ∃ c > 0, ∃ C R, 0 < R ∧ ∀ x, R ≤ ‖e x‖ →
      HasPrimitiveNear σ (range i) e C (c * ‖e x‖) x := by
  obtain ⟨hβ, hinf, δ, C, F, hF, -, hFi⟩ := hi
  obtain ⟨c, hc, C, R, hR, h⟩ := exists_forall_hasPrimitiveNear_end (s₀ := 0) (s₁ := 0)
    (F := fun _ => F) (hF.contDiff.comp contDiff_snd) (fun _ => .of_isConormalDeformation hF)
    (fun _ => ⟨he.isSmoothEmbedding, he.range_eq⟩) (fun _ => he.form_apply) (fun _ => hFi)
    (isConicalOn_const hβ hinf _)
  exact ⟨c, hc, C, R, hR, h 0 (by simp)⟩

end BareCurves

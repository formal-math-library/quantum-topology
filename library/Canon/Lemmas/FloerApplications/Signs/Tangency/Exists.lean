/-
An isotopy is a finite chain of elementary steps.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Levels
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves

/-!
# Isotopies as chains of elementary steps

In a short step a small generic rescaling of the sine makes the levels along the fixed curves
Morse with distinct critical values, and leaves the graphs between the rescaled and the plain sine
transverse.  Cutting between the finitely many critical levels gives elementary steps, and the
last one leads from the rescaled sine to the plain one without tangency.

## Main results

* `FarFloer.Signs.elementarySteps_of_isShortStep`: a short step is a chain of elementary steps.
* `FarFloer.Signs.exists_elementarySteps`: so is an isotopy.
-/

noncomputable section

open Set Function Filter FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n m : Type*}
  {K : Set S} {G : n → ℝ × ℝ → S} {r : ℝ} {α : m → ℝ → S}

/-- Small coefficients keep the graphs between the rescaled and the plain sine transverse. -/
theorem eventually_transverse_interpolation [Finite n] [Finite m] (hG : IsBandFamily K G)
    (hr : 0 < r) (hr1 : r < 1) (hα : IsCircleSystem ∅ α)
    (hlast : IsTransverse α fun i θ => G i (θ, r * Real.sin θ)) :
    ∀ᶠ c : n → Fin 6 → ℝ in 𝓝 0, ∀ i j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π),
      α j q.2.1 = G i (q.2.2, r * Real.sin q.2.2 * (1 + q.1 * waveFactor (c i) q.2.2) /
          (1 + waveFactor (c i) q.2.2)) →
        signedArea (curveVelocity (α j) q.2.1) (curveVelocity (fun u => G i (u,
          r * Real.sin u * (1 + q.1 * waveFactor (c i) u) / (1 + waveFactor (c i) u)))
            q.2.2) ≠ 0 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  set g : ((Fin 6 → ℝ) × ℝ) × ℝ → ℝ := fun w =>
    r * Real.sin w.2 * (1 + w.1.2 * waveFactor w.1.1 w.2) / (1 + waveFactor w.1.1 w.2) with hg
  set O : Set (((Fin 6 → ℝ) × ℝ) × ℝ) := {w | 0 < 1 + waveFactor w.1.1 w.2}
  have hf : ContDiff ℝ 1 fun w : ((Fin 6 → ℝ) × ℝ) × ℝ => waveFactor w.1.1 w.2 :=
    contDiff_waveFactor.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_const.add hf.continuous)
  have hgO : ContDiffOn ℝ 1 g O :=
    (((contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).mul
      (contDiff_const.add ((contDiff_snd.comp contDiff_fst).mul hf))).contDiffOn).div
      (contDiff_const.add hf).contDiffOn fun w (hw : 0 < 1 + waveFactor w.1.1 w.2) => hw.ne'
  have key : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π),
      ∀ᶠ p : (Fin 6 → ℝ) × ℝ × ℝ × ℝ in 𝓝 (0, q), α j p.2.2.1 = G i (p.2.2.2,
          g ((p.1, p.2.1), p.2.2.2)) → signedArea (curveVelocity (α j) p.2.2.1)
        (curveVelocity (fun u => G i (u, g ((p.1, p.2.1), u))) p.2.2.2) ≠ 0 := by
    rintro ⟨s, σ, θ⟩ -
    have hmem : (((0 : Fin 6 → ℝ), s), θ) ∈ O := by simp [O, waveFactor_zero]
    have h0 : ∀ u, g ((0, s), u) = r * Real.sin u := fun u => by simp [hg, waveFactor_zero]
    have h := eventually_transverse_graph (hG.isBand i) (hα.contMDiff j) (g := g)
      (g' := fun w => fderiv ℝ g w (0, 1)) (z₀ := (0, s)) (σ₀ := σ) (θ₀ := θ)
      ((hO.eventually_mem hmem).mono fun w hw => by
        exact ((hgO.differentiableOn one_ne_zero w hw).differentiableAt
          (hO.mem_nhds hw)).hasFDerivAt.comp_hasDerivAt w.2
            ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)))
      (hgO.continuousOn.continuousAt (hO.mem_nhds hmem))
      (((hgO.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hmem)).clm_apply
        continuousAt_const)
      (by
        rw [h0, abs_mul, abs_of_pos hr]
        exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)).trans_lt hr1)
      (by simp only [h0]; exact hlast j i σ θ)
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : Fin 6 → ℝ), s, σ, θ)).eventually h
  have hev := (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    (P := fun (a : Fin 6 → ℝ) (q : ℝ × ℝ × ℝ) => α j q.2.1 = G i (q.2.2, g ((a, q.1), q.2.2)) →
      signedArea (curveVelocity (α j) q.2.1)
        (curveVelocity (fun u => G i (u, g ((a, q.1), u))) q.2.2) ≠ 0) key
  exact ((continuous_apply i).tendsto (0 : n → Fin 6 → ℝ)).eventually hev

/-- **A short step is a chain of elementary steps.** -/
theorem elementarySteps_of_isShortStep [SigmaCompactSpace S] [Fintype n] [Finite m]
    {β β' : n → ℝ → S} (h : IsShortStep K r α β β') (hr : 0 < r) (hr1 : r < 1)
    (hα : IsCircleSystem ∅ α) : Relation.ReflTransGen (IsElementaryStep K r α) β β' := by
  obtain ⟨G, hG, h₀, h₁, hz⟩ := h.exists_bands
  have hzero : ∀ i j σ θ, Real.sin θ = 0 → α j σ ≠ G i (θ, 0) := hz
  have hcore : IsTransverse α fun i θ => G i (θ, 0) :=
    h.transverse_left.of_range_eq h.system_left (isCircleSystem_core hG) fun i => ⟨i, (h₀ i).symm⟩
  have hlast : IsTransverse α fun i θ => G i (θ, r * Real.sin θ) := by
    refine h.transverse_right.of_range_eq h.system_right (hG.isCircleSystem le_rfl fun i =>
      ⟨id, fun θ => r * Real.sin θ, contDiff_id, fun θ => by simp, fun θ => rfl,
        contDiff_const.mul Real.contDiff_sin, fun θ => by simp, fun θ => ?_, fun θ => ?_,
        fun θ => rfl⟩) fun i => ⟨i, (h₁ i).symm⟩
    · rw [abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)).trans_lt hr1
    · rw [((Real.hasDerivAt_sin θ).const_mul r).deriv, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one θ)).trans_lt hr1
  -- generic small coefficients with positive polynomials
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_transverse_interpolation hG hr hr1 hα hlast)
  set c₀ : n → Fin 6 → ℝ := fun _ => ![δ / 4, 0, 0, 0, 0, 0]
  obtain ⟨c, hgen, hcd⟩ := Metric.dense_iff.1 (dense_setOf_isGenericWave hG.isBand hr.ne' α) c₀
    (δ / 100) (by positivity) |>.imp fun c hc => And.intro hc.2 hc.1
  rw [Metric.mem_ball] at hcd
  have hk : ∀ i k, |c i k - c₀ i k| < δ / 100 := fun i k =>
    ((dist_le_pi_dist (c i) (c₀ i) k).trans (dist_le_pi_dist c c₀ i)).trans_lt hcd
  have hpos : ∀ i u, 0 < waveFactor (c i) u := by
    intro i u
    have hle : ∀ k, |(c i k - c₀ i k) * waveCoeff k u| ≤ δ / 100 := fun k => by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hk i k).le
      have hs := Real.abs_sin_le_one u
      have hc := Real.abs_cos_le_one u
      fin_cases k
      · simp [waveCoeff]
      · simpa [waveCoeff] using hc
      · simpa [waveCoeff] using hs
      · simpa [waveCoeff] using hc
      · simpa [waveCoeff, abs_mul] using mul_le_one₀ hc (abs_nonneg _) hs
      · simpa [waveCoeff] using hs
    have hsum : |∑ k, (c i k - c₀ i k) * waveCoeff k u| ≤ 6 * (δ / 100) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hle k).trans (by simp))
    have h0 : waveFactor (c₀ i) u = δ / 4 := by
      simp [waveFactor, c₀, Fin.sum_univ_six, waveCoeff]
    simp only [sub_mul, Finset.sum_sub_distrib] at hsum
    rw [show (∑ k, c₀ i k * waveCoeff k u) = δ / 4 from h0] at hsum
    rw [waveFactor]
    linarith [(abs_le.1 hsum).1]
  have hc : ∀ i u, 0 ≤ waveFactor (c i) u := fun i u => (hpos i u).le
  have hc' : ∀ i u, 0 < 1 + waveFactor (c i) u := fun i u => by linarith [hpos i u]
  have hcδ : dist c 0 < δ := by
    have h0 : dist c₀ 0 ≤ δ / 4 := (dist_pi_le_iff (by positivity)).2 fun i =>
      (dist_pi_le_iff (by positivity)).2 fun k => by
        fin_cases k <;> simp [c₀, abs_of_pos hδ, (show 0 ≤ δ / 4 by positivity)]
    linarith [dist_triangle c c₀ 0]
  -- the bands of the interpolation
  set F : n → ℝ × ℝ → S := fun i p => G i (p.1, scaledWave r (c i) p.1 +
    waveFactor (c i) p.1 / (1 + waveFactor (c i) p.1) * p.2)
  have hff : ∀ i, ContDiff ℝ ∞ (waveFactor (c i)) := fun i =>
    contDiff_waveFactor.comp (contDiff_const.prodMk contDiff_id)
  have hF : IsBandFamily K F := by
    refine isBandFamily_shear hG (fun i => contDiff_scaledWave r (hc' i))
      (g := fun i u => waveFactor (c i) u / (1 + waveFactor (c i) u))
      (fun i => (hff i).div (contDiff_const.add (hff i)) fun u => (hc' i u).ne')
      (fun i => scaledWave_periodic r (c i)) (fun i u => by simp [waveFactor_periodic (c i) u])
      (fun i u => div_ne_zero (hpos i u).ne' (hc' i u).ne') fun i u y hy => ?_
    rw [scaledWave, div_mul_eq_mul_div, ← add_div, abs_div, abs_of_pos (hc' i u),
      div_lt_one (hc' i u)]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (hpos i u)]
    linarith [mul_le_of_le_one_right hr.le (Real.abs_sin_le_one u),
      mul_lt_of_lt_one_right (hpos i u) hy]
  have hFg : ∀ i t u, F i (u, t * (r * Real.sin u)) =
      G i (u, r * Real.sin u * (1 + t * waveFactor (c i) u) / (1 + waveFactor (c i) u)) :=
    fun i t u => by
      simp only [F, scaledWave]
      congr 2
      ring
  have hinter : ∀ i j σ θ, ∀ t ∈ Icc (0 : ℝ) 1, α j σ = F i (θ, t * (r * Real.sin θ)) →
      signedArea (curveVelocity (α j) σ)
        (curveVelocity (fun u => F i (u, t * (r * Real.sin u))) θ) ≠ 0 := by
    intro i j σ θ t ht hmeet harea
    have hper : Periodic (fun u => F i (u, t * (r * Real.sin u))) (2 * π) := fun u => by
      simp only [Real.sin_add_two_pi, (hF.isBand i).periodic]
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun u => F i (u, t * (r * Real.sin u)) :=
      (hF.isBand i).contMDiff.comp
        (contDiff_id.prodMk (contDiff_const.mul (contDiff_const.mul Real.contDiff_sin))).contMDiff
    obtain ⟨σ', hσ', θ', hθ', e₁, e₂⟩ :=
      exists_tangency_mem_Icc (hα.contMDiff j) (hα.periodic j) hsm hper hmeet harea
    simp only [hFg] at e₁ e₂
    exact hball hcδ i j (t, σ', θ') ⟨ht, hσ', hθ'⟩ e₁ e₂
  -- the levels and their systems
  have hnode : ∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K (levelGraph G r c t) := by
    intro t ht
    rcases ht.2.lt_or_eq with h1 | rfl
    · convert isCircleSystem_core (isBandFamily_levels hG hr hr1 hc ht.1 h1 le_rfl) using 1
      funext i θ
      simp [levelGraph]
    · convert isCircleSystem_core hF using 1
      funext i θ
      simp [levelGraph, F]
  set T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (tangencyPoints G r c α {t}).Nonempty}
  have hT : T.Finite := finite_criticalLevels hG hr hr1 hc hα hgen hcore hzero
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsTransverse α (levelGraph G r c t) :=
    fun t ht htT j i σ θ he hA => htT ⟨ht, _, i, j, σ, θ, t, rfl, rfl, he, hA⟩
  have hlg : ∀ t i, levelGraph G r c t i = fun u => G i (u, t * scaledWave r (c i) u) :=
    fun _ _ => rfl
  have h0T : (0 : ℝ) ∉ T := by
    rintro ⟨-, x, i, j, σ, θ, t, rfl, rfl, he, hA⟩
    exact hcore j i σ θ (by simpa [levelGraph] using he)
      (by simpa [hlg] using hA)
  have h1T : (1 : ℝ) ∉ T := by
    rintro ⟨-, x, i, j, σ, θ, t, rfl, rfl, he, hA⟩
    refine hinter i j σ θ 0 (by simp) ?_ ?_
    · simpa [F, levelGraph] using he
    · simpa [F, hlg] using hA
  -- between two levels
  have key : ∀ k a b, 0 ≤ a → a < b → b ≤ 1 → a ∉ T → b ∉ T → (T ∩ Ioo a b).ncard ≤ k →
      ∀ X Y : n → ℝ → S, IsCircleSystem K X → IsCircleSystem K Y → IsTransverse α X →
      IsTransverse α Y → (∀ i, range (X i) = range (levelGraph G r c a i)) →
      (∀ i, range (Y i) = range (levelGraph G r c b i)) →
      Relation.ReflTransGen (IsElementaryStep K r α) X Y := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a b ha hab hb haT hbT hk X Y hX hY hXt hYt hX₀ hY₀
      by_cases hsub : (T ∩ Ioo a b).Subsingleton
      · have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
        refine .single (isElementaryStep_levels hG hr hr1 hc ha hab hb hα.contMDiff hzero
          (subsingleton_tangencyPoints hG hr hr1 hc hα hgen hcore hzero hI
            (hsub.anti fun t ht => ?_))
          (fun i j σ θ t ht he hA =>
            deriv_deriv_waveLevel_ne_zero hG hr hr1 hc hα hgen hcore hzero (hI ht) he hA)
          hX hY hXt hYt hX₀ hY₀)
        have htT : t ∈ T := ⟨hI ht.1, ht.2⟩
        exact ⟨htT, lt_of_le_of_ne ht.1.1 fun e => haT (e ▸ htT),
          lt_of_le_of_ne ht.1.2 fun e => hbT (e ▸ htT)⟩
      · obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := not_subsingleton_iff.1 hsub
        wlog hlt : t₁ < t₂ generalizing t₁ t₂
        · exact this t₂ ht₂ t₁ ht₁ hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
        obtain ⟨e, he, heT⟩ := ((Ioo_infinite hlt).sdiff hT).nonempty
        have hae : a < e := ht₁.2.1.trans he.1
        have heb : e < b := he.2.trans ht₂.2.2
        have heI : e ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hae.le, heb.le.trans hb⟩
        have hfin : (T ∩ Ioo a b).Finite := hT.inter_of_left _
        have hlo : (T ∩ Ioo a e).ncard < k := (ncard_lt_ncard ⟨inter_subset_inter_right _
          (Ioo_subset_Ioo_right heb.le), fun hs => not_lt.2 he.2.le (hs ht₂).2.2⟩ hfin).trans_le hk
        have hhi : (T ∩ Ioo e b).ncard < k := (ncard_lt_ncard ⟨inter_subset_inter_right _
          (Ioo_subset_Ioo_left hae.le), fun hs => not_lt.2 he.1.le (hs ht₁).2.1⟩ hfin).trans_le hk
        exact (ih _ hlo a e ha hae heI.2 haT heT le_rfl X _ hX (hnode e heI) hXt (hreg e heI heT)
          hX₀ fun _ => rfl).trans
          (ih _ hhi e b heI.1 heb hb heT hbT le_rfl _ Y (hnode e heI) hY (hreg e heI heT) hYt
            (fun _ => rfl) hY₀)
  have hlast' : IsElementaryStep K r α (levelGraph G r c 1) β' := by
    refine ⟨hnode 1 (by simp), h.system_right, hreg 1 (by simp) h1T, h.transverse_right, F, hF,
      fun i => by simp [F, hlg], fun i => ?_, fun i j σ θ hθ => ?_, ?_, ?_⟩
    · rw [h₁ i]
      congr 1
      funext θ
      have := hFg i 1 θ
      simp only [one_mul] at this
      rw [this, mul_div_assoc, div_self (hc' i θ).ne', mul_one]
    · simpa [F, scaledWave, hθ] using hzero i j σ θ hθ
    · intro x ⟨i, j, σ, θ, t, ht, hx, hx', hA⟩
      exact absurd hA (hinter i j σ θ t ht (hx.trans hx'))
    · exact fun i j σ θ t ht he hA => absurd hA (hinter i j σ θ t ht he)
  exact (key _ 0 1 le_rfl one_pos le_rfl h0T h1T le_rfl β _ h.system_left (hnode 1 (by simp))
    h.transverse_left (hreg 1 (by simp) h1T) (fun i => (h₀ i).trans (by simp [hlg]))
    fun _ => rfl).tail hlast'

/-- **An isotopy is a chain of elementary steps.** -/
theorem exists_elementarySteps [CompactSpace S] [Fintype n] [Finite m] (hK : IsClosed K)
    (hr : 0 < r) (hr1 : r < 1) (hα : IsCircleSystem ∅ α) {γ : n → ℝ × ℝ → S}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hsys : ∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K fun i θ => γ i (t, θ))
    (hper : ∀ i t θ, γ i (t, θ + 2 * π) = γ i (t, θ))
    (h0 : IsTransverse α fun i θ => γ i (0, θ)) (h1 : IsTransverse α fun i θ => γ i (1, θ)) :
    Relation.ReflTransGen (IsElementaryStep K r α) (fun i θ => γ i (0, θ))
      fun i θ => γ i (1, θ) := by
  have h := exists_shortSteps hK hr hα.contMDiff hγ hsys hper h0 h1
  generalize (fun i θ => γ i (1, θ)) = Y at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (elementarySteps_of_isShortStep hs hr hr1 hα)

end FarFloer.Signs

end

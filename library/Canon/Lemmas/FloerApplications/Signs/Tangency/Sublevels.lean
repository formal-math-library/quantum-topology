/-
The levels between two values as a step of their own.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Wave

/-!
# Steps between two levels

In common bands the graphs of the multiples between `a` and `b` of a rescaled sine become, after a
change of the height which is affine on each fibre, the graphs of `t r sin`, `0 ≤ t ≤ 1`.  So they
form an elementary step as soon as they touch the fixed curves once at most and not degenerately.

## Main results

* `FarFloer.Signs.isBandFamily_shear`: affine changes of the height.
* `FarFloer.Signs.levelGraph`: the graphs of the multiples of the rescaled sines.
* `FarFloer.Signs.isElementaryStep_levels`: two levels as an elementary step.
-/

noncomputable section

open Set Function Filter FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

/-- Without coefficients the rescaled sine is the sine. -/
theorem scaledWave_zero (r u : ℝ) : scaledWave r 0 u = r * Real.sin u := by
  simp [scaledWave, waveFactor_zero]

/-- The graphs of the `t`-fold rescaled sines in the bands. -/
def levelGraph (G : n → ℝ × ℝ → S) (r : ℝ) (c : n → Fin 6 → ℝ) (t : ℝ) (i : n) (θ : ℝ) : S :=
  G i (θ, t * scaledWave r (c i) θ)

/-- The points where the levels in `I` touch the curves. -/
def tangencyPoints (G : n → ℝ × ℝ → S) (r : ℝ) (c : n → Fin 6 → ℝ) (α : m → ℝ → S) (I : Set ℝ) :
    Set S :=
  {x | ∃ i j σ θ, ∃ t ∈ I, α j σ = x ∧ x = levelGraph G r c t i θ ∧
    signedArea (curveVelocity (α j) σ) (curveVelocity (levelGraph G r c t i) θ) = 0}

/-- The changed height stays in the strip. -/
theorem abs_level_lt {c : Fin 6 → ℝ} {r a b : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hc : ∀ u, 0 ≤ waveFactor c u) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (u : ℝ) {y : ℝ}
    (hy : |y| < 1) : |a * scaledWave r c u + (b - a) / (1 + waveFactor c u) * y| < 1 := by
  have h₁ : |a * scaledWave r c u| ≤ a := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha ((abs_scaledWave_le hr.le hc u).trans hr1.le)
  have h₂ : |(b - a) / (1 + waveFactor c u) * y| < b - a := by
    rw [abs_mul, abs_div, abs_of_pos (sub_pos.2 hab),
      abs_of_pos (show 0 < 1 + waveFactor c u by linarith [hc u])]
    exact (mul_le_mul_of_nonneg_right (div_le_self (sub_pos.2 hab).le (by linarith [hc u]))
      (abs_nonneg _)).trans_lt (mul_lt_of_lt_one_right (sub_pos.2 hab) hy)
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Changes of coordinates that map the strip into itself give bands. -/
theorem isBand_comp_strip [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) {A : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiff ℝ ∞ A) (hb : ∀ p : ℝ × ℝ, |p.2| < 1 → |(A p).2| < 1)
    (hfst : ∀ p, (A p).1 = p.1) (hper : ∀ u y, (A (u + 2 * π, y)).2 = (A (u, y)).2)
    (hinj : ∀ u, Injective fun y => (A (u, y)).2)
    (hd : ∀ p : ℝ × ℝ, |p.2| < 1 → Bijective (fderiv ℝ A p)) : IsBand (G ∘ A) where
  contMDiff := hG.contMDiff.comp hA.contMDiff
  periodic u y := by
    rw [comp_apply, comp_apply,
      show A (u + 2 * π, y) = ((A (u, y)).1 + 2 * π, (A (u, y)).2) from
        Prod.ext (by simp [hfst]) (hper u y), hG.periodic]
  isLocalDiffeomorphAt p hp :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
        (by rw [mfderiv_eq_fderiv]; exact hd p hp))
      (hG.isLocalDiffeomorphAt (A p) (hb p hp))
  injective p q hp hq h := by
    obtain ⟨h₂, k, hk⟩ := hG.injective (A p) (A q) (hb p hp) (hb q hq) h
    rw [hfst, hfst] at hk
    have hq' : (A (p.1, q.2)).2 = (A q).2 := by
      rw [show p.1 = q.1 + k * (2 * π) by linarith]
      exact Periodic.int_mul (f := fun u => (A (u, q.2)).2) (fun u => hper u q.2) k q.1
    exact ⟨hinj p.1 (h₂.trans hq'.symm), k, hk⟩

variable [RiemannSurface S] {K : Set S} {G : n → ℝ × ℝ → S} {r : ℝ} {c : n → Fin 6 → ℝ}
  {a b : ℝ}

/-- Bands with the height changed affinely on each fibre. -/
theorem isBandFamily_shear (hG : IsBandFamily K G) {f g : n → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfp : ∀ i, Periodic (f i) (2 * π)) (hgp : ∀ i, Periodic (g i) (2 * π))
    (hg0 : ∀ i u, g i u ≠ 0) (hbd : ∀ i u y, |y| < 1 → |f i u + g i u * y| < 1) :
    IsBandFamily K fun i (p : ℝ × ℝ) => G i (p.1, f i p.1 + g i p.1 * p.2) := by
  refine ⟨fun i => isBand_comp_strip (hG.isBand i)
      (A := fun p : ℝ × ℝ => (p.1, f i p.1 + g i p.1 * p.2)) ?_ (fun p hp => hbd i p.1 p.2 hp)
      (fun _ => rfl) (fun u y => by simp [hfp i u, hgp i u]) (fun u y y' h => ?_) fun p _ => ?_,
    fun i j p q hp hq h => hG.eq_of_apply_eq i j _ _ (hbd i _ _ hp) (hbd j _ _ hq) h,
    fun i p hp => hG.notMem i _ (hbd i _ _ hp)⟩
  · exact contDiff_fst.prodMk (((hf i).comp contDiff_fst).add
      (((hg i).comp contDiff_fst).mul contDiff_snd))
  · simp only [add_right_inj] at h
    exact mul_left_cancel₀ (hg0 i u) h
  · have hfd := ((hf i).differentiable (by simp) p.1).hasDerivAt.hasFDerivAt
    have hgd := ((hg i).differentiable (by simp) p.1).hasDerivAt.hasFDerivAt
    have hD : HasFDerivAt (fun p : ℝ × ℝ => (p.1, f i p.1 + g i p.1 * p.2)) _ p :=
      (hasFDerivAt_fst (p := p)).prodMk ((hfd.comp p hasFDerivAt_fst).add
        ((hgd.comp p hasFDerivAt_fst).mul hasFDerivAt_snd))
    rw [hD.fderiv]
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
      LinearMap.surjective_of_injective (f := ContinuousLinearMap.toLinearMap _)
        ((injective_iff_map_eq_zero _).2 fun v hv => ?_)⟩ <;>
    · have h₁ : v.1 = 0 := congrArg Prod.fst hv
      have h₂ := congrArg Prod.snd hv
      simp [h₁, hg0 i p.1] at h₂
      exact Prod.ext h₁ h₂

/-- The bands of the levels between `a` and `b`. -/
theorem isBandFamily_levels (hG : IsBandFamily K G) (hr : 0 < r) (hr1 : r < 1)
    (hc : ∀ i u, 0 ≤ waveFactor (c i) u) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsBandFamily K fun i (p : ℝ × ℝ) =>
      G i (p.1, a * scaledWave r (c i) p.1 + (b - a) / (1 + waveFactor (c i) p.1) * p.2) := by
  have hc' : ∀ i u, 0 < 1 + waveFactor (c i) u := fun i u => by linarith [hc i u]
  exact isBandFamily_shear hG (f := fun i u => a * scaledWave r (c i) u)
    (g := fun i u => (b - a) / (1 + waveFactor (c i) u))
    (fun i => contDiff_const.mul (contDiff_scaledWave r (hc' i)))
    (fun i => contDiff_const.div (contDiff_const.add (contDiff_waveFactor.comp
      (contDiff_const.prodMk contDiff_id))) fun u => (hc' i u).ne')
    (fun i u => by simp [scaledWave_periodic r (c i) u])
    (fun i u => by simp [waveFactor_periodic (c i) u])
    (fun i u => div_ne_zero (sub_pos.2 hab).ne' (hc' i u).ne')
    fun i u _ hy => abs_level_lt hr hr1 (hc i) ha hab hb u hy

/-- The cores of bands form a system of circles. -/
theorem isCircleSystem_core (hG : IsBandFamily K G) : IsCircleSystem K fun i θ => G i (θ, 0) :=
  hG.isCircleSystem le_rfl fun _ => isSmallGraph_core one_pos fun _ => rfl

/-- **Two levels as an elementary step**, when the levels between them touch the curves once at
most, and not degenerately. -/
theorem isElementaryStep_levels (hG : IsBandFamily K G) (hr : 0 < r) (hr1 : r < 1)
    (hc : ∀ i u, 0 ≤ waveFactor (c i) u) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {α : m → ℝ → S} (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α j))
    (hzero : ∀ i j σ θ, Real.sin θ = 0 → α j σ ≠ G i (θ, 0))
    (hone : (tangencyPoints G r c α (Icc a b)).Subsingleton)
    (hnondeg : ∀ i j σ θ, ∀ t ∈ Icc a b, α j σ = levelGraph G r c t i θ →
      signedArea (curveVelocity (α j) σ) (curveVelocity (levelGraph G r c t i) θ) = 0 →
      deriv (deriv fun s => waveLevel (G i) r (c i) (α j s)) σ ≠ 0)
    {β β' : n → ℝ → S} (hβ : IsCircleSystem K β) (hβ' : IsCircleSystem K β')
    (hβt : IsTransverse α β) (hβ't : IsTransverse α β')
    (h₀ : ∀ i, range (β i) = range (levelGraph G r c a i))
    (h₁ : ∀ i, range (β' i) = range (levelGraph G r c b i)) :
    IsElementaryStep K r α β β' := by
  have hF := isBandFamily_levels hG hr hr1 hc ha hab hb
  set F : n → ℝ × ℝ → S := fun i p =>
    G i (p.1, a * scaledWave r (c i) p.1 + (b - a) / (1 + waveFactor (c i) p.1) * p.2)
  have hkey : ∀ i t u, F i (u, t * (r * Real.sin u)) =
      levelGraph G r c (a + t * (b - a)) i u := fun i t u => by
    simp only [F, levelGraph, scaledWave]
    congr 2
    ring
  have hfun : ∀ i t, (fun u => F i (u, t * (r * Real.sin u))) =
      levelGraph G r c (a + t * (b - a)) i := fun i t => funext (hkey i t)
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc a b := fun t ht =>
    ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_pos.2 hab).le), by
      linarith [mul_le_of_le_one_left (sub_pos.2 hab).le ht.2]⟩
  have hz : ∀ i u, Real.sin u = 0 → F i (u, 0) = G i (u, 0) := fun i u hu => by
    simp [F, scaledWave, hu]
  refine ⟨hβ, hβ', hβt, hβ't, F, hF, fun i => ?_, fun i => ?_, fun i j σ θ hθ => ?_, ?_, ?_⟩
  · rw [h₀, ← show a + 0 * (b - a) = a by ring, ← hfun i 0]
    simp
  · rw [h₁, ← show a + 1 * (b - a) = b by ring, ← hfun i 1]
    simp
  · rw [hz i θ hθ]
    exact hzero i j σ θ hθ
  · refine hone.anti fun x ⟨i, j, σ, θ, t, ht, hx, hx', hA⟩ => ?_
    exact ⟨i, j, σ, θ, _, hI t ht, hx, hx'.trans (hkey i t θ), by rwa [← hfun]⟩
  · intro i j σ θ t ht he hA
    have h2 := hnondeg i j σ θ _ (hI t ht) (he.trans (hkey i t θ)) (by rwa [← hfun])
    have hsin : Real.sin θ ≠ 0 := fun h => hzero i j σ θ h (by
      rw [he, h, mul_zero, mul_zero, hz i θ h])
    have hbd : |t * (r * Real.sin θ)| < 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hr]
      exact (mul_le_of_le_one_left (by positivity) ht.2).trans_lt
        ((mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)).trans_lt hr1)
    obtain ⟨Q, hQ, hQσ, hev, -⟩ := (hF.isBand i).exists_lift (g := fun _ => 0) (fun _ => rfl)
      (hα j) (q := (θ, t * (r * Real.sin θ))) hbd he.symm
    have hlev : (fun s => levelThrough (F i) r (α j s)) =ᶠ[𝓝 σ]
        fun s => (waveLevel (G i) r (c i) (α j s) - a) / (b - a) := by
      have hQc := hQ.continuousAt
      filter_upwards [hev, (continuous_abs.continuousAt.comp
          (continuous_snd.continuousAt.comp hQc)).eventually_lt continuousAt_const
          (show |(Q σ).2| < 1 by rw [hQσ]; exact hbd),
        (Real.continuous_sin.continuousAt.comp
          (continuous_fst.continuousAt.comp hQc)).eventually_ne
          (show Real.sin (Q σ).1 ≠ 0 by rw [hQσ]; exact hsin)] with s hs hs' hsn
      have hp := abs_level_lt hr hr1 (hc i) ha hab hb (Q s).1 hs'
      have hsn' : Real.sin (Q s).1 ≠ 0 := hsn
      have hne : 1 + waveFactor (c i) (Q s).1 ≠ 0 := by linarith [hc i (Q s).1]
      have hb' : b - a ≠ 0 := (sub_pos.2 hab).ne'
      rw [hs, comp_apply, levelThrough_apply (hF.isBand i) hs']
      simp only [F]
      rw [waveLevel_apply (hG.isBand i) r (c i) hp]
      simp only [scaledWave]
      field_simp
      ring
    rw [hlev.deriv.deriv_eq]
    rw [show deriv (fun s => (waveLevel (G i) r (c i) (α j s) - a) / (b - a)) =
      fun s => deriv (fun u => waveLevel (G i) r (c i) (α j u)) s / (b - a) from
        funext fun s => by rw [deriv_div_const, deriv_sub_const], deriv_div_const]
    exact div_ne_zero h2 (sub_pos.2 hab).ne'

end FarFloer.Signs

end

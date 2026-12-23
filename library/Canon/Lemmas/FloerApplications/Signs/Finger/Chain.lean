/-
An elementary step as small translates and one finger, by connectedness in the level.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.BandGraph
import Canon.Lemmas.FloerApplications.Signs.Finger.Step
import Canon.Lemmas.FloerApplications.Signs.Tangency.Exists
import Mathlib.Topology.Connected.Clopen

/-!
# Chains of small moves

About each level of an elementary step the nearby levels are small multiples of one wave over the
cores of the bands about it.  So a relation that holds from transverse cores to their small
translates relates, as an equivalence, any two levels with no tangency between them: an interval
is connected, and no bound on the translates that is uniform in the level is needed.  If the
relation also holds across small fingers it relates the ends of an elementary step, and so those
of an isotopy.

## Main results

* `FarFloer.Signs.HasSmallMoves`: relations that hold for small translates and small fingers.
* `FarFloer.Signs.eqvGen_levels`: levels with no tangency between them.
* `FarFloer.Signs.eqvGen_of_isElementaryStep`: the ends of an elementary step.
* `FarFloer.Signs.eqvGen_of_isotopy`: the ends of an isotopy.
-/

noncomputable section

open Set Function Filter FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n m : Type*}
  {K : Set S} {α : m → ℝ → S}

/-- The relation `R` between systems of circles transverse to `α` holds for systems with the same
circles, from cores to their small translates, and across small fingers at a tangency. -/
structure HasSmallMoves (K : Set S) (α : m → ℝ → S)
    (R : (n → ℝ → S) → (n → ℝ → S) → Prop) : Prop where
  /-- It does not see the parametrisations. -/
  range_eq : ∀ X Y, IsCircleSystem K X → IsCircleSystem K Y → IsTransverse α X →
    IsTransverse α Y → (∀ i, range (X i) = range (Y i)) → R X Y
  /-- It holds from cores to their small translates by the sine. -/
  translate : ∀ G : n → ℝ × ℝ → S, IsBandFamily K G →
    (∀ i j σ u, Real.sin u = 0 → α j σ ≠ G i (u, 0)) →
    IsTransverse α (fun i u => G i (u, 0)) → ∀ᶠ c in 𝓝[≠] (0 : ℝ),
      IsCircleSystem K (bandGraph G (fun _ => Real.sin) c) →
        IsTransverse α (bandGraph G (fun _ => Real.sin) c) →
        R (fun i u => G i (u, 0)) (bandGraph G (fun _ => Real.sin) c)
  /-- It holds across small fingers. -/
  finger : ∀ (G : n → ℝ × ℝ → S) (a : ℝ) (i₀ : n) (u₀ : ℝ) (q : ℝ → ℝ) (ρ : ℝ),
    IsBandFamily K G → IsTangencyAt G (fun _ u => a * Real.sin u) α i₀ u₀ q ρ →
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      IsCircleSystem K (bandGraph G (fun _ u => a * Real.sin u) c) →
      IsCircleSystem K (bandGraph G (fun _ u => a * Real.sin u) (-c)) →
      IsTransverse α (bandGraph G (fun _ u => a * Real.sin u) c) →
      IsTransverse α (bandGraph G (fun _ u => a * Real.sin u) (-c)) →
        R (bandGraph G (fun _ u => a * Real.sin u) (-c))
          (bandGraph G (fun _ u => a * Real.sin u) c)

variable {R : (n → ℝ → S) → (n → ℝ → S) → Prop} {G : n → ℝ × ℝ → S} {r : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The cores of the bands about a level. -/
theorem levelBand_core (G : n → ℝ × ℝ → S) (r t : ℝ) :
    (fun i u => levelBand (G i) r t (u, 0)) = levelGraph G r 0 t :=
  funext₂ fun i u => by simp [levelBand, levelGraph, scaledWave_zero]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The small multiples of the wave about a level are the levels near it. -/
theorem bandGraph_levelBand (G : n → ℝ × ℝ → S) (hr1 : r < 1) (e t c : ℝ) :
    bandGraph (fun i => levelBand (G i) r t) (fun _ u => e * (r / (1 - r)) * Real.sin u) c =
      levelGraph G r 0 (t + c * e) :=
  funext₂ fun i u => by
    show levelBand (G i) r t (u, c * (e * (r / (1 - r)) * Real.sin u)) =
      G i (u, (t + c * e) * scaledWave r 0 u)
    rw [scaledWave_zero, ← levelBand_levelWave (G i) hr1 t (t + c * e) u, add_sub_cancel_left,
      levelWave, mul_assoc, mul_assoc]

/-- The levels are systems of circles. -/
theorem isCircleSystem_level (hG : IsBandFamily K G) (hr : 0 ≤ r) (hr1 : r < 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsCircleSystem K (levelGraph G r 0 t) :=
  levelBand_core G r t ▸ isCircleSystem_core (isBandFamily_levelBand hG hr hr1 ht)

/-- **Levels with no tangency between them** are related. -/
theorem eqvGen_levels (hR : HasSmallMoves K α R) (hG : IsBandFamily K G) (hr : 0 < r)
    (hr1 : r < 1) (hz : ∀ i j σ θ, Real.sin θ = 0 → α j σ ≠ G i (θ, 0)) {I : Set ℝ}
    (hI : I ⊆ Icc 0 1) (hIp : IsPreconnected I)
    (hreg : ∀ t ∈ I, IsTransverse α (levelGraph G r 0 t)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    Relation.EqvGen R (levelGraph G r 0 s) (levelGraph G r 0 t) := by
  refine hIp.induction₂' (fun s t => Relation.EqvGen R (levelGraph G r 0 s) (levelGraph G r 0 t))
    (fun x hx => ?_) (fun _ _ _ _ _ _ => Relation.EqvGen.trans _ _ _) hs ht
  suffices ∀ᶠ y in 𝓝[I] x, Relation.EqvGen R (levelGraph G r 0 x) (levelGraph G r 0 y) from
    this.mono fun y hy => ⟨hy, hy.symm⟩
  have hk : r / (1 - r) ≠ 0 := div_ne_zero hr.ne' (by linarith)
  -- the levels near `x` are small translates by the sine
  have hmap : Tendsto (fun y => (y - x) * (r / (1 - r))) (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
      eventually_nhdsWithin_of_forall fun y hy => mul_ne_zero (sub_ne_zero.2 hy) hk⟩
    have h : Continuous fun y => (y - x) * (r / (1 - r)) :=
      (continuous_id.sub continuous_const).mul continuous_const
    simpa using h.tendsto x
  have h := hmap.eventually (hR.translate (fun i => levelBand (G i) r x)
    (isBandFamily_levelBand hG hr.le hr1 (hI hx))
    (fun i j σ u hu => by
      rw [show levelBand (G i) r x (u, 0) = G i (u, 0) by simp [levelBand, hu]]
      exact hz i j σ u hu)
    (by rw [levelBand_core]; exact hreg x hx))
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyI
  rcases eq_or_ne y x with rfl | hne
  · exact .refl _
  have he : bandGraph (fun i => levelBand (G i) r x) (fun _ => Real.sin)
      ((y - x) * (r / (1 - r))) = levelGraph G r 0 y := by
    funext i u
    simp only [bandGraph, levelGraph, Pi.zero_apply, scaledWave_zero, mul_assoc]
    exact levelBand_levelWave (G i) hr1 x y u
  have h' := hy hne
  rw [levelBand_core, he] at h'
  exact .rel _ _ (h' (isCircleSystem_level hG hr.le hr1 (hI hyI)) (hreg y hyI))

/-- **The ends of an elementary step** are related by small translates and one finger. -/
theorem eqvGen_of_isElementaryStep [SigmaCompactSpace S] [Finite n] [Finite m] {L : Set S}
    (hR : HasSmallMoves K α R) (hα : IsCircleSystem L α) (hr : 0 < r) (hr1 : r < 1)
    {β β' : n → ℝ → S} (h : IsElementaryStep K r α β β') : Relation.EqvGen R β β' := by
  obtain ⟨G, hG, h₀, h₁, hz, hone, hnd⟩ := h.exists_bands
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hlg : ∀ t i, levelGraph G r 0 t i = fun u => G i (u, t * (r * Real.sin u)) :=
    fun t i => funext fun u => by simp [levelGraph, scaledWave_zero]
  have hr₀ : ∀ i, range (β i) = range (levelGraph G r 0 0 i) := fun i => by
    rw [hlg, h₀]; simp
  have hr₁ : ∀ i, range (β' i) = range (levelGraph G r 0 1 i) := fun i => by
    rw [hlg, h₁]; simp
  have hsys : ∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K (levelGraph G r 0 t) :=
    fun t ht => isCircleSystem_level hG hr.le hr1 ht
  have ht₀ : IsTransverse α (levelGraph G r 0 0) :=
    h.transverse_left.of_range_eq h.system_left (hsys 0 h0I) fun i => ⟨i, (hr₀ i).symm⟩
  have ht₁ : IsTransverse α (levelGraph G r 0 1) :=
    h.transverse_right.of_range_eq h.system_right (hsys 1 h1I) fun i => ⟨i, (hr₁ i).symm⟩
  suffices Relation.EqvGen R (levelGraph G r 0 0) (levelGraph G r 0 1) from
    ((Relation.EqvGen.rel _ _ (hR.range_eq _ _ h.system_left (hsys 0 h0I) h.transverse_left ht₀
      hr₀)).trans _ _ _ this).trans _ _ _
      (Relation.EqvGen.rel _ _ (hR.range_eq _ _ h.system_right (hsys 1 h1I) h.transverse_right
        ht₁ hr₁)).symm
  by_cases hreg : ∀ t ∈ Icc (0 : ℝ) 1, IsTransverse α (levelGraph G r 0 t)
  · exact eqvGen_levels hR hG hr hr1 hz subset_rfl isPreconnected_Icc hreg h0I h1I
  -- the level of the tangency
  simp only [IsTransverse, not_forall, exists_prop, not_not] at hreg
  obtain ⟨t₀, ht, j₀, i₀, σ₀, u₀, he, htan⟩ := hreg
  rw [hlg] at he htan
  have huniq : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → IsTransverse α (levelGraph G r 0 t) := by
    intro t htI hne j i σ u he' hA
    rw [hlg] at he' hA
    have hp : G i (u, t * (r * Real.sin u)) = G i₀ (u₀, t₀ * (r * Real.sin u₀)) :=
      hone ⟨i, j, σ, u, t, htI, he', rfl, hA⟩ ⟨i₀, j₀, σ₀, u₀, t₀, ht, he, rfl, htan⟩
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, |t * (r * Real.sin v)| < 1 := fun t ht v => by
      rw [abs_mul, abs_of_nonneg ht.1, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_left (by positivity) ht.2).trans_lt
        ((mul_le_of_le_one_right hr.le (Real.abs_sin_le_one v)).trans_lt hr1)
    obtain rfl := hG.eq_of_apply_eq i i₀ (_, _) (_, _) (hb t htI u) (hb t₀ ht u₀) hp
    obtain ⟨hy, k, hk⟩ := (hG.isBand i).injective (_, _) (_, _) (hb t htI u) (hb t₀ ht u₀) hp
    simp only at hy hk
    rw [show u = u₀ + k * (2 * π) by linarith, Real.sin_add_int_mul_two_pi] at hy
    refine hne (mul_right_cancel₀ (mul_ne_zero hr.ne' fun hsin => ?_) hy)
    exact hz i j₀ σ₀ u₀ hsin (by simpa [hsin] using he)
  have ht0 : 0 < t₀ := ht.1.lt_of_ne fun e => by
    subst e
    exact ht₀ j₀ i₀ σ₀ u₀ (by rw [hlg]; exact he) (by rw [hlg]; exact htan)
  have ht1 : t₀ < 1 := ht.2.lt_of_ne fun e => by
    subst e
    exact ht₁ j₀ i₀ σ₀ u₀ (by rw [hlg]; exact he) (by rw [hlg]; exact htan)
  obtain ⟨e, he1, q, ρ, htang⟩ := exists_isTangencyAt hG hα hr hr1 ht hz he htan
    (fun i j σ u he' hA => hone ⟨i, j, σ, u, t₀, ht, he', rfl, hA⟩
      ⟨i₀, j₀, σ₀, u₀, t₀, ht, he, rfl, htan⟩) (hnd i₀ j₀ σ₀ u₀ t₀ ht he htan)
  simp only [levelWave, ← mul_assoc] at htang
  obtain ⟨c, hfin, hc0, hc⟩ := ((hR.finger _ _ i₀ u₀ q ρ
    (isBandFamily_levelBand hG hr.le hr1 ht) htang).and
      (Ioo_mem_nhdsGT (lt_min ht0 (sub_pos.2 ht1)))).exists
  rw [lt_min_iff] at hc
  have hlow : t₀ - c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhigh : t₀ + c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlo := eqvGen_levels hR hG hr hr1 hz (Icc_subset_Icc_right hlow.2) isPreconnected_Icc
    (fun t ht' => huniq t ⟨ht'.1, ht'.2.trans hlow.2⟩ (by linarith [ht'.2]))
    (left_mem_Icc.2 hlow.1) (right_mem_Icc.2 hlow.1)
  have hhi := eqvGen_levels hR hG hr hr1 hz (Icc_subset_Icc_left hhigh.1) isPreconnected_Icc
    (fun t ht' => huniq t ⟨hhigh.1.trans ht'.1, ht'.2⟩ (by linarith [ht'.1]))
    (left_mem_Icc.2 hhigh.2) (right_mem_Icc.2 hhigh.2)
  rcases he1 with rfl | rfl <;>
    simp only [bandGraph_levelBand G hr1, mul_one, mul_neg, neg_neg, ← sub_eq_add_neg] at hfin
  · have hmid := Relation.EqvGen.rel _ _ (hfin (hsys _ hhigh) (hsys _ hlow)
      (huniq _ hhigh (by linarith)) (huniq _ hlow (by linarith)))
    exact (hlo.trans _ _ _ hmid).trans _ _ _ hhi
  · have hmid := (Relation.EqvGen.rel _ _ (hfin (hsys _ hlow) (hsys _ hhigh)
      (huniq _ hlow (by linarith)) (huniq _ hhigh (by linarith)))).symm
    exact (hlo.trans _ _ _ hmid).trans _ _ _ hhi

/-- **The ends of an isotopy** are related by small translates and fingers. -/
theorem eqvGen_of_isotopy [CompactSpace S] [Fintype n] [Finite m] (hR : HasSmallMoves K α R)
    (hK : IsClosed K) (hr : 0 < r) (hr1 : r < 1) (hα : IsCircleSystem ∅ α) {γ : n → ℝ × ℝ → S}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hsys : ∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K fun i θ => γ i (t, θ))
    (hper : ∀ i t θ, γ i (t, θ + 2 * π) = γ i (t, θ))
    (h0 : IsTransverse α fun i θ => γ i (0, θ)) (h1 : IsTransverse α fun i θ => γ i (1, θ)) :
    Relation.EqvGen R (fun i θ => γ i (0, θ)) fun i θ => γ i (1, θ) := by
  have h := exists_elementarySteps hK hr hr1 hα hγ hsys hper h0 h1
  generalize (fun i θ => γ i (1, θ)) = Y at h ⊢
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.trans _ _ _ (eqvGen_of_isElementaryStep hR hα hr hr1 hs)

end FarFloer.Signs

end

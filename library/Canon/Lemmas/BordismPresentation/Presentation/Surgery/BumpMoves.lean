/-
Bump systems of one Morse function and the values of its perturbations.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabStable
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueLocal
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueUnique

/-!
# Changing bumps

The value is constant along continuous curves in smooth families as long as the critical values
stay distinct.  Small perturbations of a Morse function by two bump systems at once keep the
critical points and add the coefficients to the values, so two systems give the same small
perturbations up to the values.

## Main results

* `BordismPresentation.Surgery.Rules.hasValue_iff_of_curve`: constancy along a curve.
* `BordismPresentation.Surgery.IsBumpSystem.eventually_add_add`: two systems at once.
* `BordismPresentation.Surgery.Rules.eventually_hasValue_iff_bumps`: change of bumps.
* `BordismPresentation.Surgery.IsBumpSystem.exists_equiv`: two systems differ by a bijection.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

universe v u

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ}
  {n : ℕ} {c : Fin n → W.carrier} {φ φ' : Fin n → W.carrier → ℝ}

namespace IsBumpSystem

/-- A perturbation by bumps is smooth jointly in the coefficients and the point. -/
theorem contMDiff_sum (hB : IsBumpSystem W f c φ) :
    ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
      fun q : (Fin n → ℝ) × W.carrier => ∑ i, q.1 i * φ i q.2 :=
  ContMDiff.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_fst).mul
      ((hB.contMDiff i).comp contMDiff_snd)

/-- The perturbations by bumps of a Morse function are a family adapted to common collars. -/
theorem exists_collar (hB : IsBumpSystem W f c φ) (h : IsMorseFunctionOn W f a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ lam : Fin n → ℝ,
      (∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        f (W.inCollar p) + ∑ i, lam i * φ i (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        f (W.outCollar p) + ∑ i, lam i * φ i (W.outCollar p) = b - p.1.1 0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := h.outCollar
  obtain ⟨ε₃, hε₃, h₃⟩ := hB.collar
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun lam => ⟨fun p hp => ?_,
    fun p hp => ?_⟩⟩ <;> simp only [lt_min_iff] at hp
  · simp [h₁ p hp.1, fun i => (h₃ i).1 p hp.2.2]
  · simp [h₂ p hp.2.1, fun i => (h₃ i).2 p hp.2.2]

/-- Near its points a perturbation is the function plus a constant. -/
theorem eventuallyEq_add (hB : IsBumpSystem W f c φ) (lam : Fin n → ℝ) (i : Fin n) :
    (fun x => f x + ∑ j, lam j * φ j x) =ᶠ[𝓝 (c i)] fun x => f x + lam i := by
  filter_upwards [hB.eventuallyEq_one i, eventually_all.2 fun j =>
    eventually_imp_distrib_left.2 fun hj : j ≠ i => hB.eventuallyEq_zero j i hj] with x hx hx'
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hx' j hj]) (by simp), hx, mul_one]

/-- Two bump systems of one function differ by a bijection of the indices. -/
theorem exists_equiv {n' : ℕ} {c' : Fin n' → W.carrier} {ψ : Fin n' → W.carrier → ℝ}
    (hB : IsBumpSystem W f c φ) (hB' : IsBumpSystem W f c' ψ) :
    ∃ perm : Fin n ≃ Fin n', (∀ i, c' (perm i) = c i) ∧
      IsBumpSystem W f c fun i => ψ (perm i) := by
  have hex : ∀ i, ∃ k, c' k = c i := fun i =>
    hB'.range_eq.ge (hB.range_eq.le (mem_range_self i))
  choose perm hpi using hex
  have hbij : Bijective perm := by
    refine ⟨fun i j e => hB.injective (by rw [← hpi i, ← hpi j, e]), fun k => ?_⟩
    obtain ⟨i, hi⟩ := hB.range_eq.ge (hB'.range_eq.le (mem_range_self k))
    exact ⟨i, hB'.injective ((hpi i).trans hi)⟩
  refine ⟨Equiv.ofBijective perm hbij, hpi, hB.injective, hB.range_eq, fun i => hB'.contMDiff _,
    fun i => ?_, fun i j hij => ?_, ?_⟩
  · exact hpi i ▸ hB'.eventuallyEq_one (perm i)
  · exact hpi j ▸ hB'.eventuallyEq_zero (perm i) (perm j) (hbij.1.ne hij)
  · exact hB'.collar.imp fun ε hε => ⟨hε.1, fun i => hε.2 (perm i)⟩

/-- **Two systems at once.**  Small perturbations by both keep the critical points and add both
coefficients to the values. -/
theorem eventually_add_add (hB : IsBumpSystem W f c φ) (hB' : IsBumpSystem W f c φ')
    (h : IsMorseFunctionOn W f a b) :
    ∀ᶠ q : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 0,
      IsMorseFunctionOn W (fun x => f x + ∑ i, q.1 i * φ' i x + ∑ i, q.2 i * φ i x) a b ∧
      IsBumpSystem W (fun x => f x + ∑ i, q.1 i * φ' i x + ∑ i, q.2 i * φ i x) c φ ∧
      ∀ i, f (c i) + ∑ j, q.1 j * φ' j (c i) + ∑ j, q.2 j * φ j (c i) =
        f (c i) + q.1 i + q.2 i := by
  obtain ⟨ε, hε, hcol⟩ := hB'.exists_collar h
  let K : (Fin n → ℝ) → W.carrier → ℝ := fun e x => f x + ∑ i, e i * φ' i x
  have hK0 : K 0 = f := funext fun x => by simp [K]
  have h0 : IsMorseFunctionOn W (K 0) a b := hK0.symm ▸ h
  have hB0 : IsBumpSystem W (K 0) c φ := hK0.symm ▸ hB
  obtain ⟨d, hd0, hdc, hev⟩ := hB0.exists_family
    ((h.contMDiff.comp contMDiff_snd).add hB'.contMDiff_sum)
    ⟨ε, hε, Eventually.of_forall fun e => hcol e⟩ h0
  have hsep : ∀ᶠ e in 𝓝 (0 : Fin n → ℝ), ∀ i j, j ≠ i → d e j ≠ c i :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hji => by
      have ht : Tendsto (fun e => d e j) (𝓝 0) (𝓝 (c j)) := by
        have := (continuousAt_apply j (d 0)).comp hdc.self_of_nhds
        rw [show c j = d 0 j from (congrFun hd0 j).symm]
        exact this.tendsto
      exact ht.eventually_ne (hB.injective.ne hji)
  have hfst : Tendsto (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt
  filter_upwards [hev, hfst.eventually hsep] with q hq hne
  obtain ⟨hmK, hBK, hm, hBq, hval⟩ := hq
  have hde : d q.1 = c := funext fun i => by
    have hcrit : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K q.1) (c i) :=
      (Manifold.isCriticalPoint_congr_add_const (hB'.eventuallyEq_add q.1 i)).2
        (hB.range_eq.le (mem_range_self i))
    obtain ⟨j, hj⟩ := hBK.range_eq.ge hcrit
    rcases eq_or_ne j i with rfl | hji
    · exact hj
    · exact absurd hj (hne i j hji)
  rw [hde] at hBq
  refine ⟨hm, hBq, fun i => ?_⟩
  have h1 := hval i
  rw [hde] at h1
  rw [h1]
  exact congrArg (· + q.2 i) (hB'.eventuallyEq_add q.1 i).self_of_nhds

end IsBumpSystem

namespace Rules

variable {D : Type u} [Category.{v} D] (R : Rules D)

/-- **Constancy along curves.**  Along a continuous curve in a smooth family adapted to common
collars on which the critical values stay distinct the value does not change. -/
theorem hasValue_iff_of_curve {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {K : P → W.carrier → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : P × W.carrier => K q.1 q.2)
    {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ e, (∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        K e (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        K e (W.outCollar p) = b - p.1.1 0)
    {γ : ℝ → P} (hγ : ContinuousOn γ (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunctionOn W (K (γ t)) a b)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1,
      InjOn (K (γ t)) {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (K (γ t)) x})
    (v : R.obj L ⟶ R.obj M) :
    R.HasValue W (K (γ 0)) a b v ↔ R.HasValue W (K (γ 1)) a b v := by
  have hlc : IsLocallyConstant fun t : I => {w | R.HasValue W (K (γ t)) a b w} := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨w, hw⟩ := R.exists_hasValue (hm t t.2) (hinj t t.2)
    have hev := hw.eventually hK ⟨ε, hε, Eventually.of_forall hcol⟩
    filter_upwards [((continuousOn_iff_continuous_domRestrict.1 hγ).continuousAt
      (x := t)).eventually hev] with s hs
    ext z
    exact ⟨fun hz => hz.unique hs ▸ hw, fun hz => hz.unique hw ▸ hs⟩
  exact Set.ext_iff.1 (hlc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩) v

/-- **Change of bumps.**  Small perturbations by two systems with the same coefficients and
distinct values have the same value. -/
theorem eventually_hasValue_iff_bumps (h : IsMorseFunctionOn W f a b)
    (hB : IsBumpSystem W f c φ) (hB' : IsBumpSystem W f c φ') :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℝ), Injective (fun i => f (c i) + lam i) → ∀ v,
      (R.HasValue W (fun x => f x + ∑ i, lam i * φ i x) a b v ↔
        R.HasValue W (fun x => f x + ∑ i, lam i * φ' i x) a b v) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hB.eventually_add_add hB' h)
  obtain ⟨ε, hε, hcol⟩ := hB'.exists_collar h
  obtain ⟨ε', hε', hφ⟩ := hB.collar
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hδ] with lam hlam hinj v
  let K : (Fin n → ℝ) × (Fin n → ℝ) → W.carrier → ℝ :=
    fun q x => f x + ∑ i, q.1 i * φ' i x + ∑ i, q.2 i * φ i x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, dist (t • lam, (1 - t) • lam) 0 < δ := fun t ht => by
    rw [dist_zero_right, Prod.norm_def, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    have hl : ‖lam‖ < δ := mem_ball_zero_iff.1 hlam
    exact max_lt
      ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hl)
      ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans_lt hl)
  have hcurve := R.hasValue_iff_of_curve (K := K) (a := a) (b := b) (W := W)
    (((h.contMDiff.comp contMDiff_snd).add
      (hB'.contMDiff_sum.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))).add
      (hB.contMDiff_sum.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
    (lt_min hε hε') (fun q => ⟨fun p hp => ?_, fun p hp => ?_⟩)
    (γ := fun t => (t • lam, (1 - t) • lam)) (Continuous.continuousOn (by fun_prop))
    (fun t ht => (hball (hmem t ht)).1) (fun t ht => ?_) v
  · simpa [K] using hcurve
  · simp only [K, fun i => (hφ i).1 p (hp.trans_le (min_le_right _ _)), mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (hcol q.1).1 p (hp.trans_le (min_le_left _ _))
  · simp only [K, fun i => (hφ i).2 p (hp.trans_le (min_le_right _ _)), mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (hcol q.1).2 p (hp.trans_le (min_le_left _ _))
  · obtain ⟨-, hBt, hval⟩ := hball (hmem t ht)
    rw [← hBt.range_eq]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    refine congrArg c (hinj ?_)
    have e' := ((hval i).symm.trans e).trans (hval j)
    simp only [Pi.smul_apply, smul_eq_mul] at e'
    linarith

end Rules

end BordismPresentation.Surgery

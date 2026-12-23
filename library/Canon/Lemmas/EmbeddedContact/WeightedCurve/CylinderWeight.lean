/-
Cylinders over orbit sets as holomorphic curves with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartMap
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Cylinders over orbit sets

A sequence of sets that converges to cylinders over closed orbits has eventually the right numbers
of intersections with discs across these cylinders.

## Main results

* `EmbeddedContact.cylinderWeight_eq`: the multiplicity on the cylinder over an orbit.
* `EmbeddedContact.Ends.IsFibredChart.isHolomorphicMap_cylinder`: discs in the cylinder over an
  orbit are holomorphic.
* `EmbeddedContact.Ends.IsFibredChart.eventually_eq`: intersections with a disc across the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {q q' : Set M →₀ ℕ}
  {C : Set M} {σ : ℤˣ} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

namespace Ends.IsFibredChart

/-- The points of the cylinder over the orbit have coordinates. -/
theorem exists_eq (h : IsFibredChart α X σ C K Φ) {p : ℝ × M} (hp : p.2 ∈ C) :
    ∃ w : ℂ, Φ (w.re, w.im, 0) = p := by
  obtain ⟨γ, T, hγ, rfl, h1, -⟩ := h.exists_isReebOrbit
  obtain ⟨t, ht⟩ := hp
  have hT : ((σ : ℤ) : ℝ) * T ≠ 0 := mul_ne_zero (by simp) hγ.1.ne'
  refine ⟨⟨p.1 / ((σ : ℤ) * T), t / ((σ : ℤ) * T)⟩, (h1 _ _).trans ?_⟩
  rw [mul_div_cancel₀ _ hT, mul_div_cancel₀ _ hT, ht]

/-- The cylinder over the orbit in the coordinates. -/
theorem mem_iff (h : IsFibredChart α X σ C K Φ) {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) :
    (Φ p).2 ∈ C ↔ p.2.2 = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨w, hw⟩ := h.exists_eq h1
    obtain ⟨k, hk⟩ := h.exists_eq_add _ _ (by simp) hp hw
    simp [hk]
  · obtain ⟨γ, T, -, rfl, h2, -⟩ := h.exists_isReebOrbit
    obtain ⟨s, t, z⟩ := p
    obtain rfl : z = 0 := h1
    rw [h2]
    exact mem_range_self _

/-- **Discs in the cylinder** over the orbit are holomorphic. -/
theorem isHolomorphicMap_cylinder (h : IsFibredChart α X σ C K Φ) (w : ℂ) (r : ℝ) :
    IsHolomorphicMap X univ fun z : ℂ => Φ ((w + r * z).re, (w + r * z).im, 0) := by
  let E : ℂ →L[ℝ] ℝ × ℝ × ℂ := Complex.reCLM.prod (Complex.imCLM.prod 0)
  have h1 (z : ℂ) : HasFDerivAt (fun z : ℂ => E (w + r * z)) (r • E) z := by
    have h2 : (fun z : ℂ => E (w + r * z)) = fun z => E w + (r • E) z := funext fun z => by
      rw [map_add, ← Complex.real_smul, map_smul, smul_apply]
    exact h2 ▸ (r • E).hasFDerivAt.const_add (E w)
  refine h.isHolomorphicMap (f := fun z => E (w + r * z)) isOpen_univ
    (E.contDiff.comp (by fun_prop)).contDiffOn (fun z _ => by simp [E]) fun z _ => ?_
  rw [(h1 z).fderiv]
  have h2 := congrArg (r • ·) (h.apply_height (w + r * z).im)
  simpa [E, ← map_smul] using h2.symm

/-- Points of the cylinder near a point of a disc lie in the disc. -/
theorem eventually_exists (h : IsFibredChart α X σ C K Φ) (w : ℂ) {r : ℝ} (hr : r ≠ 0) {U : Set ℂ}
    (hU : U ∈ 𝓝 0) : ∀ᶠ p in 𝓝 (Φ (w.re, w.im, 0)), p.2 ∈ C →
      ∃ z ∈ U, Φ ((w + r * z).re, (w + r * z).im, 0) = p := by
  rw [← (h.isLocalDiffeomorphAt (p := (w.re, w.im, 0)) (by simp)).map_nhds_eq', eventually_map]
  have h1 : Tendsto (fun p : ℝ × ℝ × ℂ => ((r : ℂ)⁻¹ * (Complex.equivRealProdCLM.symm (p.1, p.2.1)
      - w) : ℂ)) (𝓝 (w.re, w.im, 0)) (𝓝 0) := by
    have h2 : Continuous fun p : ℝ × ℝ × ℂ => ((r : ℂ)⁻¹ * (Complex.equivRealProdCLM.symm
      (p.1, p.2.1) - w) : ℂ) := by fun_prop
    have h3 := h2.tendsto (w.re, w.im, 0)
    have h4 : Complex.equivRealProdCLM.symm (w.re, w.im) = w :=
      Complex.equivRealProdCLM.symm_apply_apply w
    simpa [h4] using h3
  have h2 : ∀ᶠ p : ℝ × ℝ × ℂ in 𝓝 (w.re, w.im, 0), ‖p.2.2‖ < 1 :=
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℂ => ‖p.2.2‖).continuousAt.eventually_lt_const
      (by simp)
  filter_upwards [h1 hU, h2] with p hp hp2 hpC
  refine ⟨_, hp, ?_⟩
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr), add_sub_cancel]
  exact congrArg Φ (Prod.ext rfl (Prod.ext rfl ((h.mem_iff hp2).1 hpC).symm))

end Ends.IsFibredChart

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of the cylinders over an orbit set. -/
theorem cylinderWeight_ne_zero_iff {p : ℝ × M} :
    cylinderWeight q p ≠ 0 ↔ ∃ C ∈ q.support, p.2 ∈ C := by
  simp only [cylinderWeight, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_filter, not_forall,
    exists_prop, and_assoc]
  exact exists_congr fun C =>
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Finsupp.mem_support_iff.1 h.1⟩⟩

/-- The multiplicity on the cylinder over an orbit. -/
theorem cylinderWeight_eq [T2Space M] (hα : IsContactForm o α) (hq : IsOrbitSet α q)
    (hC : C ∈ reebOrbits α) {p : ℝ × M} (hp : p.2 ∈ C) : cylinderWeight q p = q C := by
  classical
  rw [cylinderWeight, Finset.sum_filter, Finset.sum_eq_single C]
  · rw [if_pos hp]
  · intro C' hC' h
    exact if_neg fun h' => h (eq_of_mem_reebOrbits hα (hq C' hC') hC h' hp)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Discs that miss a set** do not count. -/
theorem IsDiscCount.eq_zero {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} (hc : IsDiscCount Z c)
    {D : ℂ → ℝ × M} (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∉ Z) : c D = 0 := by
  simpa using hc.eq_sum D ∅ hD (by simp) (by simp) fun z hz h' =>
    (h z (mem_closedBall_zero_iff.2 hz) h').elim

/-- The discs across the cylinder over an orbit are transverse to it. -/
theorem Ends.IsFibredChart.intersectionSign_ne_zero (h : IsFibredChart α X σ C K Φ)
    (hα : IsContactForm o α) : intersectionSign α (fun z : ℂ => Φ (z.re, z.im, 0))
      (fun z : ℂ => Φ (0, 0, (1 / 2 : ℝ) * z)) 0 0 ≠ 0 := by
  let E : ℂ →L[ℝ] ℝ × ℝ × ℂ := Complex.reCLM.prod (Complex.imCLM.prod 0)
  let F : ℂ →L[ℝ] ℝ × ℝ × ℂ := (0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℝ).prod
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ))
  have hF : (fun z : ℂ => Φ (0, 0, (1 / 2 : ℝ) * z)) = fun z => Φ (F z) := rfl
  have hE : (fun z : ℂ => Φ (z.re, z.im, 0)) = fun z => Φ (E z) := rfl
  have hs (s : SignType) : (s : ℤ) ≠ 0 ↔ s ≠ 0 := by revert s; decide
  rw [intersectionSign, hE, hF, h.pairDeriv_comp E.differentiableAt,
    h.pairDeriv_comp E.differentiableAt, h.pairDeriv_comp F.differentiableAt,
    h.pairDeriv_comp F.differentiableAt, E.fderiv, F.fderiv, map_zero, map_zero, hs, sign_ne_zero,
    volume_ne_zero_iff hα]
  have h1 : LinearIndependent ℝ ![E 1, E Complex.I, F 1, F Complex.I] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp [Fin.sum_univ_four, E, F, Complex.ext_iff] at hg
    simp [Fin.forall_fin_succ, hg]
  let L : ℝ × ℝ × ℂ →ₗ[ℝ] ℝ × Space := chartDeriv Φ (0, 0, 0)
  have h2 : (![L (E 1), L (E Complex.I), L (F 1), L (F Complex.I)] : Fin 4 → _) =
      L ∘ ![E 1, E Complex.I, F 1, F Complex.I] := funext fun i => by fin_cases i <;> rfl
  exact h2 ▸ h1.map' L (LinearMap.ker_eq_bot.2 (h.injective_chartDeriv _ (by simp)))

/-- **A disc across the cylinder** over an orbit sees its multiplicity. -/
theorem Ends.IsFibredChart.eventually_eq [T2Space M]
    (h : IsFibredChart α X σ C K Φ) (hα : IsContactForm o α) (hq : IsOrbitSet α q)
    (hC : ∀ C' ∈ q.support, C' ≠ C → ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → (Φ p).2 ∉ C')
    {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} (hc : ∀ n, IsDiscCount (Z n) (c n)) {a : ℕ → ℝ}
    (hZ : TendstoCurve α X univ Z c a (cylinderWeight q)) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (Φ (0, 0, (1 / 2 : ℝ) * z))) =
      intersectionSign α (fun z : ℂ => Φ (z.re, z.im, 0)) (fun z : ℂ => Φ (0, 0, (1 / 2 : ℝ) * z))
        0 0 * q C := by
  let D (z : ℂ) : ℝ × M := Φ (0, 0, (1 / 2 : ℝ) * z)
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D :=
    h.contMDiff.comp (ContDiff.contMDiff (by fun_prop))
  have hr : C ∈ reebOrbits α := by
    obtain ⟨γ, T, hγ, hγC, -⟩ := h.exists_isReebOrbit
    exact ⟨γ, T, hγ, hγC⟩
  have h0 : (Φ (0, 0, 0)).2 ∈ C := (h.mem_iff (by simp)).2 rfl
  -- near the orbit the support is the cylinder over it
  have h1 {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) (hm : cylinderWeight q (Φ p) ≠ 0) : (Φ p).2 ∈ C := by
    obtain ⟨C', hC', h'⟩ := cylinderWeight_ne_zero_iff.1 hm
    by_contra hne
    exact hC C' hC' (fun e => hne (e ▸ h')) p hp h'
  have h2 {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖((1 / 2 : ℝ) * z : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real]
    have := mem_closedBall_zero_iff.1 hz
    norm_num
    linarith
  by_cases hqC : q C = 0
  · filter_upwards [hZ.eventually_notMem (D '' closedBall 0 1)
      ((isCompact_closedBall _ _).image hD.continuous) (subset_univ _) (by
        rintro - ⟨z, hz, rfl⟩
        by_contra hm
        exact hm ((cylinderWeight_eq hα hq hr (h1 (h2 hz) hm)).trans hqC))] with n hn
    rw [hqC, Nat.cast_zero, mul_zero]
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (raise (a n) : ℝ × M → ℝ × M) := by
      have h5 (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
          (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun p : ℝ × M => (f p.1, p.2)) :=
        (hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      exact h5 (fun s => s + a n) (by fun_prop)
    have h4 := h3.comp hD
    exact (hc n).eq_zero h4 fun z hz => hn _ ⟨z, hz, rfl⟩
  · have h3 : IsHolomorphicMap X univ fun z : ℂ => Φ (z.re, z.im, 0) := by
      simpa using h.isHolomorphicMap_cylinder 0 1
    have h4 : cylinderWeight q (Φ (0, 0, 0)) = q C := cylinderWeight_eq hα hq hr h0
    have h5 := hZ.eventually_eq (fun z : ℂ => Φ (z.re, z.im, 0)) D
      ⟨h3.1.mono (subset_univ _), fun z _ => h3.2 z (mem_univ z)⟩ hD (fun _ _ => mem_univ _)
      (by simp [D]) (fun U hU => ?_) (fun z hz => ⟨fun hm => ?_, ?_⟩)
      (h.intersectionSign_ne_zero hα)
    · exact (show cylinderWeight q (Φ (Complex.re 0, Complex.im 0, 0)) = q C from h4) ▸ h5
    · have h6 := h.eventually_exists 0 one_ne_zero hU
      have h7 : ∀ᶠ p in 𝓝 (Φ (0, 0, 0)), ∃ x : ℝ × ℝ × ℂ, ‖x.2.2‖ < 1 ∧ Φ x = p := by
        rw [← (h.isLocalDiffeomorphAt (p := (0, 0, 0)) (by simp)).map_nhds_eq', eventually_map]
        have h8 : Continuous fun p : ℝ × ℝ × ℂ => ‖p.2.2‖ := by fun_prop
        filter_upwards [h8.continuousAt.eventually_lt_const
          (by simp : ‖((0 : ℝ), (0 : ℝ), (0 : ℂ)).2.2‖ < 1)] with x hx using ⟨x, hx, rfl⟩
      simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_one, one_mul, zero_add] at h6
      simp only [Complex.zero_re, Complex.zero_im, h4]
      filter_upwards [h6, h7] with p hp6 hp7 hm
      obtain ⟨x, hx, rfl⟩ := hp7
      exact ⟨cylinderWeight_eq hα hq hr (h1 hx hm), hp6 (h1 hx hm)⟩
    · simpa using (h.mem_iff (h2 hz)).1 (h1 (h2 hz) hm)
    · rintro rfl
      simpa [D, h4] using hqC

end EmbeddedContact

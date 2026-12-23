/-
Discs that meet a limit of curves in one simple point.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveStokes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscSum
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Leaves
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Resolution
import Canon.Lemmas.SeibergWitten.SpinorFlow.CompactImage

/-!
# Discs across a limit of curves

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_disc`: a disc in a curve about a point.
* `EmbeddedContact.IsResolution.eventually_eq`: a disc that meets the surfaces of the limit in one
  simple point, across them.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes Manifold3

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

/-- **A disc in a holomorphic curve** about a given point. -/
theorem Parametrisation.IsTamedCurve.exists_disc (hu : u.IsTamedCurve α X) {ζ : u.Domain}
    (hζ : ζ ∈ u.interior) : ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = u.map ζ ∧
      (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ z in 𝓝 ζ, ∃ x ∈ U, φ x = u.map z) ∧
      (∀ f : ℂ → ℝ × M, intersectionSign α f φ 0 0 = intersectionSign α f u.map 0 ζ) ∧
      (curveDeriv u ζ ≠ 0 → curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0) := by
  have := hu.2.1
  have := hu.2.2.2.1
  set χ := chartAt ℂ ζ
  have hχ : ζ ∈ χ.source := mem_chart_source ℂ ζ
  have hO : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  have h1 := hu.isHolomorphicMap_chart ζ
  have hU : IsOpen (χ.target ∩ χ.symm ⁻¹' u.interior) := χ.isOpen_inter_preimage_symm hO
  obtain ⟨ρ, hρ, h2⟩ := Metric.isOpen_iff.1 hU (χ ζ) ⟨χ.map_source hχ, by
    rwa [mem_preimage, χ.left_inv hχ]⟩
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 u.map ζ :=
    (hu.2.2.2.2.1.contMDiffAt (hO.mem_nhds hζ)).of_le (by simp)
  have h4 := contMDiffAt_comp_chartAt_symm h3
  refine ⟨fun x => (u.map ∘ χ.symm) (χ ζ + ρ * x), h1.comp hU isOpen_ball
    (θ := fun x => χ ζ + ρ * x) (by fun_prop) fun x hx => h2 ?_,
    by simp [χ.left_inv hχ], fun U hU => ?_, fun f => ?_, mt fun h => ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hx)
  · have h5 : Tendsto (fun z => (χ z - χ ζ) / ρ) (𝓝 ζ) (𝓝 0) := by
      have h5 : ContinuousAt (fun z => (χ z - χ ζ) / ρ) ζ :=
        ((χ.continuousAt hχ).sub continuousAt_const).div_const _
      simpa [ContinuousAt] using h5
    filter_upwards [h5.eventually hU, χ.open_source.mem_nhds hχ] with z hz hzs
    refine ⟨_, hz, ?_⟩
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), add_sub_cancel, Function.comp_apply,
      χ.left_inv hzs]
  · rw [intersectionSign_add_mul (h4.mdifferentiableAt one_ne_zero) hρ.ne', intersectionSign,
      pairDeriv_comp_chartAt_symm h3]
    rfl
  · ext1 v
    have h5 := pairDeriv_add_mul (w := χ ζ) (ρ := ρ) (z := 0) (D := u.map ∘ χ.symm)
      (by simpa using h4.mdifferentiableAt one_ne_zero) (v / ρ)
    rw [mul_zero, add_zero, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'),
      pairDeriv_comp_chartAt_symm h3] at h5
    exact h5.symm.trans (DFunLike.congr_fun h (v / ρ))

namespace IsResolution

variable {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {v : ↥𝒞.support → Parametrisation M}
  (hv : IsResolution α X p m 𝒞 v) {q : ℝ × M}
include hv

theorem currentWeight_ne_zero_iff : currentWeight 𝒞 q ≠ 0 ↔ (fibre v q).Nonempty := by
  classical
  rw [currentWeight, Ne, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨S, hS, -⟩
    obtain ⟨hS, hq⟩ := Finset.mem_filter.1 hS
    obtain ⟨z, hz, h⟩ := (hv.image_eq ⟨S, hS⟩).ge hq
    exact ⟨⟨⟨S, hS⟩, z⟩, hz, h⟩
  · rintro ⟨⟨S, z⟩, hz, h⟩
    exact ⟨S, Finset.mem_filter.2 ⟨S.2, hv.image_eq S ▸ ⟨z, hz, h⟩⟩, Finsupp.mem_support_iff.1 S.2⟩

theorem currentWeight_eq {k : ↥𝒞.support} (hq : (fibre v q).Nonempty)
    (hk : ∀ r ∈ fibre v q, r.1 = k) : currentWeight 𝒞 q = 𝒞 (k : Set (ℝ × M)) := by
  classical
  rw [currentWeight, Finset.sum_eq_single (k : Set (ℝ × M)) (fun S hS hne => ?_) fun hS => ?_]
  · obtain ⟨hS, hq⟩ := Finset.mem_filter.1 hS
    obtain ⟨z, hz, h⟩ := (hv.image_eq ⟨S, hS⟩).ge hq
    exact (hne (congrArg Subtype.val (hk ⟨⟨S, hS⟩, z⟩ ⟨hz, h⟩))).elim
  · obtain ⟨r, hr⟩ := hq
    obtain rfl := hk r hr
    exact (hS (Finset.mem_filter.2 ⟨r.1.2, hv.image_eq r.1 ▸ ⟨r.2, hr.1, hr.2⟩⟩)).elim

/-- **Discs that meet the limit in one simple point**, across it, see its multiplicity. -/
theorem eventually_eq [T2Space M] (hα : IsContactForm o α) {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ∀ k, IsFramedSurface α ψ (v k)) {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
    {a : ℕ → ℝ} (hZ : TendstoCurve α X univ Z c a (currentWeight 𝒞)) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {r : Σ k, (v k).Domain}
    (hr : r ∈ fibre v (D 0)) (hr' : ∀ z, ‖z‖ ≤ 1 → ∀ r' ∈ fibre v (D z), z = 0 ∧ r' = r)
    (hs : intersectionSign α D (v r.1).map 0 r.2 ≠ 0) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (D z)) =
      𝒞 (r.1 : Set (ℝ × M)) * intersectionSign α D (v r.1).map 0 r.2 := by
  obtain ⟨φ, h1, h2, h3, h4, -⟩ := (hv.isTamedCurve r.1).exists_disc hr.1
  have h5 : φ 0 = D 0 := h2.trans hr.2
  have h6 : currentWeight 𝒞 (D 0) = 𝒞 (r.1 : Set (ℝ × M)) :=
    hv.currentWeight_eq ⟨r, hr⟩ fun r' h => congrArg Sigma.fst (hr' 0 (by simp) r' h).2
  have h7 := hZ.eventually_eq φ D h1 hD (mapsTo_univ _ _) h5.symm (fun U hU => ?_) (fun z hz => ?_)
    (by rwa [intersectionSign_comm h5, h4])
  · rwa [h5, h6, intersectionSign_comm h5, h4, mul_comm] at h7
  · rw [h5, h6]
    have h8 : Sigma.mk r.1 '' {z | ∃ x ∈ U, φ x = (v r.1).map z} ∈ 𝓝ˢ (fibre v (D 0)) := by
      have h8 : fibre v (D 0) = {r} :=
        Subset.antisymm (fun r' h => (hr' 0 (by simp) r' h).2) (singleton_subset_iff.2 hr)
      rw [h8, nhdsSet_singleton]
      exact isOpenMap_sigmaMk.image_mem_nhds (h3 U hU)
    filter_upwards [eventually_fibre_subset hα hψ h8] with q hq hqw
    obtain ⟨r', h9⟩ := hv.currentWeight_ne_zero_iff.1 hqw
    refine ⟨hv.currentWeight_eq ⟨r', h9⟩ fun r'' h => ?_, ?_⟩
    · obtain ⟨z, -, rfl⟩ := hq h
      rfl
    · obtain ⟨z, ⟨x, hx, h⟩, rfl⟩ := hq h9
      exact ⟨x, hx, h.trans h9.2⟩
  · refine hv.currentWeight_ne_zero_iff.trans ⟨fun ⟨r', h⟩ =>
      (hr' z (mem_closedBall_zero_iff.1 hz) r' h).1, ?_⟩
    rintro rfl
    exact ⟨r, hr⟩

end IsResolution

end EmbeddedContact

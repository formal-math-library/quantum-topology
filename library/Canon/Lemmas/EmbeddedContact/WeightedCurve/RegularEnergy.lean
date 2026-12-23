/-
Regular points of curves at which they have energy.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Cylinders
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Densities
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Regular
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularLimit
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Regular points with energy

A holomorphic curve with multiplicities consists of cylinders over closed Reeb orbits, or there is a
point near which it is an immersed disc with `dα`-energy.

## Main results

* `EmbeddedContact.IsSupportDisc.eventually_exists`: discs at points with one branch.
* `EmbeddedContact.IsWeightedCurve.exists_eq_cylinderWeight_or`: regular points with energy.
-/

open scoped Manifold ContDiff Topology
open Filter Metric Set FarFloer.Taubes Manifold3

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {w : ℝ × M → ℕ}
  {ψ : ℂ → ℝ × M}

omit [T2Space M] in
/-- A map of the plane is not constant where it has energy. -/
theorem curveDeriv_ne_zero_of_tamingDensity {z : ℂ} (h : tamingDensity α 0 1 ψ z ≠ 0) :
    curveDeriv (planeMap ∅ ψ) z ≠ 0 := fun h' => h (by
  simpa [tamingDensity, tamingForm, h'] using
    (Manifold.extDeriv (𝓡 3) α (ψ z).2).map_coord_zero 0 rfl)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- **A disc at a point with one branch** covers the support near the point. -/
theorem IsSupportDisc.eventually_exists (hw : IsWeightedCurve X univ w) {a : ℂ}
    (hψ : IsSupportDisc X w ψ a) (h : HasOneBranch X w (ψ a)) {U : Set ℂ} (hU : U ∈ 𝓝 a) :
    ∀ᶠ q in 𝓝 (ψ a), w q ≠ 0 → ∃ z ∈ U, ψ z = q := by
  obtain ⟨n, χ, k, h1, h2, h3, h4, -⟩ := hw (ψ a) (mem_univ _)
  have h5 (j : Fin n) : IsSupportDisc X w (χ j) 0 := by
    refine ⟨ball 0 1, isOpen_ball, mem_ball_self one_pos, (h1 j).2.2, ?_, fun z hz => ?_⟩
    · rw [← insert_eq_of_mem (mem_ball_self (x := (0 : ℂ)) one_pos), ← insert_sdiff_singleton]
      refine (injOn_insert (by simp)).2 ⟨fun z hz z' hz' h => congrArg Prod.snd
        (h2 (x₁ := (j, z)) hz (x₂ := (j, z')) hz' h), ?_⟩
      rintro ⟨z, hz, h⟩
      exact (h3 j z hz).1 (h.trans (h1 j).2.1)
    · rcases eq_or_ne z 0 with rfl | h0
      · exact (h1 j).2.1 ▸ hψ.ne_zero
      · exact (h3 j z ⟨hz, h0⟩).2 ▸ (h1 j).1.ne'
  have h6 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, χ j z ∈ ψ '' U := eventually_all.2 fun j => by
    have h6 : ψ '' U ∈ map (χ j) (𝓝[≠] 0) :=
      h ψ a (χ j) 0 hψ (h5 j) rfl (h1 j).2.1 ▸ image_mem_map (mem_nhdsWithin_of_mem_nhds hU)
    filter_upwards [eventually_nhdsWithin_iff.1 h6] with z hz
    rcases eq_or_ne z 0 with rfl | h0
    · exact (h1 j).2.1 ▸ mem_image_of_mem ψ (mem_of_mem_nhds hU)
    · exact hz h0
  filter_upwards [h4 _ h6] with q hq hq0
  obtain ⟨j, z, hz, rfl⟩ := hq hq0
  exact hz j

variable [CompactSpace M]

/-- Near a point at which a disc in the support has energy there is a regular point of this kind. -/
private theorem exists_regular (hX : IsInvariantStructure X) (hw : IsWeightedCurve X univ w)
    (hψ : IsHolomorphicMap X (ball 0 1) ψ) (hψw : ∀ z ∈ ball (0 : ℂ) 1, w (ψ z) ≠ 0)
    (hα : IsContactForm o α) (h0 : tamingDensity α 0 1 ψ 0 ≠ 0) :
    ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ tamingDensity α 0 1 φ 0 ≠ 0 ∧
      w (φ 0) ≠ 0 ∧ ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), w q ≠ 0 →
        w q = w (φ 0) ∧ ∃ z ∈ U, φ z = q := by
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have h1 := continuousOn_tamingDensity hα.1 continuous_zero continuous_one isOpen_ball hψ.1
  obtain ⟨r, hr, hr1, hi, -⟩ := hψ.exists_injOn hX (curveDeriv_ne_zero_of_tamingDensity h0)
  have hdisc {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : IsSupportDisc X w ψ z :=
    ⟨ball 0 r, isOpen_ball, hz, ⟨hψ.1.mono (ball_subset_ball hr1), fun z hz =>
      hψ.2 z (ball_subset_ball hr1 hz)⟩, hi, fun z hz => hψw z (ball_subset_ball hr1 hz)⟩
  have h2 : ∀ᶠ z in 𝓝[≠] 0, HasOneBranch X w (ψ z) := (hdisc (mem_ball_self hr)).tendsto_nhdsNE
    (hw.eventually_hasOneBranch hX (ψ 0))
  obtain ⟨z, hz1, hz0, hz⟩ := (h2.and (eventually_nhdsWithin_of_eventually_nhds
    (((h1.continuousAt hb).eventually_ne h0).and (ball_mem_nhds 0 hr)))).exists
  obtain ⟨ρ, hρ, hρr⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hρ' (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : z + ρ * ζ ∈ ball (0 : ℂ) 1 := by
    refine ball_subset_ball hr1 (hρr ?_)
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hζ)
  obtain ⟨χ, hχ⟩ : ∃ χ : ℂ → ℝ × M, χ = fun ζ => ψ (z + ρ * ζ) := ⟨_, rfl⟩
  have hχ0 : χ 0 = ψ z := by simp [hχ]
  have hχX : IsHolomorphicMap X (ball 0 1) χ := hχ ▸ hψ.comp_add_mul isOpen_ball hρ'
  have hd0 : tamingDensity α 0 1 χ 0 ≠ 0 := by
    rw [hχ, tamingDensity_add_mul (hψ.mdifferentiableAt isOpen_ball
      (hρ' 0 (mem_ball_self one_pos)))]
    exact mul_ne_zero (pow_pos hρ 2).ne' (by simpa using hz0)
  have hr' (U : Set ℂ) (hU : U ∈ 𝓝 0) : ∀ᶠ q in 𝓝 (χ 0), w q ≠ 0 → ∃ ζ ∈ U, χ ζ = q := by
    rw [hχ0]
    have h3 : {y : ℂ | (y - z) / ρ ∈ U} ∈ 𝓝 z :=
      (by fun_prop : Continuous fun y : ℂ => (y - z) / ρ).continuousAt.preimage_mem_nhds (by simpa)
    filter_upwards [(hdisc hz).eventually_exists hw hz1 h3] with q hq hq0
    obtain ⟨y, hy, rfl⟩ := hq hq0
    exact ⟨_, hy, by simp only [hχ, mul_div_cancel₀ _ hρ0, add_sub_cancel]⟩
  exact ⟨χ, hχX, hd0, hχ0 ▸ hψw z (ball_subset_ball hr1 hz), fun U hU =>
    ((hw.eventually_eq hX hχX (curveDeriv_ne_zero_of_tamingDensity hd0) hr').and
      (hr' U hU)).mono fun q hq h0 => ⟨hq.1 h0, hq.2 h0⟩⟩

/-- **Regular points with energy**: a curve consists of cylinders over closed orbits, or near some
point it is an immersed disc with energy. -/
theorem IsWeightedCurve.exists_eq_cylinderWeight_or (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hw : IsWeightedCurve X univ w) :
    (∃ q, IsOrbitSet α q ∧ w = cylinderWeight q) ∨
      ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ tamingDensity α 0 1 φ 0 ≠ 0 ∧
        w (φ 0) ≠ 0 ∧ ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), w q ≠ 0 →
          w q = w (φ 0) ∧ ∃ z ∈ U, φ z = q := by
  refine or_iff_not_imp_right.2 fun hn => ?_
  have h1 (ψ : ℂ → ℝ × M) (hψ : IsHolomorphicMap X (ball 0 1) ψ)
      (hψw : ∀ z ∈ ball (0 : ℂ) 1, w (ψ z) ≠ 0) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      tamingDensity α 0 1 ψ z = 0 := by
    by_contra h0
    have hρ : 0 < 1 - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
    have h3 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : z + (1 - ‖z‖ : ℝ) * ζ ∈ ball (0 : ℂ) 1 := by
      have h3 := mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hζ)
      have h4 := norm_add_le z ((1 - ‖z‖ : ℝ) * ζ)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h4
      exact mem_ball_zero_iff.2 (h4.trans_lt (lt_sub_iff_add_lt'.1 h3))
    refine hn (exists_regular hX.toIsInvariantStructure hw (hψ.comp_add_mul isOpen_ball h3)
      (fun ζ hζ => hψw _ (h3 ζ hζ)) hα ?_)
    rw [tamingDensity_add_mul (hψ.mdifferentiableAt isOpen_ball (h3 0 (mem_ball_self one_pos)))]
    exact mul_ne_zero (pow_pos hρ 2).ne' (by simpa using h0)
  obtain ⟨q, hq, h3⟩ := IsWeightedCurve.exists_eq_cylinderWeight hα hX (T := ⊥) (m := w)
    (fun x _ => hw x (mem_univ x)) fun ψ hψ hψw z hz =>
      extDeriv_projDeriv_eq_zero_of_tamingDensity (h1 ψ hψ (fun z hz => (hψw z hz).2) z hz)
  exact ⟨q, hq, funext fun x => h3 x (EReal.bot_lt_coe _)⟩

end EmbeddedContact

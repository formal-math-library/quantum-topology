/-
The points of a surface with standard ends over a standard end of another surface.
-/
import Canon.Lemmas.EmbeddedContact.ECHIndex.Add
import Canon.Lemmas.EmbeddedContact.Twisting.Cylinder
import Canon.Lemmas.EmbeddedContact.Twisting.Discs

/-!
# Fibres of standard ends

## Main results

* `EmbeddedContact.eventually_exists_fibre`: how often a surface with standard ends takes the points
  near a standard end of another surface.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {u v : Parametrisation M}

/-- Two negative numbers with equal multiples by signs have the same sign. -/
theorem eq_of_neg_mul_eq {σ τ : ℤˣ} {a b : ℝ} (ha : a < 0) (hb : b < 0)
    (h : -((σ : ℤ) : ℝ) * a = -((τ : ℤ) : ℝ) * b) : σ = τ := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
  · rfl
  · simp at h
    linarith
  · simp at h
    linarith
  · rfl

/-- **The fibres of standard ends**: a point near a puncture of the surface `v`, with a standard
end there, is taken by the surface `u` with standard ends as often as the ends of `u` at the same
orbit and of the same sign cover the orbit, and `u` crosses the contact planes positively there. -/
theorem eventually_exists_fibre [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℂ) ω u.Domain]
    [CompactSpace u.Domain] [T2Space u.Domain] (hα : Manifold3.IsContactForm o α)
    (hu : ContinuousOn u.map u.interior) {σ : u.Domain → ℤˣ} {C : u.Domain → Set M}
    {m : u.Domain → ℕ} (h : ∀ p ∈ u.punctures, u.IsStandardEnd α p (σ p) (C p) (m p))
    {r : v.Domain} {τ : ℤˣ} {D : Set M} {n : ℕ} (hr : v.IsStandardEnd α r τ D n) :
    ∀ᶠ w in 𝓝[≠] r,
      (∀ z ∈ u.interior, (u.map z).1 = (v.map w).1 → ∃ p ∈ u.punctures, (u.map z).2 ∈ C p) ∧
      ∃ F : Finset u.Domain, (∀ z, z ∈ F ↔ z ∈ u.interior ∧ u.map z = v.map w) ∧
        F.card = ∑ p ∈ u.punctures with σ p = τ ∧ C p = D, m p ∧
        ∀ z ∈ F, ∀ b b' : ℝ × EuclideanSpace ℝ (Fin 3), SignType.sign (volume α (u.map z).2
          ![pairDeriv u.map z 1, pairDeriv u.map z Complex.I, b, b']) =
            SignType.sign (GaugeAnalysis.curvatureAt α (u.map z).2 b.2 b'.2) := by
  classical
  have h' : ∀ p ∈ u.punctures, ∃ (γ : ℝ → M) (T : ℝ), 0 < m p ∧ Manifold3.IsReebOrbit α γ T ∧
      range γ = C p ∧ ∀ᶠ z in 𝓝 p, (z ≠ p →
        u.map z = halfCylinder γ T (σ p) ((chartAt ℂ p z - chartAt ℂ p p) ^ m p)) ∧
          ‖chartAt ℂ p z - chartAt ℂ p p‖ < 1 := fun p hp => by
    obtain ⟨hm, γ, T, hγ, hC, he⟩ := h p hp
    refine ⟨γ, T, hm, hγ, hC, (eventually_nhdsWithin_iff.1 he).and ?_⟩
    have h1 : ContinuousAt (fun z => ‖chartAt ℂ p z - chartAt ℂ p p‖) p :=
      (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).sub continuousAt_const).norm
    exact h1.eventually_lt_const (by simp)
  have : Nonempty M := ⟨(v.map r).2⟩
  choose! γ T hm hγ hC he using h'
  obtain ⟨ρ, O, hρ, hd, hO⟩ := exists_discs u.punctures he
  -- far up and down the surface is in the discs
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ z ∈ u.interior, S < |(u.map z).1| → ∃ p ∈ u.punctures, z ∈ O p := by
    have hK : IsCompact (⋃ p ∈ u.punctures, O p)ᶜ :=
      (isOpen_biUnion fun p hp => (hO p hp).1).isClosed_compl.isCompact
    obtain ⟨S, hS⟩ := ((hK.image_of_continuousOn (hu.mono fun z hz hzp =>
      hz (mem_biUnion hzp (hO z hzp).2.1))).image continuous_fst).isBounded.exists_norm_le
    refine ⟨S, fun z _ hz => ?_⟩
    by_contra! hn
    exact not_le.2 hz (hS _ ⟨_, ⟨z, fun h => by
      obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 h
      exact hn p hp hz, rfl⟩, rfl⟩)
  obtain ⟨hn, γ', T', hγ', rfl, he'⟩ := id hr
  have hη : Tendsto (fun w => ‖(chartAt ℂ r w - chartAt ℂ r r) ^ n‖) (𝓝[≠] r) (𝓝 0) := by
    have h1 : ContinuousAt (fun w => ‖(chartAt ℂ r w - chartAt ℂ r r) ^ n‖) r :=
      ((((chartAt ℂ r).continuousAt (mem_chart_source ℂ r)).sub continuousAt_const).pow n).norm
    have h2 := h1.tendsto
    rw [sub_self, zero_pow hn.ne', norm_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hη0 : ∀ᶠ w in 𝓝[≠] r, chartAt ℂ r w - chartAt ℂ r r ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds ℂ r)] with w hw hws
    exact sub_ne_zero.2 fun e => hw ((chartAt ℂ r).injOn hws (mem_chart_source ℂ r) e)
  filter_upwards [he', hη0, self_mem_nhdsWithin, eventually_nhdsWithin_iff.2
      (hr.isEnd.eventually_abs S), hη.eventually_lt_const one_pos,
    (eventually_all_finset u.punctures).2 fun p hp =>
      hη.eventually_lt_const (pow_pos (mul_pos two_pos hρ) (m p))]
    with w hw hw0 hwr hwS hw1 hwρ
  set y := (chartAt ℂ r w - chartAt ℂ r r) ^ n
  have hy0 : y ≠ 0 := pow_ne_zero n hw0
  have hdeep : ∀ z ∈ u.interior, (u.map z).1 = (v.map w).1 → ∃ p ∈ u.punctures, z ∈ O p :=
    fun z hz he => hS z hz (he ▸ hwS)
  have hmap : ∀ p ∈ u.punctures, ∀ z ∈ O p, z ≠ p →
      chartAt ℂ p z - chartAt ℂ p p ≠ 0 ∧ ‖(chartAt ℂ p z - chartAt ℂ p p) ^ m p‖ < 1 ∧
        u.map z = halfCylinder (γ p) (T p) (σ p) ((chartAt ℂ p z - chartAt ℂ p p) ^ m p) :=
    fun p hp z hz hzp => by
      obtain ⟨h1, h2⟩ := (hO p hp).2.2.1 hz
      refine ⟨sub_ne_zero.2 fun e => hzp ((chartAt ℂ p).injOn ((hO p hp).2.2.2.1 hz)
        (mem_chart_source ℂ p) e), ?_, h1 hzp⟩
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) h2 (hm p hp).ne'
  have hκ : ∀ p ∈ u.punctures, ∃ κ : ℂ, C p = range γ' → ‖κ‖ = 1 ∧ ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
      (halfCylinder (γ p) (T p) τ z = halfCylinder γ' T' τ w ↔ z = κ * w) := fun p hp => by
    by_cases h1 : C p = range γ'
    · obtain ⟨κ, h2⟩ := exists_halfCylinder_eq_iff hα (hγ p hp) hγ' ((hC p hp).trans h1) τ
      exact ⟨κ, fun _ => h2⟩
    · exact ⟨0, fun h2 => absurd h2 h1⟩
  choose! κ hκ using hκ
  have hζ : ∀ p ∈ u.punctures, C p = range γ' → ∀ ζ : ℂ, ζ ^ m p = κ p * y →
      (chartAt ℂ p).symm (chartAt ℂ p p + ζ) ∈ O p ∧
        (chartAt ℂ p).symm (chartAt ℂ p p + ζ) ≠ p ∧
          chartAt ℂ p ((chartAt ℂ p).symm (chartAt ℂ p p + ζ)) - chartAt ℂ p p = ζ :=
    fun p hp hCp ζ hζ => by
      have h1 : ‖ζ‖ ^ m p < (2 * ρ) ^ m p := by
        rw [← norm_pow, hζ, norm_mul, (hκ p hp hCp).1, one_mul]
        exact hwρ p hp
      have h2 : chartAt ℂ p p + ζ ∈ chartAt ℂ p '' O p := by
        rw [(hO p hp).2.2.2.2, mem_ball_iff_norm, add_sub_cancel_left]
        exact lt_of_pow_lt_pow_left₀ _ (by positivity) h1
      obtain ⟨z, hz, h3⟩ := h2
      rw [← h3, (chartAt ℂ p).left_inv ((hO p hp).2.2.2.1 hz), h3]
      refine ⟨hz, fun e => ?_, add_sub_cancel_left _ _⟩
      rw [e, left_eq_add] at h3
      rw [h3, zero_pow (hm p hp).ne'] at hζ
      refine mul_ne_zero (norm_ne_zero_iff.1 ?_) hy0 hζ.symm
      rw [(hκ p hp hCp).1]
      exact one_ne_zero
  let F := (u.punctures.filter fun p => σ p = τ ∧ C p = range γ').biUnion fun p =>
    (Polynomial.nthRootsFinset (m p) (κ p * y)).image fun ζ =>
      (chartAt ℂ p).symm (chartAt ℂ p p + ζ)
  have hF : ∀ z, z ∈ F ↔ ∃ p ∈ u.punctures, σ p = τ ∧ C p = range γ' ∧ z ∈ O p ∧ z ≠ p ∧
      (chartAt ℂ p z - chartAt ℂ p p) ^ m p = κ p * y := fun z => by
    simp only [F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨hp, hσ, hCp⟩, ζ, h1, rfl⟩
      rw [Polynomial.mem_nthRootsFinset (hm p hp)] at h1
      obtain ⟨h2, h3, h4⟩ := hζ p hp hCp ζ h1
      exact ⟨p, hp, hσ, hCp, h2, h3, h4.symm ▸ h1⟩
    · rintro ⟨p, hp, hσ, hCp, hz, hzp, h1⟩
      refine ⟨p, ⟨hp, hσ, hCp⟩, _, (Polynomial.mem_nthRootsFinset (hm p hp) _).2 h1, ?_⟩
      rw [add_sub_cancel, (chartAt ℂ p).left_inv ((hO p hp).2.2.2.1 hz)]
  have hFu : ∀ z, z ∈ F ↔ z ∈ u.interior ∧ u.map z = v.map w := fun z => by
    rw [hF]
    constructor
    · rintro ⟨p, hp, hσ, hCp, hz, hzp, h1⟩
      have h2 : z ∈ u.interior := fun hzu => hzp (by
        by_contra hne
        exact disjoint_left.1 (hd hzu hp hne) (hO z hzu).2.1 hz)
      obtain ⟨h3, h4, h5⟩ := hmap p hp z hz hzp
      refine ⟨h2, ?_⟩
      rw [h5, hw, hσ]
      exact ((hκ p hp hCp).2 _ _ (pow_ne_zero _ h3) hy0).2 h1
    · rintro ⟨hz, he⟩
      obtain ⟨p, hp, hzO⟩ := hdeep z hz (congrArg Prod.fst he)
      have hzp : z ≠ p := fun e => hz (e ▸ hp)
      obtain ⟨h3, h4, h5⟩ := hmap p hp z hzO hzp
      rw [h5, hw] at he
      have hσ : σ p = τ := by
        have h6 : -((σ p : ℤ) : ℝ) * (T p * Real.log ‖(chartAt ℂ p z - chartAt ℂ p p) ^ m p‖) =
            -((τ : ℤ) : ℝ) * (T' * Real.log ‖y‖) := by
          rw [← mul_assoc, ← mul_assoc]
          exact (div_left_inj' Real.two_pi_pos.ne').1 (congrArg Prod.fst he)
        exact eq_of_neg_mul_eq (mul_neg_of_pos_of_neg (hγ p hp).1
            (Real.log_neg (norm_pos_iff.2 (pow_ne_zero _ h3)) h4))
          (mul_neg_of_pos_of_neg hγ'.1 (Real.log_neg (norm_pos_iff.2 hy0) hw1)) h6
      have hCp : C p = range γ' := by
        by_contra hne
        have h6 : (halfCylinder (γ p) (T p) (σ p) ((chartAt ℂ p z - chartAt ℂ p p) ^ m p)).2 ∈
          range γ' := he ▸ mem_range_self _
        exact disjoint_left.1 (disjoint_of_mem_reebOrbits hα ⟨_, _, hγ p hp, hC p hp⟩
          ⟨_, _, hγ', rfl⟩ hne) (hC p hp ▸ mem_range_self _) h6
      rw [hσ] at he
      exact ⟨p, hp, hσ, hCp, hzO, hzp, ((hκ p hp hCp).2 _ _ (pow_ne_zero _ h3) hy0).1 he⟩
  refine ⟨fun z hz he => ?_, F, hFu, ?_, fun z hz b b' => ?_⟩
  · obtain ⟨p, hp, hzO⟩ := hdeep z hz he
    refine ⟨p, hp, ?_⟩
    rw [(hmap p hp z hzO fun e => hz (e ▸ hp)).2.2, ← hC p hp]
    exact mem_range_self _
  · rw [Finset.card_biUnion fun p hp p' hp' hne => Finset.disjoint_left.2 fun z hz hz' => ?_]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hp, -, hCp⟩ := Finset.mem_filter.1 hp
      rw [Finset.card_image_of_injOn, card_nthRootsFinset]
      · refine mul_ne_zero (norm_ne_zero_iff.1 ?_) hy0
        rw [(hκ p hp hCp).1]
        exact one_ne_zero
      · intro ζ h1 ζ' h2 h3
        rw [← (hζ p hp hCp ζ ((Polynomial.mem_nthRootsFinset (hm p hp) _).1 h1)).2.2,
          ← (hζ p hp hCp ζ' ((Polynomial.mem_nthRootsFinset (hm p hp) _).1 h2)).2.2]
        exact congrArg (fun z => chartAt ℂ p z - chartAt ℂ p p) h3
    · have h1 : ∀ {p}, p ∈ u.punctures.filter (fun p => σ p = τ ∧ C p = range γ') →
          z ∈ (Polynomial.nthRootsFinset (m p) (κ p * y)).image (fun ζ =>
            (chartAt ℂ p).symm (chartAt ℂ p p + ζ)) → p ∈ u.punctures ∧ z ∈ O p :=
          fun {p} hp hz => by
        obtain ⟨hp, -, hCp⟩ := Finset.mem_filter.1 hp
        obtain ⟨ζ, h1, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨hp, (hζ p hp hCp ζ ((Polynomial.mem_nthRootsFinset (hm p hp) _).1 h1)).1⟩
      exact disjoint_left.1 (hd (h1 hp hz).1 (h1 hp' hz').1 hne) (h1 hp hz).2 (h1 hp' hz').2
  · obtain ⟨p, hp, hσ, hCp, hzO, hzp, h1⟩ := (hF z).1 hz
    obtain ⟨c, hc, h2⟩ := exists_hasMFDerivAt_pow ((hO p hp).2.2.2.1 hzO) hzp (hm p hp)
    refine sign_volume_of_halfCylinder (hγ p hp) (σ := σ p)
      (W := fun z => (chartAt ℂ p z - chartAt ℂ p p) ^ m p) hc (pow_ne_zero _
        (hmap p hp z hzO hzp).1) h2 ?_ b b'
    filter_upwards [(hO p hp).1.mem_nhds hzO, isOpen_compl_singleton.mem_nhds hzp] with z' h3 h4
    exact (hmap p hp z' h3 h4).2.2

end EmbeddedContact

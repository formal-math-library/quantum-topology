/-
Parts of many-valued holomorphic functions.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Locality

/-!
# Parts of many-valued functions

If the graph of a many-valued function lies in the union of two disjoint open sets, the values in
one of them form a many-valued function.

## Main results

* `EmbeddedContact.IsManyValued.exists_part`: the values in an open set.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r : ℝ} {D : Set ℂ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

namespace IsManyValued

/-- The values near a point lie near its values. -/
theorem eventually_exists_norm_lt (h : IsManyValued K D g a c y y') (hD : IsOpen D) {x₀ : ℂ}
    (hx : x₀ ∈ D) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 x₀, ∀ i, ∃ j, ‖y x i - y x₀ j‖ < ε := by
  have h1 : ContinuousAt (fun x => ∑ i, ((infDist (y x i) (range (y x₀)) : ℝ) : ℂ)) x₀ :=
    (h.continuousOn (fun z => ((infDist z (range (y x₀)) : ℝ) : ℂ))
      (continuous_ofReal.comp (continuous_infDist_pt _))).continuousAt (hD.mem_nhds hx)
  have h2 : ∑ i, ((infDist (y x₀ i) (range (y x₀)) : ℝ) : ℂ) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [infDist_zero_of_mem (mem_range_self i), ofReal_zero]
  have h3 := h1.norm
  rw [ContinuousAt, h2, norm_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hε)] with x hx i
  rw [← ofReal_sum, norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun i _ => infDist_nonneg)] at hx
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (infDist_lt_iff ⟨_, mem_range_self i⟩).1
    ((Finset.single_le_sum (f := fun i => infDist (y x i) (range (y x₀)))
      (fun _ _ => infDist_nonneg) (Finset.mem_univ i)).trans_lt hx)
  exact ⟨j, by rwa [← dist_eq_norm]⟩

/-- Near a point a function of the value finds those in one of two disjoint open sets. -/
theorem exists_cutoff (h : IsManyValued K D g a c y y') (hD : IsOpen D) {U V : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hy : ∀ x ∈ D, ∀ i, (x, y x i) ∈ U ∪ V)
    {x₀ : ℂ} (hx : x₀ ∈ D) : ∃ (W : Set ℂ) (χ : ℂ → ℝ), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ D ∧
      ContDiff ℝ ∞ χ ∧ ∀ x ∈ W, ∀ i, ((x, y x i) ∈ U → χ =ᶠ[𝓝 (y x i)] 1) ∧
        ((x, y x i) ∉ U → χ =ᶠ[𝓝 (y x i)] 0) := by
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ j, ball (x₀, y x₀ j) ε ⊆ U ∨ ball (x₀, y x₀ j) ε ⊆ V := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ball (x₀, y x₀ j) ε ⊆ U ∨ ball (x₀, y x₀ j) ε ⊆ V :=
      eventually_all.2 fun j => by
        rcases hy x₀ hx j with h1 | h1
        · obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hU _ h1
          filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
          exact .inl ((ball_subset_ball hδ.2).trans h2)
        · obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hV _ h1
          filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
          exact .inr ((ball_subset_ball hδ.2).trans h2)
    obtain ⟨ε, h2, hε⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h2⟩
  set S : Set ℂ := ⋃ j ∈ {j | ball (x₀, y x₀ j) ε ⊆ V}, closedBall (y x₀ j) (ε / 3)
  set T : Set ℂ := ⋃ j ∈ {j | ball (x₀, y x₀ j) ε ⊆ U}, closedBall (y x₀ j) (ε / 3)
  have hS : IsClosed S := (toFinite _).isClosed_biUnion fun _ _ => isClosed_closedBall
  have hT : IsClosed T := (toFinite _).isClosed_biUnion fun _ _ => isClosed_closedBall
  have hST : Disjoint S T := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz'
    refine disjoint_left.1 hUV (hk (a := (x₀, y x₀ j)) ?_) (hj (mem_ball_self hε))
    rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hε, by linarith [dist_triangle_left (y x₀ j) (y x₀ k) z, mem_closedBall.1 hzj,
      mem_closedBall.1 hzk]⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤) hS hT hST
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem (hD.mem_nhds hx)
    (ball_mem_nhds x₀ hε)) (h.eventually_exists_norm_lt hD hx (div_pos hε three_pos)))
  refine ⟨W, χ, hWo, hxW, fun x hx => (hW hx).1.1, contMDiff_iff_contDiff.1 χ.contMDiff,
    fun x hx i => ?_⟩
  obtain ⟨j, hj⟩ := (hW hx).2 i
  rw [← dist_eq_norm] at hj
  have h1 : (x, y x i) ∈ ball (x₀, y x₀ j) ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(hW hx).1.2, by linarith⟩
  rcases hεU j with h2 | h2
  · refine ⟨fun _ => ?_, fun h3 => absurd (h2 h1) h3⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hj)] with z hz
    exact hχ1 (mem_iUnion₂.2 ⟨j, h2, ball_subset_closedBall hz⟩)
  · refine ⟨fun h3 => absurd (h2 h1) (disjoint_left.1 hUV h3), fun _ => ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hj)] with z hz
    exact hχ0 (mem_iUnion₂.2 ⟨j, h2, ball_subset_closedBall hz⟩)

open scoped Classical in
/-- **Parts**: the values in one of two disjoint open sets that contain the graph. -/
theorem exists_part (h : IsManyValued K D g a c y y') {D' : Set ℂ} (hD' : IsOpen D')
    (hD : D' ⊆ D) (hc : IsPreconnected D') {U V : Set (ℂ × ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hy : ∀ x ∈ D', ∀ i, (x, y x i) ∈ U ∪ V) :
    ∃ (N₁ : ℕ) (y₁ : ℂ → Fin N₁ → ℂ) (y₁' : ℂ → Fin N₁ → ℂ →L[ℝ] ℂ),
      IsManyValued K D' g a c y₁ y₁' ∧ ∀ x ∈ D', ∀ z,
        Nat.card {i // y₁ x i = z} = Nat.card {i // y x i = z ∧ (x, z) ∈ U} := by
  replace h := h.mono hD'.measurableSet hD
  set S : ℂ → Finset (Fin N) := fun x => {i | (x, y x i) ∈ U}
  have hS : ∀ x i, i ∈ S x ↔ (x, y x i) ∈ U := fun x i => by simp [S]
  choose! W χ hW hxW hWD hχ hWχ using fun x hx => h.exists_cutoff hD' hU hV hUV hy (x₀ := x) hx
  have hsum : ∀ x₀ ∈ D', ∀ x ∈ W x₀, ∀ F : ℂ → (ℂ →L[ℝ] ℂ) → ℂ,
      ∑ i ∈ S x, F (y x i) (y' x i) = ∑ i, χ x₀ (y x i) * F (y x i) (y' x i) := by
    intro x₀ hx₀ x hx F
    rw [← Finset.sum_subset (Finset.subset_univ (S x)) fun i _ hi => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [((hWχ x₀ hx₀ x hx i).1 ((hS x i).1 hi)).eq_of_nhds]
      simp
    · rw [((hWχ x₀ hx₀ x hx i).2 fun h => hi ((hS x i).2 h)).eq_of_nhds]
      simp
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ x ∈ D', (S x).card = N₁ := by
    rcases D'.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
    · exact ⟨0, fun x hx => hx.elim⟩
    have h1 : ContinuousOn (fun x => (S x).card) D' := by
      refine Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 fun x₀ hx₀ => ?_
      have h2 : ContinuousWithinAt (fun x => ∑ i, (χ x₀ (y x i) : ℂ)) D' x₀ :=
        h.continuousOn (fun z => (χ x₀ z : ℂ)) (continuous_ofReal.comp (hχ x₀ hx₀).continuous) x₀
          hx₀
      have h3 : ∀ x ∈ W x₀, ((S x).card : ℝ) = (∑ i, (χ x₀ (y x i) : ℂ)).re := fun x hx => by
        have := hsum x₀ hx₀ x hx fun _ _ => 1
        simp only [mul_one] at this
        rw [← this]
        simp
      refine (continuous_re.continuousAt.comp_continuousWithinAt h2).congr_of_eventuallyEq ?_
        (h3 x₀ (hxW x₀ hx₀))
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hW x₀ hx₀).mem_nhds (hxW x₀ hx₀))] with x hx
      exact h3 x hx
    exact ⟨_, fun x hx => hc.constant h1 hx hx₁⟩
  have hex : ∀ x ∈ D', ∃ (u : Fin N₁ → ℂ) (u' : Fin N₁ → ℂ →L[ℝ] ℂ), ∃ e : Fin N₁ ≃ S x,
      ∀ j, u j = y x (e j) ∧ u' j = y' x (e j) := fun x hx =>
    ⟨_, _, ((S x).equivFinOfCardEq (hN₁ x hx)).symm, fun j => ⟨rfl, rfl⟩⟩
  choose! y₁ y₁' he using hex
  have hsum₁ : ∀ x ∈ D', ∀ F : ℂ → (ℂ →L[ℝ] ℂ) → ℂ,
      ∑ j, F (y₁ x j) (y₁' x j) = ∑ i ∈ S x, F (y x i) (y' x i) := fun x hx F => by
    obtain ⟨e, he⟩ := he x hx
    simp only [he]
    rw [Equiv.sum_comp e fun i : S x => F (y x i) (y' x i)]
    exact Finset.sum_coe_sort (S x) fun i => F (y x i) (y' x i)
  refine ⟨N₁, y₁, y₁', of_locally hD' h.isFibred h.measurable_bound h.exists_integral_le
    fun x₀ hx₀ => ⟨W x₀, hW x₀ hx₀, hxW x₀ hx₀, hWD x₀ hx₀, ?_⟩, fun x hx z => ?_⟩
  · have hW₀ := h.mono (hW x₀ hx₀).measurableSet (hWD x₀ hx₀)
    have key : ∀ x ∈ W x₀, ∀ F : ℂ → (ℂ →L[ℝ] ℂ) → ℂ,
        ∑ j, F (y₁ x j) (y₁' x j) = ∑ i, χ x₀ (y x i) * F (y x i) (y' x i) := fun x hx F =>
      (hsum₁ x (hWD x₀ hx₀ hx) F).trans (hsum x₀ hx₀ x hx F)
    have hχc := (hχ x₀ hx₀).continuous
    refine ⟨h.isFibred, fun φ hφ => ?_, fun φ hφ => ?_, fun f hf hc hs v => ?_, ?_, ?_,
      h.measurable_bound, hW₀.exists_integral_le⟩
    · exact (hW₀.continuousOn (fun z => χ x₀ z * φ z) (by fun_prop)).congr fun x hx =>
        key x hx fun z _ => φ z
    · refine (hW₀.measurable (fun z L => χ x₀ z * φ z L) (by fun_prop)).congr ?_
      filter_upwards [ae_restrict_mem (hW x₀ hx₀).measurableSet] with x hx
      exact (key x hx φ).symm
    · set f' : ℂ × ℂ → ℂ := fun p => χ x₀ p.2 * f p
      have hf' : ContDiff ℝ ∞ f' :=
        (ofRealCLM.contDiff.comp ((hχ x₀ hx₀).comp contDiff_snd)).mul hf
      rw [← hW₀.integral_eq_zero f' hf' hc.mul_left (tsupport_mul_subset_right.trans hs) v]
      refine setIntegral_congr_fun (hW x₀ hx₀).measurableSet fun x hx => ?_
      simp only [key x hx fun z L => fderiv ℝ f (x, z) (v, L v)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∀ t : ℝ, χ x₀ =ᶠ[𝓝 (y x i)] (fun _ => t) →
          χ x₀ (y x i) * fderiv ℝ f (x, y x i) (v, y' x i v) =
            fderiv ℝ f' (x, y x i) (v, y' x i v) := fun t ht => by
        have h2 : f' =ᶠ[𝓝 (x, y x i)] fun p => (t : ℂ) * f p := by
          filter_upwards [continuous_snd.continuousAt.eventually ht] with p hp
          simp only [f', hp]
        rw [h2.fderiv_eq, ht.eq_of_nhds, fderiv_const_mul (hf.differentiable (by simp) _)]
        simp
      by_cases hi : (x, y x i) ∈ U
      · exact h1 1 ((hWχ x₀ hx₀ x hx i).1 hi)
      · exact h1 0 ((hWχ x₀ hx₀ x hx i).2 hi)
    · filter_upwards [hW₀.apply_eq] with x hx hxW j v
      obtain ⟨e, he⟩ := he x (hWD x₀ hx₀ hxW)
      rw [(he j).1, (he j).2]
      exact hx hxW (e j) v
    · filter_upwards [hW₀.norm_le] with x hx hxW j
      obtain ⟨e, he⟩ := he x (hWD x₀ hx₀ hxW)
      rw [(he j).2]
      exact hx hxW (e j)
  · obtain ⟨e, he⟩ := he x hx
    refine Nat.card_congr ((e.subtypeEquiv (q := fun i : S x => y x i = z) fun j => by
      rw [(he j).1]).trans ((Equiv.subtypeSubtypeEquivSubtypeInter (fun i => i ∈ S x)
        fun i => y x i = z).trans (Equiv.subtypeEquivRight fun i => ?_)))
    rw [hS, and_comm]
    exact and_congr_right fun h => by rw [h]

end IsManyValued

end EmbeddedContact

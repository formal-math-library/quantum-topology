/-
Logarithms of functions on punctured discs of Riemann surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.OrderLog
import Canon.Lemmas.EmbeddedContact.Index.PuncturedDisc

/-!
# Logarithms on punctured discs

A continuous function without zeros on a punctured disc is there a power of the coordinate times an
exponential.

## Main results

* `EmbeddedContact.eventually_forall_puncturedDisc`: what holds near a point holds on small
  punctured discs.
* `EmbeddedContact.IsPuncturedDisc.exists_exp`: logarithms on the punctured disc.
* `EmbeddedContact.exists_exp_of_hasOrder`: logarithms near the centre.
-/

open BorderedFloer.Strips.Adjunction (HasOrder)
open Filter Set Topology

noncomputable section

namespace EmbeddedContact

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {p : D} {R : ℝ} {X : D → ℂ}

/-- Twice a small radius is small. -/
theorem tendsto_two_mul : Tendsto (fun R : ℝ => 2 * R) (𝓝[>] 0) (𝓝[>] 0) := by
  have h1 : Tendsto (fun R : ℝ => 2 * R) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul (2 : ℝ)).tendsto 0
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (h1.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with R hR using mul_pos (two_pos (α := ℝ)) hR

/-- What holds near a point holds on small punctured discs round it. -/
theorem eventually_forall_puncturedDisc {P : D → Prop} (h : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ z ∈ puncturedDisc p R, P z := by
  let φ := chartAt ℂ p
  have hp := mem_chart_source ℂ p
  have h1 : ∀ᶠ ζ in 𝓝 (φ p), φ.symm ζ ≠ p → P (φ.symm ζ) := by
    have h2 := φ.continuousAt_symm (φ.map_source hp)
    rw [ContinuousAt, φ.left_inv hp] at h2
    exact h2.eventually (eventually_nhdsWithin_iff.1 h)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioc_mem_nhdsGT hε] with R hR z hz
  have h3 := h2 (y := φ z) (by rw [dist_eq_norm]; exact hz.2.2.trans_le hR.2)
  rw [φ.left_inv hz.1] at h3
  exact h3 hz.2.1

/-- What holds near the centre of a punctured disc holds where the coordinate is small. -/
theorem exists_forall_norm_le {P : D → Prop} (hR : 0 < R) (h : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∃ r > 0, ∀ z ∈ puncturedDisc p R, ‖discCoordinate p R z‖ ≤ r → P z := by
  obtain ⟨r, hr, hr0⟩ := ((eventually_forall_puncturedDisc h).and self_mem_nhdsWithin).exists
  have hr0' : 0 < r := hr0
  refine ⟨r / (2 * R), by positivity, fun z hz hzr => hr z ⟨hz.1, hz.2.1, ?_⟩⟩
  rw [discCoordinate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ hR (by positivity)] at hzr
  nlinarith

/-- A punctured disc contains the points near its centre. -/
theorem eventually_mem_puncturedDisc (p : D) (hR : 0 < R) :
    ∀ᶠ z in 𝓝[≠] p, z ∈ puncturedDisc p R := by
  have hp := mem_chart_source ℂ p
  filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds hp),
    nhdsWithin_le_nhds (((chartAt ℂ p).continuousAt hp).eventually (Metric.ball_mem_nhds _ hR)),
    self_mem_nhdsWithin] with z h1 h2 h3
  exact ⟨h1, h3, mem_ball_iff_norm.1 h2⟩

/-- Small punctured discs round different points are disjoint. -/
theorem eventually_pairwiseDisjoint_puncturedDisc [T2Space D] (A : Finset D) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), (A : Set D).PairwiseDisjoint fun p => puncturedDisc p R := by
  refine (Finset.eventually_all A).2 fun p _ => (Finset.eventually_all A).2 fun q _ => ?_
  by_cases h : p = q
  · exact .of_forall fun R hR => absurd h hR
  · obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ := t2_separation h
    filter_upwards [eventually_forall_puncturedDisc (nhdsWithin_le_nhds (hU.mem_nhds hp)),
      eventually_forall_puncturedDisc (nhdsWithin_le_nhds (hV.mem_nhds hq))] with R h1 h2 _
    exact hUV.mono h1 h2

/-- A continuous function on a compact surface less finitely many points is bounded outside discs
round them. -/
theorem exists_forall_le_of_notMem_puncturedDisc [CompactSpace D] {A : Finset D} (hR : 0 < R)
    {f : D → ℝ} (hf : ContinuousOn f (A : Set D)ᶜ) :
    ∃ H, ∀ z ∉ A, (∀ p ∈ A, z ∉ puncturedDisc p R) → f z ≤ H := by
  let K : Set D := ⋂ p ∈ A, (interior (insert p (puncturedDisc p R)))ᶜ
  have hK : IsCompact K :=
    (isClosed_biInter fun p _ => isOpen_interior.isClosed_compl).isCompact
  have hKA : K ⊆ (A : Set D)ᶜ := fun z hz hzA => mem_iInter₂.1 hz z hzA (mem_interior_iff_mem_nhds.2
    (insert_mem_nhds_iff.2 (eventually_mem_puncturedDisc z hR)))
  obtain ⟨H, hH⟩ := (hK.image_of_continuousOn (hf.mono hKA)).bddAbove
  refine ⟨H, fun z hz hzR => hH ⟨z, mem_iInter₂.2 fun p hp hzp => ?_, rfl⟩⟩
  rcases interior_subset hzp with rfl | h
  exacts [hz hp, hzR p hp h]

/-- The coordinate on a punctured disc covers it. -/
theorem IsPuncturedDisc.exists_chartAt_eq (h : IsPuncturedDisc (discCoordinate p R)
    (puncturedDisc p R)) (hR : 0 < R) {ζ : ℂ} (hζ : ζ ≠ chartAt ℂ p p)
    (hζR : ‖ζ - chartAt ℂ p p‖ < R) :
    ζ ∈ (chartAt ℂ p).target ∧ (chartAt ℂ p).symm ζ ∈ puncturedDisc p R := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  obtain ⟨z, hz, hzζ⟩ := h.bijOn.surjOn (a := (ζ - chartAt ℂ p p) / R)
    ⟨div_ne_zero (sub_ne_zero.2 hζ) hR0, by
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_one hR]⟩
  have h1 : chartAt ℂ p z = ζ := sub_left_injective ((div_left_inj' hR0).1 hzζ)
  rw [← h1, (chartAt ℂ p).left_inv hz.1]
  exact ⟨(chartAt ℂ p).map_source hz.1, hz⟩

/-- A power of the coordinate in the chart is one of the coordinate on the disc. -/
theorem sub_zpow_mul_exp (hR : 0 < R) (n : ℤ) (z : D) (w : ℂ) :
    (chartAt ℂ p z - chartAt ℂ p p) ^ n * Complex.exp w =
      discCoordinate p R z ^ n * Complex.exp (w + n * Complex.log R) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  rw [discCoordinate, div_zpow, Complex.exp_add, Complex.exp_int_mul, Complex.exp_log hR0]
  field_simp

/-- **Logarithms on a punctured disc** of a continuous function without zeros. -/
theorem IsPuncturedDisc.exists_exp (h : IsPuncturedDisc (discCoordinate p R) (puncturedDisc p R))
    (hR : 0 < R) (hX : ContinuousOn X (puncturedDisc p R)) (h0 : ∀ z ∈ puncturedDisc p R, X z ≠ 0) :
    ∃ (n : ℤ) (x : D → ℂ), HasOrder (fun ζ => X ((chartAt ℂ p).symm ζ)) (chartAt ℂ p p) n ∧
      ContinuousOn x (puncturedDisc p R) ∧
        ∀ z ∈ puncturedDisc p R, X z = discCoordinate p R z ^ n * Complex.exp (x z) := by
  let φ := chartAt ℂ p
  have hc : ContinuousOn φ (puncturedDisc p R) := φ.continuousOn.mono fun z hz => hz.1
  have hne {z : D} (hz : z ∈ puncturedDisc p R) : φ z ≠ φ p := fun he =>
    hz.2.1 (φ.injOn hz.1 (mem_chart_source ℂ p) he)
  obtain ⟨n, g, hn, hg, hX'⟩ := BorderedFloer.Strips.Adjunction.exists_hasOrder_exp
    (G := fun ζ => X (φ.symm ζ)) hR
    (hX.comp (φ.continuousOn_symm.mono fun ζ hζ => (h.exists_chartAt_eq hR hζ.1 hζ.2).1)
      fun ζ hζ => (h.exists_chartAt_eq hR hζ.1 hζ.2).2)
    fun ζ hζ hζR => h0 _ (h.exists_chartAt_eq hR hζ hζR).2
  refine ⟨n, fun z => g (φ z) + n * Complex.log R, hn, (hg.comp hc fun z hz => ⟨hne hz,
    hz.2.2⟩).add continuousOn_const, fun z hz => ?_⟩
  have h1 := hX' (φ z) (hne hz) hz.2.2
  simp only [φ.left_inv hz.1] at h1
  rw [h1, sub_zpow_mul_exp hR]

/-- **Logarithms near the centre** of a punctured disc. -/
theorem exists_exp_of_hasOrder {k : ℤ}
    (h : HasOrder (fun ζ => X ((chartAt ℂ p).symm ζ)) (chartAt ℂ p p) k) (hR : 0 < R) :
    ∃ g : D → ℂ, ContinuousOn g (puncturedDisc p R) ∧
      ∀ᶠ z in 𝓝[≠] p, X z = discCoordinate p R z ^ k * Complex.exp (g z) := by
  let φ := chartAt ℂ p
  have hp := mem_chart_source ℂ p
  obtain ⟨g, hg, he⟩ := h.exists_exp
  refine ⟨fun z => g (φ z) + k * Complex.log R, (hg.comp (φ.continuousOn.mono fun z hz => hz.1)
    fun z hz he => hz.2.1 (φ.injOn hz.1 hp he)).add continuousOn_const, ?_⟩
  have h1 := (φ.continuousAt hp).eventually (eventually_nhdsWithin_iff.1 he)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (φ.open_source.mem_nhds hp),
    self_mem_nhdsWithin] with z hz hzs hzp
  have h2 := hz fun he => hzp (φ.injOn hzs hp he)
  rw [φ.left_inv hzs] at h2
  rw [h2, sub_zpow_mul_exp hR]

end EmbeddedContact

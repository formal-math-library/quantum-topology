/-
The energy of a polygon that is smooth off the vertices and converges exponentially at them.
-/
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts

/-!
# Finite energy of polygons

A map of the closed disc that is smooth away from finitely many vertices on the circle has finite
energy on the open disc as soon as every vertex has a neighbourhood in which it does: on the
compact rest its density is bounded.  An end in which the map converges exponentially has finite
energy, whatever holomorphic coordinate of the strip describes it, its density read on the strip
being bounded by a multiple of `exp (-δ |t|)`.  So a triangle that is smooth off its vertices and
converges exponentially in their strip coordinates has finite energy.

## Main results

* `FloerAnalysis.energy_image_end_ne_top`: the energy of an end is finite.
* `FloerAnalysis.energy_ball_ne_top_of_finite`: finite energy from finite energy at the vertices.
* `FloerAnalysis.energy_ball_ne_top_of_ends`: the energy of the triangle is finite.
-/

open MeasureTheory Set Filter Bundle Complex Metric
open scoped Manifold ContDiff Topology ENNReal Real
open HeegaardFloer (stripMap stripInv)

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x}
  {f : ℂ → M}

/-- The coordinate of a disc turned by a number that is not zero separates the points of the open
strip. -/
theorem injOn_discChart {r : ℂ} (hr : r ≠ 0) :
    InjOn (discChart r) (Complex.re ⁻¹' Ioo (0 : ℝ) 1) := fun a ha b hb h => by
  rw [← stripInv_stripMap (Ioo_subset_Icc_self ha), ← stripInv_stripMap (Ioo_subset_Icc_self hb),
    mul_left_cancel₀ hr h]

/-- The energy of a union is at most the sum of the energies. -/
theorem energy_union_le (A B : Set ℂ) (u : ℂ → M) :
    energy G (A ∪ B) u ≤ energy G A u + energy G B u := by
  simp only [energy, ← mul_add]
  exact mul_le_mul_of_nonneg_left (lintegral_union_le _ A B) zero_le

/-- The energy of a subset is not larger. -/
theorem energy_mono {A B : Set ℂ} (h : A ⊆ B) (u : ℂ → M) : energy G A u ≤ energy G B u :=
  mul_le_mul_of_nonneg_left (lintegral_mono_set h) zero_le

/-- Finitely many sets of finite energy have a union of finite energy. -/
theorem energy_biUnion_ne_top {ι : Type*} {V : Set ι} (hV : V.Finite) {A : ι → Set ℂ}
    (h : ∀ v ∈ V, energy G (A v) f ≠ ⊤) : energy G (⋃ v ∈ V, A v) f ≠ ⊤ := by
  induction V, hV using Set.Finite.induction_on with
  | empty => simp [energy]
  | @insert a s _ _ ih =>
    rw [biUnion_insert]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h a (mem_insert a s),
      ih fun v hv => h v (mem_insert_of_mem a hv)⟩) (energy_union_le _ _ f)

/-- **An end has finite energy**: if the map read in an injective holomorphic coordinate `φ` of
the open strip converges exponentially at the end `σ t = +∞`, the energy of a deep part of this
end is finite. -/
theorem energy_image_end_ne_top [FiniteDimensional ℝ E] {φ : ℂ → ℂ}
    (hφ : ∀ w ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1, DifferentiableAt ℂ φ w)
    (hmaps : MapsTo φ (Complex.re ⁻¹' Ioo (0 : ℝ) 1) (ball 0 1))
    (hinj : InjOn φ (Complex.re ⁻¹' Ioo (0 : ℝ) 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hsm : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (ball 0 1)) {x : M}
    (h : ConvergesExponentially 𝓘(ℝ, E)
      (fun p => f (φ ((p.1 : ℂ) + ((σ * p.2 : ℝ) : ℂ) * I))) x) :
    ∃ R : ℝ, energy G (φ '' {w | w.re ∈ Ioo (0 : ℝ) 1 ∧ R < σ * w.im}) f ≠ ⊤ := by
  obtain ⟨δ, hδ, R, C, hR, hC, hb⟩ := EN.exists_sq_length_le_exp (G := G) h
  refine ⟨R, ?_⟩
  set Ω : Set ℂ := {w | w.re ∈ Ioo (0 : ℝ) 1 ∧ R < σ * w.im} with hΩ
  have hΩS : Ω ⊆ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := fun w hw => hw.1
  have hΩo : IsOpen Ω :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  rw [← EN.energy_comp_of_hasDerivAt hΩo.measurableSet (φ' := deriv φ)
    (fun w hw => (hφ w (hΩS hw)).hasDerivAt) (hinj.mono hΩS)
    fun w hw => (hsm _ (hmaps (hΩS hw))).mdifferentiableAt
      (isOpen_ball.mem_nhds (hmaps (hΩS hw)))]
  set L : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod (σ • Complex.imCLM) with hL
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have hcomp : f ∘ φ = (fun p : ℝ × ℝ => f (φ ((p.1 : ℂ) + ((σ * p.2 : ℝ) : ℂ) * I))) ∘ L :=
    funext fun w => by
      have h1 : (L w).1 = w.re := rfl
      have h2 : (L w).2 = σ * w.im := rfl
      simp only [Function.comp_apply, h1, h2, ← mul_assoc, hσσ, one_mul, Complex.re_add_im]
  refine ENNReal.mul_ne_top (by simp) ((lintegral_mono_set hΩS).trans' ?_ |>.trans_lt
    (EN.setLIntegral_strip_lt_top (C := 2 * C) hδ fun w _ => le_refl _)).ne
  refine setLIntegral_mono' hΩo.measurableSet fun w hw => ENNReal.ofReal_le_ofReal ?_
  have hp : L w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R := hw
  obtain ⟨hd, hle⟩ := hb _ hp
  have hm := (hd.hasMFDerivAt.comp w L.hasFDerivAt.hasMFDerivAt).mfderiv
  have hexp : Real.exp (-δ * (L w).2) = Real.exp (-δ * |w.im|) := by
    have h2 : (L w).2 = σ * w.im := rfl
    have hpos : 0 ≤ σ * w.im := hR.trans hw.2.le
    rw [h2]
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢
      rw [abs_of_nonneg hpos]
    · rw [neg_one_mul] at hpos ⊢
      rw [abs_of_nonpos (neg_nonneg.1 hpos)]
  have e : ∀ ξ : ℂ, ‖L ξ‖ = 1 → G.inner ((f ∘ φ) w)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ φ) w ξ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ φ) w ξ) ≤ C * Real.exp (-δ * |w.im|) := by
    intro ξ hξ
    rw [hcomp, hm, ← hexp]
    exact (hle (L ξ)).trans_eq (by rw [hξ]; ring)
  have n1 : ‖L 1‖ = 1 := by simp [hL, Prod.norm_def]
  have nI : ‖L Complex.I‖ = 1 := by
    rcases hσ with rfl | rfl <;> simp [hL, Prod.norm_def]
  linarith [e 1 n1, e Complex.I nI]

/-- A point near which the open disc lies in a set of finite energy has a neighbourhood that
meets the open disc in finite energy. -/
theorem exists_nhds_energy_ne_top {v : ℂ} {A : Set ℂ} (hA : energy G A f ≠ ⊤)
    (h : ∀ᶠ z in 𝓝[ball 0 1] v, z ∈ A) :
    ∃ U : Set ℂ, IsOpen U ∧ v ∈ U ∧ energy G (U ∩ ball 0 1) f ≠ ⊤ := by
  obtain ⟨U, hU, hUo, hUv⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  exact ⟨U, hUo, hUv, ne_top_of_le_ne_top hA (energy_mono (fun z hz => hU z hz.1 hz.2) f)⟩

/-- **Finite energy from the vertices.**  A map of the closed disc that is smooth off a finite
set of points of the circle, each of which has a neighbourhood meeting the open disc in finite
energy, has finite energy on the open disc. -/
theorem energy_ball_ne_top_of_finite {V : Set ℂ} (hV : V.Finite) (hVb : Disjoint V (ball 0 1))
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (closedBall 0 1 \ V))
    (h : ∀ v ∈ V, ∃ U : Set ℂ, IsOpen U ∧ v ∈ U ∧ energy G (U ∩ ball 0 1) f ≠ ⊤) :
    energy G (ball 0 1) f ≠ ⊤ := by
  choose! U hUo hUv hUe using h
  have hopen : IsOpen Vᶜ := hV.isClosed.isOpen_compl
  have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ V := fun z hz =>
    ⟨ball_subset_closedBall hz, fun hzv => disjoint_left.1 hVb hzv hz⟩
  -- the compact rest
  set K : Set ℂ := closedBall 0 1 \ ⋃ v ∈ V, U v with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 1).diff (isOpen_biUnion hUo)
  have hKsub : K ⊆ closedBall 0 1 \ V := fun z hz =>
    ⟨hz.1, fun hzv => hz.2 (mem_biUnion hzv (hUv z hzv))⟩
  set s : Set ℂ := closedBall 0 1 \ V with hs
  have hsu : UniqueDiffOn ℝ s := (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, mem_interior.2 ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self one_pos⟩⟩
    ).inter hopen
  set qW : ℂ → ℂ → ℝ := fun ξ z => G.inner (f z) (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f s z ξ)
    (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f s z ξ) with hqW
  have hqc : ∀ ξ, ContinuousOn (qW ξ) s := fun ξ =>
    (EN.continuous_sq_length (G := G)).comp_continuousOn
      ((hf.continuousOn_tangentMapWithin (by simp) hsu.uniqueMDiffOn).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := ξ)))).continuousOn fun z hz => hz)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (((hqc 1).add (hqc I)).mono hKsub)
  have hrest : energy G (K ∩ ball 0 1) f ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (lt_of_le_of_lt (setLIntegral_mono'
      (hKc.measurableSet.inter measurableSet_ball) fun z hz => ?_)
      (setLIntegral_const (K ∩ ball (0 : ℂ) 1) (ENNReal.ofReal B) ▸ ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ((measure_mono inter_subset_left).trans_lt hKc.measure_lt_top))).ne
    have hnhds : s ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz.2) hball
    rw [← mfderivWithin_of_mem_nhds hnhds]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB z hz.1))
  refine ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨energy_biUnion_ne_top hV hUe, hrest⟩)
    ((energy_mono (fun z hz => ?_) f).trans (energy_union_le _ _ f))
  by_cases hzU : z ∈ ⋃ v ∈ V, U v
  · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hzU
    exact Or.inl (mem_biUnion hv ⟨hzv, hz⟩)
  · exact Or.inr ⟨⟨ball_subset_closedBall hz, hzU⟩, hz⟩

/-- The vertex `r (σ i)` at which the coordinate turned by `r` ends has a neighbourhood meeting the
open disc in finite energy when the map converges exponentially there. -/
theorem exists_nhds_discChart_energy_ne_top [FiniteDimensional ℝ E] {r : ℂ} (hr : ‖r‖ = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hsm : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (ball 0 1)) {x : M}
    (h : ConvergesExponentially 𝓘(ℝ, E) (fun p => cornerForm r f (p.1, σ * p.2)) x) :
    ∃ U : Set ℂ, IsOpen U ∧ r * (σ * I) ∈ U ∧ energy G (U ∩ ball 0 1) f ≠ ⊤ := by
  have hr0 : r ≠ 0 := norm_pos_iff.1 (hr ▸ one_pos)
  obtain ⟨R, hRfin⟩ := energy_image_end_ne_top (G := G) (φ := discChart r)
    (fun w hw => by
      obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart hr (Ioo_subset_Icc_self hw)
      exact hc.differentiableAt)
    (fun w hw => mem_ball_zero_iff.2 (norm_discChart_lt hr hw)) (injOn_discChart hr0) hσ hsm h
  have hev : ∀ᶠ z in 𝓝[ball 0 1] (r * (σ * I)), R < σ * (stripInv (r⁻¹ * z)).im := by
    rcases hσ with rfl | rfl
    · have h := tendsto_stripInv_inv_mul_atTop hr0
      rw [hr] at h
      simp only [ofReal_one, one_mul]
      refine (h.eventually (eventually_gt_atTop R)).filter_mono (nhdsWithin_mono _ fun z hz => ?_)
      refine ⟨ball_subset_closedBall hz, fun e => ?_⟩
      rw [mem_singleton_iff.1 e, mem_ball_zero_iff, norm_mul, hr, norm_I, one_mul] at hz
      exact lt_irrefl _ hz
    · have h := tendsto_stripInv_inv_mul_atBot hr0
      simp only [ofReal_neg, ofReal_one, neg_one_mul]
      have hsub : ball (0 : ℂ) 1 ⊆ {r * -I}ᶜ := fun z hz e => by
        rw [mem_singleton_iff.1 e, mem_ball_zero_iff, norm_mul, hr, norm_neg, norm_I,
          one_mul] at hz
        exact lt_irrefl _ hz
      refine ((h.eventually (eventually_lt_atBot (-R))).filter_mono
        (nhdsWithin_mono _ hsub)).mono fun z hz => ?_
      linarith
  refine exists_nhds_energy_ne_top hRfin ((hev.and eventually_mem_nhdsWithin).mono fun z hz => ?_)
  have hn : ‖r⁻¹ * z‖ < 1 := by
    rw [norm_mul, norm_inv, hr, inv_one, one_mul]
    exact mem_ball_zero_iff.1 hz.2
  refine ⟨stripInv (r⁻¹ * z), ⟨⟨HeegaardFloer.re_stripInv_pos hn,
    HeegaardFloer.re_stripInv_lt_one hn⟩, hz.1⟩, ?_⟩
  rw [discChart, HeegaardFloer.stripMap_stripInv hn, mul_inv_cancel_left₀ hr0]

/-- **Finite energy of triangles.**  A map of the closed disc that is smooth off the three
vertices and converges exponentially in the coordinates of their ends has finite energy on the
open disc. -/
theorem energy_ball_ne_top_of_ends [FiniteDimensional ℝ E]
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (closedBall 0 1 \ triangleVertices)) {x y v : M}
    (hx : ConvergesExponentially 𝓘(ℝ, E) (fun p => cornerForm 1 f (p.1, -p.2)) x)
    (hv : ConvergesExponentially 𝓘(ℝ, E) (cornerForm 1 f) v)
    (hy : ConvergesExponentially 𝓘(ℝ, E) (fun p => cornerForm (-I) f (p.1, -p.2)) y) :
    energy G (ball 0 1) f ≠ ⊤ := by
  have hVb : Disjoint triangleVertices (ball (0 : ℂ) 1) := disjoint_left.2 fun z hzv hz => by
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff] at hzv
    rcases hzv with rfl | rfl | rfl <;> simp at hz
  have hsm : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (ball 0 1) :=
    (hf.mono fun z hz => ⟨ball_subset_closedBall hz, fun hzv =>
      disjoint_left.1 hVb hzv hz⟩).mdifferentiableOn (by simp)
  refine energy_ball_ne_top_of_finite (Set.toFinite {-I, (-1 : ℂ), I}) hVb hf fun z hz => ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · obtain ⟨U, hU, hzU, he⟩ := exists_nhds_discChart_energy_ne_top (G := G) (r := 1) norm_one
      (Or.inr rfl) hsm (x := x) (by simpa using hx)
    exact ⟨U, hU, by simpa using hzU, he⟩
  · obtain ⟨U, hU, hzU, he⟩ := exists_nhds_discChart_energy_ne_top (G := G) (r := -I) (by simp)
      (Or.inr rfl) hsm (x := y) (by simpa using hy)
    exact ⟨U, hU, by simpa [← mul_assoc] using hzU, he⟩
  · obtain ⟨U, hU, hzU, he⟩ := exists_nhds_discChart_energy_ne_top (G := G) (r := 1) norm_one
      (Or.inl rfl) hsm (x := v) (by simpa using hv)
    exact ⟨U, hU, by simpa using hzU, he⟩

end FloerAnalysis

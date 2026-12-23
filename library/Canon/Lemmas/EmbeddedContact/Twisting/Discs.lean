/-
Small discs about finitely many points of a Riemann surface.
-/
import Canon.Lemmas.EmbeddedContact.Reparametrisation.Sign
import Canon.Lemmas.EmbeddedContact.ZeroCount.Puncture

/-!
# Discs about finitely many points

## Main results

* `EmbeddedContact.exists_discs`: disjoint discs of one radius about finitely many points.
* `EmbeddedContact.exists_glued`: functions on such discs are joined to a function on the surface.
* `EmbeddedContact.exists_zeros_of_glued`: the zeros of this function.
* `EmbeddedContact.exists_hasMFDerivAt_pow`: the differential of a power of a coordinate.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace EmbeddedContact

/-- A complex number other than zero has `n` roots of degree `n`. -/
theorem card_nthRootsFinset {n : ℕ} {a : ℂ} (ha : a ≠ 0) :
    (Polynomial.nthRootsFinset n a).card = n := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [Polynomial.nthRootsFinset_def, Multiset.toFinset_card_of_nodup (h.nthRoots_nodup ha),
    h.card_nthRoots, if_pos ⟨a ^ (n⁻¹ : ℂ), Complex.cpow_nat_inv_pow a hn.ne'⟩]

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- Small discs about finitely many points of a surface: they are disjoint and have one radius. -/
theorem exists_discs [T2Space D] (P : Finset D) {N : D → Set D} (hN : ∀ r ∈ P, N r ∈ 𝓝 r) :
    ∃ (ρ : ℝ) (O : D → Set D), 0 < ρ ∧ (P : Set D).PairwiseDisjoint O ∧ ∀ r ∈ P,
      IsOpen (O r) ∧ r ∈ O r ∧ O r ⊆ N r ∧ O r ⊆ (chartAt ℂ r).source ∧
        chartAt ℂ r '' O r = ball (chartAt ℂ r r) (2 * ρ) := by
  obtain ⟨E, hE, hEd⟩ := P.finite_toSet.t2_separation
  have h : ∀ r ∈ P, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ball (chartAt ℂ r r) (2 * ρ) ⊆
      (chartAt ℂ r).target ∩ (chartAt ℂ r).symm ⁻¹' (interior (N r) ∩ E r) := fun r hr => by
    have h1 := ((chartAt ℂ r).isOpen_inter_preimage_symm (isOpen_interior.inter (hE r).2)).mem_nhds
      (x := chartAt ℂ r r) ⟨mem_chart_target ℂ r, by
        rw [mem_preimage, (chartAt ℂ r).left_inv (mem_chart_source ℂ r)]
        exact ⟨mem_interior_iff_mem_nhds.2 (hN r hr), (hE r).1⟩⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ρ hρ
    exact (ball_subset_ball (by linarith [hρ.2])).trans hδ'
  obtain ⟨ρ, hρ, hρ0⟩ := (((eventually_all_finset P).2 h).and self_mem_nhdsWithin).exists
  replace hρ0 : 0 < ρ := hρ0
  refine ⟨ρ, fun r => (chartAt ℂ r).source ∩ chartAt ℂ r ⁻¹' ball (chartAt ℂ r r) (2 * ρ), hρ0,
    fun r hr r' hr' hne => disjoint_left.2 fun z hz hz' => hne (hEd.elim_set hr hr' z ?_ ?_),
    fun r hr => ⟨(chartAt ℂ r).isOpen_inter_preimage isOpen_ball,
      ⟨mem_chart_source ℂ r, mem_ball_self (by linarith)⟩, fun z hz => ?_, fun z hz => hz.1, ?_⟩⟩
  · have h1 := (hρ r hr hz.2).2.2
    rwa [(chartAt ℂ r).left_inv hz.1] at h1
  · have h1 := (hρ r' hr' hz'.2).2.2
    rwa [(chartAt ℂ r').left_inv hz'.1] at h1
  · have h1 := (hρ r hr hz.2).2.1
    rw [(chartAt ℂ r).left_inv hz.1] at h1
    exact interior_subset h1
  · ext ζ
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hζ
      have h1 := (hρ r hr hζ).1
      exact ⟨(chartAt ℂ r).symm ζ, ⟨(chartAt ℂ r).map_target h1, by
        rwa [mem_preimage, (chartAt ℂ r).right_inv h1]⟩, (chartAt ℂ r).right_inv h1⟩

/-- **Functions on discs are joined** to a function that is one elsewhere. -/
theorem exists_glued [T2Space D] [IsManifold 𝓘(ℂ) ω D] {P : Finset D} {ρ : ℝ} {O : D → Set D}
    (hρ : 0 < ρ) (hd : (P : Set D).PairwiseDisjoint O)
    (hO : ∀ r ∈ P, IsOpen (O r) ∧ O r ⊆ (chartAt ℂ r).source ∧
      chartAt ℂ r '' O r = ball (chartAt ℂ r r) (2 * ρ)) {g : D → ℂ → ℂ}
    (hg : ∀ r ∈ P, ∀ η ≠ 0, ContDiffAt ℝ ∞ (g r) η) (hg1 : ∀ r ∈ P, ∀ η, 1 ≤ ‖η‖ → g r η = 1) :
    ∃ G : D → ℂ, (∀ z ∉ P, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G z) ∧
      (∀ r ∈ P, ∀ z ∈ O r, G z = g r ((chartAt ℂ r z - chartAt ℂ r r) / ρ)) ∧
      ∀ z, (∃ r ∈ P, z ∈ O r) ∨ ∀ᶠ z' in 𝓝 z, G z' = 1 := by
  classical
  let G : D → ℂ := fun z =>
    ∏ r ∈ P, if z ∈ O r then g r ((chartAt ℂ r z - chartAt ℂ r r) / ρ) else 1
  have hG : ∀ r ∈ P, ∀ z ∈ O r, G z = g r ((chartAt ℂ r z - chartAt ℂ r r) / ρ) :=
    fun r hr z hz => by
      refine (Finset.prod_eq_single_of_mem r hr fun r' hr' hne => if_neg fun hz' => ?_).trans
        (if_pos hz)
      exact hne (hd.elim_set hr' hr z hz' hz)
  have hsub : ∀ r ∈ P, closedBall (chartAt ℂ r r) ρ ⊆ chartAt ℂ r '' O r := fun r hr => by
    rw [(hO r hr).2.2]
    exact closedBall_subset_ball (by linarith)
  have hKO : ∀ r ∈ P, (chartAt ℂ r).symm '' closedBall (chartAt ℂ r r) ρ ⊆ O r := fun r hr => by
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub r hr hζ
    rwa [(chartAt ℂ r).left_inv ((hO r hr).2.1 hz)]
  have hK : IsClosed (⋃ r ∈ P, (chartAt ℂ r).symm '' closedBall (chartAt ℂ r r) ρ) := by
    refine (P.isCompact_biUnion fun r hr => (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ r).continuousOn_symm.mono fun ζ hζ => ?_)).isClosed
    obtain ⟨z, hz, rfl⟩ := hsub r hr hζ
    exact (chartAt ℂ r).map_source ((hO r hr).2.1 hz)
  have hG1 : ∀ z, (∃ r ∈ P, z ∈ O r) ∨ ∀ᶠ z' in 𝓝 z, G z' = 1 := fun z => by
    refine or_iff_not_imp_left.2 fun h => ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h' => h (by
      obtain ⟨r, hr, hz⟩ := mem_iUnion₂.1 h'
      exact ⟨r, hr, hKO r hr hz⟩)] with z' hz'
    refine Finset.prod_eq_one fun r hr => ?_
    split_ifs with h1
    · refine hg1 r hr _ ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, one_le_div hρ]
      by_contra! h2
      exact hz' (mem_biUnion hr ⟨chartAt ℂ r z', mem_closedBall_iff_norm.2 h2.le,
        (chartAt ℂ r).left_inv ((hO r hr).2.1 h1)⟩)
    · rfl
  refine ⟨G, fun z hz => ?_, hG, hG1⟩
  rcases hG1 z with ⟨r, hr, hzr⟩ | h
  · have h1 : z ∈ (chartAt ℂ r).source := (hO r hr).2.1 hzr
    have h2 : (chartAt ℂ r z - chartAt ℂ r r) / ρ ≠ 0 := div_ne_zero (sub_ne_zero.2 fun h =>
      hz ((chartAt ℂ r).injOn h1 (mem_chart_source ℂ r) h ▸ hr)) (Complex.ofReal_ne_zero.2 hρ.ne')
    have h3 : ContDiffAt ℝ ∞ (fun ζ => g r ((ζ - chartAt ℂ r r) / ρ)) (chartAt ℂ r z) :=
      ContDiffAt.comp (f := fun ζ => (ζ - chartAt ℂ r r) / ρ) (chartAt ℂ r z) (hg r hr _ h2)
        (by fun_prop)
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
    have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ r) z := contMDiffAt_extChartAt' h1
    exact (ContMDiffAt.comp z h3.contMDiffAt h4).congr_of_eventuallyEq
      (((hO r hr).1.eventually_mem hzr).mono fun z' hz' => hG r hr z' hz')
  · exact contMDiffAt_const.congr_of_eventuallyEq h

/-- The zeros of a function that is joined from functions on discs. -/
theorem exists_zeros_of_glued {P : Finset D} {ρ : ℝ} {O : D → Set D}
    (hρ : 0 < ρ) (hd : (P : Set D).PairwiseDisjoint O)
    (hO : ∀ r ∈ P, IsOpen (O r) ∧ O r ⊆ (chartAt ℂ r).source ∧
      chartAt ℂ r '' O r = ball (chartAt ℂ r r) (2 * ρ)) {g : D → ℂ → ℂ}
    (hg1 : ∀ r ∈ P, ∀ η, 1 ≤ ‖η‖ → g r η = 1) {G : D → ℂ}
    (hG : ∀ r ∈ P, ∀ z ∈ O r, G z = g r ((chartAt ℂ r z - chartAt ℂ r r) / ρ)) {Z : D → Finset ℂ}
    (hZ0 : ∀ r ∈ P, ∀ η ∈ Z r, η ≠ 0) (hZ : ∀ r ∈ P, ∀ η ≠ 0, g r η = 0 ↔ η ∈ Z r) :
    ∃ Y : Finset D, (∀ w, w ∈ Y ↔ ∃ r ∈ P, w ∈ O r ∧ w ≠ r ∧ G w = 0) ∧
      ∀ (f c : D → ℤ), (∀ r ∈ P, ∀ w ∈ O r, w ≠ r → f w = c r) →
        ∑ w ∈ Y, f w = ∑ r ∈ P, (Z r).card * c r := by
  classical
  have key : ∀ r ∈ P, ∀ η ∈ Z r, (chartAt ℂ r).symm (chartAt ℂ r r + ρ * η) ∈ O r ∧
      (chartAt ℂ r).symm (chartAt ℂ r r + ρ * η) ≠ r ∧
      (chartAt ℂ r ((chartAt ℂ r).symm (chartAt ℂ r r + ρ * η)) - chartAt ℂ r r) / ρ = η :=
    fun r hr η hη => by
      have h1 : ‖η‖ < 1 := by
        by_contra! h
        have h2 := hg1 r hr η h
        rw [(hZ r hr η (hZ0 r hr η hη)).2 hη] at h2
        exact zero_ne_one h2
      have h2 : chartAt ℂ r r + ρ * η ∈ chartAt ℂ r '' O r := by
        rw [(hO r hr).2.2, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.le]
        nlinarith
      obtain ⟨z, hz, h3⟩ := h2
      have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      rw [← h3, (chartAt ℂ r).left_inv ((hO r hr).2.1 hz), h3]
      refine ⟨hz, fun e => ?_, by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hρ']⟩
      rw [e, left_eq_add] at h3
      exact mul_ne_zero hρ' (hZ0 r hr η hη) h3
  refine ⟨P.biUnion fun r => (Z r).image fun η => (chartAt ℂ r).symm (chartAt ℂ r r + ρ * η),
    fun w => ?_, fun f c hf => ?_⟩
  · rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨r, hr, hw⟩
      obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨h1, h2, h3⟩ := key r hr η hη
      refine ⟨r, hr, h1, h2, ?_⟩
      rw [hG r hr _ h1, h3]
      exact (hZ r hr η (hZ0 r hr η hη)).2 hη
    · rintro ⟨r, hr, hw, hwr, h0⟩
      have hs := (hO r hr).2.1 hw
      have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      refine ⟨r, hr, Finset.mem_image.2 ⟨(chartAt ℂ r w - chartAt ℂ r r) / ρ, ?_, ?_⟩⟩
      · rw [← hZ r hr, ← hG r hr w hw, h0]
        exact div_ne_zero (sub_ne_zero.2 fun e => hwr ((chartAt ℂ r).injOn hs
          (mem_chart_source ℂ r) e)) hρ'
      · rw [mul_div_cancel₀ _ hρ', add_sub_cancel, (chartAt ℂ r).left_inv hs]
  · rw [Finset.sum_biUnion fun r hr r' hr' hne => Finset.disjoint_left.2 fun z hz hz' => ?_]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_image fun η hη η' hη' h => ?_]
      · refine (Finset.sum_congr rfl fun η hη => hf r hr _ (key r hr η hη).1
          (key r hr η hη).2.1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      · rw [← (key r hr η hη).2.2, ← (key r hr η' hη').2.2]
        exact congrArg (fun z => (chartAt ℂ r z - chartAt ℂ r r) / ρ) h
    · obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨η', hη', h⟩ := Finset.mem_image.1 hz'
      exact disjoint_left.1 (hd hr hr' hne) (key r hr η hη).1 (h ▸ (key r' hr' η' hη').1)

/-- The differential of a chart of a Riemann surface is the multiplication by a number. -/
theorem exists_hasMFDerivAt_chart [IsManifold 𝓘(ℂ) ω D] {p z : D} (hz : z ∈ (chartAt ℂ p).source) :
    ∃ c : ℂ, c ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z
      (c • ContinuousLinearMap.id ℝ ℂ) := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) z :=
    (contMDiffAt_extChartAt' (n := ω) hz).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p).symm (chartAt ℂ p z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := p)).contMDiffAt
      ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hz))).mdifferentiableAt
        (by simp)
  exact exists_hasMFDerivAt_smul_of_leftInverse h1 h2 ((chartAt ℂ p).eventually_left_inverse hz)

/-- The differential of a power of a coordinate. -/
theorem exists_hasMFDerivAt_pow [IsManifold 𝓘(ℂ) ω D] {p z : D} (hz : z ∈ (chartAt ℂ p).source)
    (hzp : z ≠ p) {m : ℕ} (hm : 0 < m) : ∃ c : ℂ, c ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z => (chartAt ℂ p z - chartAt ℂ p p) ^ m) z (c • ContinuousLinearMap.id ℝ ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_hasMFDerivAt_chart hz
  have h0 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 fun e =>
    hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) e)
  have h1 : HasDerivAt (fun ζ : ℂ => (ζ - chartAt ℂ p p) ^ m)
      (m * (chartAt ℂ p z - chartAt ℂ p p) ^ (m - 1)) (chartAt ℂ p z) := by
    exact (((hasDerivAt_id (chartAt ℂ p z)).sub_const (chartAt ℂ p p)).pow m).congr_deriv
      (by simp)
  refine ⟨m * (chartAt ℂ p z - chartAt ℂ p p) ^ (m - 1) * c, mul_ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ h0)) hc,
    (h1.complexToReal_fderiv.hasMFDerivAt.comp z h).congr_mfderiv
      (ContinuousLinearMap.ext fun h => ?_)⟩
  obtain ⟨h, rfl⟩ : ∃ h' : ℂ, h' = h := ⟨h, rfl⟩
  exact (mul_assoc _ c h).symm

/-- The differential of a function given in a scaled coordinate keeps the sign of its
determinant. -/
theorem exists_hasMFDerivAt_scaled [IsManifold 𝓘(ℂ) ω D] {r w : D} (hw : w ∈ (chartAt ℂ r).source)
    {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ}
    (hg : HasFDerivAt g A ((chartAt ℂ r w - chartAt ℂ r r) / ρ)) {G : D → ℂ}
    (hG : ∀ᶠ z in 𝓝 w, G z = g ((chartAt ℂ r z - chartAt ℂ r r) / ρ)) :
    ∃ G' : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G w G' ∧
      SignType.sign G'.det = SignType.sign A.det := by
  have h1 : HasFDerivAt (fun ζ : ℂ => (ζ - chartAt ℂ r r) / ρ)
      (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ) (chartAt ℂ r w) := by
    refine (((hasFDerivAt_id (chartAt ℂ r w)).sub_const (chartAt ℂ r r)).const_smul
      ρ⁻¹).congr_of_eventuallyEq (.of_forall fun ζ => ?_)
    simp [Complex.real_smul, div_eq_inv_mul]
  obtain ⟨G', h2, h3⟩ := exists_hasMFDerivAt_comp_chart hw (HasFDerivAt.comp (g := g)
    (f := fun ζ : ℂ => (ζ - chartAt ℂ r r) / ρ) (chartAt ℂ r w) hg h1)
  refine ⟨G', h2.congr_of_eventuallyEq hG, h3.trans ?_⟩
  have h4 : (A.comp (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ)).det = ρ⁻¹ ^ 2 * A.det := by
    have h5 : A.comp (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ) = ρ⁻¹ • A := by
      ext
      simp
    rw [h5]
    refine (LinearMap.det_smul _ (A : ℂ →ₗ[ℝ] ℂ)).trans ?_
    rw [Complex.finrank_real_complex]
  rw [h4, sign_mul, sign_pos (by positivity), one_mul]

end EmbeddedContact

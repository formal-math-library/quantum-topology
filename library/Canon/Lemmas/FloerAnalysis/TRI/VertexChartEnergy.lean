/-
The Dirichlet integral in the chart at a middle vertex of a rectangle is bounded by the energy.
-/
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.EN.Conformal
import Canon.Lemmas.FloerAnalysis.TRI.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexChart

/-!
# The energy in the chart at a middle vertex

The chart at a middle vertex is the map of the strip onto the disc followed by an automorphism of
the disc.  So the Dirichlet integral there of a map of the disc is at most a constant times its
energy, with one constant for all vertices and translations.

## Main results

* `FloerAnalysis.exists_forall_dirichletIntegral_vertexForm_le`: the bound.
-/

open Bundle Set Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)

/-- The chart at a middle vertex is the map of the strip onto the disc followed by a map of the
closed disc that is holomorphic and injective on the open disc, which it keeps. -/
theorem exists_discMap_vertexChart (c δ : ℝ) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ MapsTo φ (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo φ (ball 0 1) (ball 0 1) ∧ InjOn φ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ φ z) ∧
      ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → φ (stripMap w) = vertexChart c δ w := by
  set g : ℂ → ℂ := fun z => ((δ : ℂ) + (2 - I * δ) * z) / (2 * I - δ + I * δ * z) with hg
  have hden : ∀ z : ℂ, ‖z‖ ≤ 1 → (2 * I - δ + I * δ * z : ℂ) ≠ 0 := fun z hz h => by
    have h' : ‖(2 * I - δ : ℂ)‖ ≤ |δ| := by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg δ) hz
    have h2 := mul_self_le_mul_self (norm_nonneg _) h'
    rw [norm_mul_self_eq_normSq, abs_mul_abs_self] at h2
    simp [normSq_apply] at h2
    linarith
  have hgd : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ g z := fun z hz => by
    have := hden z hz
    simp only [hg]
    fun_prop (disch := exact this)
  have hval : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      g (stripMap w) = -((cexp (π * I * w) - δ - I) / (cexp (π * I * w) - δ + I)) := fun w hw => by
    have hZ := exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
    have hq := vertexChart_den_ne_zero δ hw
    have hz : ‖stripMap w‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (StripDisc.stripMap_mem_closedBall hw)
    have hd := hden _ hz
    simp only [hg, stripMap] at hd ⊢
    generalize cexp (π * I * w) = Z at hZ hq hd ⊢
    rw [eq_comm, neg_eq_iff_eq_neg, ← neg_div, div_eq_div_iff hq hd]
    field_simp
    linear_combination (2 * I * (δ : ℂ) * Z - 2 * I ^ 2 * δ) * I_mul_I
  have hzero : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      stripShift c (g (stripMap w)) = vertexChart c δ w :=
    fun w hw => by rw [hval w hw, vertexChart]
  have hinv : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → ∃ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap w = z := by
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    have h1 : z ≠ -I := fun h => by simp [h] at hz'
    have h2 : z ≠ I := fun h => by simp [h] at hz'
    have hre := re_stripInv_mem hz'.le h1 h2
    have he := stripMap_stripInv_of_ne hz'.le h1 h2
    refine ⟨stripInv z, ⟨lt_of_le_of_ne hre.1 fun h => ?_, lt_of_le_of_ne hre.2 fun h => ?_⟩, he⟩
    · have := norm_stripMap_of_re_eq_zero h.symm
      rw [he] at this
      linarith
    · have := norm_stripMap_of_re_eq_one h
      rw [he] at this
      linarith
  have hgball : MapsTo g (ball 0 1) (ball 0 1) := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hinv z hz
    rw [hval w (Ioo_subset_Icc_self hw), mem_ball_zero_iff]
    refine norm_neg_cayley_lt ?_
    rw [sub_im, ofReal_im, sub_zero, im_exp_pi_I_mul]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw.1)
      (mul_lt_of_lt_one_right Real.pi_pos hw.2))
  have hgc : ContinuousOn g (closedBall 0 1) := fun z hz =>
    (hgd z (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt
  have hgclosed : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact hgball.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  refine ⟨fun z => stripShift c (g z), ?_, fun z hz => ?_, fun z hz => ?_, ?_, fun z hz => ?_,
    hzero⟩
  · exact (contDiffOn_stripShift c).continuousOn.comp hgc hgclosed
  · exact mem_closedBall_zero_iff.2 (norm_stripShift_le _
      (mem_closedBall_zero_iff.1 (hgclosed hz)))
  · exact mem_ball_zero_iff.2 (norm_stripShift_lt _ (mem_ball_zero_iff.1 (hgball hz)))
  · intro z hz z' hz' e
    obtain ⟨w, hw, rfl⟩ := hinv z hz
    obtain ⟨w', hw', rfl⟩ := hinv z' hz'
    replace e : vertexChart c δ w = vertexChart c δ w' := by
      rwa [← hzero w (Ioo_subset_Icc_self hw), ← hzero w' (Ioo_subset_Icc_self hw')]
    have he := halfPlanePoint_vertexChart c δ (Ioo_subset_Icc_self hw)
    rw [e, halfPlanePoint_vertexChart c δ (Ioo_subset_Icc_self hw'), sub_left_inj] at he
    rw [stripMap, stripMap, he]
  · obtain ⟨a, -, ha⟩ := exists_hasDerivAt_stripShift c
      (mem_ball_zero_iff.1 (hgball hz)).le
    exact ha.differentiableAt.comp z (hgd z (mem_ball_zero_iff.1 hz).le)

/-- **In every chart at a middle vertex the Dirichlet integral is at most a constant times the
energy.** -/
theorem exists_forall_dirichletIntegral_vertexForm_le [CompactSpace X] {e : X → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ≥0, ∀ (c δ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1) →
      dirichletIntegral (e ∘ vertexForm c δ (diskExtension u)) univ ≤
        C * energy G (ball 0 1) (diskExtension u) := by
  obtain ⟨C, hC⟩ := exists_forall_dirichletIntegral_stripForm_le G he isCompact_univ
  refine ⟨C, fun c δ u hu => ?_⟩
  obtain ⟨φ, hφc, hφle, hφlt, hφinj, hφd, hφ⟩ := exists_discMap_vertexChart c δ
  set u' : C(closedBall (0 : ℂ) 1, X) :=
    u.comp ⟨hφle.restrict φ _ _, hφc.mapsToRestrict hφle⟩ with hu'
  have hd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z :=
    fun z hz => (hu.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have heq : EqOn (diskExtension u ∘ φ) (diskExtension u') (ball 0 1) := fun z hz => by
    rw [Function.comp_apply, StripDisc.diskExtension_apply (hφle (ball_subset_closedBall hz)),
      StripDisc.diskExtension_apply (ball_subset_closedBall hz)]
    rfl
  have hmd : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ φ) (ball 0 1) := fun z hz =>
    ((hd _ (hφlt hz)).comp z
      ((hφd z hz).restrictScalars ℝ).mdifferentiableAt).mdifferentiableWithinAt
  have hen : energy G (ball 0 1) (diskExtension u ∘ φ) ≤
      energy G (ball 0 1) (diskExtension u) := by
    rw [EN.energy_comp_of_hasDerivAt measurableSet_ball
      (fun z hz => (hφd z hz).hasDerivAt) hφinj fun z hz => hd _ (hφlt hz)]
    exact energy_mono hφlt.image_subset _
  refine (le_of_eq ?_).trans ((hC u' _ heq (mapsTo_univ _ _) hmd).trans (mul_le_mul_right hen _))
  refine setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
  congr 3
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
  have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hq.1
  have hb : stripMap ((q.1 : ℂ) + q.2 * I) ∈ ball (0 : ℂ) 1 := StripDisc.stripMap_mem_ball hre
  simp only [Function.comp_apply, vertexForm, stripForm, ← hφ _ (Ioo_subset_Icc_self hre)]
  exact congrArg e (heq hb)

end FloerAnalysis

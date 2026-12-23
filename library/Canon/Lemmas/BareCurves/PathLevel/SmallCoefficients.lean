/-
Coefficients that are small at one map, cut off away from it.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.Exact.Changes
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Small coefficients

Coefficients of templates that are small at one map and depend continuously on the map, the time and
a parameter are multiplied by a function that is one near this map, so that they are small
everywhere.

## Main result

* `BareCurves.IsTamedFamily.exists_isWithin_smul`: the function.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {N : ℕ} {R : Fin N → EndoField E X}

/-- Coefficients near small ones are small at nearby times, also after they are made smaller. -/
private theorem exists_forall_isWithin_smul (h : IsTamedFamily w σ J J₀ i)
    (hR : IsTemplate (range i) R) {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 2 * ε < ε') (t : ℝ) :
    ∃ η > 0, ∀ (s : ℝ) (c c' : Fin N → ℝ), (∀ y, IsWithin (σ t) (J t) ε y (∑ j, c j • R j y) 0) →
      dist (s, c') (t, c) < η → ∀ a ∈ Icc (0 : ℝ) 1, ∀ y,
        IsWithin (σ s) (J s) ε' y (∑ j, (a * c' j) • R j y) 0 := by
  have hJ := (h.isSmoothFamily t).isAlmostComplexStructure
  have hσ := h.isTamed
  obtain ⟨K, hK, -, hRK⟩ := hR.exists_support
  obtain ⟨δ, hδ, -, h1⟩ := h.isContinuousFamily.exists_forall_le_two_mul hJ (hσ t) hK one_pos
  obtain ⟨η, hη, h2⟩ := hR.exists_forall_isWithin_sum hJ (hσ t) (by linarith : 0 < ε' / 2 - ε)
  obtain ⟨η', hη', h3⟩ := Metric.eventually_nhds_iff.1
    (h1.and ((h.isSmoothFamily t).eventually_isWithin (hσ t) hK hδ))
  refine ⟨min η η', lt_min hη hη', fun s c c' hc hcc a ha y => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hcc
  obtain ⟨hs, hc'⟩ := hcc
  obtain ⟨h4, h5⟩ := h3 (hs.trans_le (min_le_right _ _))
  have h0 : 0 ≤ ε' / 2 := by linarith
  have h6 : IsWithin (σ t) (J t) (ε' / 2) y (∑ j, c' j • R j y) 0 := by
    have h7 := isWithin_add (hσ t) (by linarith) hε (h2 c c'
      ((dist_eq_norm c' c).symm.trans_le (hc'.le.trans (min_le_left _ _))) y) (hc y)
    rwa [sub_add_cancel] at h7
  by_cases hy : y ∈ K
  · have h7 : ∑ j, (a * c' j) • R j y = a • ∑ j, c' j • R j y := by
      simp only [mul_smul, Finset.smul_sum]
    have h8 : IsWithin (σ t) (J t) (ε' / 2) y (∑ j, (a * c' j) • R j y) 0 := by
      rw [isWithin_iff_structureNorm (hσ t) h0] at h6 ⊢
      intro v
      have h9 := h6 v
      rw [sub_zero] at h9 ⊢
      rw [h7]
      refine (map_smul_eq_mul (structureNorm (hσ t) y) a _).trans_le (.trans ?_ h9)
      rw [Real.norm_of_nonneg ha.1]
      exact mul_le_of_le_one_left (apply_nonneg _ _) ha.2
    intro v
    have h9 := mul_le_mul_of_nonneg_left (h4 y hy _ (h5 y hy) v).1 (sq_nonneg (ε' / 2))
    linarith [h8 v, (h4 y hy _ (h5 y hy) ((∑ j, (a * c' j) • R j y - 0) v)).2]
  · simp only [hRK _ y hy, smul_zero, Finset.sum_const_zero]
    exact isWithin_self (hσ _) _ _ _

/-- **Coefficients that are small at one map** are small everywhere, if they are multiplied by a
function that is one near this map. -/
theorem IsTamedFamily.exists_isWithin_smul (h : IsTamedFamily w σ J J₀ i)
    (hR : IsTemplate (range i) R) {κ : ℝ → ℝ → BareMap (range i) → Fin N → ℝ}
    (hκ : IsMapContinuous (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) fun x => κ x.1 x.2)
    {t : ℝ} {u : BareMap (range i)} (hu : IsNearlyHolomorphic (σ t) (J t) u) {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hε' : 2 * ε < ε')
    (hκu : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, IsWithin (σ t) (J t) ε y (∑ j, κ x t u j • R j y) 0) :
    ∃ φ : ℝ → ℝ → BareMap (range i) → ℝ,
      IsMapContinuous (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) (fun x => φ x.1 x.2) ∧
      (∀ x s v, φ x s v ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ s v y,
        IsWithin (σ s) (J s) ε' y (∑ j, (φ x s v * κ x s v j) • R j y) 0) ∧
      (∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ∀ s v j, |φ x s v * κ x s v j| ≤ C) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ q in @nhds _ (mapTopology (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2)
        (range i)) ((x, t), u), φ q.1.1 q.1.2 q.2 = 1 := by
  obtain ⟨η, hη, h1⟩ := exists_forall_isWithin_smul h hR hε hε' t
  let := mapTopology (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i)
  have hκ' : Continuous fun q : (ℝ × ℝ) × BareMap (range i) => (q.1.2, κ q.1.1 q.1.2 q.2) :=
    (isMapContinuous_iff (f := fun x v => (x.2, κ x.1 x.2 v))).1 fun x v P =>
      ((continuous_snd.tendsto x).comp tendsto_fst).prodMk_nhds (hκ x v P)
  have hc : Continuous fun x => (t, κ x t u) := by
    have h2 : (pure ⟨u, id⟩ : Filter (Σ v : BareMap (range i), u.carrier → v.carrier)) ≤
        nearly (σ t) (J t) u ∅ := le_inf (BareMap.pure_le_exactApproach (e := .refl _ _ _)
          BorderedRiemannSurface.isBiholomorphism_refl rfl ∅) (by simpa using hu)
    exact continuous_const.prodMk (continuous_iff_continuousAt.2 fun x => (hκ (x, t) u ∅).comp
      (((Continuous.prodMk_left t).tendsto x).prodMk (tendsto_const_pure.mono_right h2)))
  let S := (fun x => (t, κ x t u)) '' Icc (0 : ℝ) 1
  let f (z : ℝ × (Fin N → ℝ)) : ℝ := max 0 (min 1 (2 - 2 / η * Metric.infDist z S))
  have hf : Continuous f := by fun_prop
  have hf' {z} (hz : f z ≠ 0) : ∃ x ∈ Icc (0 : ℝ) 1, dist z (t, κ x t u) < η := by
    have h2 : Metric.infDist z S < η := by
      by_contra! h2
      have h3 : 2 ≤ 2 / η * Metric.infDist z S := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        linarith
      exact hz (max_eq_left ((min_le_right _ _).trans (by linarith)))
    simpa [S] using (Metric.infDist_lt_iff ((nonempty_Icc.2 zero_le_one).image _)).1 h2
  have hf1 (z) : f z ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun x s v => f (s, κ x s v), isMapContinuous_iff.2 (hf.comp hκ'), fun x s v => hf1 _,
    fun x _ s v y => ?_, ?_, fun x hx => ?_⟩
  · by_cases h2 : f (s, κ x s v) = 0
    · simp only [h2, zero_mul, zero_smul, Finset.sum_const_zero]
      exact isWithin_self (h.isTamed _) _ _ _
    obtain ⟨x', hx', h3⟩ := hf' h2
    exact h1 s _ _ (hκu x' hx') h3 _ (hf1 _) y
  · obtain ⟨B, hB⟩ := (isCompact_Icc.image hc).isBounded.exists_norm_le
    refine ⟨|B| + η, fun x _ s v j => ?_⟩
    by_cases h2 : f (s, κ x s v) = 0
    · simp only [h2, zero_mul, abs_zero]
      positivity
    obtain ⟨x', hx', h3⟩ := hf' h2
    have h4 : ‖κ x s v‖ ≤ |B| + η := (norm_le_norm_add_norm_sub' _ (κ x' t u)).trans (add_le_add
      ((le_max_right _ _).trans ((hB _ (mem_image_of_mem _ hx')).trans (le_abs_self B)))
      ((dist_eq_norm _ _).ge.trans ((le_max_right _ _).trans h3.le)))
    rw [abs_mul, abs_of_nonneg (hf1 _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 _).2).trans
      ((norm_le_pi_norm (κ x s v) j).trans h4)
  · filter_upwards [(hκ'.tendsto ((x, t), u)).eventually (Metric.ball_mem_nhds _ (half_pos hη))]
      with q hq
    have h4 : Metric.infDist (q.1.2, κ q.1.1 q.1.2 q.2) S < η / 2 :=
      (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hx)).trans_lt hq
    have h5 : 2 / η * Metric.infDist (q.1.2, κ q.1.1 q.1.2 q.2) S ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hη]
      linarith
    exact (congrArg _ (min_eq_left (by linarith))).trans (max_eq_right zero_le_one)

end BareCurves

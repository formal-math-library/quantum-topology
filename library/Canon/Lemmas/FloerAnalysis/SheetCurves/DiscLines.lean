/-
The values of holomorphic discs on lines along the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.REG.StripDisc

/-!
# Discs on lines along the strip

## Main results

* `FloerAnalysis.exists_forall_notMem_points`: there are lines over which a holomorphic disc of a
  symmetric product does not pass through a given point of the surface.
* `FloerAnalysis.exists_eventually_forall_stripForm_mem`: near the ends of the strip nearby discs
  are near each other.
-/

open Complex Filter HeegaardFloer Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped Manifold

noncomputable section

namespace FloerAnalysis

section General

variable {X : Type*} [TopologicalSpace X] {u : C(closedBall (0 : ℂ) 1, X)} {s t : ℝ}

/-- The ends of a disc. -/
theorem mem_inter_of_isWhitneyDisk {Tα Tβ : Set X} {y x : X} (hu : IsWhitneyDisk Tα Tβ y x u) :
    y ∈ Tα ∩ Tβ ∧ x ∈ Tα ∩ Tβ := by
  have h1 := hu.1 ⟨-I, by simp⟩ rfl
  have h2 := hu.2.1 ⟨I, by simp⟩ rfl
  exact ⟨⟨h1 ▸ hu.2.2.1 _ (by simp) (by simp), h1 ▸ hu.2.2.2 _ (by simp) (by simp)⟩,
    h2 ▸ hu.2.2.1 _ (by simp) (by simp), h2 ▸ hu.2.2.2 _ (by simp) (by simp)⟩

/-- The strip form is the value at a point of the disc. -/
theorem stripForm_eq_apply (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    stripForm u (s, t) = u ⟨stripMap (s + t * I), mem_closedBall_zero_iff.2
      (norm_stripMap_le (by simpa using hs.1) (by simpa using hs.2))⟩ :=
  dif_pos _

/-- The strip form depends continuously on the disc and the time. -/
theorem tendsto_stripForm (hs : s ∈ Icc (0 : ℝ) 1) (u : C(closedBall (0 : ℂ) 1, X)) (t : ℝ) :
    Tendsto (fun y : C(closedBall (0 : ℂ) 1, X) × ℝ => stripForm y.1 (s, y.2)) (𝓝 u ×ˢ 𝓝 t)
      (𝓝 (stripForm u (s, t))) := by
  simp only [stripForm_eq_apply hs]
  have h1 : Continuous fun t : ℝ => stripMap (s + t * I) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero (by simpa using hs.1)
      (by simpa using hs.2))).continuousAt (f := fun t : ℝ => (s + t * I : ℂ)) (by fun_prop)
  rw [← nhds_prod_eq]
  exact ((ContinuousEval.continuous_eval).comp
    (continuous_fst.prodMk ((h1.comp continuous_snd).subtype_mk _))).tendsto (u, t)

/-- **Near the ends of the strip** nearby discs are near each other. -/
theorem exists_eventually_forall_stripForm_mem {Tα Tβ O : Set X} {y x : X}
    (hu : IsWhitneyDisk Tα Tβ y x u) (hO : IsOpen O) (hy : y ∈ O) (hx : x ∈ O) :
    ∃ R : ℝ, ∀ᶠ v in 𝓝 u, ∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1, stripForm v (s, t) ∈ O := by
  have h (w : ℂ) (hw : ‖w‖ = 1) (h1 : u ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ ∈ O) :
      ∃ W ∈ 𝓝 w, ∀ᶠ v in 𝓝 u, ∀ w' (hw' : w' ∈ closedBall (0 : ℂ) 1), w' ∈ W → v ⟨w', hw'⟩ ∈ O := by
    obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds ((hO.preimage u.continuous).mem_nhds h1)
    obtain ⟨W, hW, hWK⟩ := mem_nhds_subtype _ _ _ |>.1 hK
    exact ⟨W, hW, (ContinuousMap.eventually_mapsTo hKc hO hKO).mono fun v hv w' hw' h =>
      hv (hWK h)⟩
  obtain ⟨W, hW, h1⟩ := h I (by simp) ((hu.2.1 ⟨I, _⟩ rfl).symm ▸ hx)
  obtain ⟨W', hW', h2⟩ := h (-I) (by simp) ((hu.1 ⟨-I, _⟩ rfl).symm ▸ hy)
  obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_top hW
  obtain ⟨R', hR'⟩ := StripDisc.exists_forall_stripMap_mem_bot hW'
  refine ⟨max R R', (h1.and h2).mono fun v hv t ht s hs => ?_⟩
  rw [stripForm_eq_apply hs]
  obtain h3 | h3 := le_abs.1 ht
  · exact hv.1 _ _ (hR _ (by simpa using hs) (by simpa using (le_max_left _ _).trans h3))
  · exact hv.2 _ _ (hR' _ (by simpa using hs) (by simpa using (le_max_right _ _).trans h3))

end General

section Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {g : ℕ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {s : ℝ}

/-- If a line does not pass through a point, then it does not come near the point. -/
theorem exists_isClosed_forall_mem_interior [RegularSpace S]
    {Tα Tβ : Set (SymmetricProductSpace S g)} {y x : SymmetricProductSpace S g}
    (hu : IsWhitneyDisk Tα Tβ y x u) (hs : s ∈ Icc (0 : ℝ) 1) {A : Set S} (hA : IsClosed A) {z : S}
    (hzA : z ∉ A) (hy : z ∉ points y) (hx : z ∉ points x)
    (h : ∀ t, z ∉ points (stripForm u (s, t))) :
    ∃ K, IsClosed K ∧ z ∉ K ∧ A ⊆ K ∧ ∀ t, ∀ p ∈ points (stripForm u (s, t)), p ∈ interior K := by
  -- points of nearby tuples are not near the given point
  have hO (q : SymmetricProductSpace S g) (hq : z ∉ points q) :
      ∀ᶠ y in 𝓝 q ×ˢ 𝓝 z, y.2 ∉ points y.1 := by
    rw [← nhds_prod_eq]
    exact GenericCurves.isClosed_setOf_snd_mem_points.isOpen_compl.mem_nhds hq
  obtain ⟨Uy, hUy, Vy, hVy, h1⟩ := eventually_prod_iff.1 (hO y hy)
  obtain ⟨Ux, hUx, Vx, hVx, h2⟩ := eventually_prod_iff.1 (hO x hx)
  obtain ⟨R, hR⟩ := exists_eventually_forall_stripForm_mem hu
    (isOpen_interior.union isOpen_interior) (.inl (mem_interior_iff_mem_nhds.2 hUy))
    (.inr (mem_interior_iff_mem_nhds.2 hUx))
  have h3 : ∀ᶠ p in 𝓝 z, ∀ t ∈ Icc (-R) R, p ∉ points (stripForm u (s, t)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
      have h4 : Tendsto (fun q : S × ℝ => (stripForm u (s, q.2), q.1)) (𝓝 (z, t))
          (𝓝 (stripForm u (s, t)) ×ˢ 𝓝 z) :=
        (((tendsto_stripForm hs u t).comp (tendsto_const_nhds.prodMk tendsto_id)).comp
          (continuous_snd.tendsto (z, t))).prodMk (continuous_fst.tendsto (z, t))
      exact h4.eventually (hO _ (h t))
  obtain ⟨W, hW, hWc, h4⟩ := exists_mem_nhds_isClosed_subset
    (((hVy.and hVx).and h3).and (hA.isOpen_compl.mem_nhds hzA))
  refine ⟨(interior W)ᶜ, isOpen_interior.isClosed_compl,
    fun h => h (mem_interior_iff_mem_nhds.2 hW), fun p hp h => (h4 (interior_subset h)).2 hp,
    fun t p hp => interior_maximal (compl_subset_compl.2 interior_subset) hWc.isOpen_compl
      fun hpW => ?_⟩
  obtain ⟨⟨⟨h5, h6⟩, h7⟩, -⟩ := h4 hpW
  rcases le_total R |t| with ht | ht
  · rcases hR.self_of_nhds t ht s hs with h8 | h8
    · exact h1 (interior_subset h8) h5 hp
    · exact h2 (interior_subset h8) h6 hp
  · exact h7 t (abs_le.1 ht) hp

end Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {Tα : Set (SymmetricProductSpace S g)} {y x : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {b : Fin g → Circle → S}

/-- **Lines without a given point.** -/
theorem exists_forall_notMem_points
    (hu : IsWhitneyDisk Tα (torus fun j => range (b j)) y x u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {z : S}
    (hz : ∀ j, z ∉ range (b j)) {E : Set ℂ} (hE : E.Countable) {r r' : ℝ} (hr : 0 ≤ r)
    (hrr : r < r') (hr' : r' ≤ 1) :
    ∃ s ∈ Ioo r r', ∀ t : ℝ, (s + t * I : ℂ) ∉ E ∧ z ∉ points (stripForm u (s, t)) := by
  let Z : Set ℂ := {ζ ∈ verticalStrip 0 1 | z ∈ points (stripForm u (ζ.re, ζ.im))}
  have hO : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  -- the point does not lie in all tuples, as these tend to tuples on the curves
  have h1 : ¬ ∀ ζ ∈ verticalStrip 0 1, z ∈ points (stripForm u (ζ.re, ζ.im)) := fun h => by
    have h2 : Tendsto (fun s : ℝ => stripForm u (s, 0)) (𝓝[>] 0) (𝓝 (stripForm u (0, 0))) := by
      have h3 := StripDisc.continuousOn_stripForm u (0, 0) ⟨by simp, trivial⟩
      refine h3.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs using ⟨⟨hs.1.le, hs.2⟩, trivial⟩
    have h3 := (GenericCurves.isClosed_setOf_mem_points z).mem_of_tendsto h2 (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      simpa using h s (by simpa [verticalStrip] using hs))
    obtain ⟨q, hq, hq'⟩ := StripDisc.stripForm_mem_of_zero hu 0
    rw [← hq'] at h3
    obtain ⟨i, rfl⟩ := mem_points_mk.1 h3
    exact hz i (hq i)
  have h2 : DiscreteTopology Z := discreteTopology_subtype_iff.2 fun ζ hζ => by
    rw [← disjoint_iff, disjoint_principal_right]
    by_contra h3
    refine h1 (GenericCurves.forall_mem_points hO
      ((convex_Ioo 0 1).linear_preimage reLm).isPreconnected
      (fun ζ hζ => (GenericCurves.contMDiffAt_stripForm hh hζ).mdifferentiableAt (by simp)) hζ.1
      fun h4 => h3 ?_)
    filter_upwards [h4] with ζ' h4 h5 using h4 h5.2
  have h3 : Z.Countable := countable_of_Lindelof_of_discrete
  obtain ⟨s, hs, hsZ⟩ : ∃ s ∈ Ioo r r', s ∉ re '' (E ∪ Z) := by
    by_contra! h4
    exact (Cardinal.Real.Ioo_countable_iff.1 (((hE.union h3).image re).mono h4)).not_gt hrr
  refine ⟨s, hs, fun t => ⟨fun h => hsZ ⟨_, .inl h, by simp⟩, fun h => hsZ ⟨s + t * I, .inr
    ⟨?_, by simpa using h⟩, by simp⟩⟩⟩
  simpa [verticalStrip] using And.intro (hr.trans_lt hs.1) (hs.2.trans_le hr')

end FloerAnalysis

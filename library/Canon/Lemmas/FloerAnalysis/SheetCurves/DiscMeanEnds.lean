/-
Means over the points of a disc: their limits, and how they determine the disc.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeans
import Canon.Lemmas.Manifold.IdentityTheorem
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Means over the points of a disc

The means of a function over the points of a disc in a symmetric product are continuous in the time
and tend to those of the ends.  If the means over two holomorphic discs are the same for all
functions which vanish near a closed set off the circles of an edge, then the discs are equal: they
agree near this edge.

## Main results

* `FloerAnalysis.continuous_sum_points`: sums over the points of tuples.
* `FloerAnalysis.continuous_discMean`: the limits.
* `FloerAnalysis.stripForm_eq_of_discMean`: **means determine discs**.
-/

open Complex Filter HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- Sums over the points of tuples are continuous. -/
theorem continuous_sum_points {h : S × ℝ → ℝ} (hh : Continuous h) :
    Continuous fun q : ℝ × SymmetricProductSpace S g =>
      ((points q.2).map fun p => h (p, 2 - q.1)).sum := by
  have hq : IsOpenQuotientMap
      (Prod.map id SymmetricProductSpace.mk : ℝ × (Fin g → S) → ℝ × SymmetricProductSpace S g) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff]
  refine (continuous_finsetSum (f := fun i (q : ℝ × (Fin g → S)) => h (q.2 i, 2 - q.1)) Finset.univ
    fun i _ => by fun_prop).congr fun q => ?_
  simp [points_mk, List.sum_ofFn, Function.comp_def]

variable {x y x' y' : SymmetricProductSpace S g}
  {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- The ends of a disc along a line of the strip. -/
private theorem tendsto_stripForm {A B : Set (SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk A B y x u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => stripForm u (s, t)) atBot (𝓝 y) ∧
      Tendsto (fun t => stripForm u (s, t)) atTop (𝓝 x) :=
  ⟨(GLUB.tendsto_stripForm_atBot hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
    tendsto_principal.2 (.of_forall fun _ => ⟨hs, trivial⟩)⟩),
    (GLUB.tendsto_stripForm_atTop hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
      tendsto_principal.2 (.of_forall fun _ => ⟨hs, trivial⟩)⟩)⟩

/-- **Means over the points of a disc** are continuous and tend to those of the ends. -/
theorem continuous_discMean [CompactSpace S] {A B : Set (SymmetricProductSpace S g)}
    {h : S × ℝ → ℝ} (hu : IsWhitneyDisk A B y x u) (hh : Continuous h) :
    Continuous (discMean u h) ∧
      Tendsto (discMean u h) atBot
        (𝓝 (∫ s in (0 : ℝ)..1, ((points y).map fun p => h (p, 2 - s)).sum)) ∧
      Tendsto (discMean u h) atTop
        (𝓝 (∫ s in (0 : ℝ)..1, ((points x).map fun p => h (p, 2 - s)).sum)) := by
  have h1 := continuous_sum_points (g := g) hh
  have : CompactSpace (SymmetricProductSpace S g) := mk_surjective.compactSpace mk.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set (SymmetricProductSpace S g))) h1.continuousOn
  have h2 := StripDisc.continuousOn_stripForm u
  have h3 : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := uIoc_of_le (zero_le_one' ℝ) ▸ Ioc_subset_Icc_self
  have hm (t : ℝ) : AEStronglyMeasurable (fun s => ((points (stripForm u (s, t))).map
      fun p => h (p, 2 - s)).sum) (volume.restrict (uIoc 0 1)) :=
    (ContinuousOn.aestronglyMeasurable (s := Icc 0 1) (h1.comp_continuousOn
      (continuousOn_id.prodMk (h2.comp (by fun_prop) fun s hs => ⟨hs, trivial⟩)))
        measurableSet_Icc).mono_measure (Measure.restrict_mono h3 le_rfl)
  have hb (t : ℝ) : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 →
      ‖((points (stripForm u (s, t))).map fun p => h (p, 2 - s)).sum‖ ≤ C :=
    .of_forall fun s hs => hC (s, stripForm u (s, t)) ⟨h3 hs, trivial⟩
  have hl {l : Filter ℝ} [l.IsCountablyGenerated] {z : SymmetricProductSpace S g}
      (hl : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun t => stripForm u (s, t)) l (𝓝 z)) :
      Tendsto (discMean u h) l
        (𝓝 (∫ s in (0 : ℝ)..1, ((points z).map fun p => h (p, 2 - s)).sum)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall hm) (.of_forall hb) intervalIntegrable_const (.of_forall fun s hs =>
        (h1.tendsto (s, z)).comp (tendsto_const_nhds.prodMk_nhds (hl s (h3 hs))))
  refine ⟨intervalIntegral.continuous_of_dominated_interval hm hb intervalIntegrable_const
    (.of_forall fun s hs => h1.comp (continuous_const.prodMk (h2.comp_continuous (by fun_prop)
      fun t => ⟨h3 hs, trivial⟩))), hl fun s hs => (tendsto_stripForm hu hs).1,
      hl fun s hs => (tendsto_stripForm hu hs).2⟩

/-- Means over the points of a disc of functions that are near each other. -/
theorem abs_discMean_sub_le (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    {h k : S × ℝ → ℝ} (hh : Continuous h) (hk : Continuous k) {K : ℝ}
    (hK : ∀ p, ∀ t ∈ Icc (1 : ℝ) 2, |h (p, t) - k (p, t)| ≤ K) (t : ℝ) :
    |discMean u h t - discMean u k t| ≤ g * K := by
  have h1 {h : S × ℝ → ℝ} (hh : Continuous h) : IntervalIntegrable
      (fun s => ((points (stripForm u (s, t))).map fun p => h (p, 2 - s)).sum) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (continuous_sum_points (g := g) hh).comp_continuousOn (continuousOn_id.prodMk
      ((StripDisc.continuousOn_stripForm u).comp (by fun_prop) fun s hs => ⟨hs, trivial⟩))
  rw [discMean, discMean, ← intervalIntegral.integral_sub (h1 hh) (h1 hk), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := g * K) fun s hs => ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [uIoc_of_le zero_le_one] at hs
  rw [← Multiset.sum_map_sub]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ K fun r hr => ?_).trans_eq
    ?_)
  · simp only [Multiset.map_map, Multiset.mem_map] at hr
    obtain ⟨p, -, rfl⟩ := hr
    exact hK p _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul]
    exact congrArg (fun n : ℕ => n * K) (stripForm u (s, t)).2

private theorem continuousOn_sum_stripForm {f : S → ℝ} (hf : Continuous f) (t : ℝ) :
    ContinuousOn (fun s => ((points (stripForm u (s, t))).map f).sum) (Icc 0 1) :=
  (continuous_sum_points (g := g) (h := fun q => f q.1) (by fun_prop)).comp_continuousOn
    (continuousOn_id.prodMk ((StripDisc.continuousOn_stripForm u).comp (by fun_prop)
      fun s hs => ⟨hs, trivial⟩))

/-- The sums of a function over the points of two discs agree if its means do. -/
private theorem sum_eq_of_discMean {f : S → ℝ} (hf : Continuous f) {t t' : ℝ}
    (h : ∀ k : ℝ → ℝ, ContDiff ℝ ∞ k → HasCompactSupport k → tsupport k ⊆ Ioo 1 2 →
      discMean u (fun q => f q.1 * k q.2) t = discMean u' (fun q => f q.1 * k q.2) t') {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : ((points (stripForm u (s, t))).map f).sum =
      ((points (stripForm u' (s, t'))).map f).sum := by
  have h1 := continuousOn_sum_stripForm (u := u) hf t
  have h2 := continuousOn_sum_stripForm (u := u') hf t'
  have key {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {k : ℝ → ℝ} (t : ℝ) :
      discMean v (fun q => f q.1 * k (2 - q.2)) t =
        ∫ s in (0 : ℝ)..1, k s * ((points (stripForm v (s, t))).map f).sum :=
    intervalIntegral.integral_congr fun s _ => by
      simp [Multiset.sum_map_mul_right, mul_comm]
  have h3 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (((h1.sub h2).mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun k hk hkc hks => by
    have h4 := h (fun r => k (2 - r)) (by fun_prop) (hkc.comp_homeomorph (Homeomorph.subLeft 2))
      fun r hr => by
        have h5 := hks (tsupport_comp_subset_preimage k (f := fun r => 2 - r) (by fun_prop) hr)
        exact ⟨by linarith [h5.2], by linarith [h5.1]⟩
    have h5 {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} (t : ℝ) : IntervalIntegrable
        (fun s => k s * ((points (stripForm v (s, t))).map f).sum) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact hk.continuous.continuousOn.mul (continuousOn_sum_stripForm hf t))
    refine (intervalIntegral.integral_eq_integral_of_support_subset (a := 0) (b := 1)
      ((Function.support_smul_subset_left k _).trans ((subset_tsupport k).trans
        (hks.trans Ioo_subset_Ioc_self)))).symm.trans ?_
    exact (intervalIntegral.integral_congr fun s _ => mul_sub _ _ _).trans
      ((intervalIntegral.integral_sub (h5 t) (h5 t')).trans
        (sub_eq_zero.2 ((key t).symm.trans (h4.trans (key t')))))
  exact sub_eq_zero.1 (Measure.eqOn_open_of_ae_eq (μ := volume) (g := 0)
    ((ae_restrict_iff' measurableSet_Ioo).2 h3) isOpen_Ioo ((h1.sub h2).mono Ioo_subset_Icc_self)
      continuousOn_const hs)

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- Tuples of points of an open set are determined by the sums of functions with support in it. -/
private theorem eq_of_forall_sum_eq {O : Set S} (hO : IsOpen O) {w w' : SymmetricProductSpace S g}
    (hw : ∀ p ∈ points w, p ∈ O) (hw' : ∀ p ∈ points w', p ∈ O)
    (h : ∀ f : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f → tsupport f ⊆ O →
      ((points w).map f).sum = ((points w').map f).sum) : w = w' := by
  classical
  refine SymmetricProductSpace.ext (Multiset.ext.2 fun p => ?_)
  by_cases hp : p ∈ O
  · -- a function which is one at `p` and zero at the other points
    obtain ⟨F, hF⟩ : ∃ F, F = (points w + points w').toFinset.erase p := ⟨_, rfl⟩
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) p).mem_iff.1
      (inter_mem (hO.mem_nhds hp) (F.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [hF])))
    have key {v : SymmetricProductSpace S g} (hv : ∀ q ∈ points v, q ∈ points w + points w') :
        ((points v).map f).sum = (points v).count p := by
      rw [Finset.sum_multiset_map_count, Finset.sum_eq_single p]
      · rw [f.eq_one, nsmul_one]
      · intro q hq hqp
        rw [image_eq_zero_of_notMem_tsupport fun h => (hf h).2 ?_, smul_zero]
        rw [hF]
        exact Finset.mem_erase.2 ⟨hqp, Multiset.mem_toFinset.2 (hv q (Multiset.mem_toFinset.1 hq))⟩
      · intro hp
        rw [Multiset.count_eq_zero_of_notMem fun h => hp (Multiset.mem_toFinset.2 h), zero_smul]
    exact Nat.cast_injective (R := ℝ) ((key fun q hq => Multiset.mem_add.2 (.inl hq)).symm.trans
      ((h f f.contMDiff (hf.trans inter_subset_left)).trans
        (key fun q hq => Multiset.mem_add.2 (.inr hq))))
  · rw [Multiset.count_eq_zero_of_notMem fun h => hp (hw p h),
      Multiset.count_eq_zero_of_notMem fun h => hp (hw' p h)]

variable [Nonempty S] [CompactSpace S] {a b : Fin g → Circle → S}

/-- **Means determine discs**, even if they do not see a closed set that does not meet the
circles. -/
theorem stripForm_eq_of_discMean
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u)
    (hu' : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y' x' u')
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hJ' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u') {K : Set S}
    (hK : IsClosed K) (hKb : Disjoint K (Manifold3.circleSet b)) {τ : ℝ}
    (h : ∀ h : S × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h → HasCompactSupport h →
      tsupport h ⊆ Kᶜ ×ˢ Ioo 1 2 → ∀ t, discMean u h t = discMean u' h (t + τ)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, stripForm u (s, t) = stripForm u' (s, t + τ) := by
  have hc := StripDisc.continuousOn_stripForm u
  have hc' : ContinuousOn (fun q : ℝ × ℝ => stripForm u' (q.1, q.2 + τ)) (Icc 0 1 ×ˢ univ) :=
    (StripDisc.continuousOn_stripForm u').comp (by fun_prop) fun q hq => ⟨hq.1, trivial⟩
  -- the sums of functions which vanish near `K`
  have h1 {f : S → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hfK : tsupport f ⊆ Kᶜ) {s : ℝ}
      (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) : ((points (stripForm u (s, t))).map f).sum =
        ((points (stripForm u' (s, t + τ))).map f).sum := by
    refine sum_eq_of_discMean hf.continuous (fun k hk hkc hks => h _
      ((hf.comp contMDiff_fst).mul (hk.contMDiff.comp contMDiff_snd))
      (.intro (isCompact_univ.prod hkc) fun q hq => ?_)
      ((closure_minimal (fun q hq => ?_) ((isClosed_tsupport f).prod (isClosed_tsupport k))).trans
        (prod_mono hfK hks)) t) hs
    · have h2 : k q.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => hq ⟨trivial, h⟩
      exact mul_eq_zero_of_right _ h2
    · exact ⟨subset_tsupport f (left_ne_zero_of_mul hq),
        subset_tsupport k (right_ne_zero_of_mul hq)⟩
  -- the discs agree near the edge
  have h2 : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (0, (0 : ℝ)), q.1 ∈ Ioo (0 : ℝ) 1 →
      stripForm u q = stripForm u' (q.1, q.2 + τ) := by
    have h3 {w : SymmetricProductSpace S g} (hw : w ∈ torus fun j => range (b j)) :
        {w : SymmetricProductSpace S g | ∀ p ∈ points w, p ∈ Kᶜ} ∈ 𝓝 w := by
      refine (isOpen_setOf_forall_mem hK.isOpen_compl).mem_nhds fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := hw
      obtain ⟨j, rfl⟩ := mem_points_mk.1 hp
      exact hKb.notMem_of_mem_right (mem_iUnion.2 ⟨j, hq j⟩)
    have h0 : (0, 0) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
    filter_upwards [hc _ h0 (h3 (StripDisc.stripForm_mem_of_zero hu 0)),
      hc' _ h0 (h3 (StripDisc.stripForm_mem_of_zero hu' _))] with q hq hq' hs
    exact eq_of_forall_sum_eq hK.isOpen_compl hq hq' fun f hf hfK => h1 hf hfK hs q.2
  -- so they agree on the open strip
  have h3 : EqOn (fun ζ : ℂ => stripForm u (ζ.re, ζ.im))
      (fun ζ : ℂ => stripForm u' (ζ.re, ζ.im + τ)) (verticalStrip 0 1) := by
    obtain ⟨U, hU, h0U, hUs⟩ := mem_nhdsWithin.1 h2
    have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, (s, (0 : ℝ)) ∈ U ∧ s ∈ Ioo (0 : ℝ) 1 :=
      (((Continuous.prodMk_left (0 : ℝ)).tendsto 0).eventually (hU.mem_nhds h0U)).filter_mono
        nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT one_pos)
    obtain ⟨s, hsU, hs⟩ := h4.exists
    refine Manifold.eqOn_of_mdifferentiableOn (isOpen_Ioo.preimage continuous_re)
      ((convex_Ioo 0 1).linear_preimage reLm).isPreconnected (fun ζ hζ =>
        ((GenericCurves.contMDiffAt_stripForm hJ hζ).mdifferentiableAt (by simp))
          |>.mdifferentiableWithinAt) (fun ζ hζ => ?_) (z₀ := s)
            (by simpa [verticalStrip] using hs) ?_
    · have h5 : (fun ζ : ℂ => stripForm u' (ζ.re, ζ.im + τ)) =
          (fun ζ => stripForm u' (ζ.re, ζ.im)) ∘ fun ζ => ζ + τ * I := by
        ext ζ
        simp
      rw [h5]
      exact ((GenericCurves.contMDiffAt_stripForm hJ' (by simpa [verticalStrip] using hζ))
        |>.mdifferentiableAt (by simp)).comp ζ (DifferentiableAt.mdifferentiableAt (by fun_prop))
          |>.mdifferentiableWithinAt
    · filter_upwards [(hU.preimage (continuous_re.prodMk continuous_im)).mem_nhds
        (by simpa using hsU), (isOpen_Ioo.preimage continuous_re).mem_nhds
          (by simpa using hs)] with ζ hζ hζ' using hUs ⟨hζ, Ioo_subset_Icc_self hζ', trivial⟩ hζ'
  have h4 : EqOn (stripForm u) (fun q => stripForm u' (q.1, q.2 + τ)) (Ioo 0 1 ×ˢ univ) :=
    fun q hq => by simpa using h3 (x := q.1 + q.2 * I) (by simpa [verticalStrip] using hq.1)
  exact fun s hs t => h4.of_subset_closure hc hc' (prod_mono_left Ioo_subset_Icc_self)
    (by rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]) ⟨hs, trivial⟩

/-- **Discs with the same means** are equal. -/
theorem eq_of_discMean
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u)
    (hu' : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y' x' u')
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hJ' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u') {K : Set S}
    (hK : IsClosed K) (hKb : Disjoint K (Manifold3.circleSet b))
    (h : ∀ h : S × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h → HasCompactSupport h →
      tsupport h ⊆ Kᶜ ×ˢ Ioo 1 2 → ∀ t, discMean u h t = discMean u' h t) : u = u' := by
  have h1 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u p = stripForm u' p := fun p hp => by
    simpa using stripForm_eq_of_discMean hu hu' hJ hJ' hK hKb (τ := 0) (by simpa using h) p.1 hp.1
      p.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h2 : (fun t => stripForm u (0, t)) = fun t => stripForm u' (0, t) :=
    funext fun t => h1 _ ⟨h0, trivial⟩
  obtain rfl := tendsto_nhds_unique (h2 ▸ (tendsto_stripForm hu h0).1) (tendsto_stripForm hu' h0).1
  obtain rfl := tendsto_nhds_unique (h2 ▸ (tendsto_stripForm hu h0).2) (tendsto_stripForm hu' h0).2
  exact GLUB.eq_of_stripForm_eq hu hu' h1

end FloerAnalysis

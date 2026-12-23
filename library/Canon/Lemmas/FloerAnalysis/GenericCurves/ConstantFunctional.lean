/-
Functionals that annihilate the linearised equation of a disc vanish along its constant strands.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.ConstantStrand
import Canon.Lemmas.FloerAnalysis.GenericCurves.EdgeDensity
import Canon.Lemmas.FloerAnalysis.GenericCurves.HalfStrip
import Canon.Lemmas.FloerAnalysis.GenericCurves.StrandCoordinate

/-!
# Functionals along a constant strand

When all tuples of a disc contain the same flat crossing, this point can be moved over the whole
strip.  A functional that annihilates the linearised equation has a holomorphic density along these
variations, with the edges in two lines that are not orthogonal or parallel, so it vanishes on them.

## Main results

* `FloerAnalysis.GenericCurves.exists_isStrand_of_constant`: the variations.
* `FloerAnalysis.GenericCurves.exists_eq_zero_of_constant`: the functional vanishes on them.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR Complex SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S} {φ : OpenPartialHomeomorph S ℂ} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {q₀ : ℝ × ℝ} {c : S}

/-- The variations of a disc with a constant strand at a flat crossing, over the whole strip. -/
theorem exists_isStrand_of_constant (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hφ : IsFlat a b φ) (hc : c ∈ crossings a b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) (hq₀ : q₀ ∉ strip)
    (hconst : ∀ q ∈ strip, c ∈ points (stripForm u q)) :
    ∃ G : ℝ × ℝ → ℂ → SymmetricProductSpace S d,
      IsStrand (d := d) (torus (range ∘ a)) (torus (range ∘ b)) u univ G ∧
        ∀ q ∈ strip, stripForm u q ∈ lonePoint φ (φ c) d →
          G q = fun z => moveIn φ (φ c) (7 / 8) z (stripForm u q) := by
  have hball := hφ.closedBall_subset c hc
  have hcs := hφ.mem_source c hc
  have hat := hφ.mem_maximalAtlas
  have hG₀ := isStrand_moveIn ha hb hφ hc hu hhol hsm q₀
  have ho : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  have hss : ∀ ζ ∈ verticalStrip 0 1, (ζ.re, ζ.im) ∈ strip := fun ζ hζ =>
    ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩
  obtain ⟨F, hF, hFs⟩ := exists_variation_of_forall_mem hat ho
    (u := fun ζ : ℂ => stripForm u (ζ.re, ζ.im))
    (fun ζ hζ => (contMDiffAt_stripForm hhol hζ).contMDiffWithinAt)
    fun ζ hζ => hconst _ (hss ζ hζ)
  have hstrip : ∀ q ∈ openStrip, planePoint q ∈ verticalStrip 0 1 := fun q hq => by
    simpa [verticalStrip] using hq.1
  -- the two variations agree
  have hagree : ∀ q ∈ openStrip, ∀ z, φ c + z ∈ φ.target → stripForm u q ∈ lonePoint φ (φ c) d →
      moveIn φ (φ c) (7 / 8) z (stripForm u q) = F (planePoint q) z := by
    rintro q hq z hz ⟨p, t, h, hp, hpc, ht⟩
    have hcq := hconst q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    obtain rfl : c = p := by
      rcases Multiset.mem_cons.1 (h ▸ hcq) with h1 | h1
      · exact h1
      · have h2 := ht c h1 hcs
        rw [sub_self, norm_zero] at h2
        exact absurd h2 (by norm_num)
    have h1 := hF _ (hstrip q hq) z hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h1
    rw [h, Multiset.cons_swap, Multiset.cons_inj_right] at h1
    refine SymmetricProductSpace.ext ?_
    rw [points_moveIn h hp (by linarith) (fun q hq hqs => by linarith [ht q hq hqs]), h1]
  have hedge : ∀ q ∈ strip, q ∉ openStrip → stripForm u q ∈ lonePoint φ (φ c) d := by
    rintro ⟨s, t⟩ hq hq'
    have hdist : ‖φ c - φ c‖ < 3 / 4 := by
      rw [sub_self, norm_zero]
      norm_num
    rcases eq_or_lt_of_le hq.1.1 with h0 | h0
    · obtain rfl : 0 = s := h0
      exact (mem_lonePoint_of_mem_torus hb hball (hφ.snd c hc)
        (StripDisc.stripForm_mem_of_zero hu t) (hconst _ hq) hcs hdist).1
    rcases eq_or_lt_of_le hq.1.2 with h1 | h1
    · obtain rfl : s = 1 := h1
      exact (mem_lonePoint_of_mem_torus (w := 1) ha hball
        (by simpa only [mul_one] using hφ.fst c hc)
        (StripDisc.stripForm_mem_of_one hu t) (hconst _ hq) hcs hdist).1
    · exact absurd ⟨⟨h0, h1⟩, mem_univ _⟩ hq'
  have hset : ∀ q ∈ strip, stripForm u q ∈ lonePoint φ (φ c) d →
      planePoint q ∈ strandSet u φ (φ c) q₀ := fun q hq hql => by
    refine ⟨by rwa [mem_ofPred_eq, toStrip_planePoint hq], fun h => hq₀ ?_⟩
    have h1 : q.1 = q₀.1 := by simpa using congrArg re (mem_singleton_iff.1 h)
    exact ⟨h1 ▸ hq.1, mem_univ _⟩
  classical
  set G : ℝ × ℝ → ℂ → SymmetricProductSpace S d := fun q z =>
    if stripForm u q ∈ lonePoint φ (φ c) d then moveIn φ (φ c) (7 / 8) z (stripForm u q)
    else F (planePoint q) z with hG
  have htarget : {z | φ c + z ∈ φ.target} ∈ 𝓝 (0 : ℂ) := by
    refine (Continuous.continuousAt (by fun_prop : Continuous fun z => φ c + z)).preimage_mem_nhds
      (φ.open_target.mem_nhds ?_)
    rw [add_zero]
    exact φ.map_source hcs
  have hGF : ∀ q ∈ openStrip, ∀ z, φ c + z ∈ φ.target → G q z = F (planePoint q) z :=
    fun q hq z hz => by
      rw [hG]
      simp only
      split_ifs with h
      · exact hagree q hq z hz h
      · rfl
  have hGm : ∀ q, stripForm u q ∈ lonePoint φ (φ c) d →
      G q = fun z => moveIn φ (φ c) (7 / 8) z (stripForm u q) := fun q hq =>
    funext fun z => if_pos hq
  have hFat : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (fun a : ℂ × ℂ => F a.1 a.2) (planePoint q, 0) := fun q hq =>
    hFs.contMDiffAt (prod_mem_nhds (ho.mem_nhds (hstrip q hq)) htarget)
  refine ⟨G, ⟨fun q hq _ => ?_, fun q hq _ => ?_, fun q hq _ => ?_, fun t _ => ?_, fun t _ => ?_⟩,
    fun q _ => hGm q⟩
  · by_cases hqo : q ∈ openStrip
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun a : ℂ × ℂ => F a.1 a.2)
          (planePoint q, 0) := ⟨(hFat q hqo).1, ((hFat q hqo).2.restrict_scalars ℝ).of_le le_top⟩
      have hpe : ContDiff ℝ ∞ (planePoint : ℝ × ℝ → ℂ) := by
        have h2 : (planePoint : ℝ × ℝ → ℂ) = Complex.equivRealProdCLM.symm :=
          funext fun q => (Complex.equivRealProdCLM_symm_apply q).symm
        rw [h2]
        exact Complex.equivRealProdCLM.symm.contDiff
      have h2 := ContMDiffAt.comp (g := fun a : ℂ × ℂ => F a.1 a.2)
        (f := fun a : (ℝ × ℝ) × ℂ => (planePoint a.1, a.2)) (q, (0 : ℂ)) h1
        ((hpe.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contMDiffAt
      refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [prod_mem_nhds (isOpen_openStrip.mem_nhds hqo) htarget] with a ha
      exact hGF _ ha.1 _ ha.2
    · refine (hG₀.smooth q hq (hset q hq (hedge q hq hqo))).congr_of_eventuallyEq ?_ ?_
      · have h1 : ∀ᶠ q' in 𝓝[strip] q, stripForm u q' ∈ lonePoint φ (φ c) d :=
          (StripDisc.continuousOn_stripForm u q hq).eventually
            ((isOpen_lonePoint hball).mem_nhds (hedge q hq hqo))
        have h2 : Tendsto Prod.fst (𝓝[strip ×ˢ univ] (q, (0 : ℂ))) (𝓝[strip] q) :=
          tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun a ha => ha.1⟩
        filter_upwards [h2.eventually h1] with a ha
        rw [hGm _ ha]
      · simp only [hGm _ (hedge q hq hqo)]
  · by_cases hql : stripForm u q ∈ lonePoint φ (φ c) d
    · rw [hGm q hql]
      exact moveIn_zero _
    · have hqo : q ∈ openStrip := by_contra fun h => hql (hedge q hq h)
      have h0 : φ c + 0 ∈ φ.target := by
        rw [add_zero]
        exact φ.map_source hcs
      have h1 := hF _ (hstrip q hqo) 0 h0
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, φ.left_inv hcs, Multiset.cons_inj_right] at h1
      rw [hGF q hqo 0 h0]
      exact SymmetricProductSpace.ext h1
  · refine (hFat q hq).congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds (ho.mem_nhds (hstrip q hq)) htarget] with a ha
    have h1 : planePoint (a.1.re, a.1.im) = a.1 := re_add_im a.1
    rw [hGF (a.1.re, a.1.im) ⟨ha.1, mem_univ _⟩ _ ha.2, h1]
  · have hq : ((1, t) : ℝ × ℝ) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
    have hql := hedge _ hq fun h => lt_irrefl _ h.1.2
    simp only [hGm _ hql]
    exact hG₀.edge_one t (hset _ hq hql)
  · have hq : ((0, t) : ℝ × ℝ) ∈ strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
    have hql := hedge _ hq fun h => lt_irrefl _ h.1.1
    simp only [hGm _ hql]
    exact hG₀.edge_zero t (hset _ hq hql)

/-- A functional that kills the linearised equation of a disc kills everything along a constant
strand of the disc near its end at `x`. -/
theorem exists_eq_zero_of_constant (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hφ : IsFlat a b φ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) (hq₀ : q₀ ∉ strip)
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath _) ξ η) = 0) (hc : c ∈ points x)
    (hconst : ∀ q ∈ strip, c ∈ points (stripForm u q)) :
    ∃ T : ℝ, ∀ f : ℂ → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ {ζ | ζ.im < T} →
      ∀ hm : MemLp (fun q => strandField Ψ
        (fun q z => moveIn φ (φ c) (7 / 8) z (stripForm u q)) q (f (planePoint q))) p
          (volume.restrict strip), l (hm.toLp _) = 0 := by
  have hcr := mem_crossings_of_mem_points hx hc
  have hball := hφ.closedBall_subset c hcr
  have hat := hφ.mem_maximalAtlas
  obtain ⟨G, hG, hGm⟩ := exists_isStrand_of_constant ha hb hφ hcr hu hhol hsm hq₀ hconst
  have hcy : c ∈ points y := by
    by_contra hcy
    obtain ⟨T, hT⟩ := StripDisc.exists_mapsTo_halfStrip_top hu
      ((isClosed_setOf_mem_points c).isOpen_compl.mem_nhds hcy)
    exact hT (x := (0, T)) ⟨⟨le_rfl, zero_le_one⟩, mem_Ici.2 le_rfl⟩
      (hconst _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
  obtain ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩ := (exists_subset_strandSet (q₀ := q₀) hball hu).imp
    (fun h => h (hφ.mem_lonePoint ha hx hc).1) (fun h => h (hφ.mem_lonePoint ha hy hcy).1)
  have him : ∀ q : ℝ × ℝ, (planePoint q).im = q.2 := fun q => by simp
  have hfield : ∀ q ∈ strip, stripForm u q ∈ lonePoint φ (φ c) d → strandField Ψ G q =
      strandField Ψ (fun q z => moveIn φ (φ c) (7 / 8) z (stripForm u q)) q := fun q hq hql => by
    simp only [strandField, hGm q hq hql]
  obtain ⟨C, hC⟩ : ∃ C, ∀ q ∈ strip, planePoint q ∈ univ → ‖strandField Ψ G q‖ ≤ C := by
    obtain ⟨C₁, hC₁⟩ := exists_bound_moveIn hat hball h hξ
    obtain ⟨C₂, hC₂⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -(max |T₁| |T₂|)) (b := max |T₁| |T₂|))).exists_bound_of_continuousOn
      ((hG.contDiffOn_strandField h hξ).continuousOn.mono fun q hq =>
        ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩)
    refine ⟨max C₁ C₂, fun q hq _ => ?_⟩
    rcases le_or_gt |q.2| (max |T₁| |T₂|) with hq2 | hq2
    · exact (hC₂ q ⟨hq.1, abs_le.1 hq2⟩).trans (le_max_right _ _)
    · have hql : stripForm u q ∈ lonePoint φ (φ c) d := by
        obtain ⟨h1, h2⟩ := max_lt_iff.1 hq2
        refine stripForm_mem_of_mem_strandSet (q₀ := q₀) hq ?_
        rcases le_total 0 q.2 with h0 | h0
        · rw [abs_of_nonneg h0] at h2
          exact hT₂ (show T₂ < (planePoint q).im by rw [him]; exact (le_abs_self _).trans_lt h2)
        · rw [abs_of_nonpos h0] at h1
          exact hT₁ (show (planePoint q).im < T₁ by rw [him]; linarith [neg_abs_le T₁])
      rw [hfield q hq hql]
      exact (hC₁ q hq hql).trans (le_max_left _ _)
  obtain ⟨L, hLl, hLb, hker⟩ := hG.exists_functional isOpen_univ h hp hp' hhol hsm hends hξ hC
    (fun h => absurd h hq₀) hl
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  obtain ⟨w, hwc, hwd, hw1, hw0, ⟨K, hK⟩, hw⟩ := exists_edge_density (θ := 1) isOpen_univ
    (by exact_mod_cast hp.le) hLb hker
  rw [univ_inter] at hwc hwd
  have hzero := eq_zero_of_turned_edges (θ := -1) (f := fun ζ => I * w ζ) (fun k hk => ?_)
    (continuousOn_const.mul hwc) ((differentiableOn_const _).mul hwd)
    ⟨K, fun ζ hζ => by simpa using hK ζ hζ (subset_univ _)⟩
    (fun t => by simpa using hw1 t (mem_univ _))
    (fun t => by
      have h1 := hw0 t (mem_univ _)
      rw [ofReal_one, one_mul] at h1
      rw [mul_assoc, ofReal_neg, ofReal_one, neg_mul, neg_neg, one_mul, I_mul_im, h1])
  · refine ⟨T₁, fun f hf hfc hfT hm => ?_⟩
    obtain ⟨hm', hLf⟩ := hLl ⟨f, hf, hfc, subset_univ _⟩
    have hLf0 : L ⟨f, hf, hfc, subset_univ _⟩ = 0 := by
      rw [hw]
      refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ => ?_
      rw [(mul_eq_zero_iff_left I_ne_zero).1 (hzero ζ hζ), zero_mul, zero_re]
    rw [hLf] at hLf0
    refine Eq.trans (congrArg l (MemLp.toLp_congr hm hm' ?_)) hLf0
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
    by_cases hqf : planePoint q ∈ tsupport f
    · rw [hfield q hq (stripForm_mem_of_mem_strandSet (q₀ := q₀) hq (hT₁ (hfT hqf)))]
    · simp only [image_eq_zero_of_notMem_tsupport hqf, map_zero]
  · rcases lt_trichotomy k 0 with h0 | h0 | h0
    · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      nlinarith [Real.two_le_pi]
    · rw [h0, Int.cast_zero, zero_mul] at hk
      linarith
    · have h1 : (0 : ℝ) < k := by exact_mod_cast h0
      nlinarith [Real.pi_pos]

end FloerAnalysis.GenericCurves

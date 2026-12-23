/-
Smooth functions on a wide strip are dense.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.TestMaps

/-!
# Smooth functions are dense in the square integrable paths

Smooth functions with compact support on the plane that are real on the edges of the strip
`[α, β] × ℝ` give a dense set of square integrable paths of functions on `[α, β]`. So they determine
continuous maps of such paths.

## Main result

* `FloerAnalysis.dense_stripPath`
-/

open Complex MeasureTheory Set
open FurtherProofs.InstantonKnot (SquarePaths denseRange_of_smul)
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- Smooth functions that vanish near the ends of an interval are dense. -/
private theorem dense_interval : Dense {v : IntervalFunctions d α β |
    ∃ w : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ Ioo α β ∧ v =ᵐ[volume.restrict (Icc α β)] w} := by
  let W : Submodule ℝ (IntervalFunctions d α β) :=
    { carrier := {v | ∃ w : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ Ioo α β ∧ v =ᵐ[volume.restrict (Icc α β)] w}
      add_mem' := by
        rintro v v' ⟨w, hw, hwc, hws, hv⟩ ⟨w', hw', hwc', hws', hv'⟩
        exact ⟨w + w', hw.add hw', hwc.add hwc', (tsupport_add _ _).trans (union_subset hws hws'),
          (Lp.coeFn_add v v').trans (hv.add hv')⟩
      zero_mem' := ⟨0, contDiff_const, .zero, by simp [tsupport], Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro c v ⟨w, hw, hwc, hws, hv⟩
        exact ⟨c • w, hw.const_smul c, hwc.smul_left (f := fun _ => c),
          (tsupport_smul_subset_right (fun _ => c) _).trans hws,
          (Lp.coeFn_smul c v).trans (hv.const_smul c)⟩ }
  refine (Submodule.dense_iff_topologicalClosure_eq_top (s := W)).2
    (Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun y hy => Lp.ext ?_))
  have hy1 : IntegrableOn y (Icc α β) := (Lp.memLp y).integrable one_le_two
  have h1 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hy1.mono_set Ioo_subset_Icc_self).locallyIntegrableOn fun g hg hgc hgs => by
      have h2 : ∀ x ∉ Icc α β, g x • y x = 0 := fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (Ioo_subset_Icc_self (hgs h)), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2]
      obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg.continuous
      have h3 : IntegrableOn (fun x => g x • y x) (Icc α β) :=
        hy1.bdd_smul C hg.continuous.aestronglyMeasurable (.of_forall hC)
      refine ext_inner_right ℝ fun c => ?_
      rw [inner_zero_left, real_inner_comm, ← integral_inner h3 c]
      have h4 : MemLp (fun x => g x • c) 2 (volume.restrict (Icc α β)) :=
        (hg.continuous.smul continuous_const).memLp_of_hasCompactSupport hgc.smul_right
      refine Eq.trans ?_ ((Submodule.mem_orthogonal' _ y).1 hy h4.toLp ⟨fun x => g x • c,
        hg.smul contDiff_const, hgc.smul_right, (tsupport_smul_subset_left _ _).trans hgs,
        h4.coeFn_toLp⟩)
      rw [L2.inner_def]
      refine integral_congr_ae (h4.coeFn_toLp.mono fun x hx => ?_)
      simp only
      rw [hx, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  refine (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [h1, (Ioo_ae_eq_Icc (μ := volume) (a := α) (b := β)).mem_iff] with x hx h2 h3
  exact hx (h2.2 h3)

/-- **Smooth functions are dense** in the square integrable paths. -/
theorem dense_stripPath : Dense {x : SquarePaths (IntervalFunctions d α β) |
    ∃ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a ∧ IsPlanePath a x} := by
  let M : Submodule ℝ (ℂ → EuclideanSpace ℂ (Fin d)) :=
    { carrier := {a | ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ ∀ t, a ⟨α, t⟩ = 0 ∧ a ⟨β, t⟩ = 0}
      add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, fun t => by
        simp [ha.2.2 t, hb.2.2 t]⟩
      zero_mem' := ⟨contDiff_const, .zero, by simp⟩
      smul_mem' := fun c a ha => ⟨ha.1.const_smul c, ha.2.1.smul_left (f := fun _ => c), fun t => by
        simp [ha.2.2 t]⟩ }
  obtain ⟨e, he⟩ := exists_pathMap (α := α) (β := β) (M := M) fun a ha => ⟨ha.1.continuous, ha.2.1⟩
  refine (denseRange_of_smul (e := e) dense_interval ?_).mono ?_
  · rintro θ hθ hθc v ⟨w, hw, hwc, hws, hv⟩
    have h1 (s : ℝ) (hs : s ∉ Ioo α β) : w s = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hs (hws h)
    refine ⟨⟨fun z => θ z.im • w z.re, (hθ.comp imCLM.contDiff).smul (hw.comp reCLM.contDiff),
      .intro (hwc.isCompact.reProdIm hθc.isCompact) fun z hz => ?_, fun t => ?_⟩, ?_⟩
    · by_cases h2 : z.re ∈ tsupport w
      · rw [image_eq_zero_of_notMem_tsupport fun h3 => hz ⟨h2, h3⟩, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport h2, smul_zero]
    · simp [h1]
    · filter_upwards [he ⟨fun z => θ z.im • w z.re, _⟩] with t ht
      refine Lp.ext (ht.trans ((hv.const_smul (θ t)).symm.trans (Lp.coeFn_smul (θ t) v).symm))
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, ⟨a.2.1, a.2.2.1, fun t => by rw [(a.2.2.2 t).1, map_zero], fun t => by
      rw [(a.2.2.2 t).2, map_zero]⟩, he a⟩

end FloerAnalysis

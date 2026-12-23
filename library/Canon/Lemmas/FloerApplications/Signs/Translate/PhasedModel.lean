/-
Band models whose third wave has a given phase in given bands.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists

/-!
# Band models of a given phase

A small translate in given bands is the graph of `η sin (t - ψ)` for a given `ψ`, which may be
`0`, and then no band model has it beside a second wave in the same coordinates.  After turning
the bands by a general angle it is the third wave of a band model, the second a small one.

## Main results

* `FarFloer.Signs.isBand_turn`: turned bands.
* `FarFloer.Signs.exists_isBandModel_phase`: the band models.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold Real ContDiff

namespace FarFloer.Signs

/-- A band turned by an angle is a band. -/
theorem isBand_turn {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) (δ : ℝ) : IsBand fun p => G (p.1 + δ, p.2) := by
  let A : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
    { toFun := fun p => (p.1 + δ, p.2)
      invFun := fun p => (p.1 - δ, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff
      contMDiff_invFun := ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff }
  refine ⟨hG.contMDiff.comp A.contMDiff, fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · show G (s + 2 * π + δ, t) = G (s + δ, t)
    rw [add_right_comm, hG.periodic]
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (A.isLocalDiffeomorph p)
      (hG.isLocalDiffeomorphAt (p.1 + δ, p.2) hp)
  · obtain ⟨h2, k, hk⟩ := hG.injective (p.1 + δ, p.2) (q.1 + δ, q.2) hp hq h
    exact ⟨h2, k, by linarith [hk]⟩

variable {D : PointedDiagram}

/-- **Band models of a given phase.**  Let `c` be the cores of bands with the witness `Q`, and let
the zeros of `sin (t - ψ)` on them be off the lower circles.  Then the bands turned by some angle
`δ` have, for a small `r` and every small `η`, a band model with the waves `0`, `r sin t` and
`η sin (t - φ)`, where `φ = ψ - δ`: the last is the graph of `η sin (t - ψ)` in the given bands. -/
theorem exists_isBandModel_phase {z Q : Set D.Surface} {c : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses D.lower c) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c)
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily (range D.w ∪ z ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0)) {ψ : ℝ}
    (hoff : ∀ i t, Real.sin (t - ψ) = 0 → G i (t, 0) ∉ circleSet D.lower) :
    ∃ (δ r φ η₀ : ℝ), 0 < η₀ ∧ φ + δ = ψ ∧ ∀ η ∈ Ioo 0 η₀,
      IsBandModel D z Q (fun i p => G i (p.1 + δ, p.2))
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))] := by
  classical
  have hlow : IsCircleSystem (∅ : Set D.Surface) fun i => D.lower i ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _
  have hA : IsClosed (circleSet D.lower) :=
    isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1
  -- a general angle of turning: the zeros of `sin` on the turned cores are off the lower circles
  obtain ⟨φ, hφs, hφ⟩ : ∃ φ, Real.sin φ ≠ 0 ∧
      ∀ i (k : ℤ), G i (ψ - φ + k * π, 0) ∉ circleSet D.lower := by
    have hX : (circleSet D.lower ∩ circleSet c).Finite := finite_curves_inter
      (PointedDiagram.isCurveFamily_lower D)
      (PointedDiagram.isCurveFamily_of_isSmoothEmbedding D hc.isSmoothEmbedding hc.disjoint) hx
    have hB : (⋃ i, {t | G i (t, 0) ∈ circleSet D.lower ∩ circleSet c}).Countable :=
      countable_iUnion fun i => (hG.isBand i).countable_preimage_core hX.countable
    have hZ : {t : ℝ | Real.sin t = 0}.Countable :=
      (countable_range fun k : ℤ => (k : ℝ) * π).mono fun t ht => Real.sin_eq_zero_iff.1 ht
    obtain ⟨φ, hφ⟩ := ((hZ.union (countable_iUnion fun k : ℤ =>
      hB.image fun t => ψ + k * π - t)).dense_compl ℝ).nonempty
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, mem_iUnion, mem_image, not_or, not_exists,
      not_and] at hφ
    refine ⟨φ, hφ.1, fun i k hmem => hφ.2 k (ψ - φ + k * π) ⟨i, hmem, ?_⟩ (by ring)⟩
    exact mem_iUnion.2 ⟨i, by rw [h0]; exact mem_range_self _⟩
  set δ := ψ - φ with hδ
  set G' : Fin D.d → ℝ × ℝ → D.Surface := fun i p => G i (p.1 + δ, p.2) with hG'def
  have hG' : IsBandFamily (range D.w ∪ z ∪ Q) G' :=
    ⟨fun i => isBand_turn (hG.isBand i) δ,
      fun i j p q hp hq h => hG.eq_of_apply_eq i j (p.1 + δ, p.2) (q.1 + δ, q.2) hp hq h,
      fun i p hp => hG.notMem i (p.1 + δ, p.2) hp⟩
  have hz : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hcore : ∀ i, range (bandCurve G' 0 i) = range (c i) := fun i =>
    (hG'.range_bandCurve_zero i).trans ((h0 i).trans ((Surjective.range_comp
      (fun t => ⟨t - δ, sub_add_cancel t δ⟩ : Surjective fun t : ℝ => t + δ)
      fun t => G i (t, 0)).symm)).symm
  have hT0 : IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G' 0) :=
    (isTransverse_comp_exp D.lower_isSmoothEmbedding hc.isSmoothEmbedding hx).of_range_eq
      (isCircleSystem_comp_exp hc.isSmoothEmbedding hc.disjoint (K := ∅) fun i => disjoint_empty _)
      (hG'.isCircleSystem_waveGraph hz) fun i => ⟨i, by
        rw [Circle.exp_surjective.range_comp, ← hcore, hG'.range_bandCurve]
        rfl⟩
  have hw0 : waveGraph G' 0 = fun i t => G' i (t, 0) := by funext i t; simp [waveGraph, wave]
  have hzero : ∀ i t, Real.sin t = 0 → G' i (t, 0) ∉ circleSet D.lower := fun i t ht => by
    obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.1 ht
    show G i (k * π + δ, 0) ∉ _
    rw [add_comm]
    exact hφ i k
  have hphase : ∀ i t, Real.sin (t - φ) = 0 → G' i (t, 0) ∉ circleSet D.lower := fun i t ht =>
    hoff i (t + δ) (by rwa [hδ, show t + (ψ - φ) - ψ = t - φ by ring])
  -- small waves are transverse
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), |u.1| + |u.2| < 1 ∧
      IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G' u) := by
    refine ((continuous_fst.abs.add continuous_snd.abs).continuousAt.eventually_lt
      continuousAt_const hz).and
      (eventually_all.2 fun j => eventually_all.2 fun i => ?_)
    refine (hG'.isBand i).eventually_transverse_wave (hlow.contMDiff j) (hlow.periodic j)
      fun σ θ h => ?_
    have := hT0 j i σ θ (by rw [hw0]; exact h)
    rwa [hw0] at this
  obtain ⟨r, ⟨hv, hT1⟩, hr⟩ := (((((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ)
    ((0 : ℝ), (0 : ℝ)) rfl).eventually hev).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), _).exists
  simp only [id_eq] at hv hT1
  have hr : (0 : ℝ) < r := hr
  have hev' : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∀ i t, wave (r, 0) t = wave u t →
      G' i (t, wave (r, 0) t) ∉ circleSet D.lower :=
    eventually_all.2 fun i => (hG'.isBand i).eventually_notMem_of_wave_eq hA fun t ht =>
      hzero i t (by simpa [wave, hr.ne'] using ht)
  have htend : Tendsto (fun η : ℝ => (η * Real.cos φ, -(η * Real.sin φ))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => (η * Real.cos φ, -(η * Real.sin φ)) := by fun_prop
    exact this.tendsto' 0 0 (by simp)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 (htend.eventually (hev.and hev'))
  refine ⟨δ, r, φ, η₀, hη₀, by ring, fun η hη' => ?_⟩
  obtain ⟨⟨husmall, huT⟩, huoff⟩ := hη (show dist η 0 < η₀ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη'.1]; exact hη'.2)
  set u : ℝ × ℝ := (η * Real.cos φ, -(η * Real.sin φ))
  have hcross : ∀ {v : ℝ × ℝ}, |v.1| + |v.2| < 1 →
      IsTransverse (fun i => D.lower i ∘ Circle.exp) (waveGraph G' v) →
      CurveFamily.Crosses D.lower (bandCurve G' v) := fun {v} hv' h j i s t hst => by
    have := h.velocity_circleDescent hlow (hG'.isCircleSystem_waveGraph hv') j i s t
    rw [Manifold.circleDescent_comp_exp] at this
    exact this hst
  have hpair : ∀ {v v' : ℝ × ℝ}, |v.1| + |v.2| < 1 → |v'.1| + |v'.2| < 1 →
      (∀ i t, wave v t = wave v' t → G' i (t, wave v t) ∉ circleSet D.lower) →
      circleSet D.lower ∩ circleSet (bandCurve G' v) ∩ circleSet (bandCurve G' v') = ∅ := by
    intro v v' hv hv' hoff'
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hxv⟩, hxv'⟩ => ?_
    simp only [circleSet, mem_iUnion, hG'.range_bandCurve, mem_range] at hxv hxv'
    obtain ⟨i, s, rfl⟩ := hxv
    obtain ⟨j, t, ht⟩ := hxv'
    obtain ⟨rfl, ⟨k, rfl⟩, he⟩ := hG'.exists_eq_of_mem hv hv' ht.symm
    rw [wave_sub] at he
    rw [(periodic_wave v).int_mul k t, (hG'.isBand i).periodic_int] at hx
    exact hoff' i t (by linarith) hx
  have h01 := hpair (v := 0) (v' := (r, 0)) hz hv fun i t ht => by
    simpa [wave] using hzero i t (by simpa [wave, hr.ne'] using ht.symm)
  have h02 := hpair hz husmall fun i t ht => by
    refine (show G' i (t, wave (0 : ℝ × ℝ) t) = G' i (t, 0) by simp [wave]) ▸ hphase i t ?_
    rw [wave_phase] at ht
    simpa [wave, hη'.1.ne'] using ht.symm
  have h12 := hpair hv husmall huoff
  refine ⟨hG', hQ, fun l => ?_, ?_, fun l => ?_, fun l l' hl => ?_,
    hc.of_range_eq (hG'.isCircleSystem_waveGraph hz).isSmoothEmbedding_circleDescent hcore,
    hwit.of_range_eq hcore⟩
  · fin_cases l
    · exact hz
    · exact hv
    · exact husmall
  · simpa [u, hr.ne', hη'.1.ne'] using hφs
  · fin_cases l
    · exact hcross hz hT0
    · exact hcross hv hT1
    · exact hcross husmall huT
  · fin_cases l <;> fin_cases l'
    all_goals first
      | exact absurd rfl hl
      | exact h01
      | exact h02
      | exact h12
      | (rw [inter_right_comm]; exact h01)
      | (rw [inter_right_comm]; exact h02)
      | (rw [inter_right_comm]; exact h12)

end FarFloer.Signs

end

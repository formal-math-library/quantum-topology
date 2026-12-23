/-
Frames of fields of complex lines along a curve.
-/
import Canon.Lemmas.EmbeddedContact.Index.GivenGerms
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections
import Canon.Lemmas.FloerApplications.Taubes.Surface.FieldTurns

/-!
# Frames of fields of complex lines

A field of complex lines along a curve has sections without zeros, as curves have punctures.  At the
punctures they turn against the given section, and the turns add up to the degree.

## Main results

* `FarFloer.Taubes.hasSmoothOrder_endTurn`: the number of turns as an order.
* `FarFloer.Taubes.HasLineDegree.exists_isLineFrame`
-/

universe u

open BorderedFloer.Strips.Adjunction Complex EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M}

/-- **The number of turns as an order**, and turns are smooth near the puncture. -/
theorem hasSmoothOrder_endTurn [T1Space v.Domain] [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain]
    (p : v.Domain) (s : ℤˣ) (k : ℤ) :
    HasSmoothOrder (endTurn v p s k) p (-(s * k)) := by
  refine ⟨hasOrder_endTurn s k, ?_⟩
  have hp := mem_chart_source ℂ p
  have h1 : ∀ᶠ z in 𝓝[≠] p, z ∈ (chartAt ℂ p).source ∧ chartAt ℂ p z - chartAt ℂ p p ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds hp), self_mem_nhdsWithin]
      with z hz hzp using ⟨hz, sub_ne_zero.2 fun h => hzp ((chartAt ℂ p).injOn hz hp h)⟩
  have h2 (z : v.Domain) (hz : chartAt ℂ p z - chartAt ℂ p p ≠ 0) : endTurn v p s k z =
      (‖chartAt ℂ p z - chartAt ℂ p p‖⁻¹ • (chartAt ℂ p z - chartAt ℂ p p)) ^ (-(s * k : ℤ)) := by
    nth_rw 2 [← norm_mul_exp_arg_mul_I (chartAt ℂ p z - chartAt ℂ p p)]
    rw [real_smul, ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)),
      ← exp_int_mul, endTurn, endCoordinate, show -(((s : ℤ) : ℂ) / (2 * Real.pi)) =
        ((-((s : ℤ) / (2 * Real.pi)) : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, log_im]
    have := ofReal_ne_zero.2 Real.pi_ne_zero
    congr 1
    push_cast
    field_simp
  have h3 (w : ℂ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖⁻¹ • w) ^ (-(s * k : ℤ))) w := by
    have h4 : ContDiffAt ℂ ∞ (fun w : ℂ => w ^ (-(s * k : ℤ))) (‖w‖⁻¹ • w) :=
      (analyticAt_id.zpow (by simpa using hw)).contDiffAt
    exact ContDiffAt.comp (f := fun w : ℂ => ‖w‖⁻¹ • w) w (h4.restrict_scalars ℝ)
      (((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id)
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 h1, h1] with z hz hz'
  have h4 := (h3 _ hz'.2).contMDiffAt.comp z (((contMDiffOn_chart z hz'.1).contMDiffAt
    ((chartAt ℂ p).open_source.mem_nhds hz'.1)).sub contMDiffAt_const)
  exact h4.congr_of_eventuallyEq (hz.mono fun w hw => h2 w hw.2)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {Q : v.Domain → ℝ × Space →L[ℝ] ℝ × Space} {n : ℤ}

/-- **Frames of fields of complex lines**: the turns at the punctures add up to minus the degree. -/
theorem HasLineDegree.exists_isLineFrame (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (hP : v.punctures.Nonempty) (hQ : IsLineField α J v Q)
    (hn : HasLineDegree α J ψ v Q n) (σ : v.Domain → ℤˣ) :
    ∃ k e, IsLineFrame α J ψ v Q σ k e ∧ n = -∑ p ∈ v.punctures, (σ p : ℤ) * k p := by
  classical
  obtain ⟨_, _, _, _, -, -⟩ := hv
  obtain ⟨p₀, hp₀⟩ := hP
  obtain ⟨η, Z, d, hZ, hη, hηQ, hη0, hηd, hηp, rfl⟩ := hn
  choose! e U hU hzU he heQ hd using hηd
  have hI : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  have hZP {z} (hz : z ∈ Z) : z ∉ v.punctures := hZ hz
  let k : v.Domain → ℤ := Pi.single p₀ (-(σ p₀ * ∑ z ∈ Z, d z))
  have hk : ∑ z ∈ Z, d z = -∑ p ∈ v.punctures, (σ p : ℤ) * k p := by
    rw [Finset.sum_eq_single_of_mem p₀ hp₀ fun p _ hp => by simp [k, hp]]
    simp [k, ← mul_assoc, Int.units_coe_mul_self]
  refine ⟨k, ?_⟩
  let q (t z : v.Domain) : ℂ := if t ∈ Z then (quotientMap α J (v.map z).2 (e t z) (η z))⁻¹ else
    endTurn v t (σ t) (k t) z
  have hquot (t) (ht : t ∈ Z) :
      HasSmoothOrder (fun z => quotientMap α J (v.map z).2 (e t z) (η z)) t (d t) := by
    refine ⟨(hd t ht).congr (.of_forall fun ζ => quotientMap_apply _ _ _), ?_⟩
    have hW := (hU t ht).inter hI
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds ⟨hzU t ht, hZ ht⟩)] with z hz
    exact ((((he t ht).mono inter_subset_left).contMDiffOn_quotientMap hα hJ hW (fun z hz =>
      (heQ t ht z hz.1).1) (hη.mono inter_subset_right)).contMDiffAt (hW.mem_nhds hz))
  have hq (t) (ht : t ∈ Z ∪ v.punctures) :
      HasSmoothOrder (q t) t (if t ∈ Z then -d t else -(σ t * k t)) := by
    by_cases htZ : t ∈ Z
    · simpa only [q, if_pos htZ] using (hquot t htZ).inv
    · simpa only [q, if_neg htZ] using hasSmoothOrder_endTurn t (σ t) (k t)
  obtain ⟨u, hu, huq⟩ := exists_eventuallyEq_of_sum_eq_zero hq (by
    rw [Finset.sum_union (Finset.disjoint_left.2 fun z => hZP), Finset.sum_congr rfl fun z hz =>
      if_pos hz, Finset.sum_congr rfl fun z hz => if_neg fun h => hZP h hz, Finset.sum_neg_distrib,
      Finset.sum_neg_distrib, hk]
    ring)
  have hZe (t) : ∀ᶠ z in 𝓝[≠] t, z ∉ Z :=
    Z.finite_toSet.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite t)
  refine ⟨fun z => if z ∈ Z then e z z else complexLine α J (v.map z).2 (η z) (u z),
    ⟨isSmoothAlong_of_forall_exists fun t ht => ?_, fun z hz => ?_, fun z hz => ?_,
      fun p hp => ?_⟩, hk⟩
  · by_cases htZ : t ∈ Z
    · have h1 : ∀ᶠ z in 𝓝[≠] t, complexLine α J (v.map z).2 (η z) (u z) = e t z := by
        filter_upwards [huq t (Finset.mem_union_left _ htZ), (hquot t htZ).eventually_ne_zero,
          nhdsWithin_le_nhds (((hU t htZ).inter hI).mem_nhds ⟨hzU t htZ, ht⟩)] with z h1 h2 h3
        have h4 := heQ t htZ z h3.1
        have h5 := complexLine_complexLine hα hJ (v.map z).2 (e t z)
          (quotientMap α J (v.map z).2 (e t z) (η z)) (quotientMap α J (v.map z).2 (e t z) (η z))⁻¹
        rw [hQ.complexLine_quotientMap hα hJ h3.2 h4.2 h4.1 (hηQ z h3.2), inv_mul_cancel₀ h2] at h5
        rw [h1, show q t z = _ from if_pos htZ, h5, complexLine_apply]
        simp
      obtain ⟨W, hW, hWo, htW⟩ := mem_nhds_iff.1 (inter_mem ((hU t htZ).mem_nhds (hzU t htZ))
        (eventually_nhdsWithin_iff.1 ((hZe t).and h1)))
      refine ⟨W, hWo, htW, ((he t htZ).mono fun z hz => (hW hz).1).congr fun z hz => ?_⟩
      obtain rfl | h := eq_or_ne z t
      exacts [if_pos htZ, (if_neg ((hW hz).2 h).1).trans ((hW hz).2 h).2]
    · have hW := hI.inter Z.finite_toSet.isClosed.isOpen_compl
      refine ⟨_, hW, ⟨ht, htZ⟩, ((hη.mono inter_subset_left).complexLine hα hJ hW (c := u)
        fun z hz => ?_).congr fun z hz => if_neg hz.2⟩
      exact (hu z (by simpa [show z ∉ v.punctures from hz.1] using hz.2)).1.contMDiffWithinAt
  · split_ifs with h
    · exact (heQ z h z (hzU z h)).2
    · rw [hQ.apply_complexLine hz, hηQ z hz]
  · split_ifs with h
    · exact (heQ z h z (hzU z h)).1
    · intro h1
      have h2 := quotientMap_complexLine hα hJ (v.map z).2 (η z) (η z) (u z)
      rw [h1, map_zero, quotientMap_self hα hJ _ (hη0 z ⟨hz, h⟩), mul_one] at h2
      exact (hu z (by simp [h, show z ∉ v.punctures from hz])).2 h2.symm
  · filter_upwards [hZe p, hηp p hp, huq p (Finset.mem_union_right _ hp)] with z h1 h2 h3
    rw [if_neg h1, h2, h3]
    exact congrArg _ (if_neg fun h => hZP h hp)

end FarFloer.Taubes

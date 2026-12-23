/-
The switches of the operators along the ends of curves, as functions switched at the necks.
-/
import Canon.Lemmas.EmbeddedContact.Index.Reparametrisation
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NeckSwitches
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SumCurve
import Canon.Lemmas.FloerApplications.Taubes.Signs.Switches

/-!
# The switches of curves at the necks

The normal operators of curves are deformed to complex linear ones along the ends of one sign.  On
the union of the curves, in another parametrisation, the functions that do so are switched at the
necks, at times that differ by the shifts of the ends.

## Main result

* `FarFloer.Taubes.EndLabels.areSwitches`: the functions are switched at the necks.
-/

universe u

open EmbeddedContact Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type*}
  {u u' : ι → Parametrisation M} {n m : ℕ}

/-- The switches at the parameters zero and one, for the ends of the sign `s`. -/
private theorem switchFunction_of_sign (hu : ∀ k, (u k).IsCurve α J) (lab : EndLabels u) (s : ℤˣ)
    (k : ι) :
    (∀ T z, lab.switchFunction T (switchValue (-s)) k z ≠ switchValue (-s) →
      ∃ p ∈ (u k).punctures, lab.sign k p = s ∧ z ∈ (chartAt ℂ p).source ∧
        T - 1 < (s : ℤ) * (endCoordinate (u k) p s z).re) ∧
    ∀ p ∈ (u k).punctures, lab.sign k p = s → ∃ T₀ : ℝ, ∀ᶠ z in 𝓝[≠] p, ∀ T ≥ T₀,
      lab.switchFunction T (switchValue (-s)) k z =
        Real.smoothTransition (-((endCoordinate (u k) p s z).re - (s : ℤ) * T)) := by
  obtain ⟨h1, h2, h3⟩ := lab.switchFunction_spec hu k
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h4 : switchValue (-1) = 1 := by norm_num [switchValue]
    rw [h4]
    refine ⟨fun T z h => ?_, fun p hp hs => ?_⟩
    · simpa using h2 T z h
    · obtain ⟨T₀, h5⟩ := h3 p hp
      exact ⟨T₀, h5.mono fun z hz T hT => by simpa using (hz T hT).2 hs⟩
  · have h4 : switchValue (- -1) = 0 := by norm_num [switchValue]
    rw [h4]
    refine ⟨fun T z h => ?_, fun p hp hs => ?_⟩
    · obtain ⟨p, hp, hs, hz, h5⟩ := h1 T z h
      exact ⟨p, hp, hs, hz, by push_cast; linarith⟩
    · obtain ⟨T₀, h5⟩ := h3 p hp
      exact ⟨T₀, h5.mono fun z hz T hT => by simpa using (hz T hT).1 hs⟩

/-- **The switches of curves**, in another parametrisation, are switched at the necks. -/
theorem EndLabels.areSwitches [Finite ι] (hu' : ∀ k, (u' k).IsCurve α J)
    {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain}
    (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k)) {lab : EndLabels u} {lab' : EndLabels u'}
    {e : Fin n ≃ ι} (hs : ∀ k, ∀ p ∈ (u k).punctures, lab'.sign k (φ k p) = lab.sign k p)
    {c : (sumCurve e u).Domain → ℝ} (hc : ∀ i, ∀ p ∈ (u (e i)).punctures, Tendsto
      (fun z => (endCoordinate (u' (e i)) (φ (e i) p) (lab.sign (e i) p) (φ (e i) z)).re -
        (endCoordinate (u (e i)) p (lab.sign (e i) p) z).re) (𝓝[≠] p) (𝓝 (c ⟨i, p⟩)))
    {l : (sumCurve e u).Domain → ℤ} {X : (sumCurve e u).Domain → ℂ}
    {q : Fin m → (sumCurve e u).Domain} {K : Fin m → Set (sumCurve e u).Domain}
    {H : Fin m → (sumCurve e u).Domain → ℝ} {R : ℝ}
    (hN : AreNecks (onSum e lab.sign) l X q K H R) {s : ℤˣ}
    (hq : ∀ k, onSum e lab.sign (q k) = s)
    (hq' : ∀ p ∈ (sumCurve e u).punctures, onSum e lab.sign p = s → p ∈ range q) :
    AreSwitches (sumCurve e u) (onSum e lab.sign) (fun p => switchValue (onSum e lab.sign p)) q H
      (switchValue (-s)) atTop (fun T k => T - (s : ℤ) * c (q k))
      fun T => onSum e fun k z => lab'.switchFunction T (switchValue (-s)) k (φ k z) := by
  have hτ (k : Fin m) : Tendsto (fun T : ℝ => T - (s : ℤ) * c (q k)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hH (k : Fin m) {i : Fin n} {p w : (u (e i)).Domain} (hk : q k = toSum e u i p)
      (hw : toSum e u i w ∈ (sumCurve e u).interior) (hR : R < H k (toSum e u i w)) :
      H k (toSum e u i w) = (s : ℤ) * (endCoordinate (u (e i)) p s w).re := by
    rw [← (hN.far k hw hR).2.1, tubeCoordinate_fst _ s, hk]
    exact congrArg (fun x : ℂ => (s : ℤ) * x.re) (endCoordinate_sumCurve i p w s)
  have hφp (i : Fin n) (p : (u (e i)).Domain) :
      Tendsto (φ (e i)) (𝓝[≠] p) (𝓝[≠] (φ (e i) p)) :=
    (φ (e i)).continuous.continuousWithinAt.tendsto_nhdsWithin fun z hz =>
      (φ (e i)).injective.ne hz
  have hs1 : ((s : ℤ) : ℝ) = 1 ∨ ((s : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  -- near a neck the coordinates of the two ends differ by the shift
  have hnear (k : Fin m) {i : Fin n} {p : (u (e i)).Domain} (hk : q k = toSum e u i p) {ε : ℝ}
      (hε : 0 < ε) : ∀ᶠ w in 𝓝[≠] p, R < H k (toSum e u i w) ∧
        |(endCoordinate (u' (e i)) (φ (e i) p) s (φ (e i) w)).re -
          (endCoordinate (u (e i)) p s w).re - c (q k)| ≤ ε := by
    have h1 := (hN.tendsto k).eventually_gt_atTop R
    rw [hk, nhdsNE_toSum, eventually_map] at h1
    have h2 := hc i p (toSum_mem_punctures.1 (hk ▸ hN.mem k))
    rw [show lab.sign (e i) p = s from (congrArg (onSum e lab.sign) hk).symm.trans (hq k)] at h2
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 h2).eventually_le_const hε
    filter_upwards [h1, h3] with w hw hw'
    exact ⟨hw, hk ▸ hw'⟩
  refine ⟨?_, fun ε hε => ?_, fun k ε hε => ?_⟩
  · filter_upwards [lab'.eventually_switchFunction hu'] with T hT
    refine ⟨contMDiffOn_sumCurve.2 fun i => ?_, fun ⟨i, p⟩ hp => ?_⟩
    · exact (hT _ (e i)).1.comp (contMDiff_of_holomorphic (hφ (e i)).contMDiff).contMDiffOn
        fun z hz => ((hφ (e i)).apply_mem_interior_iff z).2 hz
    · change ∀ᶠ z in 𝓝[≠] toSum e u i p, _
      rw [nhdsNE_toSum, eventually_map]
      have hp1 := toSum_mem_punctures.1 hp
      have h1 := (hT (switchValue (-s)) (e i)).2 _ (((hφ (e i)).mem_punctures_iff p).2 hp1)
      rw [hs _ p hp1] at h1
      change ∀ᶠ z in 𝓝[≠] p, lab'.switchFunction T _ (e i) (φ (e i) z) =
        switchValue (lab.sign (e i) p)
      rcases Int.units_eq_one_or (lab.sign (e i) p) with h2 | h2
      · filter_upwards [(hφp i p).eventually (h1.1 h2)] with z hz
        rw [hz, h2]
        simp [switchValue]
      · filter_upwards [(hφp i p).eventually (h1.2 h2)] with z hz
        rw [hz, h2]
        norm_num [switchValue]
  · have h1 (k : Fin m) : ∃ R' : ℝ, ∀ i p w, q k = toSum e u i p →
        φ (e i) w ∈ (chartAt ℂ (φ (e i) p)).source →
          R' < (s : ℤ) * (endCoordinate (u' (e i)) (φ (e i) p) s (φ (e i) w)).re →
            R < H k (toSum e u i w) ∧ |(endCoordinate (u' (e i)) (φ (e i) p) s (φ (e i) w)).re -
              (endCoordinate (u (e i)) p s w).re - c (q k)| ≤ 1 := by
      obtain ⟨i, p, hkp⟩ : ∃ i p, q k = toSum e u i p := ⟨_, _, rfl⟩
      have h2 : Tendsto (φ (e i)).symm (𝓝[≠] (φ (e i) p)) (𝓝[≠] p) := by
        have h3 := (φ (e i)).symm.continuous.continuousWithinAt.tendsto_nhdsWithin
          (s := {φ (e i) p}ᶜ) (t := {p}ᶜ) (x := φ (e i) p) fun z hz h4 => hz
            ((φ (e i)).symm_apply_eq.1 h4)
        rwa [(φ (e i)).symm_apply_apply] at h3
      obtain ⟨R', hR'⟩ := exists_forall_mem_source s (h2.eventually (hnear k hkp one_pos))
      refine ⟨R', fun i' p' w hk' hw hw' => ?_⟩
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (hkp.symm.trans hk')
      obtain rfl := eq_of_heq h3
      simpa using hR' _ hw hw'
    choose R' hR' using h1
    filter_upwards [eventually_all.2 fun k => eventually_gt_atTop (R' k + 1),
      eventually_all.2 fun k => (hτ k).eventually_gt_atTop 6] with T hT hT' ⟨i, w⟩ hw hk
    by_contra! hε'
    obtain ⟨p', hp', hs', h2, h3⟩ := (switchFunction_of_sign hu' lab' s (e i)).1 T (φ (e i) w)
      fun h2 => hε'.not_ge ((congrArg abs (sub_eq_zero.2 h2)).trans_le (abs_zero.trans_le hε.le))
    obtain ⟨p, rfl⟩ := (φ (e i)).surjective p'
    have hp := ((hφ (e i)).mem_punctures_iff p).1 hp'
    obtain ⟨k, hkp⟩ := hq' (toSum e u i p) (toSum_mem_punctures.2 hp) ((hs _ p hp).symm.trans hs')
    obtain ⟨h4, h5⟩ := hR' k i p w hkp h2 (by linarith [hT k])
    have h6 := hH k hkp hw h4
    have h7 : 3 * H k (toSum e u i w) ≤ 2 * (T - (s : ℤ) * c (q k)) := hk k
    have h8 := hT' k
    rw [h6] at h7
    rw [abs_le] at h5
    rcases hs1 with h | h <;> rw [h] at h3 h7 h8 <;> linarith [h5.1, h5.2]
  · obtain ⟨i, p, hkp⟩ : ∃ i p, q k = toSum e u i p := ⟨_, _, rfl⟩
    have hp := toSum_mem_punctures.1 (hkp ▸ hN.mem k)
    have h1 : lab.sign (e i) p = s := (congrArg (onSum e lab.sign) hkp).symm.trans (hq k)
    obtain ⟨T₀, h2⟩ := (switchFunction_of_sign hu' lab' s (e i)).2 _
      (((hφ (e i)).mem_punctures_iff p).2 hp) ((hs _ p hp).trans h1)
    have h3 : ∀ᶠ z in 𝓝[≠] toSum e u i p, ∃ w, z = toSum e u i w ∧
        |(endCoordinate (u' (e i)) (φ (e i) p) s (φ (e i) w)).re -
          (endCoordinate (u (e i)) p s w).re - c (q k)| ≤ ε / 22 ∧
        ∀ T ≥ T₀, lab'.switchFunction T (switchValue (-s)) (e i) (φ (e i) w) =
          Real.smoothTransition (-((endCoordinate (u' (e i)) (φ (e i) p) s (φ (e i) w)).re -
            (s : ℤ) * T)) := by
      rw [nhdsNE_toSum, eventually_map]
      filter_upwards [hnear k hkp (ε := ε / 22) (by positivity), (hφp i p).eventually h2]
        with w hw hw' using ⟨w, rfl, hw.2, hw'⟩
    obtain ⟨R', hR'⟩ := exists_forall_mem_source s h3
    filter_upwards [eventually_ge_atTop T₀, (hτ k).eventually_gt_atTop (3 * R),
      (hτ k).eventually_gt_atTop (3 * R')] with T hT hT1 hT2 z hz hzT
    have h4 := hN.far k hz (by linarith)
    have h5 := h4.2.1
    rw [tubeCoordinate_fst _ s, hkp] at h5
    obtain ⟨w, rfl, h6, h7⟩ := hR' z (hkp ▸ (hN.isTube k).subset h4.1) (by linarith)
    have h8 : endCoordinate (sumCurve e u) (q k) s (toSum e u i w) =
        endCoordinate (u (e i)) p s w := by
      rw [hkp]
      exact endCoordinate_sumCurve i p w s
    rw [hq k, h8]
    change |lab'.switchFunction T (switchValue (-s)) (e i) (φ (e i) w) - _| ≤ ε
    rw [h7 T hT, ← Real.dist_eq]
    refine (Real.smoothTransition.lipschitzWith.dist_le_mul _ _).trans ?_
    have h9 : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    rw [Real.dist_eq, ← abs_neg, show -(-((endCoordinate (u' (e i)) (φ (e i) p) s
      (φ (e i) w)).re - (s : ℤ) * T) - -((endCoordinate (u (e i)) p s w).re -
        (s : ℤ) * (T - (s : ℤ) * c (q k)))) = (endCoordinate (u' (e i)) (φ (e i) p) s
          (φ (e i) w)).re - (endCoordinate (u (e i)) p s w).re - c (q k) by
      linear_combination -c (q k) * h9]
    exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (mul_div_cancel₀ ε (by simp))

end FarFloer.Taubes

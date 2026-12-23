/-
The points of a family with the form of a minimum, by their two times.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Centre
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Patch
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# Times of the points of a minimum

In a family with the form of a minimum the last time of a point is at least that of the centre of
its member. Over an interval of the first time a member submerses onto both times, so there the
last time would have no least value on a line of constant first time, although that line is proper
over the times: so no point has its first time in an interval.

## Main results

* `CobordismLow.Sites.IsExtremum.centre_time_le`: the centre is the lowest point.
* `CobordismLow.Sites.IsExtremum.notMem_interval_of_mem_total`: no point over the intervals of
  the first time.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

/-- A function of the plane with positive second derivative is least at its critical point. -/
theorem le_of_fibreDeriv_eq_zero {F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ}
    (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < fibreDeriv (fibreDeriv F) q v v) {s}
    {x y : Fin 2 → ℝ} (hx : fibreDeriv F (x, s) = 0) : F (x, s) ≤ F (y, s) := by
  rcases eq_or_ne x y with rfl | hxy
  · exact le_rfl
  have hv : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) r := fun r ↦ by
    simpa using ((hasDerivAt_id r).smul_const (y - x)).const_add x
  have h₁ : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ F (x + r • (y - x), s))
      (fibreDeriv F (x + r • (y - x), s) (y - x)) r := fun r ↦
    HasFDerivAt.comp_hasDerivAt (l := fun z : Fin 2 → ℝ ↦ F (z, s)) r
      (hF.hasFDerivAt (q := (x + r • (y - x), s)) trivial) (hline r)
  have h₂ : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ fibreDeriv F (x + r • (y - x), s) (y - x))
      (fibreDeriv (fibreDeriv F) (x + r • (y - x), s) (y - x) (y - x)) r := fun r ↦ by
    simpa using (HasFDerivAt.comp_hasDerivAt (l := fun z : Fin 2 → ℝ ↦ fibreDeriv F (z, s)) r
      ((hF.fibreDeriv isOpen_univ).hasFDerivAt (q := (x + r • (y - x), s)) trivial)
        (hline r)).clm_apply (hasDerivAt_const r (y - x))
  have hmono := strictMono_of_hasDerivAt_pos h₂ fun r ↦ hsign _ _ hv
  have h₀ : fibreDeriv F (x + (0 : ℝ) • (y - x), s) (y - x) = 0 := by simp [hx]
  have hle : MonotoneOn (fun r : ℝ ↦ F (x + r • (y - x), s)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun r _ ↦ (h₁ r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (h₁ r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
        rw [(h₁ r).deriv, ← h₀]
        exact (hmono (interior_Ici (a := (0 : ℝ)) ▸ hr : r ∈ Ioi (0 : ℝ))).le
  simpa using hle (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one

/-- **The centre is the lowest point of its member.** -/
theorem IsExtremum.centre_time_le (h : IsExtremum σ 1) {e : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (he : (e, s) ∈ σ.family.total) :
    (centre σ s).2 1 ≤ e.2 1 := by
  obtain ⟨N, dom, φ, F, hP, hF, hsign, ht⟩ := h.form
  obtain ⟨x₀, hx₀, e₀⟩ := exists_param hP (h.isCentre_centre s).1
  obtain ⟨x, hx, rfl⟩ := exists_param hP he
  have hc := h.isCentre_centre s
  rw [← e₀] at hc ⊢
  change (φ (x₀, s)).2 1 ≤ (φ (x, s)).2 1
  rw [ht _ hx₀, ht _ hx]
  exact le_of_fibreDeriv_eq_zero hF (fun q v hv ↦ by simpa using hsign q v hv)
    ((isCentre_iff hP hF ht hx₀).1 hc)

/-- **No point of a minimum has its first time in an interval.** -/
theorem IsExtremum.notMem_interval_of_mem_total (h : IsExtremum σ 1) {e : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (he : (e, s) ∈ σ.family.total) (j : Fin (k 0 + 1)) :
    e.2 0 ∉ Icc ((σ.family.intervals 0).lo j s) ((σ.family.intervals 0).hi j s) := by
  intro hj
  obtain ⟨N, dom, φ, F, hP, hF, hsign, ht⟩ := h.form
  have hM := σ.family.isBordismFamily_total
  set c := centre σ s
  have hbox := hM.mem_box _ he
  have hcbox := hM.mem_box _ (h.isCentre_centre s).1
  -- the part of the line over the times between the centre and the point
  let K : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
    (Set.pi univ ![{e.2 0}, Icc (c.2 1) (e.2 1)]) ×ˢ {s}
  have hK : IsCompact K :=
    (isCompact_univ_pi (Fin.forall_fin_two.2 ⟨isCompact_singleton, isCompact_Icc⟩)).prod
      isCompact_singleton
  have hKI : K ⊆ σ.family.intervals.box := by
    rintro ⟨t, s'⟩ ⟨hq, rfl : s' = s⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show t 0 ∈ _
      rw [show t 0 = e.2 0 from hq 0 (mem_univ _)]
      exact hbox 0
    · exact ⟨(hcbox 1).1.trans_le (hq 1 (mem_univ _)).1,
        (hq 1 (mem_univ _)).2.trans_lt (hbox 1).2⟩
  obtain ⟨x, hx, rfl⟩ := exists_param hP he
  have hne : {q | q ∈ dom ∧ ((φ q).2, q.2) ∈ K}.Nonempty :=
    ⟨(x, s), hx, ⟨fun i _ ↦ by
      fin_cases i
      exacts [rfl, ⟨h.centre_time_le he, le_rfl⟩], rfl⟩⟩
  obtain ⟨⟨u, s'⟩, ⟨hu, hKu⟩, hmin⟩ := (hP.isCompact_inter hM hK hKI).exists_isMinOn hne
    (f := fun q ↦ (φ q).2 1)
    (((continuous_apply (1 : Fin 2)).comp continuous_snd).comp_continuousOn
      (hP.smooth.continuousOn.mono fun q hq ↦ hq.1))
  obtain ⟨hu₀, rfl : s' = s⟩ := hKu
  -- there the member submerses onto both times
  have hsurj : ∀ w, ∃ v, (fibreDeriv φ (u, s') v).2 = w := by
    intro w
    have hmem := (hP.mem_inter hu).2
    have hu' : (inclPoint N (φ (u, s'), s')).1.2 0 ∈
        Icc ((σ.family.intervals 0).lo j (inclPoint N (φ (u, s'), s')).2)
          ((σ.family.intervals 0).hi j (inclPoint N (φ (u, s'), s')).2) := by
      change (φ (u, s')).2 0 ∈ _
      rw [show (φ (u, s')).2 0 = _ from hu₀ 0 (mem_univ _)]
      exact hj
    obtain ⟨v', hv', hw⟩ := hM.submersive _ hmem 0 j hu' w
    rw [hP.verticalTangent_eq hu] at hv'
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hv'
    exact ⟨v, funext fun i ↦ hw i (Fin.zero_le _)⟩
  have hd : HasStrictFDerivAt (fun v ↦ (φ (v, s')).2)
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ)).comp (fibreDeriv φ (u, s'))) u :=
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ)).hasStrictFDerivAt.comp u
      ((hP.smooth.1 (u, s') hu).hasStrictFDerivAt' (hP.smooth.hasFDerivAt hu) (by simp))
  have hnhds := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun w ↦ hsurj w)
  have hslice : {v | (v, s') ∈ dom} ∈ 𝓝 u :=
    (hP.isOpen.preimage (Continuous.prodMk_left s')).mem_nhds hu
  have himg := image_mem_map (m := fun v ↦ (φ (v, s')).2) hslice
  rw [hnhds] at himg
  -- so the line meets the member below its lowest point there
  have hc : Tendsto (fun δ : ℝ ↦ Function.update (φ (u, s')).2 1 ((φ (u, s')).2 1 - δ)) (𝓝[>] 0)
      (𝓝 (φ (u, s')).2) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine (Continuous.tendsto' ?_ 0 _ (by simp))
    exact continuous_const.update 1 (continuous_const.sub continuous_id)
  obtain ⟨δ, ⟨v, hv, hvδ⟩, hδ⟩ :=
    ((hc.eventually_mem himg).and self_mem_nhdsWithin).exists
  have hlow : (φ (v, s')).2 1 < (φ (u, s')).2 1 := by
    rw [show (φ (v, s')).2 = _ from hvδ, Function.update_self]
    exact sub_lt_self _ hδ
  refine hlow.not_ge (hmin ⟨hv, fun i _ ↦ ?_, rfl⟩)
  fin_cases i
  · show (φ (v, s')).2 0 = _
    rw [show (φ (v, s')).2 = _ from hvδ, Function.update_of_ne (by decide)]
    exact hu₀ 0 (mem_univ _)
  · exact ⟨h.centre_time_le (hP.mem_inter hv).2,
      hlow.le.trans (hu₀ 1 (mem_univ _)).2⟩

end CobordismLow.Sites

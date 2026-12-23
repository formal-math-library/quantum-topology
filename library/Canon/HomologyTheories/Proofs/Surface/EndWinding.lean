/-
The two sides of a band beside a connected set in a space whose loops die after collapsing it.
-/
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftLoops

/-!
# Winding around a band

Let `C ⊆ D` be subsets of a space `X` such that every loop dies under a map that
collapses `C`, and let a band `β : Circle × ℝ → X` lie beside the connected set `D`, meeting it in
its half `t ≤ 0`.  A connected set outside `D` that meets the outer half of the band reaches `D`
only inside the band: otherwise the map to the circle that winds once across the band would have
no logarithm.

## Main results

* `HomologyTheories.closure_inter_subset_range_of_band`
-/

universe u

open Set Filter Topology

namespace HomologyTheories

variable {X : Type u} [TopologicalSpace X] {C : Set X}

/-- Let a band lie beside a connected set `D ⊇ C`, meeting it in its half `t ≤ 0`, in a space
whose loops die under the maps that collapse `C`.  Then a connected set outside `D` that
meets the band has no limit point in `D` outside the band. -/
theorem closure_inter_subset_range_of_band [T2Space X] [LocallyPathConnectedSpace X]
    {D : Set X} (hCD : C ⊆ D) (hD : IsPreconnected D)
    (hkill : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (y : Y), (∀ x ∈ C, f x = y) →
      ∀ (x : X) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x)))
    {β : Circle × ℝ → X} (hβ : IsOpenEmbedding β) (hmem : ∀ z t, β (z, t) ∈ D ↔ t ≤ 0)
    {S : Set X} (hS : IsPreconnected S) (hSD : Disjoint S D) {z : Circle} {t : ℝ}
    (hz : β (z, t) ∈ S) : closure S ∩ D ⊆ range β := by
  rintro x ⟨hxS, hxD⟩
  by_contra hx
  have ht : 0 < t := not_le.1 fun h => Set.disjoint_left.1 hSD hz ((hmem z t).2 h)
  -- the strip of the band over `[0, 1]`
  obtain ⟨K, hKdef⟩ : ∃ K : Set X, K = β '' (univ ×ˢ Icc (0 : ℝ) 1) := ⟨_, rfl⟩
  have hK : IsClosed K :=
    hKdef ▸ ((isCompact_univ.prod isCompact_Icc).image hβ.continuous).isClosed
  have hKr : K ⊆ range β := hKdef ▸ image_subset_range _ _
  -- the parameter of the band, cut off at `0` and `1`, and `1` outside the band
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : X → ℝ, (∀ p, θ (β p) = max 0 (min 1 p.2)) ∧
      ∀ y, y ∉ range β → θ y = 1 :=
    ⟨Function.extend β (fun p => max 0 (min 1 p.2)) fun _ => 1,
      fun p => hβ.injective.extend_apply _ _ p,
      fun y hy => Function.extend_apply' _ _ _ hy⟩
  have hθband : ∀ p, ContinuousAt θ (β p) := fun p => by
    rw [← hβ.continuousAt_iff (f := β) (g := θ), show θ ∘ β = fun q => max 0 (min 1 q.2) from
      funext hθ]
    fun_prop
  have hθD : ∀ y ∈ Kᶜ ∩ Dᶜ, θ y = 1 := by
    rintro y ⟨hyK, hyD⟩
    by_cases hy : y ∈ range β
    · obtain ⟨⟨w, s⟩, rfl⟩ := hy
      have hs : 1 < s := not_le.1 fun h => hyK (hKdef ▸ ⟨(w, s),
        ⟨mem_univ _, (not_le.1 fun h' => hyD ((hmem w s).2 h')).le, h⟩, rfl⟩)
      rw [hθ, min_eq_left hs.le, max_eq_right zero_le_one]
    · exact hθ' y hy
  -- the map to the circle that winds once across the band
  have hexpK : ∀ y ∈ Kᶜ, Circle.exp (2 * Real.pi * θ y) = 1 := by
    intro y hyK
    by_cases hy : y ∈ range β
    · obtain ⟨⟨w, s⟩, rfl⟩ := hy
      rcases le_or_gt s 0 with hs | hs
      · rw [hθ, max_eq_left (min_le_iff.2 (Or.inr hs)), mul_zero, Circle.exp_zero]
      · rw [hθD _ ⟨hyK, fun h => hs.not_ge ((hmem w s).1 h)⟩, mul_one, Circle.exp_two_pi]
    · rw [hθ' y hy, mul_one, Circle.exp_two_pi]
  have hg : Continuous fun y => Circle.exp (2 * Real.pi * θ y) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ range β
    · obtain ⟨p, rfl⟩ := hy
      exact Circle.exp.continuous.continuousAt.comp ((hθband p).const_mul _)
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (hKr h)] with v hv
      exact (hexpK v hv).symm
  have hgD : ∀ y ∈ D, Circle.exp (2 * Real.pi * θ y) = 1 := by
    intro y hy
    by_cases hyr : y ∈ range β
    · obtain ⟨⟨w, s⟩, rfl⟩ := hyr
      rw [hθ, max_eq_left (min_le_iff.2 (Or.inr ((hmem w s).1 hy))), mul_zero, Circle.exp_zero]
    · rw [hθ' y hyr, mul_one, Circle.exp_two_pi]
  let g : C(X, ULift.{u} Circle) := ⟨fun y => ⟨_⟩, continuous_uliftUp.comp hg⟩
  obtain ⟨h, hh⟩ := Canon.exists_circleLift_of_loops ⟨_, hg⟩ fun y q => Quotient.sound
    ((hkill g ⟨1⟩ (fun v hv => ULift.ext _ _ (hgD v (hCD hv))) y q).map
      ⟨ULift.down, continuous_uliftDown⟩)
  -- the logarithm is constant on `D`
  have hconst : ∀ y ∈ D, ∀ y' ∈ D, h y = h y' := fun y hy y' hy' =>
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hD h.continuous.continuousOn
      (continuousOn_const (c := h y'))
      (fun v hv => ((hh v).trans (hgD v hv)).trans ((hh y').trans (hgD y' hy')).symm) hy' rfl hy
  -- the connected set with the segment that joins it to `D` inside the band
  obtain ⟨T, hTdef⟩ : ∃ T : Set X, T = S ∪ (fun s => β (z, s)) '' Ioc 0 t := ⟨_, rfl⟩
  have hT : IsPreconnected T := hTdef ▸ hS.union (β (z, t)) hz ⟨t, right_mem_Ioc.2 ht, rfl⟩
    (isPreconnected_Ioc.image _ (hβ.continuous.comp (by fun_prop)).continuousOn)
  have hTD : T ⊆ Dᶜ := hTdef ▸ union_subset (fun y hy hD' => Set.disjoint_left.1 hSD hy hD')
    (image_subset_iff.2 fun s hs hD' => hs.1.not_ge ((hmem z s).1 hD'))
  have hzT : β (z, t) ∈ T := hTdef ▸ Or.inl hz
  have hθT : ContinuousOn θ T := fun y hy => by
    by_cases hyr : y ∈ range β
    · obtain ⟨p, rfl⟩ := hyr
      exact (hθband p).continuousWithinAt
    · refine ((continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ (hθ' y hyr))
      filter_upwards [inter_mem_nhdsWithin T (hK.isOpen_compl.mem_nhds fun h => hyr (hKr h))]
        with v hv
      exact hθD v ⟨hv.2, hTD hv.1⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = h (β (z, t)) - 2 * Real.pi * θ (β (z, t)) := ⟨_, rfl⟩
  have hlog : EqOn h (fun y => 2 * Real.pi * θ y + k) T := by
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hT h.continuous.continuousOn
      ((continuousOn_const.mul hθT).add continuousOn_const) (fun v _ => ?_) hzT
      (by rw [hk]; ring)
    simp only [Function.comp_apply, hh, ContinuousMap.coe_mk, Circle.exp_add, hk, Circle.exp_sub,
      div_self', mul_one]
  -- the segment shows that `k` is the value on `D`
  have h0 : h (β (z, 0)) = k := by
    have hlim : Tendsto (fun s => h (β (z, s))) (𝓝[>] 0) (𝓝 (h (β (z, 0)))) :=
      ((h.continuous.comp (hβ.continuous.comp (by fun_prop))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hlim' : Tendsto (fun s : ℝ => 2 * Real.pi * max 0 (min 1 s) + k) (𝓝[>] 0) (𝓝 k) :=
      (Continuous.tendsto' (by fun_prop) 0 k (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (hlim'.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact ((hlog (hTdef ▸ Or.inr ⟨s, hs, rfl⟩)).trans
      (by simp only [hθ])).symm
  -- near the limit point it is one turn more
  have hfar : h x = 2 * Real.pi + k := by
    have hxc : x ∈ closure (Kᶜ ∩ S) :=
      hK.isOpen_compl.inter_closure ⟨fun hxK => hx (hKr hxK), hxS⟩
    refine closure_minimal (t := {y | h y = 2 * Real.pi + k}) ?_
      (isClosed_eq h.continuous continuous_const) hxc
    rintro y ⟨hyK, hyS⟩
    have hyT : y ∈ T := hTdef ▸ Or.inl hyS
    simp only [mem_ofPred_eq, hlog hyT, hθD y ⟨hyK, hTD hyT⟩, mul_one]
  have := hconst x hxD _ ((hmem z 0).2 le_rfl)
  rw [hfar, h0] at this
  exact Real.two_pi_pos.ne' (by linarith)

end HomologyTheories

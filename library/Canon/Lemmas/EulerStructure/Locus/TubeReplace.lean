/-
A continuous map replaced inside the solid tori of a tube.
-/
import Canon.Lemmas.Knot.TubeTopology

/-!
# Replacing a map inside a tube

A map which is continuous on a set `A` can be replaced on the solid tori of radius `R` of a tube
by maps given in the coordinates of the tube, periodic along the components, as soon as the old
and the new values agree on the tori of radius `R`.

## Main results

* `Knot.Tube.isClosed_image_closedBall`: the solid tori of any radius are closed.
* `Knot.Tube.exists_replace`: the replaced map.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- The solid tori of radius `R` form a compact set. -/
theorem isCompact_iUnion_image_closedBall (T : Tube L) (R : ℝ) :
    IsCompact (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R)) := by
  have e : ∀ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R) =
      T i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) R) := fun i => by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨t', ht', k, rfl⟩ : ∃ t' ∈ Icc (0 : ℝ) (2 * Real.pi),
        ∃ k : ℤ, t = t' + k * (2 * Real.pi) :=
      ⟨t - (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi), by
        have h := Real.two_pi_pos
        have h1 := Int.floor_le (t / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
        rw [le_div_iff₀ h] at h1
        rw [div_lt_iff₀ h] at h2
        constructor <;> linarith, ⌊t / (2 * Real.pi)⌋, by ring⟩
    exact ⟨(t', w), ⟨ht', hw⟩, (T.apply_add_int_mul i t' k w).symm⟩
  simp only [e]
  exact isCompact_iUnion fun i =>
    (isCompact_Icc.prod (isCompact_closedBall 0 R)).image (T.continuous i)

/-- The solid tori of radius `R` form a closed set. -/
theorem isClosed_iUnion_image_closedBall [T2Space M] (T : Tube L) (R : ℝ) :
    IsClosed (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R)) :=
  (T.isCompact_iUnion_image_closedBall R).isClosed

/-- **A map replaced inside the solid tori of radius `R`.** -/
theorem exists_replace [T2Space M] (T : Tube L) (R : ℝ) {Y : Type*} [TopologicalSpace Y]
    {A : Set M} {f : M → Y} (hf : ContinuousOn f A) (g : Fin n → ℝ × ℂ → Y)
    (hg : ∀ i, ContinuousOn (g i) {p | T i p ∈ A ∧ ‖p.2‖ ≤ R})
    (hper : ∀ i t z, g i (t + 2 * Real.pi, z) = g i (t, z))
    (hmatch : ∀ i p, ‖p.2‖ = R → T i p ∈ A → g i p = f (T i p)) :
    ∃ f' : M → Y, ContinuousOn f' A ∧ (∀ i p, ‖p.2‖ ≤ R → f' (T i p) = g i p) ∧
      ∀ x, (∀ i p, ‖p.2‖ ≤ R → T i p ≠ x) → f' x = f x := by
  classical
  -- the new map in the coordinates of the tube
  let G : Fin n → ℝ × ℂ → Y := fun i p => if ‖p.2‖ ≤ R then g i p else f (T i p)
  have hGper : ∀ i (t : ℝ) (k : ℤ) (z : ℂ), G i (t + k * (2 * Real.pi), z) = G i (t, z) := by
    intro i t k z
    have h1 : g i (t + k * (2 * Real.pi), z) = g i (t, z) :=
      Function.Periodic.int_mul (f := fun t => g i (t, z)) (fun s => hper i s z) k t
    simp only [G, h1, T.apply_add_int_mul]
  let f' : M → Y := fun x =>
    if h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = x then G h.choose.1 h.choose.2 else f x
  have hf' : ∀ i p, f' (T i p) = G i p := by
    intro i p
    have h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = T i p := ⟨(i, p), rfl⟩
    simp only [f', dif_pos h]
    obtain ⟨e, hw, k, hk⟩ := T.apply_eq_iff.1 h.choose_spec
    rw [e, show h.choose.2 = (p.1 + k * (2 * Real.pi), p.2) from Prod.ext (by linarith) hw, hGper]
  refine ⟨f', ?_, fun i p hp => (hf' i p).trans (if_pos hp), fun x hx => ?_⟩
  · intro x hxA
    by_cases hx : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = x
    · obtain ⟨⟨i, p⟩, rfl⟩ := hx
      -- in the coordinates the new map is continuous
      have hG : ContinuousWithinAt (G i) (T i ⁻¹' A) p := by
        refine (ContinuousOn.if (fun q hq => ?_) ?_ ?_) p hxA
        · have := frontier_le_subset_eq (f := fun q : ℝ × ℂ => ‖q.2‖) (g := fun _ => R)
            (by fun_prop) continuous_const hq.2
          exact hmatch i q this hq.1
        · refine (hg i).mono fun q hq => ⟨hq.1, ?_⟩
          exact (isClosed_le (by fun_prop) continuous_const).closure_subset hq.2
        · exact (hf.comp (T.continuous i).continuousOn fun q hq => hq).mono fun q hq => hq.1
      show Tendsto f' (𝓝[A] (T i p)) (𝓝 (f' (T i p)))
      rw [hf']
      have hle : 𝓝[A] (T i p) ≤ Filter.map (T i) (𝓝[T i ⁻¹' A] p) := by
        rw [nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull]
        exact inf_le_inf_right _ ((T.isOpenMap i).nhds_le p)
      refine Tendsto.mono_left ?_ hle
      rw [tendsto_map'_iff]
      exact hG.tendsto.congr fun q => (hf' i q).symm
    · -- off the tube nothing changes nearby
      have hxR : x ∈ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) R))ᶜ := fun h => by
        obtain ⟨i, p, -, e⟩ := mem_iUnion.1 h
        exact hx ⟨(i, p), e⟩
      refine ((hf x hxA).congr_of_eventuallyEq ?_ (dif_neg hx))
      filter_upwards [nhdsWithin_le_nhds
        ((T.isClosed_iUnion_image_closedBall R).isOpen_compl.mem_nhds hxR)] with y hy
      by_cases h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = y
      · obtain ⟨⟨i, p⟩, rfl⟩ := h
        refine (hf' i p).trans (if_neg fun hp => hy ?_)
        exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩
      · exact dif_neg h
  · by_cases h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = x
    · obtain ⟨⟨i, p⟩, rfl⟩ := h
      exact (hf' i p).trans (if_neg fun hp => hx i p hp rfl)
    · exact dif_neg h

end Knot.Tube

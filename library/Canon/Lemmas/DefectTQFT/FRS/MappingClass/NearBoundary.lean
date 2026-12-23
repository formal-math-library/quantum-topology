/-
Homotopies of a surface changed near boundary points so as to fix the boundary there.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryPush
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-!
# Homotopies near the boundary

Let a homotopy of a manifold with boundary start at the identity, keep the boundary and fix some
boundary points, and let its end fix the boundary near them.  Then it can be changed near these
points, with both ends kept, so that all of it fixes the boundary near them.

## Main results

* `Manifold.exists_homotopy_eq_self_near_boundary`.
-/

open Set Function Filter DiscEmbedding
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]

/-- The case of one boundary point. -/
theorem exists_homotopy_eq_self_near_point {F : unitInterval × S → S} (hF : Continuous F)
    (h0 : ∀ x, F (0, x) = x) (hb : ∀ t, ∀ x ∈ (𝓡∂ n).boundary S, F (t, x) ∈ (𝓡∂ n).boundary S)
    {p : S} (hFp : ∀ t, F (t, p) = p)
    (h1 : ∀ᶠ x in 𝓝 p, x ∈ (𝓡∂ n).boundary S → F (1, x) = x) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ F' : unitInterval × S → S, Continuous F' ∧ (∀ x, F' (0, x) = x) ∧
      (∀ x, F' (1, x) = F (1, x)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ n).boundary S, F' (t, x) ∈ (𝓡∂ n).boundary S) ∧
      (∀ᶠ x in 𝓝 p, x ∈ (𝓡∂ n).boundary S → ∀ t, F' (t, x) = x) ∧
      ∀ t x, F' (t, x) = F (t, x) ∨ x ∈ U ∧ F' (t, x) ∈ U := by
  classical
  set e := extChartAt (𝓡∂ n) p with he
  set c := e p with hc
  -- a small half ball in the chart
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ w ∈ Metric.ball c δ ∩ range (𝓡∂ n),
      w ∈ e.target ∧ e.symm w ∈ U := by
    have h2 : ∀ᶠ w in 𝓝[range (𝓡∂ n)] c, w ∈ e.target ∧ e.symm w ∈ U := by
      refine (eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin p)).and ?_
      rw [← nhdsWithin_extChartAt_target_eq]
      refine ((continuousOn_extChartAt_symm (I := 𝓡∂ n) p) _ (mem_extChartAt_target p)).eventually_mem
        ?_
      rwa [extChartAt_to_inv]
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 h2
    exact ⟨δ, hδ, fun w hw => h hw⟩
  have hconv : Convex ℝ (Metric.ball c δ ∩ range (𝓡∂ n)) :=
    (convex_ball c δ).inter (𝓡∂ n).convex_range
  have hsrc : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ e y ∈ Metric.ball c δ :=
    (eventually_mem_set.2 (extChartAt_source_mem_nhds p)).and
      ((continuousAt_extChartAt p).eventually_mem (Metric.ball_mem_nhds _ hδ))
  have hrange : ∀ y, e y ∈ range (𝓡∂ n) := fun y => mem_range_self _
  -- a small neighbourhood of the point
  obtain ⟨V, hV, hVo, hpV⟩ : ∃ V : Set S, (∀ x ∈ V, x ∈ U ∧ (x ∈ e.source ∧ e x ∈ Metric.ball c δ) ∧
      (x ∈ (𝓡∂ n).boundary S → F (1, x) = x) ∧
      ∀ t, F (t, x) ∈ e.source ∧ e (F (t, x)) ∈ Metric.ball c δ) ∧ IsOpen V ∧ p ∈ V := by
    refine eventually_nhds_iff.1 ((eventually_mem_set.2 hU).and (hsrc.and (h1.and ?_)))
    have h2 : ∀ᶠ x in 𝓝 p, ∀ t ∈ (univ : Set unitInterval),
        F (t, x) ∈ e.source ∧ e (F (t, x)) ∈ Metric.ball c δ := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have h3 : Tendsto (fun z : S × unitInterval => F (z.2, z.1)) (𝓝 (p, t)) (𝓝 p) :=
        (hF.comp (continuous_snd.prodMk continuous_fst)).tendsto' _ _ (hFp t)
      exact h3.eventually hsrc
    exact h2.mono fun x hx t => hx t (mem_univ t)
  obtain ⟨C, hCp, hC, hCV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hpV)
  obtain ⟨C', hCp', hC', hCC⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hCp)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := C)).isClosed_compl hC' (disjoint_compl_left_iff_subset.2 hCC)
  -- the weight of the point itself
  let θ : unitInterval × S → ℝ := fun z => χ z.2 * ((1 - (z.1 : ℝ)) / ((1 - (z.1 : ℝ)) + e z.2 0))
  have hnn : ∀ y, 0 ≤ e y 0 := fun y => by
    have h2 := hrange y
    rwa [range_modelWithCornersEuclideanHalfSpace] at h2
  have hθ : ∀ z, θ z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h2 : 0 ≤ 1 - (z.1 : ℝ) := sub_nonneg.2 z.1.2.2
    have h3 := hnn z.2
    exact ⟨mul_nonneg (hχI _).1 (div_nonneg h2 (add_nonneg h2 h3)), mul_le_one₀ (hχI _).2
      (div_nonneg h2 (add_nonneg h2 h3)) (div_le_one_of_le₀ (by linarith) (add_nonneg h2 h3))⟩
  let u : unitInterval × S → EuclideanSpace ℝ (Fin n) := fun z =>
    e (F z) + θ z • (e z.2 - e (F z))
  have hu : ∀ z : unitInterval × S, z.2 ∈ V → u z ∈ Metric.ball c δ ∩ range (𝓡∂ n) := by
    rintro ⟨t, x⟩ hx
    have h2 := hconv ⟨((hV x hx).2.2.2 t).2, hrange _⟩ ⟨(hV x hx).2.1.2, hrange _⟩
      (sub_nonneg.2 (hθ (t, x)).2) (hθ (t, x)).1 (by ring)
    convert h2 using 1
    simp only [u]
    module
  have huc : ContinuousOn u (univ ×ˢ V) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    have hx : x ∈ V := hx
    have h2 : ContinuousAt (fun z : unitInterval × S => e (F z)) (t, x) :=
      (continuousAt_extChartAt' (by rw [← he]; exact ((hV x hx).2.2.2 t).1)).comp hF.continuousAt
    have h3 : ContinuousAt (fun z : unitInterval × S => e z.2) (t, x) :=
      ContinuousAt.comp (g := e) (continuousAt_extChartAt' (by rw [← he]; exact (hV x hx).2.1.1))
        continuousAt_snd
    refine (h2.add ?_).continuousWithinAt
    by_cases h4 : (1 - (t : ℝ)) + e x 0 = 0
    · have h5 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      have h6 := hnn x
      obtain rfl : t = 1 := Subtype.ext (by
        rw [Set.Icc.coe_one]
        linarith)
      have h7 : F (1, x) = x := (hV x hx).2.2.1
        ((mem_boundary_iff_extChartAt_eq_zero (hV x hx).2.1.1).2 (by rw [← he]; linarith))
      have h8 : Tendsto (fun z : unitInterval × S => e z.2 - e (F z)) (𝓝 (1, x)) (𝓝 0) := by
        have h9 : Tendsto (fun z : unitInterval × S => e z.2 - e (F z)) (𝓝 (1, x))
            (𝓝 (e x - e (F (1, x)))) := (h3.sub h2).tendsto
        rwa [h7, sub_self] at h9
      show Tendsto (fun z => θ z • (e z.2 - e (F z))) (𝓝 (1, x)) (𝓝 (θ (1, x) • (e x - e (F (1, x)))))
      rw [h7, sub_self, smul_zero]
      refine squeeze_zero_norm (fun z => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h8)
      rw [norm_smul, Real.norm_of_nonneg (hθ z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ z).2
    · have h5 : ContinuousAt (fun z : unitInterval × S => 1 - (z.1 : ℝ)) (t, x) := by fun_prop
      have h6 : ContinuousAt (fun z : unitInterval × S => e z.2 0) (t, x) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.continuousAt.comp h3
      exact ((χ.continuous.comp continuous_snd).continuousAt.mul (h5.div (h5.add h6) h4)).smul
        (h3.sub h2)
  -- the new homotopy
  let F' : unitInterval × S → S := fun z => if z.2 ∈ V then e.symm (u z) else F z
  have hon : ∀ t, ∀ x ∈ V, F' (t, x) = e.symm (u (t, x)) := fun t x hx => if_pos hx
  have hoff : ∀ t, ∀ x ∉ interior C, F' (t, x) = F (t, x) := fun t x hx => by
    by_cases hxV : x ∈ V
    · rw [hon t x hxV]
      have h2 : u (t, x) = e (F (t, x)) := by
        simp only [u, θ]
        rw [show χ x = 0 from hχ0 hx, zero_mul, zero_smul, add_zero]
      rw [h2, e.left_inv ((hV x hxV).2.2.2 t).1]
    · exact if_neg hxV
  refine ⟨F', ?_, fun x => ?_, fun x => ?_, fun t x hx => ?_, ?_, fun t x => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : x ∈ C
    · have hVn : univ ×ˢ V ∈ 𝓝 (t, x) := (isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hCV hx⟩
      refine ContinuousAt.congr (f := fun z => e.symm (u z)) ?_
        (eventually_of_mem hVn fun z hz => (hon z.1 z.2 hz.2).symm)
      exact ((continuousOn_extChartAt_symm p).comp huc fun z hz =>
        (hball _ (hu z hz.2)).1).continuousAt hVn
    · refine hF.continuousAt.congr ?_
      have h2 : univ ×ˢ Cᶜ ∈ 𝓝 (t, x) := (isOpen_univ.prod hC.isOpen_compl).mem_nhds
        ⟨mem_univ _, hx⟩
      exact eventually_of_mem h2 fun z hz => (hoff z.1 z.2 fun h => hz.2 (interior_subset h)).symm
  · by_cases hx : x ∈ V
    · rw [hon 0 x hx]
      have h2 : u (0, x) = e x := by
        simp only [u]
        rw [h0, sub_self, smul_zero, add_zero]
      rw [h2, e.left_inv (hV x hx).2.1.1]
    · rw [hoff 0 x fun h => hx (hCV (interior_subset h)), h0]
  · by_cases hx : x ∈ V
    · rw [hon 1 x hx]
      have h2 : u (1, x) = e (F (1, x)) := by
        simp only [u, θ]
        rw [Set.Icc.coe_one, sub_self, zero_div, mul_zero, zero_smul, add_zero]
      rw [h2, e.left_inv ((hV x hx).2.2.2 1).1]
    · exact hoff 1 x fun h => hx (hCV (interior_subset h))
  · by_cases hxV : x ∈ V
    · rw [hon t x hxV]
      have h2 := (hball _ (hu (t, x) hxV)).1
      rw [mem_boundary_iff_extChartAt_eq_zero (x := p) (e.map_target h2), ← he, e.right_inv h2]
      have h3 := (mem_boundary_iff_extChartAt_eq_zero (hV x hxV).2.1.1).1 hx
      have h4 := (mem_boundary_iff_extChartAt_eq_zero ((hV x hxV).2.2.2 t).1).1 (hb t x hx)
      rw [← he] at h3 h4
      simp [u, h3, h4]
    · rw [hoff t x fun h => hxV (hCV (interior_subset h))]
      exact hb t x hx
  · filter_upwards [hCp'] with x hx hxb t
    have hxV : x ∈ V := hCV (interior_subset (hCC hx))
    rw [hon t x hxV]
    have h3 := (mem_boundary_iff_extChartAt_eq_zero (hV x hxV).2.1.1).1 hxb
    rw [← he] at h3
    have h2 : u (t, x) = e x := by
      by_cases ht : t = 1
      · subst ht
        simp only [u]
        rw [(hV x hxV).2.2.1 hxb, sub_self, smul_zero, add_zero]
      · have h4 : 1 - (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext (by
          rw [Set.Icc.coe_one]
          linarith))
        simp only [u, θ]
        rw [show χ x = 1 from hχ1 hx, h3, add_zero, div_self h4, mul_one, one_smul, add_sub_cancel]
    rw [h2, e.left_inv (hV x hxV).2.1.1]
  · by_cases hxV : x ∈ V
    · refine Or.inr ⟨(hV x hxV).1, ?_⟩
      rw [hon t x hxV]
      exact (hball _ (hu (t, x) hxV)).2
    · exact Or.inl (hoff t x fun h => hxV (hCV (interior_subset h)))

/-- **A homotopy can be changed so as to fix the boundary near points** which it fixes, when its
end fixes the boundary near them. -/
theorem exists_homotopy_eq_self_near_boundary {F : unitInterval × S → S} (hF : Continuous F)
    (h0 : ∀ x, F (0, x) = x) (hb : ∀ t, ∀ x ∈ (𝓡∂ n).boundary S, F (t, x) ∈ (𝓡∂ n).boundary S)
    {ι : Type*} [Finite ι] {p : ι → S} (hFp : ∀ i t, F (t, p i) = p i)
    (h1 : ∀ i, ∀ᶠ x in 𝓝 (p i), x ∈ (𝓡∂ n).boundary S → F (1, x) = x) {U : ι → Set S}
    (hU : ∀ i, IsOpen (U i)) (hpU : ∀ i, p i ∈ U i) (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ F' : unitInterval × S → S, Continuous F' ∧ (∀ x, F' (0, x) = x) ∧
      (∀ x, F' (1, x) = F (1, x)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ n).boundary S, F' (t, x) ∈ (𝓡∂ n).boundary S) ∧
      (∀ i, ∀ᶠ x in 𝓝 (p i), x ∈ (𝓡∂ n).boundary S → ∀ t, F' (t, x) = x) ∧
      ∀ t x, F' (t, x) = F (t, x) ∨ ∃ i, x ∈ U i ∧ F' (t, x) ∈ U i := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ F' : unitInterval × S → S, Continuous F' ∧ (∀ x, F' (0, x) = x) ∧
      (∀ x, F' (1, x) = F (1, x)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ n).boundary S, F' (t, x) ∈ (𝓡∂ n).boundary S) ∧
      (∀ i ∈ s, ∀ᶠ x in 𝓝 (p i), x ∈ (𝓡∂ n).boundary S → ∀ t, F' (t, x) = x) ∧
      ∀ t x, F' (t, x) = F (t, x) ∨ ∃ i ∈ s, x ∈ U i ∧ F' (t, x) ∈ U i by
    obtain ⟨F', hc, h0', h1', hb', hfix, hor⟩ := h Finset.univ
    exact ⟨F', hc, h0', h1', hb', fun i => hfix i (Finset.mem_univ i), fun t x =>
      (hor t x).imp_right fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨F, hF, h0, fun _ => rfl, hb, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ _ => Or.inl rfl⟩
  | insert a s ha ih =>
    obtain ⟨F', hc, h0', h1', hb', hfix, hor⟩ := ih
    have hoff : ∀ i ∉ s, ∀ x ∈ U i, ∀ t, F' (t, x) = F (t, x) := fun i hi x hx t =>
      (hor t x).resolve_right fun ⟨j, hj, hxj, _⟩ =>
        disjoint_left.1 (hd fun h : i = j => hi (h ▸ hj)) hx hxj
    obtain ⟨G, hGc, hG0, hG1, hGb, hGa, hGor⟩ := exists_homotopy_eq_self_near_point hc h0' hb'
      (p := p a) (fun t => (hoff a ha _ (hpU a) t).trans (hFp a t))
      ((h1 a).mono fun x hx hxb => (h1' x).trans (hx hxb)) ((hU a).mem_nhds (hpU a))
    refine ⟨G, hGc, hG0, fun x => (hG1 x).trans (h1' x), hGb, fun i hi => ?_, fun t x => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact hGa
      · filter_upwards [hfix i hi', (hU i).mem_nhds (hpU i)] with x hx hxU hxb t
        refine ((hGor t x).resolve_right fun h => ?_).trans (hx hxb t)
        exact disjoint_left.1 (hd fun h : i = a => ha (h ▸ hi')) hxU h.1
    · rcases hGor t x with h | h
      · rw [h]
        exact (hor t x).imp_right fun ⟨i, hi, h'⟩ => ⟨i, Finset.mem_insert_of_mem hi, h'⟩
      · exact Or.inr ⟨a, Finset.mem_insert_self a s, h⟩

end Manifold

end

import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedCoordinates
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.LowerBound

/-!
# The differentials of the largest smoothed coordinates

Where some of the smoothed barycentric coordinates of a `C¹` triangulation are the largest ones,
their differentials are affinely independent.  So the strata of the dual are smooth submanifolds.

## Main results

* `TriangulationB.IsSmoothedAt.le_coordinates`: the barycentric coordinates are large where the
  smoothed ones are the largest ones.
* `TriangulationB.IsSmoothed.affineIndependent_mfderiv`: the differentials are independent.
-/

open Set Filter Topology AbstractSimplicialComplex
open DefectTQFT (coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M}
  {ε : ℝ} {l : M → Fin T.numVertices → ℝ} {x : M}

/-- One of the coordinates of a point is not small. -/
theorem exists_le_coordinates (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1) (x : M) :
    ∃ v, 4 * ε ≤ coordinates T x v := by
  obtain ⟨s, hs, hxs⟩ := exists_coordinates_mem (T := T) x
  by_contra! h4
  have h5 : ∑ v ∈ s, coordinates T x v = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hxs.2 v hv).trans hxs.1.2
  have h6 := Finset.sum_lt_sum_of_nonempty (T.nonempty_of_mem s hs) fun v _ => h4 v
  rw [h5, Finset.sum_const, nsmul_eq_mul, mul_comm] at h6
  exact h6.not_ge (hTε s hs)

/-- Where a smoothed coordinate is the largest one, the barycentric coordinate is not small. -/
theorem IsSmoothedAt.le_coordinates (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1)
    (h : T.IsSmoothedAt ε l x) {v : Fin T.numVertices} (hv : ∀ w, l x w ≤ l x v) :
    ε ≤ coordinates T x v := by
  obtain ⟨w, hw⟩ := exists_le_coordinates hTε x
  have hd : ∀ u, |l x u - coordinates T x u| < ε := fun u =>
    (norm_le_pi_norm (l x - coordinates T x) u).trans_lt h.norm_sub_lt
  have hε : 0 < ε := (abs_nonneg _).trans_lt (hd v)
  linarith [(abs_lt.1 (hd v)).2, (abs_lt.1 (hd w)).1, hv w]

variable [ChartedSpace H M]

/-- **The differentials of the largest smoothed coordinates are affinely independent.** -/
theorem IsSmoothed.affineIndependent_mfderiv [IsManifold I 1 M] (hT : T.IsOfClass I 1)
    (hε : 0 < ε) (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1) (h : T.IsSmoothed I ε l)
    (x : M) :
    AffineIndependent ℝ (P := E →L[ℝ] ℝ) fun v : {v // ∀ w, l x w ≤ l x v} =>
      mfderiv I 𝓘(ℝ, ℝ) (fun y => l y v) x := by
  classical
  refine (affineIndependent_iff (V := E →L[ℝ] ℝ)).2 fun s w hw hsum => ?_
  let c : Fin T.numVertices → ℝ := fun v =>
    if hv : ∀ u, l x u ≤ l x v then if ⟨v, hv⟩ ∈ s then w ⟨v, hv⟩ else 0 else 0
  have hcs : ∀ v ∈ s, c v = w v := fun v hv => (dif_pos v.2).trans (if_pos hv)
  have hc0 : ∀ v, v ∉ s.map (Function.Embedding.subtype _) → c v = 0 := fun v hv => by
    by_cases h1 : ∀ u, l x u ≤ l x v
    · exact (dif_pos h1).trans (if_neg fun h2 => hv (Finset.mem_map_of_mem _ h2))
    · exact dif_neg h1
  have hsumc : ∀ f : Fin T.numVertices → ℝ, ∑ v, c v * f v = ∑ v ∈ s, w v * f v := fun f => by
    rw [← Finset.sum_subset (Finset.subset_univ (s.map (Function.Embedding.subtype _)))
      fun v _ hv => by rw [hc0 v hv, zero_mul], Finset.sum_map]
    exact Finset.sum_congr rfl fun v hv => by rw [← hcs v hv]; rfl
  have hcε : ∀ v, c v ≠ 0 → ε ≤ coordinates T x v := fun v hv => by
    by_cases h1 : ∀ u, l x u ≤ l x v
    · exact (h.isSmoothedAt x).le_coordinates hTε h1
    · exact absurd (dif_neg h1) hv
  have hcx : ∀ v, coordinates T x v = 0 → c v = 0 := fun v hv => by
    by_contra h1
    exact absurd (hcε v h1) (by rw [hv]; exact not_le.2 hε)
  have hcsum : ∑ v, c v = 0 := by simpa [hw] using hsumc fun _ => 1
  suffices hc : c = 0 from fun v hv => by rw [← hcs v hv, hc, Pi.zero_apply]
  by_contra hc
  obtain ⟨γ, hγ⟩ := exists_curve hcx hcsum
  -- the curve has a velocity
  obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le (h := extChartAt I x)
    (contMDiffAt_extChartAt (n := 1))
  have hd := hasDerivAt_of_forall_eventually hL hcx hγ
  have hγ0 := eq_of_eventually_coordinates hγ
  let D : Fin T.numVertices → E →L[ℝ] ℝ := fun v => mfderiv I 𝓘(ℝ, ℝ) (fun y => l y v) x
  have hsumD : ∑ v ∈ s, w v • D v = 0 := hsum
  have hlv : ∀ v, HasDerivAt (fun a => l (γ a) v) (D v (L c)) 0 := fun v => by
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => l y v) x :=
      ((contDiff_apply ℝ ℝ v).contMDiff.comp h.contMDiff).mdifferentiable (by simp) x
    have h2 : HasFDerivWithinAt ((fun y => l y v) ∘ (extChartAt I x).symm)
        (D v) (range I) (extChartAt I x (γ 0)) := by
      rw [hγ0]
      exact h1.hasMFDerivAt.2
    refine (h2.comp_hasDerivAt (0 : ℝ) hd (Eventually.of_forall fun a =>
      mem_range_self (f := I) (chartAt H x (γ a)))).congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_of_eventually_coordinates hγ).eventually
      (extChartAt_source_mem_nhds (I := I) x)] with a ha
    simp only [Function.comp_apply, (extChartAt I x).left_inv ha]
  have hpos := (h.isSmoothedAt x).deriv_pos c hc hcsum hcε γ hγ
  rw [(HasDerivAt.fun_sum fun v _ => (hlv v).const_mul (c v)).deriv,
    hsumc fun v => D v (L c)] at hpos
  refine hpos.ne' ?_
  simpa using congrArg (fun A : E →L[ℝ] ℝ => A (L c)) hsumD

end TriangulationB

/-
Segments of a triangulation in a compatible smooth structure.
-/
import Canon.Topology.PiecewiseLinear.Smoothing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Segments of a triangulation that is compatible with a smooth structure

Let a finite triangulation of a smooth manifold be compatible with the smooth structure. The
homeomorphism from the polyhedron need not be smooth, but every straight segment of the polyhedron
goes to a path that has a velocity at its starting point, and this velocity is not zero.

## Main results

* `ComplementaryLemmas.exists_hasDerivWithinAt_of_isCompatibleSmoothing`: the image of a segment starts
  with a nonzero velocity.
* `ComplementaryLemmas.not_isCompatibleSmoothing_of_hasDerivWithinAt_zero`: a smooth structure for which
  some segment starts with velocity zero is not compatible with the triangulation.
-/

open Set Filter Topology Geometry Geometry.SimplicialComplex
open scoped Manifold ContDiff

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A segment in the union of finitely many simplices has a piece at its starting point that lies
in one of them. -/
theorem exists_segment_mem_convexHull {R : SimplicialComplex ℝ E} (hR : R.faces.Finite) {x v : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ R.space) :
    ∃ r ∈ R.faces, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 δ, x + t • v ∈ convexHull ℝ (r : Set E) := by
  have hn : ∀ n : ℕ, (1 / (n + 1 : ℝ)) ∈ Ioc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
  choose r hr using fun n : ℕ => mem_space_iff.1 (h _ (Ioc_subset_Icc_self (hn n)))
  have : Finite R.faces := hR
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber fun n => (⟨r n, (hr n).1⟩ : R.faces)
  rw [Set.infinite_coe_iff] at hs
  have hmem : ∀ n ∈ (fun n => (⟨r n, (hr n).1⟩ : R.faces)) ⁻¹' {s},
      x + (1 / (n + 1 : ℝ)) • v ∈ convexHull ℝ (s.1 : Set E) := fun n hn' => by
    have h1 : r n = s.1 := congrArg Subtype.val (show (⟨r n, (hr n).1⟩ : R.faces) = s from hn')
    exact h1 ▸ (hr n).2
  obtain ⟨n, hn'⟩ := hs.nonempty
  have h0 : x ∈ convexHull ℝ (s.1 : Set E) := by
    refine (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed.mem_of_frequently_of_tendsto
      (f := fun n : ℕ => x + (1 / (n + 1 : ℝ)) • v) (b := atTop) ?_ ?_
    · exact (Nat.frequently_atTop_iff_infinite.2 hs).mono hmem
    · simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v).const_add x
  refine ⟨s.1, s.2, _, hn n, fun t ht => ?_⟩
  have h1 := (convex_convexHull ℝ (s.1 : Set E)).add_smul_mem h0 (hmem n hn')
    (t := t / (1 / (n + 1 : ℝ))) ⟨div_nonneg ht.1 (hn n).1.le, div_le_one_of_le₀ ht.2 (hn n).1.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ (hn n).1.ne'] at h1

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If a finite triangulation is compatible with a smooth structure, then every straight segment
of its polyhedron goes to a path whose expression in a chart has a nonzero derivative at the
starting point. -/
theorem exists_hasDerivWithinAt_of_isCompatibleSmoothing {I : ModelWithCorners ℝ G H}
    {T : SpaceTriangulation M E} (hT : T.IsCompatibleSmoothing I) (hfin : T.complex.faces.Finite)
    {x v : E} (hv : v ≠ 0) (γ : ℝ → T.complex.Polyhedron)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = x + t • v) :
    ∃ w ≠ 0, HasDerivWithinAt (fun t => extChartAt I (T.homeo (γ 0)) (T.homeo (γ t))) w
      (Icc 0 1) 0 := by
  obtain ⟨F, _, _, S, hS, ⟨R, hR, hR1, hR2, hR3⟩, -⟩ := hT
  have hRfin : R.faces.Finite := by
    refine (hfin.biUnion hR2).subset fun s hs => ?_
    obtain ⟨t, ht, a, ha⟩ := hR1 s hs
    refine mem_biUnion ht ⟨hs, fun y hy => ?_⟩
    have h1 := ha ⟨y, R.convexHull_subset_space hs hy⟩ hy
    rw [← h1.1] at h1
    exact h1.2
  obtain ⟨r, hr, δ, hδ, hseg⟩ := exists_segment_mem_convexHull hRfin (x := x) (v := v)
    fun t ht => by rw [hR, ← hγ t ht]; exact (γ t).2
  obtain ⟨s, hs, a, ha⟩ := hR3 r hr
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hδ.2
  -- The points of the segment, seen in the smooth triangulation.
  set y : ℝ → S.complex.Polyhedron := fun t => S.homeo.symm (T.homeo (γ t)) with hy
  have hya : ∀ t ∈ Icc 0 δ, (y t).1 = a x + t • a.linear v ∧
      (y t).1 ∈ convexHull ℝ (s : Set F) := fun t ht => by
    have h1 : (γ t).1 ∈ convexHull ℝ (r : Set E) := hγ t (hsub ht) ▸ hseg t ht
    obtain ⟨h2, h3⟩ := ha ⟨(γ t).1, R.convexHull_subset_space hr h1⟩ h1
    have h4 : (y t).1 = a (γ t).1 := h2
    refine ⟨?_, h4 ▸ h3⟩
    rw [h4, hγ t (hsub ht), add_comm x, ← vadd_eq_add, a.map_vadd, vadd_eq_add, map_smul, add_comm]
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.1.le⟩
  have h0a : (y 0).1 = a x := by simpa using (hya 0 h0).1
  have hδa := hya δ ⟨hδ.1.le, le_rfl⟩
  have hw : a.linear v ≠ 0 := fun hw => by
    have h1 : y δ = y 0 := Subtype.ext (by rw [hδa.1, hw, smul_zero, add_zero, h0a])
    have h2 : γ δ = γ 0 := T.homeo.injective (S.homeo.symm.injective h1)
    have h3 := congrArg Subtype.val h2
    rw [hγ δ ⟨hδ.1.le, hδ.2⟩, hγ 0 ⟨le_rfl, zero_le_one⟩, zero_smul, add_right_inj] at h3
    exact (smul_ne_zero hδ.1.ne' hv) h3
  have hspan : a.linear v ∈ vectorSpan ℝ (s : Set F) := by
    have h1 := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (convexHull_subset_affineSpan _ hδa.2) (convexHull_subset_affineSpan _ (hya 0 h0).2)
    rw [hδa.1, h0a, vsub_eq_sub, add_sub_cancel_left] at h1
    exact (Submodule.smul_mem_iff _ hδ.1.ne').1 h1
  obtain ⟨g, U, hU, hg, heq, hinj⟩ := hS s hs (y 0) (hya 0 h0).2
  refine ⟨fderiv ℝ g (y 0).1 (a.linear v), fun h => hw (hinj _ hspan h), ?_⟩
  have hline : HasDerivAt (fun t : ℝ => (y 0).1 + t • a.linear v) (a.linear v) 0 := by
    have h := HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ)) (a.linear v)
    rw [one_smul] at h
    exact HasDerivAt.const_add _ h
  have hgd : HasFDerivAt g (fderiv ℝ g (y 0).1) ((y 0).1 + (0 : ℝ) • a.linear v) := by
    simpa using ((hg.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivWithinAt (fun t : ℝ => g ((y 0).1 + t • a.linear v))
      (fderiv ℝ g (y 0).1 (a.linear v)) (Icc 0 δ) 0 :=
    (hgd.comp_hasDerivAt (0 : ℝ) hline).hasDerivWithinAt
  have hnear : ∀ᶠ t : ℝ in 𝓝[Icc 0 δ] 0, (y 0).1 + t • a.linear v ∈ U :=
    nhdsWithin_le_nhds (hline.continuousAt.preimage_mem_nhds (by simpa using hU))
  have hval : ∀ t ∈ Icc 0 δ, (y 0).1 + t • a.linear v ∈ U →
      extChartAt I (T.homeo (γ 0)) (T.homeo (γ t)) = g ((y 0).1 + t • a.linear v) := by
    intro t ht htU
    have h2 : (y t).1 = (y 0).1 + t • a.linear v := by rw [(hya t ht).1, h0a]
    have h3 := (heq (y t) ⟨h2 ▸ htU, (hya t ht).2⟩).2
    rw [← h2, h3]
    simp [hy]
  have h2 : HasDerivWithinAt (fun t => extChartAt I (T.homeo (γ 0)) (T.homeo (γ t)))
      (fderiv ℝ g (y 0).1 (a.linear v)) (Icc 0 δ) 0 := by
    refine h1.congr_of_eventuallyEq ?_ (hval 0 h0 (by simpa using mem_of_mem_nhds hU))
    filter_upwards [hnear, self_mem_nhdsWithin] with t htU ht using hval t ht htU
  refine h2.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio δ, isOpen_Iio, hδ.1, fun t ht => ⟨ht.2.1, ht.1.le⟩⟩

/-- A smooth structure is not compatible with a finite triangulation if the homeomorphism takes
some straight segment of the polyhedron to a path that starts with velocity zero. -/
theorem not_isCompatibleSmoothing_of_hasDerivWithinAt_zero {I : ModelWithCorners ℝ G H}
    {T : SpaceTriangulation M E} (hfin : T.complex.faces.Finite) {x v : E} (hv : v ≠ 0)
    (γ : ℝ → T.complex.Polyhedron) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = x + t • v)
    (h : HasDerivWithinAt (fun t => extChartAt I (T.homeo (γ 0)) (T.homeo (γ t))) 0
      (Icc 0 1) 0) : ¬ T.IsCompatibleSmoothing I := fun hT => by
  obtain ⟨w, hw, hd⟩ := exists_hasDerivWithinAt_of_isCompatibleSmoothing hT hfin hv γ hγ
  exact hw ((uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hd h)

end ComplementaryLemmas

/-
Two regular equations of the boundary of a manifold differ by a positive smooth factor.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.InteriorInfinite
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.ExtendFrom

/-!
# The ratio of two regular equations of the boundary

On a manifold `M` modelled on a half-space, let `h` and `h'` be smooth nonnegative functions which
vanish exactly on the boundary and whose differentials do not vanish there.  Then `h' = r * h` for
a positive smooth function `r`; the same holds on an open set of `M`.  In a chart at a boundary
point this is Hadamard's lemma up to the boundary: `h` is the first coordinate times a smooth
positive function.

## Main results

* `Manifold.HalfSpace.exists_eq_coord_mul`: division by the first coordinate on a half-ball.
* `Manifold.HalfSpace.exists_contMDiffOn_pos_eq_mul`: the positive smooth ratio on an open set.
* `Manifold.HalfSpace.exists_contMDiff_pos_eq_mul`: the positive smooth ratio.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n]

/-- A function that is smooth up to the boundary on a half-ball and vanishes on its flat side is
the first coordinate times a smooth function, whose value at the centre is the normal
derivative. -/
theorem exists_eq_coord_mul {p : EuclideanSpace ℝ (Fin n)} (hp : p 0 = 0) {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiffOn ℝ ∞ H ({y | 0 ≤ y 0} ∩ ball p ε))
    (hzero : ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} ∩ ball p ε, y 0 = 0 → H y = 0) :
    ∃ G : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ G ({y | 0 ≤ y 0} ∩ ball p ε) ∧
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} ∩ ball p ε, H y = y 0 * G y := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y 0} ∩ ball p ε with hKdef
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with he
  have he0 : e 0 = 1 := by simp [he]
  have hKc : Convex ℝ K := by
    refine Convex.inter ?_ (convex_ball p ε)
    exact convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap.isLinear 0
  have hKi : (interior K).Nonempty := by
    refine ⟨p + (ε / 2) • e, mem_interior.2
      ⟨{y | 0 < y 0} ∩ ball p ε, fun y hy => ⟨le_of_lt (show 0 < y 0 from hy.1), hy.2⟩,
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter isOpen_ball,
        ?_, ?_⟩⟩
    · show 0 < (p + (ε / 2) • e) 0
      simp [hp, he0, hε]
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, PiLp.norm_single,
        norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hKc hKi
  -- the projection on the flat side stays in the half-ball
  have hproj : ∀ y ∈ K, y - y 0 • e ∈ K := fun y hy => by
    refine ⟨show 0 ≤ (y - y 0 • e) 0 by simp [he0], ?_⟩
    refine lt_of_le_of_lt ?_ (mem_ball.1 hy.2)
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rcases eq_or_ne i 0 with rfl | hi
    · simp [he0, hp, sq_nonneg]
    · simp [he, hi]
  have hline : ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, y - y 0 • e + s • (y 0 • e) ∈ K := fun y hy s hs => by
    have h := hKc (hproj y hy) hy (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    convert h using 1
    module
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ H K) K := hH.fderivWithin hKu (by simp)
  refine ⟨fun y => ∫ s in (0 : ℝ)..1, fderivWithin ℝ H K (y - y 0 • e + s • (y 0 • e)) e, ?_, ?_⟩
  · refine contDiffOn_intervalIntegral_of_convex hKc hKu
      (ψ := fun y s => fderivWithin ℝ H K (y - y 0 • e + s • (y 0 • e)) e) ?_
    have h2 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        z.1 - z.1 0 • e + z.2 • (z.1 0 • e) := by
      have h0 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin n) × ℝ => z.1 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.comp contDiff_fst
      exact (contDiff_fst.sub (h0.smul contDiff_const)).add
        (contDiff_snd.smul (h0.smul contDiff_const))
    exact (hD.comp h2.contDiffOn fun z hz => hline z.1 hz.1 z.2 hz.2).clm_apply contDiffOn_const
  · intro y hy
    have hcs : ContinuousOn (fun s : ℝ => y - y 0 • e + s • (y 0 • e)) (Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ => H (y - y 0 • e + s • (y 0 • e)))
          (y 0 * fderivWithin ℝ H K (y - y 0 • e + s • (y 0 • e)) e) (Ioi s) s := by
      intro s hs
      have h1 : HasDerivAt (fun s : ℝ => y - y 0 • e + s • (y 0 • e)) (y 0 • e) s := by
        simpa using ((hasDerivAt_id s).smul_const (y 0 • e)).const_add (y - y 0 • e)
      have h2 : HasFDerivWithinAt H (fderivWithin ℝ H K (y - y 0 • e + s • (y 0 • e))) K
          (y - y 0 • e + s • (y 0 • e)) :=
        ((hH.differentiableOn (by simp)) _
          (hline y hy s (Ioo_subset_Icc_self hs))).hasFDerivWithinAt
      have h3 := h2.comp_hasDerivWithinAt s (h1.hasDerivWithinAt (s := Icc (0 : ℝ) 1))
        fun t ht => hline y hy t ht
      rw [map_smul, smul_eq_mul] at h3
      exact ((h3.mono Ioo_subset_Icc_self).hasDerivAt
        (isOpen_Ioo.mem_nhds hs)).hasDerivWithinAt
    have hint : ContinuousOn
        (fun s : ℝ => y 0 * fderivWithin ℝ H K (y - y 0 • e + s • (y 0 • e)) e) (Icc 0 1) :=
      continuousOn_const.mul
        ((hD.continuousOn.comp hcs (hline y hy)).clm_apply continuousOn_const)
    have h4 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
      (hH.continuousOn.comp hcs (hline y hy)) hderiv
      (hint.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_const_mul] at h4
    simpa [hzero _ (hproj y hy) (by simp [he0])] using h4.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

/-- Near a boundary point a regular equation of the boundary on a neighbourhood is, in the chart,
the first coordinate times a positive smooth function on a half-ball. -/
theorem exists_halfBall_eq_coord_mul_of_mem_nhds {x : M} (hx : (𝓡∂ n).IsBoundaryPoint x)
    {V : Set M} (hV : V ∈ 𝓝 x) {h : M → ℝ}
    (hs : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h V) (hnn : ∀ y ∈ V, 0 ≤ h y)
    (hzero : ∀ y ∈ V, (𝓡∂ n).IsBoundaryPoint y → h y = 0)
    (hreg : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ G : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ G ({y | 0 ≤ y 0} ∩ ball (extChartAt (𝓡∂ n) x x) ε) ∧
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} ∩ ball (extChartAt (𝓡∂ n) x x) ε,
        y ∈ (extChartAt (𝓡∂ n) x).target ∧ (extChartAt (𝓡∂ n) x).symm y ∈ V ∧ 0 < G y ∧
          h ((extChartAt (𝓡∂ n) x).symm y) = y 0 * G y := by
  set φ := extChartAt (𝓡∂ n) x with hφ
  have hp : φ x 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hx
  obtain ⟨ε, hε, hεt⟩ := mem_nhdsWithin_iff.1 (inter_mem
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) x)
    (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds hV)))
  set K : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y 0} ∩ ball (φ x) ε with hKdef
  have hKt' : K ⊆ φ.target ∩ φ.symm ⁻¹' V := fun y hy => hεt ⟨hy.2, by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hy.1⟩
  have hKt : K ⊆ φ.target := fun y hy => (hKt' hy).1
  have hH : ContDiffOn ℝ ∞ (h ∘ φ.symm) K := contMDiffOn_iff_contDiffOn.1
    (hs.comp ((contMDiffOn_extChartAt_symm x).mono hKt) fun y hy => (hKt' hy).2)
  obtain ⟨G, hG, hHG⟩ := exists_eq_coord_mul hp hε hH fun y hy hy0 => by
    refine hzero _ (hKt' hy).2 ((isBoundaryPoint_iff_extChartAt_apply_zero (x := x) ?_).2 ?_)
    · rw [← extChartAt_source (𝓡∂ n)]
      exact φ.map_target (hKt hy)
    · rw [← hφ, φ.right_inv (hKt hy), hy0]
  have hxK : φ x ∈ K := ⟨hp.ge, mem_ball_self hε⟩
  have hG0 : G (φ x) ≠ 0 := by
    intro hG0
    refine hreg ?_
    rw [MDifferentiableAt.mfderiv ((hs.contMDiffAt hV).mdifferentiableAt (by simp))]
    show fderivWithin ℝ (h ∘ φ.symm) (range (𝓡∂ n)) (φ x) = 0
    rw [← fderivWithin_inter (t := ball (φ x) ε) (ball_mem_nhds _ hε),
      range_modelWithCornersEuclideanHalfSpace]
    change fderivWithin ℝ (h ∘ φ.symm) K (φ x) = 0
    have hd : UniqueDiffWithinAt ℝ K (φ x) := by
      have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ n) ∩ ball (φ x) ε) (φ x) :=
        ((𝓡∂ n).uniqueDiffWithinAt_image).inter (ball_mem_nhds _ hε)
      rwa [range_modelWithCornersEuclideanHalfSpace] at hu
    have hprod := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.hasFDerivWithinAt
      (s := K) (x := φ x)).mul ((hG.differentiableOn (by simp)) _ hxK).hasFDerivWithinAt
    rw [(HasFDerivWithinAt.congr hprod (f₁ := h ∘ φ.symm) (fun y hy => hHG y hy) (hHG _ hxK)).fderivWithin hd]
    simp [hG0, hp]
  have hGpos : 0 < G (φ x) := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (Ne.symm hG0)
    obtain ⟨δ, hδ, hδG⟩ := mem_nhdsWithin_iff.1
      ((hG.continuousOn _ hxK).eventually_lt_const hlt)
    set t : ℝ := min δ ε / 2 with ht
    have htpos : 0 < t := by positivity
    set y : EuclideanSpace ℝ (Fin n) := φ x + t • EuclideanSpace.single 0 1 with hy
    have hy0 : y 0 = t := by simp [hy, hp]
    have hd : dist y (φ x) = t := by
      rw [dist_eq_norm, hy, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_pos htpos]
    have hyK : y ∈ K := ⟨(hy0 ▸ htpos.le : 0 ≤ y 0), by
      rw [mem_ball, hd, ht]
      linarith [min_le_right δ ε]⟩
    have hneg : G y < 0 := hδG ⟨by
      rw [mem_ball, hd, ht]
      linarith [min_le_left δ ε], hyK⟩
    have := hnn (φ.symm y) (hKt' hyK).2
    rw [show h (φ.symm y) = y 0 * G y from hHG y hyK, hy0] at this
    exact (mul_neg_of_pos_of_neg htpos hneg).not_ge this
  obtain ⟨δ, hδ, hδG⟩ := mem_nhdsWithin_iff.1
    ((hG.continuousOn _ hxK).eventually_const_lt hGpos)
  have hmono : {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} ∩ ball (φ x) (min δ ε) ⊆ K :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_right δ ε))
  exact ⟨min δ ε, lt_min hδ hε, G, hG.mono hmono, fun y hy =>
    ⟨hKt (hmono hy), (hKt' (hmono hy)).2, hδG ⟨ball_subset_ball (min_le_left δ ε) hy.2, hmono hy⟩,
      hHG y (hmono hy)⟩⟩

/-- Near a boundary point a regular equation of the boundary is, in the chart, the first
coordinate times a positive smooth function on a half-ball. -/
theorem exists_halfBall_eq_coord_mul {x : M} (hx : (𝓡∂ n).IsBoundaryPoint x) {h : M → ℝ}
    (hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, (𝓡∂ n).IsBoundaryPoint y → h y = 0)
    (hreg : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ G : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ G ({y | 0 ≤ y 0} ∩ ball (extChartAt (𝓡∂ n) x x) ε) ∧
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} ∩ ball (extChartAt (𝓡∂ n) x x) ε,
        y ∈ (extChartAt (𝓡∂ n) x).target ∧ 0 < G y ∧
          h ((extChartAt (𝓡∂ n) x).symm y) = y 0 * G y := by
  obtain ⟨ε, hε, G, hG, hGy⟩ := exists_halfBall_eq_coord_mul_of_mem_nhds hx univ_mem hs.contMDiffOn
    (fun y _ => hnn y) (fun y _ => hzero y) hreg
  exact ⟨ε, hε, G, hG, fun y hy => ⟨(hGy y hy).1, (hGy y hy).2.2⟩⟩

/-- **The ratio of two regular equations of the boundary on an open set.**  Two functions which
are smooth and nonnegative on an open set and vanish there exactly on the boundary, with
differentials that do not vanish there, differ by a positive smooth factor. -/
theorem exists_contMDiffOn_pos_eq_mul {V : Set M} (hV : IsOpen V) {h h' : M → ℝ}
    (hs : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h V) (hnn : ∀ y ∈ V, 0 ≤ h y)
    (hzero : ∀ y ∈ V, h y = 0 ↔ y ∈ (𝓡∂ n).boundary M)
    (hreg : ∀ y ∈ V, y ∈ (𝓡∂ n).boundary M → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hs' : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h' V) (hnn' : ∀ y ∈ V, 0 ≤ h' y)
    (hzero' : ∀ y ∈ V, h' y = 0 ↔ y ∈ (𝓡∂ n).boundary M)
    (hreg' : ∀ y ∈ V, y ∈ (𝓡∂ n).boundary M → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h' y ≠ 0) :
    ∃ r : M → ℝ, ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r V ∧
      ∀ y ∈ V, 0 < r y ∧ h' y = r y * h y := by
  have : IsManifold (𝓡∂ n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hne : ∀ y ∈ V, y ∈ (𝓡∂ n).interior M → h y ≠ 0 ∧ h' y ≠ 0 := fun y hy hi =>
    have hb : y ∉ (𝓡∂ n).boundary M := fun hb =>
      (Set.disjoint_left.1 (𝓡∂ n).disjoint_interior_boundary) hi hb
    ⟨fun h0 => hb ((hzero y hy).1 h0), fun h0 => hb ((hzero' y hy).1 h0)⟩
  have hloc : ∀ x ∈ V, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ V ∧ ∃ q : M → ℝ,
      ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ q O ∧ ∀ y ∈ O, 0 < q y ∧ h' y = q y * h y := by
    intro x hxV
    rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · refine ⟨V ∩ (𝓡∂ n).interior M,
        hV.inter ((𝓡∂ n).isOpen_interior (n := ∞) (by simp)), ⟨hxV, hx⟩, inter_subset_left,
        fun y => h' y / h y, fun y hy => ?_, fun y hy => ?_⟩
      · exact ((hs'.contMDiffAt (hV.mem_nhds hy.1)).div₀ (hs.contMDiffAt (hV.mem_nhds hy.1))
          (hne y hy.1 hy.2).1).contMDiffWithinAt
      · obtain ⟨h1, h2⟩ := hne y hy.1 hy.2
        exact ⟨div_pos (lt_of_le_of_ne (hnn' y hy.1) h2.symm)
          (lt_of_le_of_ne (hnn y hy.1) h1.symm), (div_mul_cancel₀ _ h1).symm⟩
    · obtain ⟨ε, hε, G, hG, hGy⟩ := exists_halfBall_eq_coord_mul_of_mem_nhds hx
        (hV.mem_nhds hxV) hs hnn (fun y hy => (hzero y hy).2) (hreg x hxV hx)
      obtain ⟨ε', hε', G', hG', hGy'⟩ := exists_halfBall_eq_coord_mul_of_mem_nhds hx
        (hV.mem_nhds hxV) hs' hnn' (fun y hy => (hzero' y hy).2) (hreg' x hxV hx)
      set φ := extChartAt (𝓡∂ n) x with hφ
      have hsub : ∀ δ ≥ min ε ε', {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} ∩
          ball (φ x) (min ε ε') ⊆ {y | 0 ≤ y 0} ∩ ball (φ x) δ := fun δ hδ =>
        inter_subset_inter_right _ (ball_subset_ball hδ)
      set O : Set M := φ.source ∩ φ ⁻¹' ball (φ x) (min ε ε') with hO
      have hOK : ∀ y ∈ O, φ y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} ∩
          ball (φ x) (min ε ε') := fun y hy => by
        refine ⟨?_, hy.2⟩
        have := extChartAt_target_subset_range (I := 𝓡∂ n) x (φ.map_source hy.1)
        rwa [range_modelWithCornersEuclideanHalfSpace] at this
      refine ⟨O, (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        isOpen_ball, ⟨mem_extChartAt_source x, mem_ball_self (lt_min hε hε')⟩, fun y hy => ?_,
        fun y => G' (φ y) / G (φ y), ?_, fun y hy => ?_⟩
      · have := (hGy _ (hsub _ (min_le_left _ _) (hOK y hy))).2.1
        rwa [φ.left_inv hy.1] at this
      · have hq : ContDiffOn ℝ ∞ (fun z => G' z / G z)
            ({y | 0 ≤ y 0} ∩ ball (φ x) (min ε ε')) :=
          (hG'.mono (hsub _ (min_le_right _ _))).div (hG.mono (hsub _ (min_le_left _ _)))
            fun z hz => (hGy z (hsub _ (min_le_left _ _) hz)).2.2.1.ne'
        exact hq.contMDiffOn.comp
          ((contMDiffOn_extChartAt (x := x)).mono fun y hy => by
            simpa [hφ] using hy.1) hOK
      · obtain ⟨-, -, hpos, heq⟩ := hGy _ (hsub _ (min_le_left _ _) (hOK y hy))
        obtain ⟨-, -, hpos', heq'⟩ := hGy' _ (hsub _ (min_le_right _ _) (hOK y hy))
        rw [φ.left_inv hy.1] at heq heq'
        refine ⟨div_pos hpos' hpos, ?_⟩
        rw [heq, heq']
        field_simp
  choose! O hO hxO hOV q hq hqy using hloc
  set r : M → ℝ := extendFrom (V ∩ (𝓡∂ n).interior M) (fun y => h' y / h y) with hr
  have hrq : ∀ x ∈ V, ∀ y ∈ O x, r y = q x y := by
    intro x hx y hy
    refine extendFrom_eq (hV.inter_closure
      ⟨hOV x hx hy, ((𝓡∂ n).dense_interior (M := M)) y⟩) ?_
    refine Tendsto.congr' ?_
      (((hq x hx).continuousOn.continuousAt ((hO x hx).mem_nhds hy)).tendsto.mono_left
        nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hO x hx).mem_nhds hy)]
      with z hz hzO
    rw [(hqy x hx z hzO).2, mul_div_cancel_right₀ _ (hne z hz.1 hz.2).1]
  refine ⟨r, fun x hx => ?_, fun x hx => ?_⟩
  · exact (((hq x hx).contMDiffAt ((hO x hx).mem_nhds (hxO x hx))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hO x hx).mem_nhds (hxO x hx)) (hrq x hx))).contMDiffWithinAt
  · rw [hrq x hx x (hxO x hx)]
    exact hqy x hx x (hxO x hx)

/-- **The ratio of two regular equations of the boundary.**  Two smooth nonnegative functions
which vanish exactly on the boundary, with differentials that do not vanish there, differ by a
positive smooth factor. -/
theorem exists_contMDiff_pos_eq_mul {h h' : M → ℝ}
    (hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, h y = 0 ↔ y ∈ (𝓡∂ n).boundary M)
    (hreg : ∀ y ∈ (𝓡∂ n).boundary M, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hs' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h') (hnn' : ∀ y, 0 ≤ h' y)
    (hzero' : ∀ y, h' y = 0 ↔ y ∈ (𝓡∂ n).boundary M)
    (hreg' : ∀ y ∈ (𝓡∂ n).boundary M, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h' y ≠ 0) :
    ∃ r : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ y, 0 < r y) ∧ ∀ y, h' y = r y * h y := by
  obtain ⟨r, hr, hry⟩ := exists_contMDiffOn_pos_eq_mul isOpen_univ hs.contMDiffOn
    (fun y _ => hnn y) (fun y _ => hzero y) (fun y _ => hreg y) hs'.contMDiffOn
    (fun y _ => hnn' y) (fun y _ => hzero' y) (fun y _ => hreg' y)
  exact ⟨r, contMDiffOn_univ.1 hr, fun y => (hry y trivial).1, fun y => (hry y trivial).2⟩

end Manifold.HalfSpace

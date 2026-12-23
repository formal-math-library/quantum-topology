/-
Near an interior point the coordinates of a triangulation are deformed to linear ones.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Height
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Independence
import Canon.Lemmas.Manifold.Largest.Transport
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# The coordinates near a point become linear

In a small ball around an interior point the lowered coordinates of a `C¹` triangulation are joined
by a deformation to those of a small linear star.

## Main results

* `TriangulationB.IsOfClass.eventually_isDeformation`: the deformation.
-/

open Set Filter Topology Manifold
open DefectTQFT (coordinates)
open DefectTQFT.Linear
open scoped ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {z : E}

/-- Lipschitz functions on a normed space, with norms. -/
theorem isLipschitzAt_iff_exists_norm_sub_le {G : Type*} [NormedAddCommGroup G] {f : E → G} :
    IsLipschitzAt 𝓘(ℝ, E) f z ↔
      ∃ C : ℝ, ∀ᶠ q : E × E in 𝓝 (z, z), ‖f q.1 - f q.2‖ ≤ C * ‖q.1 - q.2‖ := by
  simp only [IsLipschitzAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq]
  constructor
  · rintro ⟨C, s, hs, h⟩
    refine ⟨C, ?_⟩
    filter_upwards [prod_mem_nhds hs hs] with q hq
    have := h.dist_le_mul _ hq.1 _ hq.2
    rwa [dist_eq_norm, dist_eq_norm] at this
  · rintro ⟨C, h⟩
    rw [nhds_prod_eq] at h
    obtain ⟨s, hs, h⟩ :=
      (eventually_prod_self_iff (r := fun q q' => ‖f q - f q'‖ ≤ C * ‖q - q'‖)).1 h
    refine ⟨C.toNNReal, s, hs, LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (h q hq q' hq').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))

/-- A mixture of Lipschitz functions is Lipschitz. -/
theorem IsLipschitzAt.mix {A B : E → Fin N → ℝ} {τ : E → ℝ} {K : ℝ}
    (hA : IsLipschitzAt 𝓘(ℝ, E) A z) (hB : IsLipschitzAt 𝓘(ℝ, E) B z)
    (hτ : ∀ q, τ q ∈ Icc (0 : ℝ) 1) (hτK : ∀ q q', |τ q - τ q'| ≤ K * ‖q - q'‖) {D : ℝ}
    (hD : ∀ᶠ q in 𝓝 z, ‖B q - A q‖ ≤ D) :
    IsLipschitzAt 𝓘(ℝ, E) (fun q => (1 - τ q) • A q + τ q • B q) z := by
  rw [isLipschitzAt_iff_exists_norm_sub_le] at hA hB ⊢
  obtain ⟨C, hC⟩ := hA
  obtain ⟨C', hC'⟩ := hB
  refine ⟨C + C' + K * D, ?_⟩
  filter_upwards [hC, hC', (continuous_snd.tendsto (z, z)).eventually hD] with q h1 h2 h3
  have h4 : (1 - τ q.1) • A q.1 + τ q.1 • B q.1 - ((1 - τ q.2) • A q.2 + τ q.2 • B q.2) =
      (1 - τ q.1) • (A q.1 - A q.2) + τ q.1 • (B q.1 - B q.2) +
        (τ q.1 - τ q.2) • (B q.2 - A q.2) := by module
  rw [h4]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hτ q.1).1, abs_of_nonneg (sub_nonneg.2 (hτ q.1).2)]
  have h5 := mul_le_of_le_one_left (norm_nonneg (A q.1 - A q.2)) (sub_le_self 1 (hτ q.1).1)
  have h6 := mul_le_of_le_one_left (norm_nonneg (B q.1 - B q.2)) (hτ q.1).2
  have h7 := mul_le_mul (hτK q.1 q.2) h3 (norm_nonneg _) ((abs_nonneg _).trans (hτK q.1 q.2))
  linarith

end Manifold

namespace TriangulationB

/-- The height is the largest multiple of the coordinates of `x` below those of `y`. -/
theorem height_eq_share {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {N : ℕ}
    {e : Fin T.numVertices → Fin N} (he : Function.Injective e) (x y : M) :
    height T x y = share (T.coordinatesIn e x) (T.coordinatesIn e y) := by
  obtain ⟨i, hi, h⟩ := exists_height_mul_eq T x y
  exact (share_eq (fun i _ => (le_height_iff_coordinatesIn he).1 le_rfl i)
    ⟨e i, by simpa only [coordinatesIn_apply he] using ⟨hi, h.symm⟩⟩).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {x : M}

/-- Small copies of a ball lie in a given neighbourhood. -/
theorem eventually_forall_mem_ball (hx : I.IsInteriorPoint x) {W : Set M} (hW : W ∈ 𝓝 x) (R : ℝ) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q ∈ Metric.ball (0 : E) R,
      extChartAt I x x + d • q ∈ interior (extChartAt I x).target ∧
        (extChartAt I x).symm (extChartAt I x x + d • q) ∈ W := by
  have h1 : ∀ᶠ w in 𝓝 (extChartAt I x x), w ∈ interior (extChartAt I x).target ∧
      (extChartAt I x).symm w ∈ W := by
    refine (isOpen_interior.eventually_mem (I.isInteriorPoint_iff.1 hx)).and ?_
    have := continuousAt_extChartAt_symm (I := I) x
    rw [ContinuousAt, extChartAt_to_inv] at this
    exact this.eventually hW
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r / (|R| + 1) by positivity)] with d hd q hq
  refine h2 _ ?_
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd.1]
  rw [mem_ball_zero_iff] at hq
  have h3 := (lt_div_iff₀ (by positivity)).1 hd.2
  have h4 : ‖q‖ ≤ |R| + 1 := (hq.le.trans (le_abs_self R)).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left h4 hd.1.le).trans_lt h3

/-- The small copies are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_small [IsManifold I ∞ M] {d : ℝ} (hd : d ≠ 0) {q : E}
    (hq : extChartAt I x x + d • q ∈ interior (extChartAt I x).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (fun q => (extChartAt I x).symm (extChartAt I x x + d • q))
      q := by
  let D : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toFun := fun q => extChartAt I x x + d • q
      invFun := fun w => d⁻¹ • (w - extChartAt I x x)
      left_inv := fun q => by simp [smul_smul, hd]
      right_inv := fun w => by simp [smul_smul, hd]
      contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ fun q => extChartAt I x x + d • q).contMDiff
      contMDiff_invFun :=
        (by fun_prop : ContDiff ℝ ∞ fun w => d⁻¹ • (w - extChartAt I x x)).contMDiff }
  exact (D.isLocalDiffeomorph q).comp _ _ (isLocalDiffeomorphAt_extChartAt_symm x hq)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {T : TriangulationB M} {N N' : ℕ}

/-- **The coordinates near a point may be replaced by linear ones.**  In a small ball around `x` the
lowered coordinates are joined by a deformation to functions which in a small copy of the star, of
size `d`, are `d` times the coordinates of the linear star. So are their sums with given numbers
`f`. -/
theorem IsOfClass.eventually_isDeformation (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x)
    {e : Fin T.numVertices → Fin N} (he : Function.Injective e) {p : Fin N → E}
    {b : E → Fin N → ℝ} {ρ : E → ℝ} (h : IsStar p (T.coordinatesIn e x) b ρ)
    (hb : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖T.coordinatesIn e y - T.coordinatesIn e x -
      b (extChartAt I x y - extChartAt I x x)‖ ≤ ε * ‖extChartAt I x y - extChartAt I x x‖)
    (hp : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ c : Fin N → ℝ, ∑ i, c i = 0 →
        (∀ i, c i ≠ 0 → 0 < T.coordinatesIn e y i) → ∀ᶠ q : E × ℝ in 𝓝 (extChartAt I x y, 0),
          ‖T.coordinatesIn e ((extChartAt I x).symm (q.1 + q.2 • ∑ i, c i • p i)) -
            T.coordinatesIn e ((extChartAt I x).symm q.1) - q.2 • c‖ ≤ ε * ‖c‖ * |q.2|)
    (f : Fin N → Fin N') {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψI : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    {F : M → Fin N' → ℝ} (hF : ∀ y ∈ U, F y = merge f (T.coordinatesIn e y)) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), IsDeformation I U
      (fun y => F y - min (height T x y) (1 - d) • merge f (T.coordinatesIn e x)) fun y =>
        let z := d⁻¹ • (extChartAt I x y - extChartAt I x x)
        let χ := (extChartAt I x).source.indicator (fun _ => ψ z) y
        (1 - χ) • (F y - min (height T x y) (1 - d) • merge f (T.coordinatesIn e x)) +
          χ • d • merge f (b z + max 1 (ρ z) • T.coordinatesIn e x) := by
  set φ := extChartAt I x with hφ
  set a := T.coordinatesIn e x with ha
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψc hψ (by simp)
  obtain ⟨δ, hδ, hind⟩ := h.exists_isIndependentAt f K.2
  obtain ⟨R, hR, hψR⟩ := hψc.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨C, hC, hCx⟩ := hT.exists_norm_coordinates_sub_le x
  rw [nhds_prod_eq] at hCx
  obtain ⟨O, hO, hCO⟩ := (eventually_prod_self_iff (r := fun y y' =>
    ‖coordinates T y - coordinates T y'‖ ≤ C * ‖φ y - φ y'‖)).1 hCx
  obtain ⟨D, hD⟩ := exists_lipschitzWith_subShare (a := a) h.nonneg h.exists_pos
  have hW := ((hU.eventually_mem hxU).and (eventually_mem_set.2 hO)).and
    ((hb (δ / R) (by positivity)).and (hp δ hδ))
  filter_upwards [eventually_forall_mem_ball hx hW R, Ioc_mem_nhdsGT one_pos] with d hd hd01
  have hd0 : 0 < d := hd01.1
  set g : E → M := fun q => φ.symm (φ x + d • q) with hg
  have hφg : ∀ q ∈ Metric.ball (0 : E) R, φ (g q) = φ x + d • q := fun q hq =>
    φ.right_inv (interior_subset (hd q hq).1)
  have hgs : ∀ q ∈ Metric.ball (0 : E) R, g q ∈ φ.source := fun q hq =>
    φ.map_target (interior_subset (hd q hq).1)
  have hld : ∀ q ∈ Metric.ball (0 : E) R, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ g q := fun q hq =>
    isLocalDiffeomorphAt_small hd0.ne' (hd q hq).1
  set V : E → Fin N → ℝ := fun q => T.coordinatesIn e (g q) with hV
  set G : M → Fin N' → ℝ := fun y => F y - min (height T x y) (1 - d) • merge f a with hG
  have hGg : ∀ q ∈ Metric.ball (0 : E) R, G (g q) = merge f (subShare a (1 - d) (V q)) :=
      fun q hq => by
    have h1 : F (g q) = merge f (T.coordinatesIn e (g q)) := hF _ (hd q hq).2.1.1
    simp only [hG, hV, h1, height_eq_share he, subShare, ha, map_sub, map_smul]
  set G' : M → Fin N' → ℝ := fun y =>
    let z := d⁻¹ • (φ y - φ x)
    let χ := φ.source.indicator (fun _ => ψ z) y
    (1 - χ) • G y + χ • d • merge f (b z + max 1 (ρ z) • a) with hG'
  have hG'g : ∀ q ∈ Metric.ball (0 : E) R, G' (g q) = merge f
      ((1 - ψ q) • subShare a (1 - d) (V q) + ψ q • subShare a (1 - d) (a + d • b q)) :=
      fun q hq => by
    have h1 : d⁻¹ • (φ (g q) - φ x) = q := by
      rw [hφg q hq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hd0.ne', one_smul]
    simp only [hG', h1, indicator_of_mem (hgs q hq), hGg q hq, h.subShare_add hd0, map_add,
      map_smul]
  refine ⟨g '' tsupport ψ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hd q (hψR hq)).2.1.1
  · exact hψc.isCompact.image_of_continuousOn fun q hq =>
      (hld q (hψR hq)).contMDiffAt.continuousAt.continuousWithinAt
  · intro y hy
    by_cases hys : y ∈ φ.source
    · have h1 : ψ (d⁻¹ • (φ y - φ x)) = 0 := by
        by_contra h1
        refine hy ⟨_, subset_tsupport _ h1, ?_⟩
        simp only [hg, smul_smul, mul_inv_cancel₀ hd0.ne', one_smul, add_sub_cancel]
        exact φ.left_inv hys
      simp [hG', indicator_of_mem hys, h1]
    · simp [hG', indicator_of_notMem hys]
  · rintro _ ⟨z, hz, rfl⟩
    have hzR := hψR hz
    have hnear : ∀ᶠ q in 𝓝 z, q ∈ Metric.ball (0 : E) R := Metric.isOpen_ball.eventually_mem hzR
    have hψK : ∀ q q', |ψ q - ψ q'| ≤ K * ‖q - q'‖ := fun q q' => by
      rw [← Real.dist_eq, ← dist_eq_norm]
      exact hK.dist_le_mul q q'
    -- the functions are Lipschitz
    have hVL : IsLipschitzAt 𝓘(ℝ, E) V z := by
      refine isLipschitzAt_iff_exists_norm_sub_le.2 ⟨C * d, ?_⟩
      filter_upwards [prod_mem_nhds hnear hnear] with q hq
      refine (norm_coordinatesIn_sub_le he _ _).trans
        ((hCO _ (hd _ hq.1).2.1.2 _ (hd _ hq.2).2.1.2).trans_eq ?_)
      rw [hφg _ hq.1, hφg _ hq.2, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hd0, mul_assoc]
    have hVc : ContinuousAt V z :=
      (continuous_coordinatesIn he).continuousAt.comp (hld z hzR).contMDiffAt.continuousAt
    have hclose : ∀ᶠ q in 𝓝 z, ‖V q - (a + d • b q)‖ ≤ δ * d := hnear.mono fun q hq => by
      have h1 := (hd q hq).2.2.1
      rw [hφg q hq, add_sub_cancel_left, h.smul _ _ hd0.le, norm_smul, Real.norm_eq_abs,
        abs_of_pos hd0, sub_sub] at h1
      refine h1.trans ?_
      have h2 := (mem_ball_zero_iff.1 hq).le
      calc δ / R * (d * ‖q‖) ≤ δ / R * (d * R) := by gcongr
        _ = δ * d := by field_simp
    have hVp : ∀ c : Fin N → ℝ, ∑ i, c i = 0 → (∀ i, c i ≠ 0 → 0 < V z i) →
        ∀ᶠ q : E × ℝ in 𝓝 (z, 0), ‖V (q.1 + q.2 • ∑ i, c i • p i) - V q.1 - (q.2 * d) • c‖ ≤
          δ * (‖c‖ * (|q.2| * d)) := by
      intro c hc hpos
      have h1 : Tendsto (fun q : E × ℝ => (φ x + d • q.1, q.2 * d)) (𝓝 (z, 0))
          (𝓝 (φ (g z), 0)) := by
        have : Continuous fun q : E × ℝ => (φ x + d • q.1, q.2 * d) := by fun_prop
        simpa [hφg z hzR] using this.tendsto (z, (0 : ℝ))
      filter_upwards [h1.eventually ((hd z hzR).2.2.2 c hc hpos)] with q hq
      rw [abs_mul, abs_of_pos hd0, mul_assoc] at hq
      have h2 : φ x + d • (q.1 + q.2 • ∑ i, c i • p i) =
          φ x + d • q.1 + (q.2 * d) • ∑ i, c i • p i := by module
      simpa only [hV, hg, h2] using hq
    have hlow : ∀ {B : E → Fin N → ℝ}, IsLipschitzAt 𝓘(ℝ, E) B z →
        IsLipschitzAt 𝓘(ℝ, E) (fun q => subShare a (1 - d) (B q)) z := by
      rintro B ⟨C, s, hs, hC⟩
      exact ⟨_, s, hs, (hD _).comp_lipschitzOnWith hC⟩
    have hbL : IsLipschitzAt 𝓘(ℝ, E) (fun q => a + d • b q) z := by
      obtain ⟨C, hC⟩ := h.lipschitz
      refine isLipschitzAt_iff_exists_norm_sub_le.2 ⟨d * C, .of_forall fun q => ?_⟩
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd0,
        mul_assoc, ← dist_eq_norm, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hC.dist_le_mul _ _) hd0.le
    have hbound : ∀ᶠ q in 𝓝 z, ‖subShare a (1 - d) (a + d • b q) - subShare a (1 - d) (V q)‖ ≤
        D * (δ * d) := hclose.mono fun q hq => by
      rw [← dist_eq_norm]
      refine ((hD _).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ D.2)
      rwa [dist_comm, dist_eq_norm]
    -- mixtures with a part of the cut-off
    have hmix : ∀ s ∈ Icc (0 : ℝ) 1, IsLipschitzAt I ((1 - s) • G + s • G') (g z) ∧
        IsIndependentAt I ((1 - s) • G + s • G') (g z) := by
      intro s hs
      have hτ : ∀ q, s * ψ q ∈ Icc (0 : ℝ) 1 := fun q =>
        ⟨mul_nonneg hs.1 (hψI q).1, mul_le_one₀ hs.2 (hψI q).1 (hψI q).2⟩
      have hτK : ∀ q q', |s * ψ q - s * ψ q'| ≤ K * ‖q - q'‖ := fun q q' => by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hψK q q')
      have heq : ((1 - s) • G + s • G') ∘ g =ᶠ[𝓝 z] fun q => merge f ((1 - s * ψ q) •
          subShare a (1 - d) (V q) + (s * ψ q) • subShare a (1 - d) (a + d • b q)) :=
        hnear.mono fun q hq => by
          simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, hGg q hq, hG'g q hq, map_add,
            map_smul]
          module
      have hL := (merge f).lipschitz.isLipschitzAt_comp ((hlow hVL).mix (hlow hbL) hτ hτK hbound)
      exact ⟨(isLipschitzAt_comp_iff (hld z hzR)).1 (hL.congr heq.symm),
        isIndependentAt_of_comp one_pos (hld z hzR) hL (hind d V _ z hd0 hd01.2 hVc
          (coordinatesIn_nonneg he _) (sum_coordinatesIn he _) hτ hτK hclose hVp)
            (by rwa [one_smul])⟩
    refine ⟨?_, ?_, fun s hs => (hmix s hs).2⟩
    · simpa using (hmix 0 ⟨le_rfl, zero_le_one⟩).1
    · simpa using (hmix 1 ⟨zero_le_one, le_rfl⟩).1

end TriangulationB

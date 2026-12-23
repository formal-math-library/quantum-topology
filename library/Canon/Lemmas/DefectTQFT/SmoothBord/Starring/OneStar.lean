import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.ConeOfStar
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Linearize
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.SubHeight

/-!
# Starring one simplex

Let one of two `C¹` triangulations of a manifold arise from the other when a simplex, which is not
in the boundary, is starred at an inner point.  Then the coordinates of both are joined by
deformations and exchanges.  First the coordinates are lowered in the star of the simplex.  Then
they are made linear near the point, in a small copy of the star, where coordinates of linear
complexes remain to be compared.

## Main results

* `TriangulationB.eq_of_isStar`: the linear star after the starring.
* `TriangulationB.IsOfClass.areLinked_of_star`: the coordinates are joined.
-/

open Set Filter Topology Manifold
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {p : Fin N → E}
  {a : Fin N → ℝ} {b : E → Fin N → ℝ} {ρ : E → ℝ}

/-- The size of the star at `z` is the least multiple of the weights that makes all coordinates
nonnegative. -/
theorem IsStar.size_le_iff (h : IsStar p a b ρ) {z : E} {r : ℝ} :
    ρ z ≤ r ↔ ∀ i, 0 ≤ b z i + r * a i := by
  refine ⟨fun hr i => (h.add_nonneg z i).trans (by gcongr; exact h.nonneg i), fun hr => ?_⟩
  obtain ⟨i, hi, h0⟩ := h.exists_eq_zero z
  exact le_of_mul_le_mul_right (by linarith [hr i]) hi

/-- The star is bounded. -/
theorem IsStar.exists_norm_le (h : IsStar p a b ρ) : ∃ P > 0, ∀ z, ‖z‖ ≤ P * ρ z := by
  refine ⟨∑ i, ‖p i‖ + 1, by positivity, fun z => ?_⟩
  have h0 := h.size_nonneg z
  have h1 : ∀ i, |b z i| ≤ ρ z := fun i => by
    have h2 := Finset.single_le_sum (fun i _ => h.add_nonneg z i) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.sum_eq_zero, h.sum_eq_one, zero_add,
      mul_one] at h2
    have h3 := Finset.single_le_sum (fun i _ => h.nonneg i) (Finset.mem_univ i)
    rw [h.sum_eq_one] at h3
    exact abs_le.2 ⟨by linarith [h.add_nonneg z i, mul_le_of_le_one_right h0 h3],
      by linarith [mul_nonneg h0 (h.nonneg i)]⟩
  calc ‖z‖ = ‖∑ i, b z i • p i‖ := by rw [h.sum_apply_smul]
    _ ≤ ∑ i, ‖b z i • p i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ρ z * ‖p i‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h1 i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith

end DefectTQFT.Linear

namespace TriangulationB

open DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {T T' : TriangulationB M} {x y : M} {N : ℕ}
  {e : Fin T.numVertices → Fin N} {F : M → Fin N → ℝ} {p : Fin N → E} {b : E → Fin N → ℝ}
  {ρ : E → ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Near `x` the height is one minus the size of the star, up to small errors. -/
theorem eventually_abs_height_sub_le (he : Function.Injective e)
    (h : IsStar p (T.coordinatesIn e x) b ρ)
    (hb : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖T.coordinatesIn e y - T.coordinatesIn e x -
      b (extChartAt I x y - extChartAt I x x)‖ ≤ ε * ‖extChartAt I x y - extChartAt I x x‖)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x,
      |height T x y - (1 - ρ (extChartAt I x y - extChartAt I x x))| ≤
        ε * ‖extChartAt I x y - extChartAt I x x‖ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i, (coordinates T x i)⁻¹ ≤ C :=
    (finite_range fun i => (coordinates T x i)⁻¹).bddAbove.imp fun C hC i => hC ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := exists_coordinates_pos T x
  have hC0 : 0 < C := (inv_pos.2 hj).trans_le (hC j)
  filter_upwards [hb (ε / C) (by positivity)] with y hy
  set ζ := extChartAt I x y - extChartAt I x x
  have h1 : ∀ i, |coordinates T y i - coordinates T x i - b ζ (e i)| ≤ ε / C * ‖ζ‖ := fun i => by
    simpa [coordinatesIn_apply he] using (norm_le_pi_norm _ (e i)).trans hy
  have h2 : ∀ i, 0 < coordinates T x i → ε / C * ‖ζ‖ ≤ ε * ‖ζ‖ * coordinates T x i := fun i hi => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC0, mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hi).1 (hC i)
  refine abs_le.2 ⟨?_, ?_⟩
  · have h3 : 1 - ρ ζ - ε * ‖ζ‖ ≤ height T x y := le_height_iff.2 fun i => by
      rcases (coordinates_nonneg (T := T) x i).eq_or_lt' with h0 | h0
      · simpa [h0] using coordinates_nonneg y i
      · have h4 := h.add_nonneg ζ (e i)
        rw [coordinatesIn_apply he] at h4
        linarith [(abs_le.1 (h1 i)).1, h2 i h0]
    linarith
  · obtain ⟨i, hi, h3⟩ := h.exists_eq_zero ζ
    obtain ⟨i, rfl⟩ : i ∈ range e := by
      by_contra h0
      exact hi.ne' (coordinatesIn_eq_zero h0 x)
    rw [coordinatesIn_apply he] at hi h3
    refine le_of_mul_le_mul_right ?_ hi
    linarith [(abs_le.1 (h1 i)).2, h2 i hi, height_mul_le (T := T) (x := x) (y := y) i]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The linear star after a starring: the new vertex has the number `j`. -/
theorem eq_of_isStar (hx : I.IsInteriorPoint x) (he : Function.Injective e)
    (h : IsStar p (T.coordinatesIn e x) b ρ)
    (hb : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖T.coordinatesIn e y - T.coordinatesIn e x -
      b (extChartAt I x y - extChartAt I x x)‖ ≤ ε * ‖extChartAt I x y - extChartAt I x x‖)
    {e' : Fin T'.numVertices → Fin N} {p' : Fin N → E} {b' : E → Fin N → ℝ} {ρ' : E → ℝ}
    (h' : IsStar p' (T'.coordinatesIn e' x) b' ρ')
    (hb' : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖T'.coordinatesIn e' y - T'.coordinatesIn e' x -
      b' (extChartAt I x y - extChartAt I x x)‖ ≤ ε * ‖extChartAt I x y - extChartAt I x x‖)
    {j : Fin N} (hj : j ∉ range e) (hbj : ∀ z, b z j = 0)
    (hco : ∀ y, T'.coordinatesIn e' y = T.coordinatesIn e y - height T x y • T.coordinatesIn e x +
      height T x y • Pi.single j 1) (z : E) :
    b' z = b z + ρ z • (T.coordinatesIn e x - Pi.single j 1) ∧ ρ' z = ρ z := by
  have hx' : T'.coordinatesIn e' x = Pi.single j 1 := by rw [hco, height_self]; simp
  set a := T.coordinatesIn e x with ha
  have haj : a j = 0 := coordinatesIn_eq_zero hj x
  have hz : b' z = b z + ρ z • (a - Pi.single j 1) := by
    set w := a - Pi.single j 1 with hw
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    have hlim : Tendsto (fun ε : ℝ => ε * (‖z‖ * (2 + ‖w‖))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => ε * (‖z‖ * (2 + ‖w‖)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
    have ht : Tendsto (fun t : ℝ => extChartAt I x x + t • z) (𝓝[>] 0) (𝓝 (extChartAt I x x)) := by
      have : Continuous fun t : ℝ => extChartAt I x x + t • z := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hs : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
      simpa using (continuousAt_extChartAt_symm (I := I) x).tendsto
    obtain ⟨t, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ht0⟩ := ((((hs.comp ht).eventually ((hb ε hε).and
      (hb' ε hε))).and ((hs.comp ht).eventually (eventually_abs_height_sub_le he h hb hε))).and
      (ht (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)))).and
      self_mem_nhdsWithin |>.exists
    have ht0' : 0 < t := ht0
    simp only [Function.comp_apply] at h1 h2 h3
    set y := (extChartAt I x).symm (extChartAt I x x + t • z)
    have hy : extChartAt I x y - extChartAt I x x = t • z := by
      rw [(extChartAt I x).right_inv h4, add_sub_cancel_left]
    rw [hy] at h1 h2 h3
    rw [hx', h'.smul z t ht0'.le] at h2
    rw [h.smul z t ht0'.le] at h1
    rw [h.size_smul z ht0'.le] at h3
    have h5 : t • (b' z - (b z + ρ z • w)) = T.coordinatesIn e y - a - t • b z -
        (T'.coordinatesIn e' y - Pi.single j 1 - t • b' z) -
          (height T x y - (1 - t * ρ z)) • w := by
      rw [hco, hw]
      module
    have h6 : t * ‖b' z - (b z + ρ z • w)‖ ≤ t * (ε * (‖z‖ * (2 + ‖w‖))) := by
      rw [← norm_smul_of_nonneg ht0'.le, h5]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_smul_le _ _)).trans ?_)
      rw [Real.norm_eq_abs]
      rw [norm_smul_of_nonneg ht0'.le] at h1 h2 h3
      linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg w)]
    exact le_of_mul_le_mul_left h6 ht0'
  refine ⟨hz, eq_of_forall_ge_iff fun r => ?_⟩
  rw [h'.size_le_iff, hx', hz]
  refine ⟨fun h0 => ?_, fun hr i => ?_⟩
  · simpa [haj, hbj] using h0 j
  · rcases eq_or_ne i j with rfl | hi
    · simpa [haj, hbj] using hr
    · simpa [hi] using h.add_nonneg z i

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Outside small balls around `x` the height is at most `1 - d`. -/
theorem exists_forall_eventually_height_le (he : Function.Injective e)
    (h : IsStar p (T.coordinatesIn e x) b ρ)
    (hb : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖T.coordinatesIn e y - T.coordinatesIn e x -
      b (extChartAt I x y - extChartAt I x x)‖ ≤ ε * ‖extChartAt I x y - extChartAt I x x‖) :
    ∃ R > 0, (∀ z, R ≤ ‖z‖ → 1 < ρ z) ∧ ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ y,
      (y ∈ (extChartAt I x).source → d * R ≤ ‖extChartAt I x y - extChartAt I x x‖) →
        height T x y ≤ 1 - d := by
  have := T.compactSpace
  obtain ⟨P, hP, hPρ⟩ := h.exists_norm_le
  refine ⟨2 * P, by positivity, fun z hz => ?_, ?_⟩
  · have h1 := hz.trans (hPρ z)
    rw [mul_comm] at h1
    exact one_lt_two.trans_le (le_of_mul_le_mul_left h1 hP)
  · obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 ((eventually_abs_height_sub_le he h hb
      (ε := (2 * P)⁻¹) (by positivity)).and (extChartAt_source_mem_nhds (I := I) x))
    obtain ⟨m, hm, hmV⟩ : ∃ m < 1, ∀ y ∉ V, height T x y ≤ m := by
      rcases Vᶜ.eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, one_pos, fun y hy => absurd hy (by simp [compl_empty_iff.1 h0])⟩
      · obtain ⟨y₀, hy₀, hmax⟩ := hVo.isClosed_compl.isCompact.exists_isMaxOn h0
          (continuous_height T x).continuousOn
        exact ⟨_, height_lt_one (by rintro rfl; exact hy₀ hxV), fun y hy => hmax hy⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (sub_pos.2 hm))] with d (hd : 0 < d) (hdm : d < 1 - m) y hy
    by_cases hyV : y ∈ V
    · obtain ⟨h1, h2⟩ := hV hyV
      have h3 := hy h2
      have h4 := hPρ (extChartAt I x y - extChartAt I x x)
      set n := ‖extChartAt I x y - extChartAt I x x‖
      have h5 : (2 * P)⁻¹ * n ≥ d := by
        rw [ge_iff_le, le_inv_mul_iff₀ (by positivity)]
        linarith
      have h6 : ρ (extChartAt I x y - extChartAt I x x) ≥ 2 * ((2 * P)⁻¹ * n) := by
        rw [ge_iff_le, mul_inv]
        field_simp
        exact h4
      linarith [(abs_le.1 h1).2]
    · linarith [hmV y hyV]

/-- **One starring.**  The triangulation `T'` is `T` with the simplex that carries the interior
point `x` starred at `x`, or with a new number `j` of the vertex `x`.  Deformations and exchanges
join the coordinates of both. -/
theorem IsOfClass.areLinked_of_star (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I 1)
    (hx : I.IsInteriorPoint x) {e : Fin T.numVertices → Fin N} (he : Function.Injective e)
    {e' : Fin T'.numVertices → Fin N} (he' : Function.Injective e') {j : Fin N} (hj : j ∉ range e)
    (hco : ∀ y, T'.coordinatesIn e' y = T.coordinatesIn e y - height T x y • T.coordinatesIn e x +
      height T x y • Pi.single j 1) {U : Set M} (hU : IsOpen U)
    (hUI : U ⊆ I.interior M) (hxU : closure {y | 0 < height T x y} ⊆ U) {F : M → Fin N → ℝ}
    (hF : ∀ y ∈ U, F y = T.coordinatesIn e y) :
    AreLinked I U F fun y => F y - height T x y • T.coordinatesIn e x +
      height T x y • Pi.single j 1 := by
  classical
  have hxU' : x ∈ U := hxU (subset_closure (by simp [height_self]))
  obtain ⟨p, b, ρ, h, hbr, hb, hp⟩ := hT.exists_isStar hx he
  obtain ⟨p', b', ρ', h', -, hb', hp'⟩ := hT'.exists_isStar hx he'
  have hbj : ∀ z, b z j = 0 := fun z => hbr z j hj
  have hstar := eq_of_isStar hx he h hb h' hb' hj hbj hco
  have ha' : T'.coordinatesIn e' x = Pi.single j 1 := by rw [hco, height_self]; simp
  set a := T.coordinatesIn e x with ha
  have haj : a j = 0 := coordinatesIn_eq_zero hj x
  have hh : ∀ y, height T' x y = height T x y := fun y => by
    refine eq_of_forall_le_iff fun t => ?_
    rw [le_height_iff_coordinatesIn he', ha']
    refine ⟨fun h0 => ?_, fun ht i => ?_⟩
    · simpa [hco, haj, coordinatesIn_eq_zero hj] using h0 j
    · rcases eq_or_ne i j with rfl | hi
      · simpa [hco, haj, coordinatesIn_eq_zero hj] using ht
      · simpa [hi] using coordinatesIn_nonneg he' y i
  obtain ⟨R, hR, hRρ, hRh⟩ := exists_forall_eventually_height_le he h hb
  -- a function which is one in the ball of radius `R`
  let ψ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  have hψ₁ : ∀ z ∈ Metric.ball (0 : E) R, ψ z = 1 := fun z hz =>
    ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hρR : {z | ρ z ≤ 1} ⊆ Metric.ball (0 : E) R := fun z hz => by
    by_contra h0
    exact (hRρ z (by simpa using h0)).not_ge hz
  obtain ⟨F', hF'⟩ : ∃ F' : M → Fin N → ℝ, F' = fun y => F y - height T x y • a +
      height T x y • Pi.single j 1 := ⟨_, rfl⟩
  rw [← hF']
  have hF'U : ∀ y ∈ U, F' y = T'.coordinatesIn e' y := fun y hy => by rw [hF', hco, ← hF y hy]
  have hM := hT.eventually_isDeformation hx he h hb hp id ψ.contDiff ψ.hasCompactSupport
    (fun z => ⟨ψ.nonneg, ψ.le_one⟩) hU hxU' (F := F) (by simpa only [merge_id] using hF)
  have hM' := hT'.eventually_isDeformation hx he' h' hb' hp' id ψ.contDiff ψ.hasCompactSupport
    (fun z => ⟨ψ.nonneg, ψ.le_one⟩) hU hxU' (F := F') (by simpa only [merge_id] using hF'U)
  simp only [merge_id] at hM hM'
  obtain ⟨d, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hd⟩ := ((((hM.and hM').and hRh).and
    (eventually_forall_mem_ball hx (hU.mem_nhds hxU') R)).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hd1 : 1 - d ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hset : {y | 0 < height T' x y} = {y | 0 < height T x y} := by simp only [hh]
  -- the sums of the functions are positive
  have hpos : ∀ {T : TriangulationB M} {e : Fin T.numVertices → Fin N}, Function.Injective e →
      ∀ {p : Fin N → E} {b : E → Fin N → ℝ} {ρ : E → ℝ}, IsStar p (T.coordinatesIn e x) b ρ → ∀ y,
      0 < ∑ i, (T.coordinatesIn e y - min (height T x y) (1 - d) • T.coordinatesIn e x) i ∧
        ∀ χ ∈ Icc (0 : ℝ) 1, ∀ z, 0 < ∑ i, ((1 - χ) • (T.coordinatesIn e y -
          min (height T x y) (1 - d) • T.coordinatesIn e x) +
            χ • d • (b z + max 1 (ρ z) • T.coordinatesIn e x)) i := by
    intro T e he p b ρ h y
    have h5 : 0 < 1 - min (height T x y) (1 - d) := by
      linarith [min_le_right (height T x y) (1 - d), hd.1]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coordinatesIn he, h.sum_eq_zero, mul_one,
      zero_add]
    refine ⟨h5, fun χ hχ z => ?_⟩
    have h6 : 0 < d * max 1 (ρ z) := mul_pos hd.1 (lt_max_of_lt_left one_pos)
    rcases hχ.1.eq_or_lt with rfl | h7
    · linarith
    · nlinarith [mul_pos h7 h6, mul_nonneg (sub_nonneg.2 hχ.2) h5.le]
  have hχ : ∀ y, (extChartAt I x).source.indicator
      (fun _ => ψ (d⁻¹ • (extChartAt I x y - extChartAt I x x))) y ∈ Icc (0 : ℝ) 1 := fun y => by
    by_cases hy : y ∈ (extChartAt I x).source
    · rw [indicator_of_mem hy]
      exact ⟨ψ.nonneg, ψ.le_one⟩
    · rw [indicator_of_notMem hy]
      exact ⟨le_rfl, zero_le_one⟩
  refine (hT.areLinked_sub_height he hU hUI hxU hF hd1).trans ((h1.areLinked (fun y hy => ?_)
    fun y hy => ?_).trans (AreLinked.trans ?_ ((h2.areLinked (fun y hy => ?_)
    fun y hy => ?_).symm.trans (hT'.areLinked_sub_height he' hU hUI (hset ▸ hxU) hF'U hd1).symm)))
  · rw [hF y hy]
    exact (hpos he h y).1
  · simp only [hF y hy]
    exact (hpos he h y).2 _ (hχ y) _
  · -- the ball of radius `d * R` around `x`
    let g : E → M := fun z => (extChartAt I x).symm (extChartAt I x x + d • z)
    have hgs : ∀ z ∈ Metric.ball (0 : E) R, g z ∈ (extChartAt I x).source := fun z hz =>
      (extChartAt I x).map_target (interior_subset (h4 z hz).1)
    have hgz : ∀ z ∈ Metric.ball (0 : E) R,
        d⁻¹ • (extChartAt I x (g z) - extChartAt I x x) = z := fun z hz => by
      rw [(extChartAt I x).right_inv (interior_subset (h4 z hz).1), add_sub_cancel_left,
        inv_smul_smul₀ hd.1.ne']
    have happ : ∀ {k : ℕ} (v : Fin N → ℝ), Fin.append (d • v) (0 : Fin k → ℝ) =
        d • Fin.append v 0 := fun {k} v => funext fun i =>
      Fin.addCases (fun i => by simp) (fun i => by simp) i
    refine (areLinked_of_isStar h haj hbj hρR).mono fun k hk =>
      AreJoined.of_comp (g := g) Metric.isOpen_ball (fun z hz => ?_) (fun z hz w hw hzw => ?_) hk
        hd.1 (fun z hz => ?_) (fun z hz => ?_) (fun y hy => ?_)
        (image_subset_iff.2 fun z hz => (h4 z hz).2)
    · exact isLocalDiffeomorphAt_small hd.1.ne' (h4 z hz).1
    · rw [← hgz z hz, hzw, hgz w hw]
    · rw [← happ]
      simp only [indicator_of_mem (hgs z hz), hgz z hz, hψ₁ z hz, sub_self, zero_smul, one_smul,
        zero_add]
      rfl
    · rw [← happ]
      simp only [indicator_of_mem (hgs z hz), hgz z hz, hψ₁ z hz, sub_self, zero_smul, one_smul,
        zero_add]
      congr 2
      rw [(hstar z).1, (hstar z).2, ha', show max 1 (ρ z) = ρ z + max 0 (1 - ρ z) by
        rw [← max_add_add_left, add_zero, add_sub_cancel, max_comm]]
      module
    · have h6 (hys : y ∈ (extChartAt I x).source) :
          R ≤ ‖d⁻¹ • (extChartAt I x y - extChartAt I x x)‖ := by
        by_contra! h0
        refine hy ⟨_, mem_ball_zero_iff.2 h0, ?_⟩
        simp only [g]
        rw [smul_inv_smul₀ hd.1.ne', add_sub_cancel, (extChartAt I x).left_inv hys]
      have h7 : height T x y ≤ 1 - d := h3 y fun hys => by
        have h8 := h6 hys
        rwa [norm_smul_of_nonneg (inv_nonneg.2 hd.1.le), le_inv_mul_iff₀ hd.1] at h8
      have h8 : F' y - min (height T' x y) (1 - d) • T'.coordinatesIn e' x =
          F y - min (height T x y) (1 - d) • a := by
        rw [hh, min_eq_left h7, hF', ha', add_sub_cancel_right]
      simp only [h8]
      congr 2
      by_cases hys : y ∈ (extChartAt I x).source
      · have h9 := (hRρ _ (h6 hys)).le
        rw [(hstar _).1, (hstar _).2, ha', max_eq_right h9]
        congr 2
        module
      · simp only [indicator_of_notMem hys, zero_smul]
  · rw [hF'U y hy]
    exact (hpos he' h' y).1
  · simp only [hF'U y hy]
    exact (hpos he' h' y).2 _ (hχ y) _

end TriangulationB

end

/-
A disc onto the standard triangle that runs evenly along the sides.
-/
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The disc as a triangle

The closed unit disc goes onto the standard triangle of barycentric coordinates so that each third
of the circle runs evenly along one side.

## Main results

* `Checks.TriangleSurface.exists_triangle_disc`: the map.
-/

open Set Metric Complex Surface

namespace Checks.TriangleSurface

/-- The triangle with the corners `0`, `1` and `i` in the complex plane. -/
def planeTriangle : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

/-- The triangle is convex. -/
theorem convex_planeTriangle : Convex ℝ planeTriangle := fun x hx y hy a b ha hb hab => by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re, smul_re, add_im, smul_im, smul_eq_mul]
  · positivity
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left h6 hb]

/-- The triangle is closed. -/
theorem isClosed_planeTriangle : IsClosed planeTriangle :=
  (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le (continuous_re.add continuous_im) continuous_const))

/-- The triangle is compact. -/
theorem isCompact_planeTriangle : IsCompact planeTriangle :=
  isCompact_of_isClosed_isBounded isClosed_planeTriangle <|
    (isBounded_iff_forall_norm_le.2 ⟨1, fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hz
      refine (norm_le_abs_re_add_abs_im z).trans ?_
      rwa [abs_of_nonneg h1, abs_of_nonneg h2]⟩)

/-- The inner points of the triangle. -/
theorem interior_planeTriangle :
    interior planeTriangle = {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} := by
  refine subset_antisymm (fun z hz => ?_) (interior_maximal ?_ ?_)
  · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have key : ∀ w : ℂ, ‖w‖ < ε → z + w ∈ planeTriangle := fun w hw =>
      interior_subset (h (by simpa [mem_ball, dist_eq_norm] using hw))
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h1 := (key (-((ε / 2 : ℝ) : ℂ)) (by rwa [norm_neg])).1
    have h2 := (key (-((ε / 2 : ℝ) : ℂ) * I) (by rwa [norm_mul, norm_I, mul_one, norm_neg])).2.1
    have h3 := (key ((ε / 2 : ℝ) : ℂ) hn).2.2
    simp at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  · exact (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt (continuous_re.add continuous_im) continuous_const))

/-- The barycentric coordinates of a point of the plane. -/
def coords (z : ℂ) : Fin 3 → ℝ := ![1 - z.re - z.im, z.re, z.im]

/-- The coordinates are continuous. -/
theorem continuous_coords : Continuous coords := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact (continuous_const.sub continuous_re).sub continuous_im
  · exact continuous_re
  · exact continuous_im

/-- The points of the triangle have coordinates in the standard triangle. -/
theorem coords_mem {z : ℂ} (hz : z ∈ planeTriangle) : coords z ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨fun k => ?_, by simp only [coords, Fin.sum_univ_three, Matrix.cons_val]; ring⟩
  fin_cases k
  · exact (by linarith : (0 : ℝ) ≤ 1 - z.re - z.im)
  · exact h1
  · exact h2

/-- The point at the time `t` on the side with the number `k`. -/
def sideCoords (k : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  (1 - t) • Pi.single k 1 + t • Pi.single (k + 1) 1

/-- The loop along the three sides of the triangle in the plane. -/
noncomputable def loop (T : ℝ) : ℂ :=
  if T ≤ 1 then T else if T ≤ 2 then (2 - T : ℝ) + (T - 1 : ℝ) * I else (3 - T : ℝ) * I

/-- The loop runs along each side evenly. -/
theorem coords_loop (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coords (loop ((k : ℕ) + t)) = sideCoords k t := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k
  · have h : loop ((0 : ℕ) + t) = t := by simp [loop, h1]
    funext m
    change coords (loop ((0 : ℕ) + t)) m = _
    rw [h]
    fin_cases m <;> simp [coords, sideCoords]
  · have h : loop ((1 : ℕ) + t) = (1 - t : ℝ) + (t : ℝ) * I := by
      rcases h0.eq_or_lt with rfl | h0
      · simp [loop]
      · have h2 : ¬ (1 : ℝ) + t ≤ 1 := by linarith
        have h3 : (1 : ℝ) + t ≤ 2 := by linarith
        simp only [loop, Nat.cast_one, if_neg h2, if_pos h3]
        congr 2 <;> ring_nf
    funext m
    change coords (loop ((1 : ℕ) + t)) m = _
    rw [h]
    fin_cases m <;> simp [coords, sideCoords]
  · have h : loop ((2 : ℕ) + t) = (1 - t : ℝ) * I := by
      rcases h0.eq_or_lt with rfl | h0
      · norm_num [loop]
      · have h2 : ¬ (2 : ℝ) + t ≤ 1 := by linarith
        have h3 : ¬ (2 : ℝ) + t ≤ 2 := by linarith
        simp only [loop, Nat.cast_ofNat, if_neg h2, if_neg h3]
        congr 2
        ring
    funext m
    change coords (loop ((2 : ℕ) + t)) m = _
    rw [h]
    fin_cases m <;> simp [coords, sideCoords]

/-- The coordinate at the first end of a side. -/
theorem sideCoords_self (k : Fin 3) (t : ℝ) : sideCoords k t k = 1 - t := by
  simp [sideCoords]

/-- The coordinate at the second end of a side. -/
theorem sideCoords_succ (k : Fin 3) (t : ℝ) : sideCoords k t (k + 1) = t := by
  simp [sideCoords]

/-- The coordinate at the corner opposite to a side. -/
theorem sideCoords_opposite (k : Fin 3) (t : ℝ) : sideCoords k t (k + 2) = 0 := by
  have h1 : k + 2 ≠ k := by simp
  have h2 : k + 2 ≠ k + 1 := by simp
  simp [sideCoords, h1]

/-- A point of the triangle with a vanishing coordinate is on the opposite side. -/
theorem eq_sideCoords {y : Fin 3 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 3)) {k : Fin 3}
    (h : y (k + 2) = 0) : y = sideCoords k (y (k + 1)) := by
  have hs : y k + y (k + 1) + y (k + 2) = 1 := by
    rw [← hy.2, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  funext m
  obtain rfl | rfl | rfl : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
  · rw [sideCoords_self]; linarith
  · rw [sideCoords_succ]
  · rw [sideCoords_opposite, h]

/-- The coordinates tell the points of the plane apart. -/
theorem coords_injective : Function.Injective coords := fun _ _ h =>
  Complex.ext (congrFun h 1) (congrFun h 2)

/-- The triangle in coordinates. -/
theorem mem_planeTriangle_iff {z : ℂ} : z ∈ planeTriangle ↔ ∀ k, 0 ≤ coords z k :=
  ⟨fun h => (coords_mem h).1, fun h => ⟨h 1, h 2, by
    have h0 : 0 ≤ 1 - z.re - z.im := h 0
    linarith⟩⟩

/-- The inner points of the triangle in coordinates. -/
theorem mem_interior_planeTriangle_iff {z : ℂ} :
    z ∈ interior planeTriangle ↔ ∀ k, 0 < coords z k := by
  rw [interior_planeTriangle]
  constructor
  · rintro ⟨h1, h2, h3⟩ k
    fin_cases k
    · exact (by linarith : 0 < 1 - z.re - z.im)
    · exact h1
    · exact h2
  · exact fun h => ⟨h 1, h 2, by
      have h0 : 0 < 1 - z.re - z.im := h 0
      linarith⟩

/-- Every time on the loop is a time on one of the three sides. -/
theorem exists_side_time {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 3) :
    ∃ k : Fin 3, ∃ t ∈ Icc (0 : ℝ) 1, T = (k : ℕ) + t := by
  rcases le_total T 1 with h | h
  · exact ⟨0, T, ⟨hT.1, h⟩, by simp⟩
  rcases le_total T 2 with h2 | h2
  · exact ⟨1, T - 1, ⟨by linarith, by linarith⟩, by simp⟩
  · exact ⟨2, T - 2, ⟨by linarith, by linarith [hT.2]⟩, by simp⟩

/-- A time on one of the sides is a time on the loop. -/
theorem side_time_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((k : ℕ) : ℝ) + t ∈ Icc (0 : ℝ) (3 : ℕ) := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ (3 : ℕ) := by exact_mod_cast k.2
  exact ⟨add_nonneg (Nat.cast_nonneg _) ht.1, by linarith [ht.2]⟩

/-- The loop is continuous. -/
theorem continuous_loop : Continuous loop := by
  refine continuous_if_le continuous_id continuous_const continuous_ofReal.continuousOn
    (continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop)
      fun T hT => ?_).continuousOn fun T hT => ?_
  · have hT' : T = 2 := hT
    subst hT'
    norm_num
  · have hT' : T = 1 := hT
    subst hT'
    norm_num

/-- Two sides meet in corners only, and a side runs through its points once. -/
theorem eq_of_sideCoords_eq {k l : Fin 3} {t u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) (h : sideCoords k t = sideCoords l u) : k = l ∧ t = u := by
  obtain rfl | rfl | rfl : l = k ∨ l = k + 1 ∨ l = k + 2 := by omega
  · exact ⟨rfl, by rw [← sideCoords_succ l t, h, sideCoords_succ]⟩
  · have h1 := congrFun h k
    have h2 : sideCoords (k + 1) u k = 0 := by
      have := sideCoords_opposite (k + 1) u
      rwa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero] at this
    rw [sideCoords_self, h2] at h1
    linarith [ht.2]
  · have h1 := congrFun h k
    have h2 : sideCoords (k + 2) u k = u := by
      have := sideCoords_succ (k + 2) u
      rwa [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero] at this
    have h3 := congrFun h (k + 1)
    have h4 : sideCoords (k + 2) u (k + 1) = 0 := by
      have := sideCoords_opposite (k + 2) u
      rwa [add_assoc, show (2 : Fin 3) + 2 = 1 from rfl] at this
    rw [sideCoords_self, h2] at h1
    rw [sideCoords_succ, h4] at h3
    linarith [hu.2]

/-- The loop runs once along the border of the triangle. -/
theorem injOn_loop : InjOn loop (Ico (0 : ℝ) (3 : ℕ)) := by
  have key : ∀ T ∈ Ico (0 : ℝ) (3 : ℕ), ∃ k : Fin 3, ∃ t ∈ Ico (0 : ℝ) 1, T = (k : ℕ) + t := by
    intro T hT
    have hT3 : T < 3 := by exact_mod_cast hT.2
    refine ⟨⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 (by exact_mod_cast hT3)⟩, T - ⌊T⌋₊,
      ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩, by simp⟩
  intro T hT T' hT' he
  obtain ⟨k, t, ht, rfl⟩ := key T hT
  obtain ⟨l, u, hu, rfl⟩ := key T' hT'
  have h := congrArg coords he
  rw [coords_loop k (Ico_subset_Icc_self ht), coords_loop l (Ico_subset_Icc_self hu)] at h
  obtain ⟨rfl, rfl⟩ := eq_of_sideCoords_eq ht hu h
  rfl

/-- A point of a side has nonnegative coordinates. -/
theorem sideCoords_nonneg (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (m : Fin 3) :
    0 ≤ sideCoords k t m := by
  obtain rfl | rfl | rfl : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
  · rw [sideCoords_self]; linarith [ht.2]
  · rw [sideCoords_succ]; exact ht.1
  · rw [sideCoords_opposite]

/-- The loop covers the border of the triangle. -/
theorem image_loop : loop '' Icc (0 : ℝ) (3 : ℕ) = frontier planeTriangle := by
  rw [isClosed_planeTriangle.frontier_eq]
  refine subset_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨k, t, ht, rfl⟩ := exists_side_time (by simpa using hT)
    refine ⟨mem_planeTriangle_iff.2 fun m => ?_, fun h => ?_⟩
    · rw [coords_loop k ht]
      exact sideCoords_nonneg k ht m
    · have := mem_interior_planeTriangle_iff.1 h (k + 2)
      rw [coords_loop k ht, sideCoords_opposite] at this
      exact lt_irrefl _ this
  · have hm := coords_mem hz.1
    obtain ⟨m, hm0⟩ : ∃ m, coords z m = 0 := by
      by_contra! h
      exact hz.2 (mem_interior_planeTriangle_iff.2 fun k => (hm.1 k).lt_of_ne (h k).symm)
    have e := eq_sideCoords (k := m + 1) hm (by
      rwa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero])
    have ht : coords z (m + 1 + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨hm.1 _, by rw [← hm.2]; exact Finset.single_le_sum (fun k _ => hm.1 k) (Finset.mem_univ _)⟩
    exact ⟨((m + 1 : Fin 3) : ℕ) + coords z (m + 1 + 1), side_time_mem _ ht,
      coords_injective ((coords_loop _ ht).trans e.symm)⟩

/-- **The disc as a triangle.**  It goes onto the standard triangle, its inside onto the inside,
and each third of the circle runs evenly along one side. -/
theorem exists_triangle_disc :
    ∃ D : ℂ → Fin 3 → ℝ, (∀ z, D z ∈ stdSimplex ℝ (Fin 3)) ∧ ContinuousOn D (closedBall 0 1) ∧
      InjOn D (closedBall 0 1) ∧ SurjOn D (closedBall 0 1) (stdSimplex ℝ (Fin 3)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (∀ k, 0 < D z k) ↔ ‖z‖ < 1) ∧
      ∀ k : Fin 3, ∀ t ∈ Icc (0 : ℝ) 1, D (rim 3 ((k : ℕ) + t)) = sideCoords k t := by
  classical
  have h03 : loop 0 = loop (3 : ℕ) := by norm_num [loop]
  have hi : (1 / 4 + 1 / 4 * I : ℂ) ∈ interior planeTriangle := by
    rw [interior_planeTriangle]
    norm_num
  obtain ⟨f, g, hf, hfm, -, hgm, hgf, hfg, hfr, hft⟩ := exists_disc_loop (n := 3)
    convex_planeTriangle isCompact_planeTriangle ⟨_, hi⟩ (by norm_num)
    continuous_loop.continuousOn h03 injOn_loop image_loop
  let D : ℂ → Fin 3 → ℝ := fun z => if z ∈ closedBall (0 : ℂ) 1 then coords (f z) else coords 0
  have hD : ∀ z ∈ closedBall (0 : ℂ) 1, D z = coords (f z) := fun z hz => if_pos hz
  refine ⟨D, fun z => ?_, ?_, fun z hz w hw h => ?_, fun y hy => ?_, fun z hz => ?_,
    fun k t ht => ?_⟩
  · by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · rw [hD z hz]
      exact coords_mem (hfm hz)
    · rw [show D z = coords 0 from if_neg hz]
      exact coords_mem ⟨by simp, by simp, by simp⟩
  · exact (continuous_coords.comp_continuousOn hf).congr hD
  · rw [hD z hz, hD w hw] at h
    rw [← hgf z hz, coords_injective h, hgf w hw]
  · have hz : (y 1 + y 2 * I : ℂ) ∈ planeTriangle := by
      have hs := hy.2
      rw [Fin.sum_univ_three] at hs
      exact ⟨by simpa using hy.1 1, by simpa using hy.1 2, by simp; linarith [hy.1 0]⟩
    refine ⟨g (y 1 + y 2 * I), hgm hz, ?_⟩
    rw [hD _ (hgm hz), hfg _ hz]
    have hs := hy.2
    rw [Fin.sum_univ_three] at hs
    funext k
    fin_cases k <;> simp [coords]
    linarith
  · rw [hD z hz, ← mem_interior_planeTriangle_iff, lt_iff_le_and_ne,
      and_iff_right (mem_closedBall_zero_iff.1 hz), Ne, ← hfr z hz,
      isClosed_planeTriangle.frontier_eq, mem_sdiff, not_and, not_not]
    exact ⟨fun h _ => h, fun h => h (hfm hz)⟩
  · rw [hD _ (rim_mem_closedBall _ _), hft _ (by exact_mod_cast side_time_mem k ht),
      coords_loop k ht]

end Checks.TriangleSurface

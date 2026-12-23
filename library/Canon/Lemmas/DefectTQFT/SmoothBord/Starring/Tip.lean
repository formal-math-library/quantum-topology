/-
The tip of a vertex of a triangulation gets the number of a neighbour.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.CentreNumber
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Renumber
import Canon.Lemmas.Manifold.Largest.Linked

/-!
# The tip of a vertex

Let the coordinates of a `C¹` triangulation be lowered at a vertex in the interior, so that only a
small tip of the coordinate of this vertex is left.  The families in which the tip belongs to the
vertex, or to one of its neighbours, are linked, since the same is true for linear stars.

## Main results

* `TriangulationB.IsOfClass.eventually_areLinked_tip`: all vertices have different numbers.
* `TriangulationB.IsOfClass.eventually_areLinked_tip_of_injOn`: the vertices of the star have
  different numbers.
-/

open Set Filter Topology Manifold
open DefectTQFT (coordinates)
open DefectTQFT.Linear
open scoped ContDiff

noncomputable section

namespace DefectTQFT.Linear

variable {N : ℕ}

/-- The sums of the entries when a single one gets a new number. -/
theorem merge_eq_add {g : Fin N → Fin N} {i : Fin N} (hg : ∀ k ≠ i, g k = k) (v : Fin N → ℝ) :
    merge g v = v + v i • (Pi.single (g i) 1 - Pi.single i 1) := by
  have h : merge g v - merge id v = v i • (Pi.single (g i) 1 - Pi.single i 1) := by
    rw [merge_eq_sum, merge_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i, smul_sub, id]
    · intro k _ hk
      rw [hg k hk, id, sub_self]
    · simp
  rw [← h, merge_id, add_sub_cancel]

end DefectTQFT.Linear

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {T : TriangulationB M} {x : M} {N : ℕ}
  {e : Fin T.numVertices → Fin N} {F : M → Fin N → ℝ}

/-- A small tip over the vertex `w` has the number of this vertex, or another one. -/
theorem IsOfClass.eventually_areLinked_tip (hT : T.IsOfClass I 1)
    (hx : I.IsInteriorPoint x) {w : Fin T.numVertices} (hw : coordinates T x = Pi.single w 1)
    (he : Function.Injective e) {j : Fin N} (hj : j ≠ e w) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (hF : ∀ y ∈ U, F y + coordinates T y w • Pi.single (e w) 1 = T.coordinatesIn e y) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), AreLinked I U
      (fun y => F y + max 0 (coordinates T y w - (1 - d)) • Pi.single (e w) 1)
      fun y => F y + max 0 (coordinates T y w - (1 - d)) • Pi.single j 1 := by
  classical
  obtain ⟨p, b, ρ, h, -, hb, hp⟩ := hT.exists_isStar hx he
  have hh := height_eq_coordinates hw
  have hex : T.coordinatesIn e x = Pi.single (e w) 1 := by
    rw [coordinatesIn_eq_sum he, hw, Finset.sum_eq_single w] <;> simp +contextual
  obtain ⟨R, hR, hRρ, hRh⟩ := exists_forall_eventually_height_le he h hb
  -- a function which is one in the ball of radius `R`
  let ψ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  have hψ₁ : ∀ z ∈ Metric.ball (0 : E) R, ψ z = 1 := fun z hz =>
    ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hρR : {z | ρ z ≤ 1} ⊆ Metric.ball (0 : E) R := fun z hz => by
    by_contra h0
    exact (hRρ z (by simpa using h0)).not_ge hz
  have hbw : ∀ z, b z (e w) = -ρ z := fun z => by
    obtain ⟨i, hi, h0⟩ := h.exists_eq_zero z
    rw [hex] at hi h0
    obtain rfl : i = e w := by_contra fun h => by simp [h] at hi
    simp only [Pi.single_eq_same, mul_one] at h0
    linarith
  -- the two numberings
  have hM (g : Fin N → Fin N) (hg : ∀ i ≠ e w, g i = i) : ∀ᶠ d in 𝓝[>] (0 : ℝ), IsDeformation I U
      (fun y => F y + max 0 (coordinates T y w - (1 - d)) • Pi.single (g (e w)) 1) fun y =>
        let z := d⁻¹ • (extChartAt I x y - extChartAt I x x)
        let χ := (extChartAt I x).source.indicator (fun _ => ψ z) y
        (1 - χ) • (F y + max 0 (coordinates T y w - (1 - d)) • Pi.single (g (e w)) 1) +
          χ • d • (b z + ρ z • Pi.single (e w) 1 + max 0 (1 - ρ z) • Pi.single (g (e w)) 1) := by
    have h1 := hT.eventually_isDeformation hx he h hb hp g ψ.contDiff ψ.hasCompactSupport
      (fun z => ⟨ψ.nonneg, ψ.le_one⟩) hU hxU
      (F := fun y => F y + coordinates T y w • Pi.single (g (e w)) 1) fun y hy => by
        rw [merge_eq_add hg, coordinatesIn_apply he, ← hF y hy]
        module
    have h2 (y : M) (d : ℝ) : F y + coordinates T y w • Pi.single (g (e w)) 1 -
        min (height T x y) (1 - d) • (Pi.single (g (e w)) 1 : Fin N → ℝ) =
          F y + max 0 (coordinates T y w - (1 - d)) • Pi.single (g (e w)) 1 := by
      rw [hh]
      have : max 0 (coordinates T y w - (1 - d)) =
          coordinates T y w - min (coordinates T y w) (1 - d) := by
        rw [← max_sub_sub_left, sub_self]
      rw [this]
      module
    have h3 (z : E) : merge g (b z + max 1 (ρ z) • Pi.single (e w) 1) =
        b z + ρ z • Pi.single (e w) 1 + max 0 (1 - ρ z) • Pi.single (g (e w)) 1 := by
      have : max 0 (1 - ρ z) = max 1 (ρ z) - ρ z := by
        rw [← max_sub_sub_right, sub_self, max_comm]
      rw [merge_eq_add hg, this, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hbw, smul_eq_mul]
      module
    simpa only [hex, merge_single, h2, h3] using h1
  have hid := hM id fun _ _ => rfl
  have hju := hM (Function.update id (e w) j) fun i hi => by simp [hi]
  simp only [Function.update_self, id_eq] at hid hju
  filter_upwards [hid, hju, hRh, eventually_forall_mem_ball hx (hU.mem_nhds hxU) R,
    Ioo_mem_nhdsGT zero_lt_one] with d h1 h2 h3 h4 hd
  -- the sums of the functions are positive
  have hsum (v : Fin N → ℝ) (s : ℝ) (k : Fin N) :
      ∑ i, (v + s • (Pi.single k 1 : Fin N → ℝ)) i = ∑ i, v i + s := by
    simp [Finset.sum_add_distrib, Pi.single_apply]
  have hpos (k : Fin N) (y : M) (hy : y ∈ U) :
      0 < ∑ i, (F y + max 0 (coordinates T y w - (1 - d)) • (Pi.single k 1 : Fin N → ℝ)) i := by
    have h5 := hsum (F y) (coordinates T y w) (e w)
    rw [hF y hy, sum_coordinatesIn he] at h5
    rw [hsum]
    linarith [le_max_right 0 (coordinates T y w - (1 - d)), hd.1]
  have hpos' (k : Fin N) (y : M) (hy : y ∈ U) (z : E) (χ : ℝ) (hχ : χ ∈ Icc (0 : ℝ) 1) :
      0 < ∑ i, ((1 - χ) • (F y + max 0 (coordinates T y w - (1 - d)) •
        (Pi.single k 1 : Fin N → ℝ)) + χ • d • (b z + ρ z • (Pi.single (e w) 1 : Fin N → ℝ) +
          max 0 (1 - ρ z) • (Pi.single k 1 : Fin N → ℝ))) i := by
    have h5 := hpos k y hy
    have h6 : 0 < d * (0 + ρ z + max 0 (1 - ρ z)) := mul_pos hd.1 (by
      linarith [le_max_right 0 (1 - ρ z)])
    have h7 : ∀ u v : Fin N → ℝ, ∑ i, ((1 - χ) • u + χ • d • v) i =
        (1 - χ) * ∑ i, u i + χ * (d * ∑ i, v i) := fun u v => by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [h7, hsum (b z + _), hsum (b z), h.sum_eq_zero]
    rcases hχ.1.eq_or_lt with rfl | h8
    · linarith
    · nlinarith [mul_pos h8 h6, mul_nonneg (sub_nonneg.2 hχ.2) h5.le]
  have hχ : ∀ y, (extChartAt I x).source.indicator
      (fun _ => ψ (d⁻¹ • (extChartAt I x y - extChartAt I x x))) y ∈ Icc (0 : ℝ) 1 := fun y => by
    by_cases hy : y ∈ (extChartAt I x).source
    · rw [indicator_of_mem hy]
      exact ⟨ψ.nonneg, ψ.le_one⟩
    · rw [indicator_of_notMem hy]
      exact ⟨le_rfl, zero_le_one⟩
  refine (h1.areLinked (hpos _) fun y hy => hpos' _ y hy _ _ (hχ y)).trans (AreLinked.trans ?_
    (h2.areLinked (hpos _) fun y hy => hpos' _ y hy _ _ (hχ y)).symm)
  -- the ball of radius `d * R` around `x`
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
  refine Eventually.mono ((hex ▸ h).areLinked_number hj hρR) fun k hk => .of_comp (g := g)
    Metric.isOpen_ball (fun z hz => isLocalDiffeomorphAt_small hd.1.ne' (h4 z hz).1)
    (fun z hz w hw hzw => by rw [← hgz z hz, hzw, hgz w hw]) hk hd.1 (fun z hz => ?_)
    (fun z hz => ?_) (fun y hy => ?_) (image_subset_iff.2 fun z hz => (h4 z hz).2)
  · rw [← happ]
    simp only [indicator_of_mem (hgs z hz), hgz z hz, hψ₁ z hz, sub_self, zero_smul, one_smul,
      zero_add]
    congr 2
    rw [show max 1 (ρ z) = ρ z + max 0 (1 - ρ z) by
      rw [← max_add_add_left, add_zero, add_sub_cancel, max_comm]]
    module
  · rw [← happ]
    simp only [indicator_of_mem (hgs z hz), hgz z hz, hψ₁ z hz, sub_self, zero_smul, one_smul,
      zero_add]
  · have h6 (hys : y ∈ (extChartAt I x).source) :
        R ≤ ‖d⁻¹ • (extChartAt I x y - extChartAt I x x)‖ := by
      by_contra! h0
      refine hy ⟨_, mem_ball_zero_iff.2 h0, ?_⟩
      simp only [g]
      rw [smul_inv_smul₀ hd.1.ne', add_sub_cancel, (extChartAt I x).left_inv hys]
    have h7 : coordinates T y w ≤ 1 - d := hh y ▸ h3 y fun hys => by
      have h8 := h6 hys
      rwa [norm_smul_of_nonneg (inv_nonneg.2 hd.1.le), le_inv_mul_iff₀ hd.1] at h8
    simp only [max_eq_left (sub_nonpos.2 h7), zero_smul, add_zero]
    congr 2
    by_cases hys : y ∈ (extChartAt I x).source
    · rw [max_eq_left (sub_nonpos.2 (hRρ _ (h6 hys)).le), zero_smul, zero_smul]
    · simp only [indicator_of_notMem hys, zero_smul]

/-- **The tip of a vertex.**  When the vertices in the star of `w` have different numbers, a small
tip over `w` may have the number of `w` or another one. -/
theorem IsOfClass.eventually_areLinked_tip_of_injOn (hT : T.IsOfClass I 1)
    (hx : I.IsInteriorPoint x) {w : Fin T.numVertices} (hw : coordinates T x = Pi.single w 1)
    (he : InjOn e {v | {v, w} ∈ T.faces}) {j : Fin N} (hj : j ≠ e w) {U : Set M} (hU : IsOpen U)
    (hxU : x ∈ U)
    (hF : ∀ y ∈ U, F y + coordinates T y w • Pi.single (e w) 1 = merge e (coordinates T y)) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), AreLinked I U
      (fun y => F y + max 0 (coordinates T y w - (1 - d)) • Pi.single (e w) 1)
      fun y => F y + max 0 (coordinates T y w - (1 - d)) • Pi.single j 1 := by
  classical
  let f (v : Fin T.numVertices) : Fin (N + T.numVertices) :=
    if {v, w} ∈ T.faces then Fin.castAdd T.numVertices (e v) else Fin.natAdd N v
  have hf : Function.Injective f := fun v v' h => by
    simp only [f] at h
    split_ifs at h with h1 h2 h2
    · exact he h1 h2 (Fin.castAdd_injective _ _ h)
    · exact absurd h (castAdd_ne_natAdd _ _)
    · exact absurd h.symm (castAdd_ne_natAdd _ _)
    · exact Fin.natAdd_injective _ _ h
  have hfw : f w = Fin.castAdd T.numVertices (e w) := if_pos (by simpa using T.singleton_mem w)
  have happ (v : Fin N → ℝ) (t : ℝ) (i : Fin N) : Fin.append (v + t • Pi.single i 1)
      (0 : Fin T.numVertices → ℝ) =
        Fin.append v 0 + t • Pi.single (Fin.castAdd T.numVertices i) 1 := by
    ext k
    induction k using Fin.addCases <;> simp [Pi.single_apply, (castAdd_ne_natAdd _ _).symm]
  have hU' : IsOpen (U ∩ {y | 0 < coordinates T y w}) := hU.inter (isOpen_lt continuous_const
    ((continuous_apply w).comp FieldTheoryResults.Orbifold.continuous_coordinates))
  have hF' : ∀ y ∈ U ∩ {y | 0 < coordinates T y w},
      Fin.append (F y) 0 + coordinates T y w • Pi.single (f w) 1 = T.coordinatesIn f y := by
    intro y hy
    have h1 : Fin.append (merge e (coordinates T y)) 0 =
        ∑ v, coordinates T y v • Pi.single (Fin.castAdd T.numVertices (e v)) 1 := by
      ext k
      induction k using Fin.addCases <;>
        simp [merge_eq_sum, Pi.single_apply, (castAdd_ne_natAdd _ _).symm]
    rw [hfw, ← happ, hF y hy.1, h1, coordinatesIn_eq_sum hf]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : coordinates T y v = 0
    · rw [hv, zero_smul, zero_smul]
    obtain ⟨s, hs, hys⟩ := exists_coordinates_mem (T := T) y
    have hsub : {v, w} ⊆ s := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨by_contra fun h => hv (hys.2 v h), by_contra fun h => (ne_of_gt hy.2) (hys.2 w h)⟩
    rw [show f v = Fin.castAdd T.numVertices (e v) from
      if_pos (T.down_closed _ hs _ hsub (by simp))]
  filter_upwards [hT.eventually_areLinked_tip hx hw hf (hfw ▸ (Fin.castAdd_injective _ _).ne hj) hU'
    ⟨hxU, by simp [hw]⟩ hF'] with d h
  refine .of_append (m := T.numVertices) ?_
  simp only [happ, ← hfw]
  exact AreLinked.mono inter_subset_left h

end TriangulationB

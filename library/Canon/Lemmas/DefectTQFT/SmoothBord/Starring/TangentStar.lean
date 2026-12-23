import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Basic
import Canon.Lemmas.Triangulation.CoordinateCurves

/-!
# The linear star of a `C¹` triangulation at an interior point

Near an interior point `x` of a manifold with a `C¹` triangulation the barycentric coordinates are,
up to small errors, the coordinates of a linear star in the chart at `x`.  Its vertices are the
derivatives of the chart along the segments from `x` to the vertices of the triangulation.

## Main results

* `TriangulationB.IsOfClass.exists_isStar`: the linear star.
-/

open Set Filter Topology Metric Function AbstractSimplicialComplex
open DefectTQFT (coordinates)
open DefectTQFT.Linear (IsStar sum_smul_extend)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {x : M}

/-- The directions in which the realisation of the triangulation leaves the point with the
coordinates of `x`. -/
def starDirections (T : TriangulationB M) (x : M) : Set (Fin T.numVertices → ℝ) :=
  {c | ∑ v, c v = 0 ∧ (∀ v, coordinates T x v = 0 → 0 ≤ c v) ∧
    ∃ s ∈ T.faces, coordinates T x ∈ closedFace s ∧ ∀ v ∉ s, c v = 0}

/-- The directions form a closed set. -/
theorem isClosed_starDirections : IsClosed (starDirections T x) := by
  have : starDirections T x = {c | ∑ v, c v = 0} ∩
      (⋂ v, ⋂ _ : coordinates T x v = 0, {c | 0 ≤ c v}) ∩
        ⋃ s ∈ {s | s ∈ T.faces ∧ coordinates T x ∈ closedFace s},
          ⋂ v, ⋂ _ : v ∉ s, {c | c v = 0} := by
    ext c
    simp [starDirections, and_assoc]
  rw [this]
  exact ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply v))).inter
      ((toFinite _).isClosed_biUnion fun s _ => isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const)

/-- The directions form a cone. -/
theorem smul_mem_starDirections {c : Fin T.numVertices → ℝ} (hc : c ∈ starDirections T x) {t : ℝ}
    (ht : 0 ≤ t) : t • c ∈ starDirections T x := by
  obtain ⟨h1, h2, s, hs, hx, h3⟩ := hc
  exact ⟨by simp [← Finset.mul_sum, h1], fun v hv => mul_nonneg ht (h2 v hv), s, hs, hx,
    fun v hv => by simp [h3 v hv]⟩

/-- Near `x` the differences of the coordinates from those of `x` are such directions. -/
theorem eventually_coordinates_sub_mem : ∀ᶠ y in 𝓝 x,
    coordinates T y - coordinates T x ∈ starDirections T x := by
  filter_upwards [eventually_forall_mem_closedFace (T := T) x] with y hy
  obtain ⟨s, hs, h⟩ := exists_coordinates_mem (T := T) y
  have hx := hy s h
  exact ⟨by simp [Finset.sum_sub_distrib, h.1.2, hx.1.2], fun v hv => by simpa [hv] using h.1.1 v,
    s, hs, hx, fun v hv => by simp [h.2 v hv, hx.2 v hv]⟩

/-- Small multiples of the directions lead to points of the manifold. -/
theorem eventually_exists_coordinates_eq {c : Fin T.numVertices → ℝ} (hc : c ∈ starDirections T x) :
    ∃ s ∈ T.faces, coordinates T x ∈ closedFace s ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      coordinates T x + t • c ∈ closedFace s := by
  obtain ⟨h1, h2, s, hs, hx, h3⟩ := hc
  refine ⟨s, hs, hx, ?_⟩
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ v, 0 ≤ coordinates T x v + (t • c) v :=
    eventually_all.2 fun v => by
      by_cases hv : coordinates T x v = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [hv] using mul_nonneg ht (h2 v hv)
      · exact eventually_nhdsWithin_of_eventually_nhds
          (((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
            |>.eventually_const_lt (by simpa using (hx.1.1 v).lt_of_ne' hv)).mono
              fun a ha => le_of_lt ha)
  filter_upwards [hev] with t ht
  exact add_mem_closedFace hx (fun v hv => by simp [h3 v hv]) (by simp [← Finset.mul_sum, h1])
    fun v _ => ht v


section Differential

variable [ChartedSpace H M] {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
  (hL : ∀ ε > 0, ∀ᶠ p in 𝓝 (x, x), ∀ s ∈ T.faces, coordinates T p.1 ∈ closedFace s →
    coordinates T p.2 ∈ closedFace s →
      ‖extChartAt I x p.1 - extChartAt I x p.2 - L (coordinates T p.1 - coordinates T p.2)‖ ≤
        ε * ‖coordinates T p.1 - coordinates T p.2‖)
include hL

/-- In each direction there is a curve with constant velocity in the coordinates, and its velocity
in the chart is given by the differential. -/
theorem exists_curve_of_mem_starDirections {c : Fin T.numVertices → ℝ}
    (hc : c ∈ starDirections T x) : ∃ γ : ℝ → M, Tendsto γ (𝓝[>] 0) (𝓝 x) ∧
      (∀ᶠ t in 𝓝[>] 0, coordinates T (γ t) = coordinates T x + t • c) ∧
      ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, ‖extChartAt I x (γ t) - extChartAt I x x - t • L c‖ ≤ ε * t := by
  obtain ⟨s, hs, hx, h⟩ := eventually_exists_coordinates_eq hc
  have hpt : ∀ t : ℝ, ∃ y, coordinates T x + t • c ∈ closedFace s →
      coordinates T y = coordinates T x + t • c := fun t => by
    by_cases ht : coordinates T x + t • c ∈ closedFace s
    · exact (exists_coordinates_eq hs ht).imp fun y hy _ => hy
    · exact ⟨x, fun h => absurd h ht⟩
  choose γ hγ using hpt
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), coordinates T x + t • c ∈ closedFace s :=
    h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : Tendsto γ (𝓝[>] 0) (𝓝 x) := fun W hW => by
    obtain ⟨β, hβ, h⟩ := exists_forall_norm_coordinates_sub_lt (T := T) hW
    have h0 : Tendsto (fun a : ℝ => ‖a • c‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun a : ℝ => ‖a • c‖ := by fun_prop
      simpa using this.tendsto 0
    have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), γ a ∈ W := by
      filter_upwards [h1, eventually_nhdsWithin_of_eventually_nhds (h0.eventually_lt_const hβ)]
        with a ha ha'
      exact h _ (by rwa [hγ a ha, add_sub_cancel_left])
    exact h2
  refine ⟨γ, h2, h1.mono fun t ht => hγ t ht, fun ε hε => ?_⟩
  have h3 : Tendsto (fun a => (γ a, x)) (𝓝[>] 0) (𝓝 (x, x)) := h2.prodMk_nhds tendsto_const_nhds
  have h4 : 0 < ε / (‖c‖ + 1) := by positivity
  filter_upwards [h1, h3.eventually (hL _ h4), self_mem_nhdsWithin] with t ht ht' ht0
  have h5 := ht' s hs (by rwa [hγ t ht]) hx
  rw [hγ t ht, add_sub_cancel_left, map_smul] at h5
  refine h5.trans ?_
  rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg c, mul_nonneg hε.le (le_of_lt ht0)]

/-- The differential is injective on the directions, with a Lipschitz inverse. -/
theorem IsOfClass.exists_norm_sub_le_of_mem_starDirections [IsManifold I 1 M]
    (hT : T.IsOfClass I 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c ∈ starDirections T x, ∀ c' ∈ starDirections T x,
      ‖c - c'‖ ≤ K * ‖L c - L c'‖ := by
  obtain ⟨K, hK, h⟩ := hT.exists_norm_coordinates_sub_le x
  refine ⟨K, hK, fun c hc c' hc' => le_of_forall_pos_le_add fun δ hδ => ?_⟩
  obtain ⟨γ, h1, h2, h3⟩ := exists_curve_of_mem_starDirections hL hc
  obtain ⟨γ', h1', h2', h3'⟩ := exists_curve_of_mem_starDirections hL hc'
  have h4 : 0 < δ / (2 * K + 1) := by positivity
  obtain ⟨t, ht, ht2, ht2', ht3, ht3', ht0⟩ := (((h1.prodMk_nhds h1').eventually h).and
    (h2.and (h2'.and ((h3 _ h4).and ((h3' _ h4).and self_mem_nhdsWithin))))).exists
  have ht0' : (0 : ℝ) < t := ht0
  simp only [ht2, ht2'] at ht
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0'.le] at ht
  have h5 : ‖extChartAt I x (γ t) - extChartAt I x (γ' t)‖ ≤
      t * ‖L c - L c'‖ + 2 * (δ / (2 * K + 1) * t) := by
    have h6 : extChartAt I x (γ t) - extChartAt I x (γ' t) =
        t • (L c - L c') + ((extChartAt I x (γ t) - extChartAt I x x - t • L c) -
          (extChartAt I x (γ' t) - extChartAt I x x - t • L c')) := by
      rw [smul_sub]
      abel
    rw [h6]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (by linarith)))
    rw [norm_smul, Real.norm_of_nonneg ht0'.le]
  have h7 : t * ‖c - c'‖ ≤ t * (K * ‖L c - L c'‖ + δ) := by
    refine ht.trans ((mul_le_mul_of_nonneg_left h5 hK).trans ?_)
    have h8 : K * (2 * (δ / (2 * K + 1))) ≤ δ := by
      rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  exact le_of_mul_le_mul_left h7 ht0'

/-- At an interior point each vector is the image of a direction. -/
theorem IsOfClass.exists_mem_starDirections [IsManifold I 1 M] (hT : T.IsOfClass I 1)
    (hx : I.IsInteriorPoint x) (z : E) : ∃ c ∈ starDirections T x, L c = z := by
  obtain ⟨K, hK, h⟩ := hT.exists_norm_coordinates_sub_le x
  set φ := extChartAt I x
  have htarget : φ.target ∈ 𝓝 (φ x) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)] at this
  have hline : Tendsto (fun t : ℝ => φ x + t • z) (𝓝[>] 0) (𝓝 (φ x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have hsymm : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have := continuousAt_extChartAt_symm'' (I := I) (mem_extChartAt_target x)
    rwa [ContinuousAt, extChartAt_to_inv] at this
  have hy : Tendsto (fun t : ℝ => (φ.symm (φ x + t • z), x)) (𝓝[>] 0) (𝓝 (x, x)) :=
    (hsymm.comp hline).prodMk_nhds tendsto_const_nhds
  have hcomp : IsCompact (starDirections T x ∩ closedBall 0 (K * ‖z‖)) :=
    (isCompact_closedBall _ _).inter_left isClosed_starDirections
  have hz : z ∈ closure (L '' (starDirections T x ∩ closedBall 0 (K * ‖z‖))) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h4 : 0 < ε / (K * ‖z‖ + 1) := by positivity
    obtain ⟨t, ht1, ht2, ht3, ht4, ht5, ht0⟩ := ((hline.eventually htarget).and
      ((hy.eventually h).and ((hy.eventually (hL _ h4)).and (((hsymm.comp hline).eventually
        (eventually_coordinates_sub_mem (T := T))).and (((hsymm.comp hline).eventually
          (eventually_forall_mem_closedFace (T := T) x)).and self_mem_nhdsWithin))))).exists
    have ht0' : (0 : ℝ) < t := ht0
    set y := φ.symm (φ x + t • z) with hydef
    have hφy : φ y = φ x + t • z := φ.right_inv ht1
    obtain ⟨s, hs, hys⟩ := exists_coordinates_mem (T := T) y
    have h5 : ‖coordinates T y - coordinates T x‖ ≤ t * (K * ‖z‖) := by
      rw [hφy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0'.le] at ht2
      exact ht2.trans_eq (by ring)
    have h6 : ‖t • z - L (coordinates T y - coordinates T x)‖ ≤
        ε / (K * ‖z‖ + 1) * ‖coordinates T y - coordinates T x‖ := by
      have := ht3 s hs hys (ht5 s hys)
      rwa [hφy, add_sub_cancel_left] at this
    refine ⟨_, mem_image_of_mem L (x := t⁻¹ • (coordinates T y - coordinates T x))
      ⟨smul_mem_starDirections ht4 (inv_nonneg.2 ht0'.le), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht0'.le,
        inv_mul_le_iff₀ ht0']
      exact h5
    · have h7 : z - L (t⁻¹ • (coordinates T y - coordinates T x)) =
          t⁻¹ • (t • z - L (coordinates T y - coordinates T x)) := by
        rw [map_smul, smul_sub, inv_smul_smul₀ ht0'.ne']
      rw [dist_eq_norm, h7, norm_smul, norm_inv, Real.norm_of_nonneg ht0'.le, inv_mul_lt_iff₀ ht0']
      refine (h6.trans (mul_le_mul_of_nonneg_left h5 h4.le)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε ht0']
  rw [(hcomp.image L.continuous).isClosed.closure_eq] at hz
  obtain ⟨c, hc, hcz⟩ := hz
  exact ⟨c, hc.1, hcz⟩

end Differential

variable [ChartedSpace H M] [IsManifold I 1 M]

/-- Near an interior point the coordinates of a `C¹` triangulation are those of a linear star, up to
small errors, with the given numbers of the vertices. -/
theorem IsOfClass.exists_isStar_coordinates (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x) :
    ∃ (p : Fin T.numVertices → E) (b : E → Fin T.numVertices → ℝ) (ρ : E → ℝ),
      IsStar p (coordinates T x) b ρ ∧
      (∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖coordinates T y - coordinates T x -
        b (extChartAt I x y - extChartAt I x x)‖ ≤ ε * ‖extChartAt I x y - extChartAt I x x‖) ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ c : Fin T.numVertices → ℝ, ∑ i, c i = 0 →
        (∀ i, c i ≠ 0 → 0 < coordinates T y i) → ∀ᶠ q : E × ℝ in 𝓝 (extChartAt I x y, 0),
          ‖coordinates T ((extChartAt I x).symm (q.1 + q.2 • ∑ i, c i • p i)) -
            coordinates T ((extChartAt I x).symm q.1) - q.2 • c‖ ≤ ε * ‖c‖ * |q.2| := by
  obtain ⟨L, hL0, hL⟩ := hT.exists_forall_eventually_norm_sub_le_of_mem
    (contMDiffAt_extChartAt (I := I) (n := 1) (x := x))
  obtain ⟨K, hK, hKL⟩ := hT.exists_norm_sub_le_of_mem_starDirections hL
  obtain ⟨K', hK', hKL'⟩ := hT.exists_norm_coordinates_sub_le x
  choose b hbD hbL using hT.exists_mem_starDirections hL hx
  have hb : ∀ c ∈ starDirections T x, b (L c) = c := fun c hc => by
    have := hKL _ (hbD (L c)) c hc
    rwa [hbL, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
  have hblip : ∀ z z', ‖b z - b z'‖ ≤ K * ‖z - z'‖ := fun z z' => by
    simpa only [hbL] using hKL _ (hbD z) _ (hbD z')
  have hblip' : LipschitzWith ⟨K, hK⟩ b := LipschitzWith.of_dist_le_mul fun z z' => by
    rw [dist_eq_norm, dist_eq_norm]
    exact hblip z z'
  have hbc : Continuous b := hblip'.continuous
  let p : Fin T.numVertices → E := fun v => L (Pi.single v 1)
  have hp : ∀ c : Fin T.numVertices → ℝ, ∑ v, c v • p v = L c := fun c => by
    simp only [p, ← map_smul, ← map_sum]
    congr 1
    ext w
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨s₀, hs₀, hx₀⟩ := exists_coordinates_mem (T := T) x
  have hne : (Finset.univ.filter (0 < coordinates T x ·)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have := hx₀.1.2
    rw [Finset.sum_eq_zero fun v _ => le_antisymm (not_lt.1 (h (Finset.mem_univ v))) (hx₀.1.1 v)]
      at this
    exact zero_ne_one this
  let ρ : E → ℝ := fun z =>
    (Finset.univ.filter (0 < coordinates T x ·)).sup' hne fun v => -b z v / coordinates T x v
  refine ⟨p, b, ρ, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · refine ⟨hx₀.1.1, hx₀.1.2, (hp _).trans hL0, fun z => (hbD z).1, fun z => (hp _).trans (hbL z),
      fun z t ht => ?_, ⟨_, hblip'⟩, fun z e he he' => ?_, fun z i => ?_, fun z => ?_⟩
    · have := hb _ (smul_mem_starDirections (hbD z) ht)
      rwa [map_smul, hbL] at this
    · have h1 : ∀ᶠ q : E × ℝ in 𝓝 (z, 0), ∀ i, 0 < b z i → 0 < b q.1 i ∧ 0 < b q.1 i + q.2 * e i :=
        eventually_all.2 fun i => by
          by_cases hi : 0 < b z i
          · have hc1 : Continuous fun q : E × ℝ => b q.1 i := by fun_prop
            have hc2 : Continuous fun q : E × ℝ => b q.1 i + q.2 * e i := by fun_prop
            filter_upwards [(hc1.tendsto (z, 0)).eventually_const_lt hi,
              (hc2.tendsto (z, 0)).eventually_const_lt (by simpa using hi)] with q h1 h2 _
            exact ⟨h1, h2⟩
          · exact Eventually.of_forall fun _ h => absurd h hi
      filter_upwards [h1] with q hq
      obtain ⟨h2, h3, s, hs, hxs, h4⟩ := hbD q.1
      have h5 : b q.1 + q.2 • e ∈ starDirections T x := by
        refine ⟨by simp [Finset.sum_add_distrib, ← Finset.mul_sum, h2, he], fun v hv => ?_, s, hs,
          hxs, fun v hv => ?_⟩
        · by_cases hev : e v = 0
          · simpa [hev] using h3 v hv
          · exact (hq v ((he' v hev).resolve_left hv.not_gt)).2.le
        · have hev : e v = 0 := by
            by_contra hev
            rcases he' v hev with h | h
            · exact h.ne' (hxs.2 v hv)
            · exact (hq v h).1.ne' (h4 v hv)
          simp [h4 v hv, hev]
      have := hb _ h5
      rwa [map_add, map_smul, hbL, ← hp] at this
    · rcases (hx₀.1.1 i).eq_or_lt with h | h
      · rw [← h, mul_zero, add_zero]
        exact (hbD z).2.1 i h.symm
      · have h1 : -b z i / coordinates T x i ≤ ρ z :=
          Finset.le_sup' (fun v => -b z v / coordinates T x v)
            (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        rw [div_le_iff₀ h] at h1
        linarith
    · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hne fun v => -b z v / coordinates T x v
      have hi' := (Finset.mem_filter.1 hi).2
      refine ⟨i, hi', ?_⟩
      have : ρ z = -b z i / coordinates T x i := h
      rw [this, div_mul_cancel₀ _ hi'.ne', add_neg_cancel]
  · have h0 : 0 < ε / (K * K' + 1) := by positivity
    have h1 : Tendsto (fun y => (y, x)) (𝓝 x) (𝓝 (x, x)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h1.eventually (hL _ h0), h1.eventually hKL',
      eventually_coordinates_sub_mem (T := T), eventually_forall_mem_closedFace (T := T) x]
      with y h2 h3 h4 h5
    obtain ⟨s, hs, hys⟩ := exists_coordinates_mem (T := T) y
    have h6 := hblip (L (coordinates T y - coordinates T x)) (extChartAt I x y - extChartAt I x x)
    rw [hb _ h4, norm_sub_rev (L _)] at h6
    refine (h6.trans (mul_le_mul_of_nonneg_left ((h2 s hs hys (h5 s hys)).trans
      (mul_le_mul_of_nonneg_left h3 h0.le)) hK)).trans ?_
    have h7 : K * (ε / (K * K' + 1) * K') ≤ ε := by
      rw [mul_comm K, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact (by ring : _ = K * (ε / (K * K' + 1) * K') * _).trans_le
      (mul_le_mul_of_nonneg_right h7 (norm_nonneg _))
  · set φ := extChartAt I x
    have h0 : 0 < ε / (K' + 1) := by positivity
    have htarget : φ.target ∈ 𝓝 (φ x) := by
      have := extChartAt_target_mem_nhdsWithin (I := I) x
      rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)] at this
    have hW := (hL _ h0).and hKL'
    rw [nhds_prod_eq, eventually_prod_self_iff'] at hW
    obtain ⟨W, hW, hWL⟩ := hW
    filter_upwards [eventually_mem_nhds_iff.2 hW, extChartAt_source_mem_nhds (I := I) x,
      (continuousAt_extChartAt (I := I) x).eventually (eventually_mem_nhds_iff.2 htarget)]
      with y hyW hys hyt c hc hc'
    rw [hp]
    have hsymm : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
      have := continuousAt_extChartAt_symm'' (I := I) (mem_of_mem_nhds hyt)
      rwa [ContinuousAt, φ.left_inv hys] at this
    have hq1 : Tendsto (fun q : E × ℝ => q.1) (𝓝 (φ y, 0)) (𝓝 (φ y)) := continuous_fst.tendsto _
    have hq2 : Tendsto (fun q : E × ℝ => q.1 + q.2 • L c) (𝓝 (φ y, 0)) (𝓝 (φ y)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hcoord : Tendsto (fun q : E × ℝ => coordinates T (φ.symm q.1) + q.2 • c) (𝓝 (φ y, 0))
        (𝓝 (coordinates T y)) := by
      have h1 : Tendsto (fun q : E × ℝ => q.2 • c) (𝓝 (φ y, 0)) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      simpa using ((continuous_coordinates (T := T)).tendsto y |>.comp (hsymm.comp hq1)).add h1
    obtain ⟨β, hβ, hβW⟩ := exists_forall_norm_coordinates_sub_lt (T := T) hyW
    have hpos : ∀ᶠ q : E × ℝ in 𝓝 (φ y, 0), ∀ i, c i ≠ 0 → 0 < coordinates T (φ.symm q.1) i ∧
        0 < (coordinates T (φ.symm q.1) + q.2 • c) i := eventually_all.2 fun i => by
      by_cases hi : c i = 0
      · exact Eventually.of_forall fun _ h => absurd hi h
      · filter_upwards [(((continuous_apply i).tendsto _).comp ((continuous_coordinates
          (T := T)).tendsto y |>.comp (hsymm.comp hq1))).eventually_const_lt (hc' i hi),
          (((continuous_apply i).tendsto _).comp hcoord).eventually_const_lt (hc' i hi)]
          with q h1 h2 _
        exact ⟨h1, h2⟩
    filter_upwards [(hsymm.comp hq1).eventually hyW, (hsymm.comp hq2).eventually hyW,
      hq1.eventually hyt, hq2.eventually hyt, hpos, hcoord.eventually (ball_mem_nhds _ hβ)]
      with q (h1 : φ.symm q.1 ∈ W) (h2 : φ.symm (q.1 + q.2 • L c) ∈ W) h3 h4 h5 h6
    obtain ⟨s, hs, hws⟩ := exists_coordinates_mem (T := T) (φ.symm q.1)
    have hvs : coordinates T (φ.symm q.1) + q.2 • c ∈ closedFace s :=
      add_mem_closedFace hws (fun i hi => by
        by_contra h
        exact (h5 i fun h0 => h (by simp [h0])).1.ne' (hws.2 i hi))
        (by simp [← Finset.mul_sum, hc]) fun i _ => by
          by_cases hi : c i = 0
          · simpa [hi] using hws.1.1 i
          · exact (h5 i hi).2.le
    obtain ⟨v, hv⟩ := exists_coordinates_eq hs hvs
    have hvW : v ∈ W := hβW v (by rwa [hv, ← dist_eq_norm])
    have h7 := (hWL v hvW _ h1).1 s hs (by rwa [hv]) hws
    have h8 := (hWL _ h2 v hvW).2
    dsimp only at h7 h8
    rw [hv, add_sub_cancel_left, map_smul, φ.right_inv h3] at h7
    rw [hv, ← sub_sub, φ.right_inv h4, norm_sub_rev (q.1 + q.2 • L c), ← sub_sub] at h8
    refine (h8.trans (mul_le_mul_of_nonneg_left h7 hK')).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h9 : K' * (ε / (K' + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact (by ring : _ = K' * (ε / (K' + 1)) * (‖c‖ * |q.2|)).trans_le
      ((mul_le_mul_of_nonneg_right h9 (by positivity)).trans_eq (by ring))

/-- Near an interior point the coordinates of a `C¹` triangulation are those of a linear star, up to
small errors, with any numbers of the vertices. -/
theorem IsOfClass.exists_isStar (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x) {N : ℕ}
    {e : Fin T.numVertices → Fin N} (he : Injective e) :
    ∃ (p : Fin N → E) (b : E → Fin N → ℝ) (ρ : E → ℝ), IsStar p (T.coordinatesIn e x) b ρ ∧
      (∀ z, ∀ i ∉ range e, b z i = 0) ∧
      (∀ ε > 0, ∀ᶠ y in 𝓝 x, ‖T.coordinatesIn e y - T.coordinatesIn e x -
        b (extChartAt I x y - extChartAt I x x)‖ ≤ ε * ‖extChartAt I x y - extChartAt I x x‖) ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ c : Fin N → ℝ, ∑ i, c i = 0 →
        (∀ i, c i ≠ 0 → 0 < T.coordinatesIn e y i) → ∀ᶠ q : E × ℝ in 𝓝 (extChartAt I x y, 0),
          ‖T.coordinatesIn e ((extChartAt I x).symm (q.1 + q.2 • ∑ i, c i • p i)) -
            T.coordinatesIn e ((extChartAt I x).symm q.1) - q.2 • c‖ ≤ ε * ‖c‖ * |q.2| := by
  obtain ⟨p, b, ρ, h, h1, h2⟩ := hT.exists_isStar_coordinates hx
  have hsub : ∀ f g : Fin T.numVertices → ℝ,
      extend e f 0 - extend e g (0 : Fin N → ℝ) = extend e (f - g) 0 := fun f g => by
    rw [← extend_sub, sub_zero]
  refine ⟨_, _, ρ, h.extend he, fun z i hi => extend_apply' _ _ _ hi, fun ε hε => ?_,
    fun ε hε => ?_⟩
  · filter_upwards [h1 ε hε] with y hy
    rwa [coordinatesIn, coordinatesIn, hsub, hsub, he.norm_extend_zero]
  · filter_upwards [h2 ε hε] with y hy c hc hc'
    have hce : extend e (fun v => c (e v)) 0 = c := by
      funext i
      by_cases hi : ∃ v, e v = i
      · obtain ⟨v, rfl⟩ := hi
        rw [he.extend_apply]
      · rw [extend_apply' _ _ _ hi]
        by_contra h
        have := hc' i fun h0 => h h0.symm
        rw [coordinatesIn, extend_apply' _ _ _ hi] at this
        exact lt_irrefl _ this
    filter_upwards [hy (fun v => c (e v)) (by rwa [← he.sum_extend_zero, hce]) fun v hv => by
      simpa only [coordinatesIn, he.extend_apply] using hc' (e v) hv] with q hq
    rw [sum_smul_extend he, coordinatesIn, coordinatesIn, hsub]
    rw [← he.norm_extend_zero, ← hsub, ← he.norm_extend_zero (fun v => c (e v)), hce,
      ← smul_zero q.2, extend_smul, hce] at hq
    simpa using hq

end TriangulationB

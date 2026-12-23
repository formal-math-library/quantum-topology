/-
Moving the avoided point of a homotopy of relative vector fields.
-/
import Canon.Lemmas.EulerStructure.BodyRetraction
import Canon.Lemmas.EulerStructure.Correspondence.Outward
import Canon.Lemmas.Manifold.TangentSection

/-!
# The avoided point of a homotopy of relative vector fields

Let `u` and `v` be relative vector fields on a manifold `M`, boundary and corners allowed, and let
`a` and `b` be points of one component `M₀` of `M`, inside or on the boundary.  If `u` and `v` are
homotopic on `M₀` without `a`, through fields without zeros directed outwards along the boundary,
then they are so on `M₀` without `b`.

For `a` and `b` in one small convex body `N` of a chart, the homotopy is kept outside of `N`.  On
the frontier of `N` it is averaged near `a` with a constant outward vector, when `a` lies on the
boundary of `M`.  It is extended to `N` without `b` along a retraction of `N` without `b` to the
frontier of `N`.

## Main result

* `ComparisonTheorems.EulerStructure.exists_homotopy_of_mem_connectedComponent`
-/

open Set Metric Filter Bundle
open scoped Manifold Topology

noncomputable section

namespace ComparisonTheorems.EulerStructure

open SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {u v : ∀ x : M, TangentSpace I x} {S : Set M} {p y : M}

variable (I) in
/-- The vector `w` at `y` is not zero, and at a boundary point it points outwards. -/
private def Good (y : M) (w : TangentSpace I y) : Prop :=
  w ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y w)

variable [IsManifold I 1 M]

/-- The fields `u` and `v` are homotopic on `S` through fields without zeros directed outwards
along the boundary. -/
private def HomotopicOn (u v : ∀ x : M, TangentSpace I x) (S : Set M) : Prop :=
  ∃ F : ℝ → ∀ y : M, TangentSpace I y,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ S) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, Good I y (F t y)) ∧ ∀ y ∈ S, F 0 y = u y ∧ F 1 y = v y

/-- A homotopy whose ends can be joined to `u` and `v` by straight lines gives a homotopy from `u`
to `v`. -/
private theorem HomotopicOn.of_segments
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M))
    {G : ℝ → ∀ y : M, TangentSpace I y}
    (hG : ContinuousOn (fun p : ℝ × M => (⟨p.2, G p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ S))
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, Good I y (G t y))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, Good I y ((1 - s) • u y + s • G 0 y))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, Good I y ((1 - s) • v y + s • G 1 y)) :
    HomotopicOn u v S := by
  let α : ℝ → ℝ := fun t => max 0 (1 - 3 * t)
  let β : ℝ → ℝ := fun t => max 0 (3 * t - 2)
  let τ : ℝ → ℝ := fun t => max 0 (min 1 (3 * t - 1))
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one
    (min_le_left _ _)⟩
  have hτ' : ContinuousOn (fun q : ℝ × M => (⟨q.2, G (τ q.1) q.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ S) := hG.comp (f := fun q : ℝ × M => (τ q.1, q.2))
        (Continuous.continuousOn (by fun_prop)) fun q hq => ⟨hτ _, hq.2⟩
  refine ⟨fun t y => α t • u y + (1 : ℝ) • ((1 - α t - β t) • G (τ t) y + β t • v y),
    Manifold.continuousOn_tangent_smul_add_smul (hu.comp continuous_snd).continuousOn
      (Manifold.continuousOn_tangent_smul_add_smul hτ' (hv.comp continuous_snd).continuousOn
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)))
      (Continuous.continuousOn (by fun_prop)) continuousOn_const, fun t ht y hy => ?_,
      fun y _ => ⟨?_, ?_⟩⟩
  · rcases le_total t (1 / 3) with h | h
    · have h2 : β t = 0 := max_eq_left (by linarith)
      have h3 : τ t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      have h4 : α t = 1 - 3 * t := max_eq_right (by linarith)
      convert h0 (3 * t) ⟨by linarith [ht.1], by linarith⟩ y hy using 1
      dsimp only
      rw [h2, h3, h4]
      module
    have h5 : α t = 0 := max_eq_left (by linarith)
    rcases le_total t (2 / 3) with h' | h'
    · have h2 : β t = 0 := max_eq_left (by linarith)
      convert hG' (τ t) (hτ t) y hy using 1
      dsimp only
      rw [h2, h5]
      module
    · have h2 : β t = 3 * t - 2 := max_eq_right (by linarith)
      have h3 : τ t = 1 := (max_eq_right (le_min zero_le_one (by linarith))).trans
        (min_eq_left (by linarith))
      convert h1 (3 - 3 * t) ⟨by linarith [ht.2], by linarith⟩ y hy using 1
      dsimp only
      rw [h2, h3, h5]
      module
  · simp [α, β]
  · norm_num [α, β]

/-! ### Coordinates in a chart -/

section Coordinates

variable {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → M}

theorem coord_symm (hy : y ∈ (extChartAt I p).source) (w : E) :
    tangentCoordChange I y p y (tangentCoordChange I p y y w) = w :=
  (tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩).trans (tangentCoordChange_self hy)

theorem symm_coord (hy : y ∈ (extChartAt I p).source) (w : TangentSpace I y) :
    tangentCoordChange I p y y (tangentCoordChange I y p y w) = w :=
  (tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source y))

private theorem mem_baseSet (hy : y ∈ (extChartAt I p).source) :
    y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
  rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]

/-- The coordinates of a continuous family of tangent vectors are continuous. -/
theorem continuousOn_coord {w : ∀ x, TangentSpace I (f x)}
    (h : ContinuousOn (fun x => (⟨f x, w x⟩ : TangentBundle I M)) s)
    (hs : ∀ x ∈ s, f x ∈ (extChartAt I p).source) :
    ContinuousOn (fun x => tangentCoordChange I (f x) p (f x) (w x)) s :=
  continuous_snd.comp_continuousOn ((trivializationAt E (TangentSpace I) p).continuousOn.comp h
    fun x hx => (Trivialization.mem_source _).2 (mem_baseSet (hs x hx)))

/-- Tangent vectors with continuous coordinates are continuous. -/
theorem continuousOn_symm_coord {w : X → E} (hf : ContinuousOn f s)
    (hw : ContinuousOn w s) (hs : ∀ x ∈ s, f x ∈ (extChartAt I p).source) :
    ContinuousOn (fun x => (⟨f x, tangentCoordChange I p (f x) (f x) (w x)⟩ : TangentBundle I M))
      s := by
  refine ((trivializationAt E (TangentSpace I) p).continuousOn_symm.comp (hf.prodMk hw)
    fun x hx => ⟨mem_baseSet (hs x hx), mem_univ _⟩).congr fun x hx => ?_
  have h1 := (trivializationAt E (TangentSpace I) p).symm_apply_apply_mk (mem_baseSet (hs x hx))
    (tangentCoordChange I p (f x) (f x) (w x))
  have h2 : (trivializationAt E (TangentSpace I) p
      ⟨f x, tangentCoordChange I p (f x) (f x) (w x)⟩).2 = w x := coord_symm (hs x hx) (w x)
  rw [h2] at h1
  exact congrArg (fun z : TangentSpace I (f x) => (⟨f x, z⟩ : TangentBundle I M)) h1.symm

/-- The points of the boundary in a chart. -/
theorem mem_boundary_iff (hy : y ∈ (extChartAt I p).source) :
    y ∈ I.boundary M ↔ extChartAt I p y ∉ interior (range I) := by
  have hy' : y ∈ (chartAt H p).source := extChartAt_source I p ▸ hy
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  refine not_congr ((I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H p)
    hy').trans ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h,
      fun h => ?_⟩)
  exact (chartAt H p).mem_interior_extend_target ((chartAt H p).map_source hy') h

end Coordinates

omit [IsManifold I 1 M] in
/-- Small balls of a chart lie in a given neighbourhood. -/
private theorem exists_ball {U : Set M} (hU : U ∈ 𝓝 p) {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, r ≤ ε ∧
    range I ∩ closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      ∀ y ∈ (extChartAt I p).source,
        extChartAt I p y ∈ closedBall (extChartAt I p p) r → y ∈ U := by
  have h1 := extChartAt_preimage_mem_nhdsWithin (I := I) (nhdsWithin_univ p ▸ hU : U ∈ 𝓝[univ] p)
  rw [preimage_univ, univ_inter] at h1
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.inter_mem (extChartAt_target_mem_nhdsWithin p) h1)
  refine ⟨min ε (δ / 2), by positivity, min_le_left _ _, fun z hz => (hb ⟨?_, hz.1⟩).1,
    fun y hy hyr => ?_⟩
  · exact closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ)) hz.2
  · have h2 := (hb ⟨closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ)) hyr,
      extChartAt_target_subset_range p ((extChartAt I p).map_source hy)⟩).2
    rwa [mem_preimage, (extChartAt I p).left_inv hy] at h2

/-- Near `p` the coordinates of a continuous field are near those at `p`. -/
private theorem coord_near (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M)) (p : M) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝 p,
      ‖tangentCoordChange I y p y (u y) - tangentCoordChange I p p p (u p)‖ < ε := by
  have h1 : ContinuousOn (fun y => tangentCoordChange I y p y (u y)) (extChartAt I p).source :=
    continuousOn_coord hu.continuousOn fun y hy => hy
  filter_upwards [(h1.continuousAt (extChartAt_source_mem_nhds p)).eventually (ball_mem_nhds _ hε)]
    with y hy using mem_ball_iff_norm.1 hy

/-- Near a point `p` the coordinates of two relative vector fields `u` and `v` lie in convex sets of
nonzero vectors which, when `p` is a boundary point, are directed outwards and have a common
element. -/
private theorem exists_convex (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v)
    (p : M) : ∃ r > 0, range I ∩ closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      ∃ (A B : Set E) (ω : E), Convex ℝ A ∧ Convex ℝ B ∧ 0 ∉ A ∧ 0 ∉ B ∧
        ∀ y ∈ (extChartAt I p).source, extChartAt I p y ∈ closedBall (extChartAt I p p) r →
          tangentCoordChange I y p y (u y) ∈ A ∧ tangentCoordChange I y p y (v y) ∈ B ∧
            (y ∈ I.boundary M → ω ∈ A ∧ ω ∈ B ∧ ∀ w ∈ A ∪ B, ∀ᶠ t : ℝ in 𝓝[>] 0,
              extChartAt I p y - t • w ∈ interior (range I)) := by
  have hself : ∀ w : TangentSpace I p, tangentCoordChange I p p p w = w := fun w =>
    tangentCoordChange_self (mem_extChartAt_source p)
  by_cases hp : p ∈ I.boundary M
  · have hu' : ∀ᶠ t : ℝ in 𝓝[>] 0,
        extChartAt I p p - t • tangentCoordChange I p p p (u p) ∈ interior (range I) := by
      rw [hself]
      exact hu.2.2 p hp
    have hv' : ∀ᶠ t : ℝ in 𝓝[>] 0,
        extChartAt I p p - t • tangentCoordChange I p p p (v p) ∈ interior (range I) := by
      rw [hself]
      exact hv.2.2 p hp
    have hu1 := fun ε : ℝ => coord_near hu.1 p (ε := ε)
    have hv1 := fun ε : ℝ => coord_near hv.1 p (ε := ε)
    generalize tangentCoordChange I p p p (u p) = u₀ at hu' hu1
    generalize tangentCoordChange I p p p (v p) = v₀ at hv' hv1
    obtain ⟨δ, ⟨h1, h2⟩, hδ : 0 < δ⟩ := ((hu'.and hv').and self_mem_nhdsWithin).exists
    obtain ⟨ε, hε, h3, h4⟩ : ∃ ε > 0, ball (extChartAt I p p - δ • u₀) ε ⊆ interior (range I) ∧
        ball (extChartAt I p p - δ • v₀) ε ⊆ interior (range I) := by
      obtain ⟨a, ha, h3⟩ := Metric.isOpen_iff.1 isOpen_interior _ h1
      obtain ⟨b, hb, h4⟩ := Metric.isOpen_iff.1 isOpen_interior _ h2
      exact ⟨min a b, lt_min ha hb, (ball_subset_ball (min_le_left _ _)).trans h3,
        (ball_subset_ball (min_le_right _ _)).trans h4⟩
    have hεδ : 0 < ε / (2 * δ) := by positivity
    obtain ⟨r, hr, hrε, hrt, hrU⟩ := exists_ball (I := I) (p := p)
      ((hu1 _ hεδ).and (hv1 _ hεδ)) (ε := ε / 4) (by positivity)
    let O : Set E := {w | ∀ z ∈ closedBall (extChartAt I p p) r, z - δ • w ∈ interior (range I)}
    -- vectors near the one at `p` belong to the set
    have hO : ∀ w₀ w : E, ball (extChartAt I p p - δ • w₀) ε ⊆ interior (range I) →
        ‖w - w₀‖ < ε / (2 * δ) → w ∈ O := fun w₀ w h0 hw z hz => h0 <| by
      rw [mem_ball_iff_norm, show z - δ • w - (extChartAt I p p - δ • w₀) =
        (z - extChartAt I p p) - δ • (w - w₀) by module]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      have h5 : δ * ‖w - w₀‖ < δ * (ε / (2 * δ)) := mul_lt_mul_of_pos_left hw hδ
      rw [show δ * (ε / (2 * δ)) = ε / 2 by field_simp] at h5
      linarith [mem_closedBall_iff_norm.1 hz]
    have hOc : Convex ℝ O := fun w hw w' hw' a b ha hb hab z hz => by
      have h5 := I.convex_range.interior (hw z hz) (hw' z hz) ha hb hab
      convert h5 using 1
      obtain rfl : b = 1 - a := by linarith
      module
    have hO0 : (0 : E) ∉ O := fun h => hp.2 <| by
      simpa using h _ (mem_closedBall_self hr.le)
    have hω : u₀ ∈ O := hO u₀ u₀ h3 (by rwa [sub_self, norm_zero])
    refine ⟨r, hr, hrt, O, O, u₀, hOc, hOc, hO0, hO0, fun y hy hyr =>
      ⟨hO u₀ _ h3 (hrU y hy hyr).1, hO v₀ _ h4 (hrU y hy hyr).2, fun _ => ⟨hω, hω, fun w hw => ?_⟩⟩⟩
    rw [union_self] at hw
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have h5 := I.convex_range.add_smul_sub_mem_interior
      (extChartAt_target_subset_range p ((extChartAt I p).map_source hy)) (hw _ hyr) (t := t / δ)
      ⟨div_pos ht.1 hδ, (div_le_one hδ).2 ht.2.le⟩
    convert h5 using 1
    rw [sub_sub_cancel_left, smul_neg, smul_smul, div_mul_cancel₀ _ hδ.ne', sub_eq_add_neg]
  · have hpi : ∀ᶠ y in 𝓝 p, y ∉ I.boundary M :=
      (I.isClosed_boundary (n := 1) one_ne_zero).isOpen_compl.mem_nhds hp
    have hu0 : 0 < ‖tangentCoordChange I p p p (u p)‖ :=
      norm_pos_iff.2 ((hself _).trans_ne (hu.2.1 p))
    have hv0 : 0 < ‖tangentCoordChange I p p p (v p)‖ :=
      norm_pos_iff.2 ((hself _).trans_ne (hv.2.1 p))
    obtain ⟨r, hr, -, hrt, hrU⟩ := exists_ball (I := I) (p := p)
      ((coord_near hu.1 p hu0).and ((coord_near hv.1 p hv0).and hpi)) one_pos
    refine ⟨r, hr, hrt, ball _ _, ball _ _, 0, convex_ball _ _, convex_ball _ _, ?_, ?_,
      fun y hy hyr => ⟨mem_ball_iff_norm.2 (hrU y hy hyr).1, mem_ball_iff_norm.2 (hrU y hy hyr).2.1,
        fun h => absurd h (hrU y hy hyr).2.2⟩⟩
    · simp
    · simp

omit [IsManifold I 1 M] in
/-- Vectors directed into the interior of the model from one point form a convex set. -/
private theorem convex_out (z : E) :
    Convex ℝ {w : E | ∀ᶠ t : ℝ in 𝓝[>] 0, z - t • w ∈ interior (range I)} := by
  intro w hw w' hw' a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [mem_ofPred_eq] at hw hw' ⊢
  filter_upwards [hw, hw'] with t h1 h2
  have h3 := I.convex_range.interior h1 h2 ha hb hab
  convert h3 using 1
  module

variable [FiniteDimensional ℝ E]

/-- A tangent vector is good when its coordinates are. -/
private theorem good_symm_coord (hy : y ∈ (extChartAt I p).source) {w : E} (hw : w ≠ 0)
    (h : y ∈ I.boundary M → ∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt I p y - t • w ∈ interior (range I)) :
    Good I y (tangentCoordChange I p y y w) := by
  refine ⟨fun h0 => hw ((coord_symm hy w).symm.trans ((congrArg _ h0).trans (map_zero _))),
    fun hb => (isOutward_iff_extChartAt hy hb).2 ?_⟩
  rw [coord_symm hy]
  exact h hb

/-- The coordinates of a good tangent vector. -/
private theorem Good.coord {w : TangentSpace I y} (h : Good I y w)
    (hy : y ∈ (extChartAt I p).source) : tangentCoordChange I y p y w ≠ 0 ∧
      (y ∈ I.boundary M → ∀ᶠ t : ℝ in 𝓝[>] 0,
        extChartAt I p y - t • tangentCoordChange I y p y w ∈ interior (range I)) :=
  ⟨fun h0 => h.1 ((symm_coord hy w).symm.trans ((congrArg _ h0).trans (map_zero _))),
    fun hb => (isOutward_iff_extChartAt hy hb).1 (h.2 hb)⟩

variable [T2Space M]

/-- **One step.**  In a small convex body of a chart the avoided point can be moved. -/
private theorem HomotopicOn.move (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v)
    {D : Set M} {r : ℝ} (hrt : range I ∩ closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target)
    (hD : ∀ y ∈ (extChartAt I p).source, extChartAt I p y ∈ closedBall (extChartAt I p p) r → y ∈ D)
    {A B : Set E} {ω : E} (hA : Convex ℝ A) (hB : Convex ℝ B) (hA0 : 0 ∉ A) (hB0 : 0 ∉ B)
    (hAB : ∀ y ∈ (extChartAt I p).source, extChartAt I p y ∈ closedBall (extChartAt I p p) r →
      tangentCoordChange I y p y (u y) ∈ A ∧ tangentCoordChange I y p y (v y) ∈ B ∧
        (y ∈ I.boundary M → ω ∈ A ∧ ω ∈ B ∧ ∀ w ∈ A ∪ B, ∀ᶠ t : ℝ in 𝓝[>] 0,
          extChartAt I p y - t • w ∈ interior (range I)))
    {a b : M} (ha : a ∈ (extChartAt I p).source)
    (har : extChartAt I p a ∈ ball (extChartAt I p p) r) (hb : b ∈ (extChartAt I p).source)
    (hbr : extChartAt I p b ∈ ball (extChartAt I p p) r) (h : HomotopicOn u v (D \ {a})) :
    HomotopicOn u v (D \ {b}) := by
  classical
  obtain ⟨F, hF, hF', hF01⟩ := h
  set c := extChartAt I p
  let N : Set E := range I ∩ closedBall (c p) r
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 har)
  have hcI : ∀ y ∈ c.source, c y ∈ range I := fun y hy =>
    extChartAt_target_subset_range p (c.map_source hy)
  -- the body `N`, its image `K` in the manifold and the inner part `V`
  have hNk : IsCompact N := (isCompact_closedBall _ _).inter_left I.isClosed_range
  have hNi : interior (range I) ∩ ball (c p) r ⊆ interior N := interior_maximal
    (inter_subset_inter interior_subset ball_subset_closedBall) (isOpen_interior.inter isOpen_ball)
  have hNne : (interior N).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (I.range_subset_closure_interior
      (hcI p (mem_extChartAt_source p))) _ isOpen_ball (mem_ball_self hr)
    exact ⟨z, hNi ⟨hz', hz⟩⟩
  let K : Set M := c.source ∩ c ⁻¹' closedBall (c p) r
  let V : Set M := c.source ∩ c ⁻¹' ball (c p) r
  have hVo : IsOpen V := isOpen_extChartAt_preimage' p isOpen_ball
  have hVK : V ⊆ K := fun y hy => ⟨hy.1, ball_subset_closedBall hy.2⟩
  have hKN : c.symm '' N = K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c.map_target (hrt hz), by rw [mem_preimage, c.right_inv (hrt hz)]; exact hz.2⟩
    · exact fun hy => ⟨c y, ⟨hcI y hy.1, hy.2⟩, c.left_inv hy.1⟩
  have hKc : IsClosed K := hKN ▸ (hNk.image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hrt)).isClosed
  -- the retraction of `N` without a point to its frontier, seen in the manifold
  obtain ⟨ρ, hρ, hρN, hρf⟩ := exists_retraction_frontier
    (I.convex_range.inter (convex_closedBall _ _)) hNk hNne (b := c b)
      ⟨hcI b hb, ball_subset_closedBall hbr⟩
  let W : Set M := c.source ∩ c ⁻¹' frontier N
  have hWK : W ⊆ K := fun y hy => ⟨hy.1, (hNk.isClosed.frontier_subset hy.2).2⟩
  have hW : ∀ y ∈ K, y ∈ I.boundary M ∨ y ∉ V → y ∈ W := fun y hy h =>
    ⟨hy.1, subset_closure ⟨hcI y hy.1, hy.2⟩, fun hi => by
      have h1 := interior_inter.subset hi
      rw [interior_closedBall _ hr.ne'] at h1
      exact h.elim (fun hyb => (mem_boundary_iff hy.1).1 hyb h1.1) fun hyV => hyV ⟨hy.1, h1.2⟩⟩
  have hW' : ∀ y ∈ W, y ∈ I.boundary M ∨ c y ∉ ball (c p) r := fun y hy => by
    by_contra! h
    refine hy.2.2 (hNi ⟨?_, h.2⟩)
    by_contra h1
    exact h.1 ((mem_boundary_iff hy.1).2 h1)
  let R : M → M := fun y => c.symm (ρ (c y))
  have hcb : ∀ y ∈ K, y ≠ b → c y ≠ c b := fun y hy hyb e => hyb (c.injOn hy.1 hb e)
  have hρt : ∀ y ∈ K, y ≠ b → ρ (c y) ∈ c.target := fun y hy hyb =>
    hrt (hNk.isClosed.frontier_subset (hρN _ (hcb y hy hyb)))
  have hR : ∀ y ∈ K, y ≠ b → R y ∈ W := fun y hy hyb => ⟨c.map_target (hρt y hy hyb), by
    rw [mem_preimage, c.right_inv (hρt y hy hyb)]
    exact hρN _ (hcb y hy hyb)⟩
  have hRf : ∀ y ∈ W, y ≠ b → R y = y := fun y hy hyb => by
    show c.symm (ρ (c y)) = y
    rw [hρf _ hy.2 (hcb y (hWK hy) hyb), c.left_inv hy.1]
  have hRc : ContinuousOn R (K \ {b}) := (continuousOn_extChartAt_symm p).comp (hρ.comp
    ((continuousOn_extChartAt p).mono fun y hy => hy.1.1) fun y hy => hcb y hy.1 hy.2)
      fun y hy => hρt y hy.1 hy.2
  -- a cutoff function which is one near `a`
  obtain ⟨χ, hχc, hχ01, hχ0, hχ1⟩ : ∃ χ : M → ℝ, ContinuousOn χ c.source ∧
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, c y ∉ ball (c p) r → χ y = 0) ∧ ∀ᶠ y in 𝓝 a, χ y = 1 := by
    obtain ⟨δ, hδ, hδr⟩ := Metric.isOpen_iff.1 isOpen_ball _ har
    refine ⟨fun y => max 0 (min 1 (2 - 2 / δ * dist (c y) (c a))), ?_, fun y => ⟨le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩, fun y hy => max_eq_left ((min_le_right _ _).trans ?_),
      ?_⟩
    · have h1 := continuousOn_extChartAt (I := I) p
      fun_prop
    · have h1 : δ ≤ dist (c y) (c a) := not_lt.1 fun h => hy (hδr h)
      have h2 : 2 / δ * δ ≤ 2 / δ * dist (c y) (c a) := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [div_mul_cancel₀ _ hδ.ne'] at h2
      linarith
    · have h1 : ContinuousAt c a := (continuousOn_extChartAt p).continuousAt
        ((isOpen_extChartAt_source p).mem_nhds ha)
      filter_upwards [h1.eventually (ball_mem_nhds _ (half_pos hδ))] with y hy
      have h2 : 2 / δ * dist (c y) (c a) ≤ 2 / δ * (δ / 2) :=
        mul_le_mul_of_nonneg_left (mem_ball.1 hy).le (by positivity)
      rw [show 2 / δ * (δ / 2) = 1 by field_simp] at h2
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  -- the homotopy on the frontier of `N`, in coordinates
  let Φ : ℝ → M → E := fun t z => (1 - χ z) • tangentCoordChange I z p z (F t z) + χ z • ω
  have hΦc : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 1 ×ˢ W) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    by_cases hza : z = a
    · subst hza
      have h1 : ∀ᶠ q : ℝ × M in 𝓝 (t, z), Φ q.1 q.2 = ω := by
        filter_upwards [continuous_snd.continuousAt.eventually hχ1] with q hq
        simp [Φ, hq]
      exact continuousWithinAt_const.congr_of_eventuallyEq (nhdsWithin_le_nhds h1) h1.self_of_nhds
    · have h1 : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 1 ×ˢ (W \ {a})) := by
        have h2 := continuousOn_coord (p := p) (hF.mono (prod_mono subset_rfl
          (sdiff_subset_sdiff_left fun y hy => hD y hy.1 (hWK hy).2))) fun q hq => hq.2.1.1
        have h3 : ContinuousOn (fun q : ℝ × M => χ q.2) (Icc 0 1 ×ˢ (W \ {a})) :=
          hχc.comp continuousOn_snd fun q hq => hq.2.1.1
        exact ((continuousOn_const.sub h3).smul h2).add (h3.smul continuousOn_const)
      refine (h1 (t, z) ⟨ht, hz, hza⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_ne.preimage continuous_snd).mem_nhds (show (t, z).2 ≠ a from hza))] with q hq hq'
      exact ⟨hq.1, hq.2, hq'⟩
  have hΦ0 : ∀ t, ∀ z, c z ∉ ball (c p) r → Φ t z = tangentCoordChange I z p z (F t z) :=
    fun t z hz => by simp [Φ, hχ0 z hz]
  have hne0 : ∀ z ∈ c.source, z ∈ I.boundary M → ∀ w : E,
      (∀ᶠ t : ℝ in 𝓝[>] 0, c z - t • w ∈ interior (range I)) → w ≠ 0 := by
    rintro z hz hzb w hw rfl
    obtain ⟨t, ht⟩ := hw.exists
    rw [smul_zero, sub_zero] at ht
    exact (mem_boundary_iff hz).1 hzb ht
  have hΦg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ W, Φ t z ≠ 0 ∧ (z ∈ I.boundary M →
      ∀ᶠ s : ℝ in 𝓝[>] 0, c z - s • Φ t z ∈ interior (range I)) := by
    intro t ht z hz
    have hzD := hD z hz.1 (hWK hz).2
    rcases hW' z hz with hzb | hzr
    · obtain ⟨hωA, -, hω⟩ := (hAB z hz.1 (hWK hz).2).2.2 hzb
      have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, c z - s • Φ t z ∈ interior (range I) := by
        by_cases hza : z = a
        · have h2 : Φ t z = ω := by simp [Φ, hza, hχ1.self_of_nhds]
          rw [h2]
          exact hω ω (Or.inl hωA)
        · exact convex_out (c z) (((hF' t ht z ⟨hzD, hza⟩).coord hz.1).2 hzb) (hω ω (Or.inl hωA))
            (sub_nonneg.2 (hχ01 z).2) (hχ01 z).1 (sub_add_cancel _ _)
      exact ⟨hne0 z hz.1 hzb _ h1, fun _ => h1⟩
    · rw [hΦ0 t z hzr]
      exact (hF' t ht z ⟨hzD, fun e => hzr (by rw [show z = a from e]; exact har)⟩).coord hz.1
  let G : ℝ → ∀ y : M, TangentSpace I y := fun t y =>
    if y ∈ K then tangentCoordChange I p y y (Φ t (R y)) else F t y
  have hGK : ∀ t, ∀ y ∈ K, G t y = tangentCoordChange I p y y (Φ t (R y)) := fun t y hy => if_pos hy
  have hGK' : ∀ t, ∀ y ∉ K, G t y = F t y := fun t y hy => if_neg hy
  -- the ends of the homotopy are joined to the fields by straight lines
  have hseg : ∀ (w : ∀ x : M, TangentSpace I x) (O : Set E) (t : ℝ), Convex ℝ O → 0 ∉ O →
      (∀ y ∈ K, tangentCoordChange I y p y (w y) ∈ O ∧ (y ∈ I.boundary M → ω ∈ O ∧
        ∀ x ∈ O, ∀ᶠ s : ℝ in 𝓝[>] 0, c y - s • x ∈ interior (range I))) →
      (∀ y ∈ D \ {a}, F t y = w y) → (∀ y, Good I y (w y)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D \ {b}, Good I y ((1 - s) • w y + s • G t y) := by
    intro w O t hO hO0 hK hFw hw s hs y hy
    by_cases hyK : y ∈ K
    · have h1 : Φ t (R y) ∈ O := by
        have hz := hR y hyK hy.2
        have hzK := hK _ (hWK hz)
        rcases hW' _ hz with hzb | hzr
        · by_cases hza : R y = a
          · have h2 : Φ t (R y) = ω := by simp [Φ, hza, hχ1.self_of_nhds]
            rw [h2]
            exact (hzK.2 hzb).1
          · have h2 := hFw (R y) ⟨hD _ hz.1 (hWK hz).2, hza⟩
            have h3 := hO hzK.1 (hzK.2 hzb).1 (sub_nonneg.2 (hχ01 (R y)).2) (hχ01 (R y)).1
              (sub_add_cancel _ _)
            rw [← h2] at h3
            exact h3
        · rw [hΦ0 t _ hzr, hFw (R y) ⟨hD _ hz.1 (hWK hz).2,
            fun e => hzr (by rw [show R y = a from e]; exact har)⟩]
          exact hzK.1
      have h2 := hO (hK y hyK).1 h1 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
      have h3 := good_symm_coord hyK.1 (fun h0 => hO0 (h0 ▸ h2))
        fun hyb => ((hK y hyK).2 hyb).2 _ h2
      rw [map_add, map_smul, map_smul, symm_coord hyK.1] at h3
      rw [hGK t y hyK]
      exact h3
    · have hya : y ≠ a := fun e => hyK (hVK (by rw [e]; exact ⟨ha, har⟩))
      rw [hGK' t y hyK, hFw y ⟨hy.1, hya⟩, ← add_smul, sub_add_cancel, one_smul]
      exact hw y
  have hside := fun y (hy : y ∈ K) => hAB y hy.1 hy.2
  refine HomotopicOn.of_segments hu.1 hv.1 (G := G) ?_ (fun t ht y hy => ?_)
    (hseg u A 0 hA hA0 (fun y hy => ⟨(hside y hy).1, fun hyb => ⟨((hside y hy).2.2 hyb).1,
      fun x hx => ((hside y hy).2.2 hyb).2.2 x (Or.inl hx)⟩⟩) (fun y hy => (hF01 y hy).1)
      fun y => ⟨hu.2.1 y, hu.2.2 y⟩)
    (hseg v B 1 hB hB0 (fun y hy => ⟨(hside y hy).2.1, fun hyb => ⟨((hside y hy).2.2 hyb).2.1,
      fun x hx => ((hside y hy).2.2 hyb).2.2 x (Or.inr hx)⟩⟩) (fun y hy => (hF01 y hy).2)
      fun y => ⟨hv.2.1 y, hv.2.2 y⟩)
  · have h1 : (fun q : ℝ × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle I M)) = fun q : ℝ × M =>
        if q.2 ∈ K then (⟨q.2, tangentCoordChange I p q.2 q.2 (Φ q.1 (R q.2))⟩ : TangentBundle I M)
          else ⟨q.2, F q.1 q.2⟩ := by
      funext q
      by_cases hq : q.2 ∈ K
      · rw [if_pos hq, hGK _ _ hq]
      · rw [if_neg hq, hGK' _ _ hq]
    rw [h1]
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h2 : q.2 ∈ frontier K := continuous_snd.frontier_preimage_subset K hq.2
      have h3 : q.2 ∈ K := hKc.frontier_subset h2
      have h4 : q.2 ∉ V := fun h => h2.2 (interior_maximal hVK hVo h)
      rw [hRf _ (hW _ h3 (Or.inr h4)) hq.1.2.2, hΦ0 _ _ fun h => h4 ⟨h3.1, h⟩, symm_coord h3.1]
    · have h2 : closure {q : ℝ × M | q.2 ∈ K} = {q | q.2 ∈ K} :=
        (hKc.preimage continuous_snd).closure_eq
      rw [h2]
      exact continuousOn_symm_coord continuousOn_snd (hΦc.comp (f := fun q : ℝ × M => (q.1, R q.2))
        (continuousOn_fst.prodMk (hRc.comp continuousOn_snd fun q hq => ⟨hq.2, hq.1.2.2⟩))
          fun q hq => ⟨hq.1.1, hR _ hq.2 hq.1.2.2⟩) fun q hq => hq.2.1
    · refine hF.mono fun q hq => ⟨hq.1.1, hq.1.2.1, fun e => ?_⟩
      have h2 : closure {q : ℝ × M | q.2 ∉ K} ⊆ {q | q.2 ∉ V} :=
        (hVo.isClosed_compl.preimage continuous_snd).closure_subset_iff.2
          fun z (hz : z.2 ∉ K) (hzV : z.2 ∈ V) => hz (hVK hzV)
      exact h2 hq.2 (by rw [show q.2 = a from e]; exact ⟨ha, har⟩)
  · by_cases hyK : y ∈ K
    · rw [hGK t y hyK]
      have hz := hR y hyK hy.2
      refine good_symm_coord hyK.1 (hΦg t ht _ hz).1 fun hyb => ?_
      have hyW := hW y hyK (Or.inl hyb)
      rw [hRf y hyW hy.2]
      exact (hΦg t ht y hyW).2 hyb
    · rw [hGK' t y hyK]
      exact hF' t ht y ⟨hy.1, fun e => hyK (hVK (by rw [show y = a from e]; exact ⟨ha, har⟩))⟩

/-- **The avoided point can be chosen.**  Let `u` and `v` be relative vector fields and let `a` and
`b` be points of one component of the manifold.  If `u` and `v` are homotopic on the component
without `a`, through fields without zeros directed outwards along the boundary, then they are so on
the component without `b`. -/
theorem exists_homotopy_of_mem_connectedComponent (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v) {a b : M} (hab : b ∈ connectedComponent a)
    (h : ∃ F : ℝ → ∀ y : M, TangentSpace I y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
        (Icc 0 1 ×ˢ (connectedComponent a \ {a})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent a \ {a},
        F t y ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y (F t y))) ∧
      ∀ y ∈ connectedComponent a \ {a}, F 0 y = u y ∧ F 1 y = v y) :
    ∃ F : ℝ → ∀ y : M, TangentSpace I y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
        (Icc 0 1 ×ˢ (connectedComponent b \ {b})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent b \ {b},
        F t y ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y (F t y))) ∧
      ∀ y ∈ connectedComponent b \ {b}, F 0 y = u y ∧ F 1 y = v y := by
  rw [← connectedComponent_eq hab]
  refine isPreconnected_connectedComponent.induction₂' (fun x y =>
    HomotopicOn u v (connectedComponent a \ {x}) → HomotopicOn u v (connectedComponent a \ {y}))
    (fun p hp => ?_) (fun _ _ _ _ _ _ h1 h2 h3 => h2 (h1 h3)) mem_connectedComponent hab h
  obtain ⟨r, hr, hrt, A, B, ω, hA, hB, hA0, hB0, hAB⟩ := exists_convex hu hv p
  have hD : ∀ y ∈ (extChartAt I p).source, extChartAt I p y ∈ closedBall (extChartAt I p p) r →
      y ∈ connectedComponent a := by
    intro y hy hyr
    have h1 : IsPreconnected
        ((extChartAt I p).symm '' (range I ∩ closedBall (extChartAt I p p) r)) :=
      (I.convex_range.inter (convex_closedBall _ _)).isPreconnected.image _
        ((continuousOn_extChartAt_symm p).mono hrt)
    rw [connectedComponent_eq hp]
    refine h1.subset_connectedComponent ⟨extChartAt I p p, ⟨?_, mem_closedBall_self hr.le⟩,
      (extChartAt I p).left_inv (mem_extChartAt_source p)⟩ ⟨extChartAt I p y, ⟨?_, hyr⟩,
        (extChartAt I p).left_inv hy⟩
    · exact extChartAt_target_subset_range p (mem_extChartAt_target p)
    · exact extChartAt_target_subset_range p ((extChartAt I p).map_source hy)
  have hp' := mem_extChartAt_source (I := I) p
  refine nhdsWithin_le_nhds ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt p).preimage_mem_nhds
      (ball_mem_nhds (extChartAt I p p) hr)] with y hy hyr
  exact ⟨HomotopicOn.move hu hv hrt hD hA hB hA0 hB0 hAB hp' (mem_ball_self hr) hy hyr,
    HomotopicOn.move hu hv hrt hD hA hB hA0 hB0 hAB hy hyr hp' (mem_ball_self hr)⟩

end ComparisonTheorems.EulerStructure

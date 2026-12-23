/-
Thin tubes about saddles exist.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.FlowProduct

/-!
# Existence of saddle tubes

Saddles at one height between two levels without other zeros have boxes thin enough for slabs, and
thin enough for the landings of the faces to lie in any given neighbourhood of the feet, the
points of the lower level whose orbits run into the saddles.

## Main results

* `Sutured.exists_isSaddleTube`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real

noncomputable section

namespace Sutured

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {m : ℕ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {β c : ℝ}
  {p : Fin m → M} {k : Fin m → Fin 3} {Φ : Fin m → OpenPartialHomeomorph M E3}

/-- The linear flow between two parameters of a box stays in it. -/
private theorem bounds_of_mem_uIcc {σ : ℝ} {u : E2} {t s R : ℝ} (hs : s ∈ uIcc 0 t)
    (hσ : |σ| ≤ R) (hu : ‖u‖ ≤ R) (hσ' : exp (-t) * |σ| ≤ R) (hu' : exp t * ‖u‖ ≤ R) :
    |exp (-s) * σ| ≤ R ∧ ‖exp s • u‖ ≤ R := by
  rw [abs_mul, abs_exp, norm_smul, norm_eq_abs, abs_exp]
  rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(mul_le_of_le_one_left (abs_nonneg σ) (exp_le_one_iff.2 (by linarith))).trans hσ,
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 h2) (norm_nonneg u)).trans hu'⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (abs_nonneg σ)).trans hσ',
      (mul_le_of_le_one_left (norm_nonneg u) (exp_le_one_iff.2 h2)).trans hu⟩

/-- The point of a box by saddle and coordinates. -/
private def boxPoint (k : Fin m → Fin 3) (Φ : Fin m → OpenPartialHomeomorph M E3)
    (a : Fin m × ℝ × E2) : M :=
  saddleBoxPoint k Φ a.1 a.2.1 a.2.2

/-- The zeros between the levels are saddles at one height, and cubes of radius `R` in their charts
lie between the levels. -/
private structure IsSaddleBox (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (Θ : ℝ → M → M)
    (β c : ℝ) (p : Fin m → M) (k : Fin m → Fin 3) (Φ : Fin m → OpenPartialHomeomorph M E3)
    (R : ℝ) : Prop where
  flow : IsHeightFlow v g Θ
  chart : ∀ i, IsSaddleChart v (p i) (k i) (Φ i)
  injective : Injective p
  zeros : ∀ q, g q ∈ Icc β 0 → v q = 0 → q ∈ range p
  height : ∀ i, g (p i) = c
  lower_lt : β < c
  neg : c < 0
  radius_pos : 0 < R
  box : ∀ i σ u, |σ| ≤ R → ‖u‖ ≤ R →
    axialPoint (k i) σ u ∈ (Φ i).target ∧ g (saddleBoxPoint k Φ i σ u) ∈ Ioo β 0

omit [T2Space M] [CompactSpace M] in
/-- Small cubes lie between the levels. -/
private theorem exists_isSaddleBox (h : IsHeightFlow v g Θ)
    (hΦ : ∀ i, IsSaddleChart v (p i) (k i) (Φ i)) (hp : Injective p)
    (hzero : ∀ q, g q ∈ Icc β 0 → v q = 0 → q ∈ range p) (hgp : ∀ i, g (p i) = c)
    (hβc : β < c) (hc : c < 0) : ∃ R, IsSaddleBox v g Θ β c p k Φ R := by
  have hgc := h.contMDiff_height.continuous
  have hev : ∀ᶠ a in 𝓝 ((0 : ℝ), (0 : E2)), ∀ i, axialPoint (k i) a.1 a.2 ∈ (Φ i).target ∧
      g (saddleBoxPoint k Φ i a.1 a.2) ∈ Ioo β 0 := by
    refine eventually_all.2 fun i => ?_
    have h1 : ContinuousAt (fun a : ℝ × E2 => axialPoint (k i) a.1 a.2) (0, 0) :=
      (continuous_axialPoint (k i)).continuousAt
    have ht : axialPoint (k i) 0 0 ∈ (Φ i).target := by
      rw [axialPoint_zero]; exact (hΦ i).zero_mem_target
    have h2 : ContinuousAt (fun a : ℝ × E2 => g (saddleBoxPoint k Φ i a.1 a.2)) (0, 0) :=
      hgc.continuousAt.comp (((Φ i).continuousAt_symm ht).comp (f := fun a : ℝ × E2 =>
        axialPoint (k i) a.1 a.2) h1)
    refine (h1.eventually ((Φ i).open_target.mem_nhds ht)).and
      (h2.eventually (isOpen_Ioo.mem_nhds ?_))
    show g ((Φ i).symm (axialPoint (k i) 0 0)) ∈ Ioo β 0
    rw [axialPoint_zero, (hΦ i).symm_zero, hgp]
    exact ⟨hβc, hc⟩
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  refine ⟨R, h, hΦ, hp, hzero, hgp, hβc, hc, hR, fun i σ u hσ hu => hsub (x := (σ, u)) ?_ i⟩
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, dist_zero_right, sub_zero]
  exact ⟨hσ, hu⟩

namespace IsSaddleBox

variable {R : ℝ} (hB : IsSaddleBox v g Θ β c p k Φ R)

include hB

omit [CompactSpace M] in
private theorem flow_point {i : Fin m} {σ t : ℝ} {u : E2} (h1 : |σ| ≤ R) (h2 : ‖u‖ ≤ R)
    (h3 : exp (-t) * |σ| ≤ R) (h4 : exp t * ‖u‖ ≤ R) :
    Θ t (saddleBoxPoint k Φ i σ u) = saddleBoxPoint k Φ i (exp (-t) * σ) (exp t • u) := by
  rw [saddleBoxPoint, saddleBoxPoint, ← saddleFlow_axialPoint]
  refine (hB.chart i).flow_symm hB.flow fun s hs => ?_
  rw [saddleFlow_axialPoint]
  obtain ⟨h5, h6⟩ := bounds_of_mem_uIcc hs h1 h2 h3 h4
  exact (hB.box i _ _ h5 h6).1

omit [T2Space M] [CompactSpace M] in
private theorem chart_point {i : Fin m} {σ : ℝ} {u : E2} (h1 : |σ| ≤ R) (h2 : ‖u‖ ≤ R) :
    Φ i (saddleBoxPoint k Φ i σ u) = axialPoint (k i) σ u :=
  (Φ i).right_inv (hB.box i σ u h1 h2).1

omit [T2Space M] [CompactSpace M] in
private theorem field_point {i : Fin m} {σ : ℝ} {u : E2} (h1 : |σ| ≤ R) (h2 : ‖u‖ ≤ R)
    (hne : σ ≠ 0 ∨ u ≠ 0) : v (saddleBoxPoint k Φ i σ u) ≠ 0 := by
  refine (hB.chart i).field_ne_zero ((Φ i).map_target (hB.box i σ u h1 h2).1) fun e => ?_
  rw [saddleBoxPoint, (Φ i).right_inv (hB.box i σ u h1 h2).1, ← axialPoint_zero (k i),
      axialPoint_inj] at e
  exact hne.elim (fun h' => h' e.1) fun h' => h' e.2

omit [T2Space M] [CompactSpace M] in
private theorem centre (i : Fin m) : saddleBoxPoint k Φ i 0 0 = p i := by
  rw [saddleBoxPoint, axialPoint_zero, (hB.chart i).symm_zero]

omit [T2Space M] [CompactSpace M] in
private theorem continuousAt_centre (i : Fin m) :
    ContinuousAt (fun a : ℝ × E2 => saddleBoxPoint k Φ i a.1 a.2) (0, 0) :=
  ((Φ i).continuousAt_symm
    (hB.box i 0 0 (by simp [hB.radius_pos.le]) (by simp [hB.radius_pos.le])).1).comp
    (f := fun a : ℝ × E2 => axialPoint (k i) a.1 a.2) (continuous_axialPoint (k i)).continuousAt

omit [CompactSpace M] in
private theorem tendsto_plane {i : Fin m} {u : E2} (hu : ‖u‖ ≤ R) :
    Tendsto (fun t => Θ t (saddleBoxPoint k Φ i 0 u)) atBot (𝓝 (p i)) := by
  have h1 : Tendsto (fun t : ℝ => saddleBoxPoint k Φ i 0 (exp t • u)) atBot (𝓝 (p i)) :=
    hB.centre i ▸ (hB.continuousAt_centre i).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (by simpa using tendsto_exp_atBot.smul_const u))
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  rw [hB.flow_point (by simp [hB.radius_pos.le]) hu (by simp [hB.radius_pos.le])
    ((mul_le_of_le_one_left (norm_nonneg u) (exp_le_one_iff.2 ht)).trans hu), mul_zero]

omit [CompactSpace M] in
private theorem tendsto_axis {i : Fin m} {σ : ℝ} (hσ : |σ| ≤ R) :
    Tendsto (fun t => Θ t (saddleBoxPoint k Φ i σ 0)) atTop (𝓝 (p i)) := by
  have h1 : Tendsto (fun t : ℝ => saddleBoxPoint k Φ i (exp (-t) * σ) 0) atTop (𝓝 (p i)) :=
    hB.centre i ▸ (hB.continuousAt_centre i).tendsto.comp
      ((by simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const σ :
        Tendsto (fun t : ℝ => exp (-t) * σ) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hB.flow_point hσ (by simp [hB.radius_pos.le]) ((mul_le_of_le_one_left (abs_nonneg σ)
    (exp_le_one_iff.2 (by linarith))).trans hσ) (by simp [hB.radius_pos.le]), smul_zero]

private theorem exists_landing {O : Set M} (hO : IsOpen O)
    (hfeet : ∀ y, g y = β → ∀ i, Tendsto (fun t => Θ t y) atTop (𝓝 (p i)) → y ∈ O)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) : ∃ δ > 0, ∀ i σ u, |σ| = ρ → ‖u‖ ≤ δ →
      (∃ t, g (Θ t (saddleBoxPoint k Φ i σ u)) = β) ∧
        levelPoint g Θ β (saddleBoxPoint k Φ i σ u) ∈ O := by
  have hev : ∀ᶠ u in 𝓝 (0 : E2), ∀ (i : Fin m) (b : Bool),
      (∃ t, g (Θ t (saddleBoxPoint k Φ i (cond b ρ (-ρ)) u)) = β) ∧
        levelPoint g Θ β (saddleBoxPoint k Φ i (cond b ρ (-ρ)) u) ∈ O := by
    refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
    set σ := cond b ρ (-ρ)
    have hσ : |σ| = ρ := by cases b <;> simp [σ, abs_of_pos hρ]
    set x := saddleBoxPoint k Φ i σ 0
    have hσR : |σ| ≤ R := by rw [hσ]; linarith
    have hx : v x ≠ 0 := hB.field_point hσR (by simp [hB.radius_pos.le])
      (.inl fun e => by simp [e] at hσ; linarith)
    have hlim := hB.tendsto_axis (i := i) hσR
    have hle : ∀ t, g (Θ t x) ≤ c := fun t =>
      hB.height i ▸ (hB.flow.monotone_height x).ge_of_tendsto
          ((hB.flow.contMDiff_height.continuous.tendsto _).comp hlim) t
    have hlt : g x < c := by
      have := hB.flow.strictMono_height hx (zero_lt_one' ℝ)
      simp only [hB.flow.map_zero] at this
      exact this.trans_le (hle 1)
    have hgx := (hB.box i σ 0 hσR (by simp [hB.radius_pos.le])).2
    have hex : ∃ t, g (Θ t x) = β := hB.flow.exists_time_of_slab (lo := β) (hi := g x)
      (fun q hq hv => by
        obtain ⟨j, rfl⟩ := hB.zeros q ⟨hq.1, hq.2.trans hgx.2.le⟩ hv
        rw [hB.height j] at hq
        linarith [hq.2])
      ⟨hgx.1.le, le_rfl⟩ ⟨le_rfl, hgx.1.le⟩
    have hy : levelPoint g Θ β x ∈ O := hfeet _ (IsHeightFlow.height_levelPoint hex) i <| by
      simpa [levelPoint, comp_def, hB.flow.map_add] using
        hlim.comp (tendsto_atTop_add_const_right atTop (levelTime g Θ β x) tendsto_id)
    have hcu : ContinuousAt (fun u : E2 => saddleBoxPoint k Φ i σ u) 0 :=
      ((Φ i).continuousAt_symm (hB.box i σ 0 hσR (by simp [hB.radius_pos.le])).1).comp
        (f := fun u : E2 => axialPoint (k i) σ u)
        ((continuous_axialPoint (k i)).comp (continuous_const.prodMk continuous_id)).continuousAt
    exact (hcu.eventually (hB.flow.eventually_levelTime_mem hx hex one_pos)).mono (fun u hu => hu.1)
      |>.and (((hB.flow.continuousAt_flow_levelTime hx hex).comp
        (f := fun u : E2 => saddleBoxPoint k Φ i σ u) hcu).eventually (hO.mem_nhds hy))
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  refine ⟨δ, hδ, fun i σ u hσ hu => ?_⟩
  have := hsub (x := u) (by simpa using hu) i
  rcases (abs_eq hρ.le).1 hσ with rfl | rfl
  exacts [this true, this false]

omit [CompactSpace M] in
private theorem landing_mem {O : Set M} {ρ δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hland : ∀ i σ u, |σ| = ρ → ‖u‖ ≤ δ → (∃ t, g (Θ t (saddleBoxPoint k Φ i σ u)) = β) ∧
      levelPoint g Θ β (saddleBoxPoint k Φ i σ u) ∈ O) {i : Fin m} {σ : ℝ} {u : E2} (h0 : σ ≠ 0)
    (h1 : |σ| ≤ ρ) (h2 : ‖u‖ ≤ R) (h3 : |σ| * ‖u‖ ≤ ρ * δ) :
    (∃ t, g (Θ t (saddleBoxPoint k Φ i σ u)) = β) ∧
      levelPoint g Θ β (saddleBoxPoint k Φ i σ u) ∈ O := by
  have hpos := abs_pos.2 h0
  set t := log (|σ| / ρ)
  have he : exp t = |σ| / ρ := exp_log (by positivity)
  have he' : exp (-t) * |σ| = ρ := by rw [exp_neg, he]; field_simp
  have hle : |σ| / ρ ≤ 1 := (div_le_one hρ).2 h1
  have hf := hB.flow_point (i := i) (t := t) (h1.trans hρR) h2 (he'.trans_le hρR) (by
    rw [he]; exact (mul_le_of_le_one_left (norm_nonneg u) hle).trans h2)
  have hσ' : |exp (-t) * σ| = ρ := by rw [abs_mul, abs_exp, he']
  have hu' : ‖exp t • u‖ ≤ δ := by
    rw [norm_smul, norm_eq_abs, abs_exp, he, div_mul_eq_mul_div, div_le_iff₀ hρ]
    linarith
  obtain ⟨⟨s, hs⟩, hmem⟩ := hland i _ _ hσ' hu'
  rw [← hf] at hs hmem
  have hex : ∃ s, g (Θ s (saddleBoxPoint k Φ i σ u)) = β := ⟨s + t,
      by rw [hB.flow.map_add]; exact hs⟩
  exact ⟨hex, by
    rwa [hB.flow.levelPoint_flow (hB.field_point (h1.trans hρR) h2 (.inl h0)) hex] at hmem⟩

omit [CompactSpace M] in
/-- A side point over the centre is above the saddles. -/
private theorem lt_height_plane {i : Fin m} {u : E2} (hu : ‖u‖ ≤ R) (hu0 : u ≠ 0) :
    c < g (saddleBoxPoint k Φ i 0 u) := by
  have hgc := hB.flow.contMDiff_height.continuous
  have hv := hB.field_point (i := i) (σ := 0) (by simp [hB.radius_pos.le]) hu (.inr hu0)
  have h1 := (hB.flow.monotone_height (saddleBoxPoint k Φ i 0 u)).le_of_tendsto
    ((hgc.tendsto _).comp (hB.tendsto_plane hu)) (-1)
  have h2 := hB.flow.strictMono_height hv (show (-1 : ℝ) < 0 by norm_num)
  simp only [hB.flow.map_zero] at h2
  rw [hB.height] at h1
  linarith

/-- Above the saddles the level zero is reached. -/
private theorem exists_time_zero {q : M} (h1 : c < g q) (h2 : g q ≤ 0) : ∃ t, g (Θ t q) = 0 :=
  hB.flow.exists_time_of_slab (lo := g q) (hi := 0)
    (fun x hx hv => by
      obtain ⟨j, rfl⟩ := hB.zeros x ⟨(hB.lower_lt.trans h1).le.trans hx.1, hx.2⟩ hv
      rw [hB.height j] at hx
      linarith [hx.1])
    ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩

omit [CompactSpace M] in
/-- The circles over the centres have different crossings. -/
private theorem crossing_inj {i j : Fin m} {u u' : E2} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hu : ‖u‖ = r) (hu' : ‖u'‖ = r)
    (he : levelPoint g Θ 0 (saddleBoxPoint k Φ i 0 u) =
        levelPoint g Θ 0 (saddleBoxPoint k Φ j 0 u')) :
    i = j ∧ u = u' := by
  have key : ∀ {i : Fin m} {u u' : E2} {t : ℝ}, ‖u‖ = r → ‖u'‖ = r → t ≤ 0 →
      Θ t (saddleBoxPoint k Φ i 0 u) = saddleBoxPoint k Φ i 0 u' → u = u' := by
    intro i u u' t hu hu' ht he
    have h0 : |(0 : ℝ)| ≤ R := by simp [hB.radius_pos.le]
    have h1 : exp t * ‖u‖ ≤ R :=
      (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 ht)).trans (hu ▸ hrR)
    rw [hB.flow_point h0 (hu ▸ hrR) (by simp [hB.radius_pos.le]) h1, mul_zero] at he
    have h2 := congrArg (Φ i) he
    rw [hB.chart_point h0 (by rwa [norm_smul, norm_eq_abs, abs_exp]),
      hB.chart_point h0 (hu' ▸ hrR), axialPoint_inj] at h2
    have h3 := congrArg norm h2.2
    rw [norm_smul, norm_eq_abs, abs_exp, hu, hu', mul_eq_right₀ hr.ne'] at h3
    rw [← h2.2, h3, one_smul]
  set a := levelTime g Θ 0 (saddleBoxPoint k Φ i 0 u)
  set b := levelTime g Θ 0 (saddleBoxPoint k Φ j 0 u')
  have h1 : Θ (-b + a) (saddleBoxPoint k Φ i 0 u) = saddleBoxPoint k Φ j 0 u' := by
    rw [hB.flow.map_add]; exact (congrArg _ he).trans (hB.flow.flow_neg_flow _ _)
  have h2 : Tendsto (fun t => Θ t (saddleBoxPoint k Φ j 0 u')) atBot (𝓝 (p i)) := by
    rw [← h1]
    simpa [comp_def, hB.flow.map_add] using (hB.tendsto_plane (i := i) (hu.trans_le hrR)).comp
      (tendsto_atBot_add_const_right atBot (-b + a) tendsto_id)
  obtain rfl : i = j := hB.injective (tendsto_nhds_unique h2 (hB.tendsto_plane (hu'.trans_le hrR)))
  refine ⟨rfl, ?_⟩
  rcases le_total (-b + a) 0 with ht | ht
  · exact key hu hu' ht h1
  · exact (key hu' hu (neg_nonpos.2 ht) (by rw [← h1, hB.flow.flow_neg_flow])).symm

omit [T2Space M] [CompactSpace M] in
/-- The points of the boxes depend continuously on the coordinates. -/
private theorem continuousAt_point {a : Fin m × ℝ × E2} (h1 : |a.2.1| ≤ R) (h2 : ‖a.2.2‖ ≤ R) :
    ContinuousAt (boxPoint k Φ) a := by
  obtain ⟨i, b⟩ := a
  refine continuousAt_prod_of_discrete_left.2 ?_
  exact ((Φ i).continuousAt_symm (hB.box i _ _ h1 h2).1).comp
    (f := fun b : ℝ × E2 => axialPoint (k i) b.1 b.2)
    (continuous_axialPoint (k i)).continuousAt

/-- Side points near the circles over the centres with one crossing are equal. -/
private theorem eventually_crossing_inj {r : ℝ} (hr : 0 < r) (hrR : r < R)
    {a b : Fin m × ℝ × E2} (ha : a.2.1 = 0) (ha' : ‖a.2.2‖ = r) (hb : b.2.1 = 0)
    (hb' : ‖b.2.2‖ = r) :
    ∀ᶠ x in 𝓝 (a, b), ‖x.1.2.2‖ = r → ‖x.2.2.2‖ = r →
      levelPoint g Θ 0 (boxPoint k Φ x.1) = levelPoint g Θ 0 (boxPoint k Φ x.2) →
        x.1 = x.2 := by
  have hR := hB.radius_pos
  have hbox : ∀ {a : Fin m × ℝ × E2}, a.2.1 = 0 → ‖a.2.2‖ = r → |a.2.1| ≤ R ∧ ‖a.2.2‖ ≤ R :=
    fun h h' => ⟨by simp [h, hR.le], h' ▸ hrR.le⟩
  have hv : ∀ {a : Fin m × ℝ × E2}, a.2.1 = 0 → ‖a.2.2‖ = r → v (boxPoint k Φ a) ≠ 0 := fun h h' =>
    hB.field_point (hbox h h').1 (hbox h h').2 (.inr fun e => by simp [e, hr.ne] at h')
  have hex : ∀ {a : Fin m × ℝ × E2}, a.2.1 = 0 → ‖a.2.2‖ = r →
      ∃ t, g (Θ t (boxPoint k Φ a)) = 0 := by
    intro a h h'
    show ∃ t, g (Θ t (saddleBoxPoint k Φ a.1 a.2.1 a.2.2)) = 0
    rw [h]
    exact hB.exists_time_zero (hB.lt_height_plane (hbox h h').2 fun e => by simp [e, hr.ne] at h')
      (hB.box a.1 0 a.2.2 (by simp [hR.le]) (hbox h h').2).2.2.le
  have hψ : ∀ {a : Fin m × ℝ × E2}, a.2.1 = 0 → ‖a.2.2‖ = r →
      ContinuousAt (fun a => levelPoint g Θ 0 ((boxPoint k Φ) a)) a := fun h h' =>
    (hB.flow.continuousAt_flow_levelTime (hv h h') (hex h h')).comp (f := (boxPoint k Φ))
      (hB.continuousAt_point (hbox h h').1 (hbox h h').2)
  rcases eq_or_ne (levelPoint g Θ 0 (boxPoint k Φ a)) (levelPoint g Θ 0 (boxPoint k Φ b))
    with he | hne
  swap
  · have h1 := ((hψ ha ha').comp (f := Prod.fst) (x := (a, b)) continuousAt_fst).prodMk_nhds
      ((hψ hb hb').comp (f := Prod.snd) (x := (a, b)) continuousAt_snd)
      (isClosed_diagonal.isOpen_compl.mem_nhds (show (_, _) ∈ (diagonal M)ᶜ from hne))
    filter_upwards [h1] with x hx _ _ he
    exact absurd he hx
  obtain rfl : a = b := by
    obtain ⟨i, σ, u⟩ := a
    obtain ⟨j, σ', u'⟩ := b
    obtain rfl : σ = 0 := ha
    obtain rfl : σ' = 0 := hb
    obtain ⟨rfl, rfl⟩ := hB.crossing_inj (u := u) (u' := u') hr hrR.le ha' hb' he
    rfl
  set T : Fin m × ℝ × E2 → ℝ := fun a => levelTime g Θ 0 ((boxPoint k Φ) a)
  have hT : ContinuousAt T a := (hB.flow.continuousAt_levelTime (hv ha ha') (hex ha ha')).comp
    (f := (boxPoint k Φ)) (hB.continuousAt_point (hbox ha ha').1 (hbox ha ha').2)
  let P := (Fin m × ℝ × E2) × Fin m × ℝ × E2
  have hd : ContinuousAt (fun x : P => -T x.2 + T x.1) (a, a) :=
    (hT.comp (f := Prod.snd) (x := (a, a)) continuousAt_snd).neg.add
      (hT.comp (f := Prod.fst) (x := (a, a)) continuousAt_fst)
  have hσ : ContinuousAt (fun x : P => exp (-(-T x.2 + T x.1)) * |x.1.2.1|) (a, a) :=
    hd.neg.rexp.mul (by fun_prop : Continuous fun x : P => |x.1.2.1|).continuousAt
  have hu : ContinuousAt (fun x : P => exp (-T x.2 + T x.1) * ‖x.1.2.2‖) (a, a) :=
    hd.rexp.mul (by fun_prop : Continuous fun x : P => ‖x.1.2.2‖).continuousAt
  have hdisc : ∀ᶠ y in 𝓝 a.1, y = a.1 := mem_nhds_discrete.2 rfl
  have h1 : ∀ᶠ x : P in 𝓝 (a, a), x.1.1 = a.1 ∧ x.2.1 = a.1 :=
    (((by fun_prop : Continuous fun x : P => x.1.1).tendsto (a, a)).eventually hdisc).and
      (((by fun_prop : Continuous fun x : P => x.2.1).tendsto (a, a)).eventually hdisc)
  have h2 : ∀ᶠ x : P in 𝓝 (a, a), |x.1.2.1| < R ∧ |x.2.2.1| < R :=
    ((by fun_prop : Continuous fun x : P => |x.1.2.1|).continuousAt.eventually
      (eventually_lt_nhds (by simpa [ha] using hR))).and
      ((by fun_prop : Continuous fun x : P => |x.2.2.1|).continuousAt.eventually
        (eventually_lt_nhds (by simpa [ha] using hR)))
  filter_upwards [h1, h2, hσ.eventually (eventually_lt_nhds (by simpa [ha] using hR)),
    hu.eventually (eventually_lt_nhds (show exp (-T a + T a) * ‖a.2.2‖ < R by
      rw [ha', neg_add_cancel, exp_zero, one_mul]; exact hrR))] with x hi hb hσx hux hn1 hn2 he
  set t := -T x.2 + T x.1
  have h3 : Θ t ((boxPoint k Φ) x.1) = (boxPoint k Φ) x.2 := by
    rw [hB.flow.map_add]; exact (congrArg _ he).trans (hB.flow.flow_neg_flow _ _)
  simp only [boxPoint] at h3
  rw [hB.flow_point hb.1.le (hn1 ▸ hrR.le) hσx.le hux.le, hi.1, hi.2] at h3
  have h4 := congrArg (Φ a.1) h3
  rw [hB.chart_point (by rw [abs_mul, abs_exp]; exact hσx.le)
      (by rw [norm_smul, norm_eq_abs, abs_exp]; exact hux.le),
    hB.chart_point hb.2.le (hn2 ▸ hrR.le), axialPoint_inj] at h4
  have h5 := congrArg norm h4.2
  rw [norm_smul, norm_eq_abs, abs_exp, hn1, hn2, mul_eq_right₀ hr.ne', exp_eq_one_iff] at h5
  refine Prod.ext (hi.1.trans hi.2.symm) (Prod.ext ?_ ?_)
  · rw [← h4.1, h5]; simp
  · rw [← h4.2, h5]; simp

/-- A thickness for the sides. -/
private theorem exists_thickness {r : ℝ} (hr : 0 < r) (hrR : r < R) : ∃ ε > 0,
    ∀ a b : Fin m × ℝ × E2,
    |a.2.1| < ε → ‖a.2.2‖ = r → |b.2.1| < ε → ‖b.2.2‖ = r →
      c < g ((boxPoint k Φ) a) ∧ (levelPoint g Θ 0 ((boxPoint k Φ) a) =
          levelPoint g Θ 0 ((boxPoint k Φ) b) → a = b) := by
  set K : Set (ℝ × E2) := {0} ×ˢ sphere 0 r
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_sphere 0 r)
  set G : Set ((ℝ × E2) × ℝ × E2) := {x | ∀ i j, ‖x.1.2‖ = r → ‖x.2.2‖ = r →
    c < g (boxPoint k Φ (i, x.1)) ∧
      (levelPoint g Θ 0 (boxPoint k Φ (i, x.1)) = levelPoint g Θ 0 (boxPoint k Φ (j, x.2)) →
        ((i, x.1) : Fin m × ℝ × E2) = (j, x.2))}
  have hGK : G ∈ 𝓝ˢ (K ×ˢ K) := mem_nhdsSet_iff_forall.2 fun ⟨x, y⟩ ⟨hx, hy⟩ => by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have hx0 : x.1 = 0 := hx.1
    have hx' : ‖x.2‖ = r := mem_sphere_zero_iff_norm.1 hx.2
    have hgt : c < g (boxPoint k Φ (i, x)) := by
      show c < g (saddleBoxPoint k Φ i x.1 x.2)
      rw [hx0]
      exact hB.lt_height_plane (hx' ▸ hrR.le) fun e => by simp [e, hr.ne] at hx'
    have hc : ContinuousAt (fun z : (ℝ × E2) × ℝ × E2 => g (boxPoint k Φ (i, z.1))) (x, y) :=
      (hB.flow.contMDiff_height.continuous.continuousAt.comp
        (hB.continuousAt_point (a := (i, x)) (by simp [hx0, hB.radius_pos.le])
          (hx' ▸ hrR.le))).comp (f := fun z : (ℝ × E2) × ℝ × E2 => (i, z.1)) (x := (x, y))
            (continuous_const.prodMk continuous_fst).continuousAt
    have hmap : Tendsto (fun z : (ℝ × E2) × ℝ × E2 => ((i, z.1), (j, z.2))) (𝓝 (x, y))
        (𝓝 ((i, x), (j, y))) :=
      ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)).tendsto (x, y)
    filter_upwards [hmap.eventually (hB.eventually_crossing_inj hr hrR (a := (i, x)) (b := (j, y))
      hx0 hx' hy.1 (mem_sphere_zero_iff_norm.1 hy.2)), hc.eventually (eventually_gt_nhds hgt)]
      with z hz hz' h1 h2
    exact ⟨hz', hz h1 h2⟩
  have hU : K ×ˢ K ⊆ interior G := subset_interior_iff_mem_nhdsSet.2 hGK
  obtain ⟨ε, hε, hsub⟩ := (hK.prod hK).exists_thickening_subset_open isOpen_interior hU
  refine ⟨ε, hε, fun ⟨i, a⟩ ⟨j, b⟩ h1 h2 h3 h4 => ?_⟩
  have hd : ∀ x : ℝ × E2, |x.1| < ε → dist x (0, x.2) < ε := fun x hx => by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt hx hε
  have hab : dist (a, b) (((0 : ℝ), a.2), ((0 : ℝ), b.2)) < ε := by
    rw [Prod.dist_eq]
    exact max_lt (hd a h1) (hd b h3)
  have hmem : (a, b) ∈ G := interior_subset (hsub (mem_thickening_iff.2 ⟨_,
    mk_mem_prod (mk_mem_prod rfl (mem_sphere_zero_iff_norm.2 h2))
      (mk_mem_prod rfl (mem_sphere_zero_iff_norm.2 h4)), hab⟩))
  exact hmem i j h2 h4

end IsSaddleBox

/-- **Thin tubes exist**, with the landings of their faces in any neighbourhood of the feet. -/
theorem exists_isSaddleTube (h : IsHeightFlow v g Θ)
    (hΦ : ∀ i, IsSaddleChart v (p i) (k i) (Φ i)) (hp : Injective p)
    (hzero : ∀ q, g q ∈ Icc β 0 → v q = 0 → q ∈ range p) (hgp : ∀ i, g (p i) = c)
    (hβc : β < c) (hc : c < 0) {O : Set M} (hO : IsOpen O)
    (hfeet : ∀ y, g y = β → ∀ i, Tendsto (fun t => Θ t y) atTop (𝓝 (p i)) → y ∈ O) :
    ∃ r η, IsSaddleTube v g Θ β c p k Φ r η ∧
      faceLanding g Θ β (saddleSlab g Θ k Φ r η) ⊆ O := by
  obtain ⟨R, hB⟩ := exists_isSaddleBox h hΦ hp hzero hgp hβc hc
  have hR := hB.radius_pos
  obtain ⟨δ, hδ, hland⟩ := hB.exists_landing hO hfeet (half_pos hR) (half_le_self hR.le)
  set r := R / 2 with hrdef
  have hr : 0 < r := half_pos hR
  obtain ⟨ε, hε, hside⟩ := hB.exists_thickness hr (half_lt_self hR)
  obtain ⟨η, hη, hηε, hηR, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η < ε ∧ 2 * η ≤ r ∧ 2 * η ≤ δ :=
    ⟨min (ε / 4) (min (r / 2) (δ / 2)), by positivity,
      by linarith [min_le_left (ε / 4) (min (r / 2) (δ / 2))],
      by linarith [(min_le_right (ε / 4) _).trans (min_le_left (r / 2) (δ / 2))],
      by linarith [(min_le_right (ε / 4) _).trans (min_le_right (r / 2) (δ / 2))]⟩
  have htube : IsSaddleTube v g Θ β c p k Φ r η :=
    { flow := h, chart := hΦ, injective := hp, zeros := hzero, height := hgp, lower_lt := hβc,
      neg := hc, radius_pos := hr, thickness_pos := hη
      box := fun i σ u h1 h2 => hB.box i σ u (by linarith) (by linarith)
      side_gt := fun i σ u h1 h2 =>
        (hside (i, σ, u) (i, σ, u) (h1.trans_lt hηε) h2 (h1.trans_lt hηε) h2).1
      side_inj := fun i j σ σ' u u' h1 h2 h3 h4 he => by
        have e := (hside (i, σ, u) (j, σ', u') (h1.trans_lt hηε) h2 (h3.trans_lt hηε) h4).2 he
        simp only [Prod.mk.injEq] at e
        exact e }
  refine ⟨r, η, htube, ?_⟩
  rintro _ ⟨⟨i, w⟩, hw, rfl⟩
  show levelPoint g Θ β (saddleSlab g Θ k Φ r η i w) ∈ O
  have hw1 : |(w.2 : ℝ)| = 1 := hw
  have hσ0 : (w.2 : ℝ) * η ≠ 0 := mul_ne_zero (fun e => by simp [e] at hw1) hη.ne'
  have hσa : |(w.2 : ℝ) * η| = η := by rw [abs_mul, hw1, one_mul, abs_of_pos hη]
  have hrR : r ≤ R := half_le_self hR.le
  by_cases hw2 : ‖(w.1 : E2)‖ ≤ 1 / 2
  · obtain ⟨h1, h2⟩ := htube.lid_bounds hw2
    rw [saddleSlab, if_pos hw2]
    refine (hB.landing_mem hr hrR hland hσ0 (by linarith) (h2.trans hrR) ?_).2
    rw [hσa]
    exact (mul_le_mul (by linarith : η ≤ δ) h2 (norm_nonneg _) hδ.le).trans_eq (mul_comm δ r)
  · have hne : (w.1 : E2) ≠ 0 := fun e => hw2 (by rw [e, norm_zero]; norm_num)
    obtain ⟨h1, h2⟩ := htube.side_bounds (w := w) hne
    obtain ⟨-, he⟩ := htube.saddleSlab_eq_levelPoint i hne
    obtain ⟨hex, hmem⟩ := hB.landing_mem hr hrR hland (i := i)
      (u := (r / ‖(w.1 : E2)‖) • (w.1 : E2)) (mul_ne_zero (by positivity) hσ0) (h1.trans hηR)
      (h2.le.trans hrR) (by
        rw [h2]; exact (mul_le_mul_of_nonneg_right (h1.trans hηδ) hr.le).trans_eq (mul_comm δ r))
    rw [he, h.levelPoint_levelPoint (htube.field_side i hne) hex]
    exact hmem

end Sutured

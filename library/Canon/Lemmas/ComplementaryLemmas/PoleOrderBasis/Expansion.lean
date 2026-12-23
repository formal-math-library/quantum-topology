/-
Expansions of the functions with one pole on a compact Riemann surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PoleOrderBasis.Reduced
import Canon.Lemmas.ComplementaryLemmas.TorusState.Laurent
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.LargeDegree

/-!
# Expansions of the functions with one pole

On a compact connected Riemann surface a function that is holomorphic off the point `Q` is
determined by the terms of degree `≤ 0` of its expansion at `Q`.

## Main definitions

* `ComplementaryLemmas.PoleOrderBasis.expansion`: the expansions at `Q` of the functions holomorphic off
  `Q`.
-/

open Filter RiemannSurface Set StableMappingClass.Moduli
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComplementaryLemmas.Laurent

variable {f : ℂ → ℂ} {F : LaurentSeries ℂ} {x : ℂ}

/-- The expansion of a multiple by a power of the coordinate. -/
theorem zpow_mul (m : ℤ) (h : HasLaurentSeriesAt f F x) :
    HasLaurentSeriesAt (fun w => (w - x) ^ m * f w) (HahnSeries.single m 1 * F) x := by
  rw [hasLaurentSeriesAt_iff] at h ⊢
  filter_upwards [h, self_mem_nhdsWithin] with w hw hwx
  have hne : w - x ≠ 0 := sub_ne_zero.2 hwx
  rw [← (Equiv.addRight m).hasSum_iff]
  refine (hw.mul_left ((w - x) ^ m)).congr_fun fun n => ?_
  rw [Function.comp_apply, Equiv.coe_addRight, HahnSeries.coeff_single_mul_add, zpow_add₀ hne]
  ring

/-- The order of a function is that of its expansion. -/
theorem meromorphicOrderAt_eq_orderTop (h : HasLaurentSeriesAt f F x) :
    meromorphicOrderAt f x = F.orderTop := by
  by_cases hF : F = 0
  · subst hF
    rw [HahnSeries.orderTop_zero, meromorphicOrderAt_eq_top_iff]
    filter_upwards [hasLaurentSeriesAt_iff.1 h] with w hw
    exact hw.unique (by simp)
  have h1 (n : ℤ) : (HahnSeries.single (-F.order) 1 * F).coeff n = F.coeff (n + F.order) := by
    simpa using HahnSeries.coeff_single_mul_add (r := 1) (x := F) (a := n + F.order) (b := -F.order)
  obtain ⟨p, hp, he⟩ := exists_hasFPowerSeriesAt (N := 0) (zpow_mul (-F.order) h) fun n hn => by
    rw [h1, HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hF, meromorphicOrderAt_eq_int_iff (meromorphicAt h)]
  refine ⟨p, hp.analyticAt, ?_, ?_⟩
  · rw [← hp.coeff_zero fun _ => 0]
    simpa [h1, HahnSeries.coeff_order_eq_zero] using hF
  · filter_upwards [he, self_mem_nhdsWithin] with w hw hwx
    rw [← hw, pow_zero, one_mul, smul_eq_mul, zpow_neg,
      mul_inv_cancel_left₀ (zpow_ne_zero _ (sub_ne_zero.2 hwx))]

end ComplementaryLemmas.Laurent

namespace ComplementaryLemmas.PoleOrderBasis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A function holomorphic off `Q` has a pole of some finite order there. -/
theorem mem_functionsRegularAway {Q : X} {φ : Germ (codiscrete X) ℂ} :
    φ ∈ functionsRegularAway Q ↔ ∃ n : ℕ, φ ∈ riemannRochSpace (Finsupp.single Q (n : ℤ)) :=
  Submodule.mem_iSup_of_directed _ <| Monotone.directed_le fun m n h =>
    riemannRochSpace_mono (Finsupp.single_mono (by exact_mod_cast h))

omit [RiemannSurface X] in
/-- The coordinate takes the value `0`. -/
theorem zero_mem_target (c : BoundaryCoordinates X 1) : (0 : ℂ) ∈ (c.coord 0).target :=
  c.closedBall_subset 0 (Metric.mem_closedBall_self zero_le_one)

omit [RiemannSurface X] in
/-- Points near the marked point, in the coordinate. -/
theorem tendsto_coord_symm (c : BoundaryCoordinates X 1) :
    Tendsto (c.coord 0).symm (𝓝[≠] 0) (𝓝[≠] (c.point 0)) := by
  have h := (c.coord 0).tendsto_symm (c.point_mem 0)
  rw [c.coord_point] at h
  refine tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((c.coord 0).open_target.mem_nhds (zero_mem_target c)),
    self_mem_nhdsWithin] with w hw hw0 h2
  rw [mem_singleton_iff] at h2
  exact hw0 (by rw [← (c.coord 0).right_inv hw, h2, c.coord_point]; rfl)

omit [RiemannSurface X] in
/-- Functions that agree off a discrete set agree near the marked point. -/
theorem eventuallyEq_comp_coord {c : BoundaryCoordinates X 1} {f g : X → ℂ}
    (h : f =ᶠ[codiscrete X] g) :
    f ∘ (c.coord 0).symm =ᶠ[𝓝[≠] 0] g ∘ (c.coord 0).symm := by
  have h1 := mem_codiscrete.1 h (c.point 0)
  rw [disjoint_principal_right, compl_compl] at h1
  exact (tendsto_coord_symm c).eventually h1

/-- The order at the marked point, in the coordinate. -/
theorem order_point (c : BoundaryCoordinates X 1) (f : X → ℂ) :
    order f (c.point 0) = meromorphicOrderAt (f ∘ (c.coord 0).symm) 0 := by
  rw [order_eq_meromorphicOrderAt_of_mem_atlas f (c.coord_mem 0) (c.point_mem 0), c.coord_point]

/-- A function holomorphic off the marked point has an expansion there. -/
theorem exists_expansion {c : BoundaryCoordinates X 1} {φ : Germ (codiscrete X) ℂ}
    (h : φ ∈ functionsRegularAway (c.point 0)) : ∃ F, ∀ f : X → ℂ, (f : Germ _ ℂ) = φ →
      HasLaurentSeriesAt (f ∘ (c.coord 0).symm) F 0 := by
  obtain ⟨n, f, rfl, hf, -⟩ := mem_functionsRegularAway.1 h
  set χ := chartAt ℂ (c.point 0)
  have h0 : (c.coord 0).symm 0 = c.point 0 := by
    rw [← c.coord_point 0, (c.coord 0).left_inv (c.point_mem 0)]
  have hs : (c.coord 0).symm 0 ∈ χ.source := h0 ▸ mem_chart_source ℂ _
  have h1 : AnalyticAt ℂ (χ ∘ (c.coord 0).symm) 0 :=
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hs).comp _
      (contMDiffAt_symm_of_mem_maximalAtlas (c.coord_mem 0)
        (zero_mem_target c))).contDiffAt.analyticAt
  have h2 : _root_.MeromorphicAt (f ∘ χ.symm) ((χ ∘ (c.coord 0).symm) 0) := by
    rw [Function.comp_apply, h0]
    exact hf _ trivial
  have h3 : _root_.MeromorphicAt (f ∘ (c.coord 0).symm) 0 := by
    refine (h2.comp_analyticAt h1).congr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (((c.coord 0).symm.continuousAt
      (zero_mem_target c)).preimage_mem_nhds (χ.open_source.mem_nhds hs))] with w hw
    simp [χ.left_inv hw]
  obtain ⟨F, hF⟩ := Laurent.exists_hasLaurentSeriesAt h3
  exact ⟨F, fun g hg => Laurent.congr hF (eventuallyEq_comp_coord (Germ.coe_eq.1 hg.symm))⟩

/-- The expansion at the marked point of a function holomorphic off it. -/
def expansion (c : BoundaryCoordinates X 1) :
    functionsRegularAway (c.point 0) →ₗ[ℂ] LaurentSeries ℂ where
  toFun φ := (exists_expansion φ.2).choose
  map_add' := by
    rintro ⟨⟨f⟩, hf⟩ ⟨⟨g⟩, hg⟩
    exact Laurent.eq_of_hasLaurentSeriesAt ((exists_expansion (add_mem hf hg)).choose_spec (f + g)
      rfl) (Laurent.add ((exists_expansion hf).choose_spec f rfl)
        ((exists_expansion hg).choose_spec g rfl)) .rfl
  map_smul' := by
    rintro a ⟨⟨f⟩, hf⟩
    exact Laurent.eq_of_hasLaurentSeriesAt ((exists_expansion (Submodule.smul_mem _ a
      hf)).choose_spec (a • f) rfl) (Laurent.smul a ((exists_expansion hf).choose_spec f rfl)) .rfl

variable {c : BoundaryCoordinates X 1}

/-- The expansion converges to the function. -/
theorem hasLaurentSeriesAt_expansion (φ : functionsRegularAway (c.point 0)) {f : X → ℂ}
    (hf : (f : Germ _ ℂ) = φ.1) : HasLaurentSeriesAt (f ∘ (c.coord 0).symm) (expansion c φ) 0 :=
  (exists_expansion φ.2).choose_spec f hf

/-- The expansions of the functions holomorphic off the marked point. -/
theorem range_expansion (c : BoundaryCoordinates X 1) :
    LinearMap.range (expansion c) = laurentSubspace c := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨⟨f⟩, hf⟩, rfl⟩
    exact Submodule.subset_span ⟨f, hf, hasLaurentSeriesAt_expansion ⟨_, hf⟩ rfl⟩
  · rintro F ⟨f, hf, hF⟩
    exact ⟨⟨_, hf⟩, Laurent.eq_of_hasLaurentSeriesAt (hasLaurentSeriesAt_expansion ⟨_, hf⟩ rfl) hF
      .rfl⟩

variable [CompactSpace X] [ConnectedSpace X]

/-- On a compact connected surface a function holomorphic off the marked point is zero if it
vanishes there. -/
theorem eq_zero_of_expansion {φ : functionsRegularAway (c.point 0)}
    (h : ∀ m : ℤ, m ≤ 0 → (expansion c φ).coeff m = 0) : φ = 0 := by
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨n, f, rfl, hf, hn⟩ := mem_functionsRegularAway.1 hφ
  have h1 : 1 ≤ order f (c.point 0) := by
    rw [order_point, Laurent.meromorphicOrderAt_eq_orderTop (hasLaurentSeriesAt_expansion
      ⟨_, hφ⟩ rfl), HahnSeries.le_orderTop_iff_forall]
    exact fun m hm => h m (by norm_cast at hm; omega)
  refine Subtype.ext ((Submodule.mem_bot ℂ).1 ?_)
  rw [← riemannRochSpace_eq_bot (D := -Finsupp.single (c.point 0) 1) (x := c.point 0) (by simp)
    (by simp)]
  refine (coe_mem_riemannRochSpace hf).2 fun P => ?_
  by_cases hP : P = c.point 0
  · subst hP
    simpa using h1
  · simpa [Finsupp.single_apply, Ne.symm hP] using hn P

/-- A series that is the expansion of a function holomorphic off the marked point is zero if it has
no terms of degree `≤ 0`. -/
theorem eq_zero_of_mem_laurentSubspace {F : LaurentSeries ℂ} (hF : F ∈ laurentSubspace c)
    (h : ∀ m : ℤ, m ≤ 0 → F.coeff m = 0) : F = 0 := by
  rw [← range_expansion] at hF
  obtain ⟨φ, rfl⟩ := hF
  rw [eq_zero_of_expansion h, map_zero]

end ComplementaryLemmas.PoleOrderBasis

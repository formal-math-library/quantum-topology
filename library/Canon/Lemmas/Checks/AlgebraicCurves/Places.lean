/-
The places of the field of meromorphic functions on a compact Riemann surface.
-/
import Canon.Lemmas.Checks.AlgebraicCurves.CurveField
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Surface

/-!
# A compact Riemann surface is the surface of its field of functions

Let `X` be a compact connected Riemann surface.  The values of the meromorphic functions at a point
of `X` are those at a place of their field.  The map from `X` to the Riemann surface of the places
is holomorphic and bijective: it is injective, as some function has a pole at one given point only,
and surjective, as a function whose only pole is a place outside the image would have none on `X`.

## Main definitions

* `Checks.AlgebraicCurves.toSurface e`: the map to the surface of a field isomorphic to that of the
  meromorphic functions.

## Main results

* `Checks.AlgebraicCurves.toSurface_injective`, `toSurface_surjective`, `continuous_toSurface` and
  `mdifferentiable_toSurface`.
-/

open Filter Set AlgebraicSet CurveField CurveField.Complex
open scoped Manifold Topology OnePoint

noncomputable section

namespace Checks.AlgebraicCurves

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X]

namespace FunctionField

/-- The value at a point. -/
def eval (φ : FunctionField X) (x : X) : ℂ :=
  (φ.toFun : X → ℂ) x

/-- The value is characterised by the order. -/
theorem eval_eq_iff {φ : FunctionField X} {x : X} (h : 0 ≤ φ.order x) {c : ℂ} :
    φ.eval x = c ↔ 0 < (φ - algebraMap ℂ _ c).order x := by
  refine ⟨fun hc => hc ▸ order_sub_pos h, fun hc => by_contra fun hne => ?_⟩
  have h1 := (lt_min hc (order_sub_pos h)).trans_le
    ((valuation x).map_sub (φ - algebraMap ℂ _ c) (φ - algebraMap ℂ _ (φ.eval x)))
  rw [sub_sub_sub_cancel_left, ← map_sub, valuation_apply,
    order_algebraMap (sub_ne_zero.2 hne)] at h1
  exact lt_irrefl _ h1

/-- The value on the sphere, infinite at the poles. -/
def sphereEval (x : X) (φ : FunctionField X) : OnePoint ℂ :=
  open scoped Classical in if 0 ≤ φ.order x then (φ.eval x : OnePoint ℂ) else ∞

/-- A finite value on the sphere. -/
theorem sphereEval_eq_coe_iff {φ : FunctionField X} {x : X} {c : ℂ} :
    sphereEval x φ = (c : OnePoint ℂ) ↔ 0 ≤ φ.order x ∧ 0 < (φ - algebraMap ℂ _ c).order x := by
  by_cases h : 0 ≤ φ.order x <;> simp [sphereEval, h, eval_eq_iff]

/-- The value is infinite at the poles. -/
theorem sphereEval_eq_infty_iff {φ : FunctionField X} {x : X} :
    sphereEval x φ = ∞ ↔ φ.order x < 0 := by
  by_cases h : 0 ≤ φ.order x <;> simp [sphereEval, h, not_lt.2, not_le.1]

/-- The values at a point are those at a place. -/
theorem isValueFamily_sphereEval (x : X) :
    IsValueFamily (K := FunctionField X) (sphereEval x) := by
  refine ⟨fun c => sphereEval_eq_coe_iff.2 ⟨order_algebraMap_nonneg c x, ?_⟩,
    fun φ ψ a b hφ hψ => ?_, fun φ ψ a b hφ hψ => ?_, fun φ h => ?_⟩
  · rw [sub_self, order_eq_top_iff.2 rfl]
    exact WithTop.coe_lt_top 0
  · rw [sphereEval_eq_coe_iff] at hφ hψ ⊢
    refine ⟨(le_min hφ.1 hψ.1).trans (le_order_add φ ψ x), ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (lt_min hφ.2 hψ.2).trans_le (le_order_add _ _ x)
  · rw [sphereEval_eq_coe_iff] at hφ hψ ⊢
    refine ⟨(add_nonneg hφ.1 hψ.1).trans_eq (order_mul φ ψ x).symm, ?_⟩
    have h1 : φ * ψ - algebraMap ℂ _ (a * b) =
        (φ - algebraMap ℂ _ a) * ψ + algebraMap ℂ _ a * (ψ - algebraMap ℂ _ b) := by
      rw [map_mul]
      ring
    rw [h1]
    refine (lt_min ?_ ?_).trans_le (le_order_add _ _ x) <;> rw [order_mul]
    · exact hφ.2.trans_le (le_add_of_nonneg_right hψ.1)
    · exact hψ.2.trans_le (le_add_of_nonneg_left (order_algebraMap_nonneg a x))
  · rw [sphereEval_eq_infty_iff] at h
    have h1 : 0 < φ⁻¹.order x := by
      rw [← valuation_apply, AddValuation.map_inv, valuation_apply]
      cases h2 : φ.order x with
      | top => simp [h2] at h
      | coe m =>
        rw [h2] at h
        exact WithTop.coe_lt_coe.2 (neg_pos.2 (WithTop.coe_lt_coe.1 h))
    rw [sphereEval_eq_coe_iff, map_zero, sub_zero]
    exact ⟨h1.le, h1⟩

/-- There is no pole next to a point without a pole. -/
theorem eventually_order_nonneg [CompactSpace X] {φ : FunctionField X} {x : X}
    (h : 0 ≤ φ.order x) : ∀ᶠ y in 𝓝 x, 0 ≤ φ.order y := by
  have hfin : {y | φ.order y < 0}.Finite := by
    rcases eq_or_ne φ 0 with rfl | hφ
    · convert finite_empty
      exact eq_empty_of_forall_notMem fun y hy => (order_algebraMap_nonneg 0 y).not_gt (by
        rwa [map_zero])
    · exact (StableMappingClass.Moduli.finite_setOf_order_ne_zero φ.toFun.2 fun y hy =>
        hφ (order_eq_top_iff.1 hy)).subset fun y hy => (hy : φ.order y < 0).ne
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds (by simpa using h)] with y hy
  exact not_lt.1 hy

end FunctionField

open AlgebraicCurves.FunctionField

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K] (e : K ≃ₐ[ℂ] FunctionField X)

/-- A point gives a place. -/
theorem exists_sphereValue_eq (x : X) :
    ∃ y : Surface K, ∀ f, sphereValue y f = sphereEval x (e f) := by
  obtain ⟨h1, h2, h3, h4⟩ := isValueFamily_sphereEval x
  obtain ⟨y, hy⟩ := IsValueFamily.exists_eq (φ := fun f : K => sphereEval x (e f))
    ⟨fun c => by rw [e.commutes, h1], fun f g a b hf hg => by rw [map_add, h2 _ _ _ _ hf hg],
      fun f g a b hf hg => by rw [map_mul, h3 _ _ _ _ hf hg],
      fun f hf => by rw [map_inv₀, h4 _ hf]⟩
  exact ⟨y, congrFun hy⟩

/-- The place of a point. -/
def toSurface (x : X) : Surface K :=
  (exists_sphereValue_eq e x).choose

/-- The elements without a pole at the place. -/
theorem mem_ring_toSurface_iff {x : X} {f : K} :
    f ∈ (toSurface e x).place.ring ↔ 0 ≤ (e f).order x := by
  rw [← not_iff_not, ← sphereValue_eq_infty_iff, toSurface, (exists_sphereValue_eq e x).choose_spec,
    sphereEval_eq_infty_iff, not_le]

/-- The value at the place. -/
theorem value_toSurface {x : X} {f : K} (h : 0 ≤ (e f).order x) :
    value (toSurface e x) f = (e f).eval x := by
  have h1 := (exists_sphereValue_eq e x).choose_spec f
  rw [sphereEval, if_pos h] at h1
  exact (sphereValue_eq_coe_iff.1 h1).2

variable [CompactSpace X]

/-- Different points have different places. -/
theorem toSurface_injective : Function.Injective (toSurface e) := fun x y h => by
  by_contra hne
  obtain ⟨c, hc⟩ := exists_order_eq X
  obtain ⟨φ, h1, h2⟩ := hc x (c + 1) (by omega)
  have h3 := (mem_ring_toSurface_iff e (x := y) (f := e.symm φ)).2
    (by simpa using h2 y (Ne.symm hne))
  rw [← h, mem_ring_toSurface_iff, e.apply_symm_apply, h1] at h3
  have := WithTop.coe_le_coe.1 h3
  omega

/-- Every place is that of a point. -/
theorem toSurface_surjective : Function.Surjective (toSurface e) := fun y => by
  obtain ⟨f, h1, h2⟩ := exists_pole_only_at y
  by_contra! h
  obtain ⟨c, hc⟩ := exists_eq_algebraMap (φ := e f) fun x =>
    (mem_ring_toSurface_iff e).1 (h2 _ (h x))
  rw [← e.commutes, e.injective.eq_iff] at hc
  exact h1 (hc ▸ y.place.algebraMap_mem c)

/-- The map is continuous. -/
theorem continuous_toSurface : Continuous (toSurface e) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_nhds_of_unique_mapClusterPt fun y hy => ?_
  by_contra hne
  obtain ⟨f, h1, h2⟩ := exists_pole_only_at y
  have h3 := (mem_ring_toSurface_iff e).1 (h2 _ (Ne.symm hne))
  have h4 : Tendsto (fun z => sphereValue (toSurface e z) f) (𝓝 x)
      (𝓝 ((e f).eval x : OnePoint ℂ)) := by
    refine ((OnePoint.continuous_coe.tendsto _).comp
      (mdifferentiableAt_toFun h3).continuousAt).congr' ?_
    filter_upwards [eventually_order_nonneg h3] with z hz
    rw [sphereValue_of_mem ((mem_ring_toSurface_iff e).2 hz), value_toSurface e hz]
    rfl
  have h5 := hy.tendsto_comp (continuous_sphereValue f).continuousAt
  exact OnePoint.infty_ne_coe _
    ((sphereValue_eq_infty_iff.2 h1).symm.trans (eq_of_nhds_neBot (ClusterPt.mono h5 h4)))

/-- The map is holomorphic. -/
theorem mdifferentiable_toSurface : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (toSurface e) := fun x => by
  set y := toSurface e x
  obtain ⟨h1, -, h2, -⟩ := surfaceChart_spec y
  have h3 := (mem_ring_toSurface_iff e).1 (h2 y h1).1
  have h4 : (e (uniformiser y)).eval x = chartAt ℂ y y :=
    (value_toSurface e h3).symm.trans (h2 y h1).2.symm
  have h5 := (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ y)
    (mem_chart_target ℂ y))
  rw [← h4] at h5
  refine (h5.comp x (mdifferentiableAt_toFun h3)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_toSurface e).continuousAt.preimage_mem_nhds
    ((chartAt ℂ y).open_source.mem_nhds h1)] with z hz
  obtain ⟨h6, h7⟩ := h2 _ hz
  rw [value_toSurface e ((mem_ring_toSurface_iff e).1 h6)] at h7
  exact ((chartAt ℂ y).left_inv hz).symm.trans (congrArg _ h7)

end Checks.AlgebraicCurves

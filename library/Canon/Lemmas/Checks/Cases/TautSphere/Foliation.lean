import Canon.Lemmas.FurtherNotions.Taut.Crossing
import Canon.Lemmas.FurtherProofs.GraphManifold.HeightFoliation
import Canon.Lemmas.Topology.Pseudogroup.CoorientableSmooth
import Canon.Topology.Pseudogroup.Taut.OneTransversal
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Foliations from a local diffeomorphism

Let `q` be a local diffeomorphism from space onto a three-manifold. If the identifications made by
`q` keep the order of the last coordinate, then the horizontal planes become the leaves of a smooth
foliation with a transverse orientation. If `q` is periodic along the vertical axis, the image of
the axis is a closed transversal through all leaves.

The identifications of matrices by a discrete group, acting from the right, keep the order of the
angle of the second row.

## Main results

* `Checks.TautSphere.Descent.exists_isCoorientable`: the foliation.
* `Checks.TautSphere.Descent.isTautWithOneTransversal`: its closed transversal.
* `Checks.TautSphere.Descent.sameOrder_of_mk_eq`: the angle of the second row.
-/

open Filter Matrix FurtherNotions FurtherProofs.GraphManifold Set Topology Topology.Pseudogroup
open scoped ContDiff Manifold MatrixGroups Real

noncomputable section

namespace Checks.TautSphere.Descent

/-! ### The charts -/

section Charts

variable {M : Type*} [TopologicalSpace M] {q : SlicedModel 3 → M}

/-- The identifications that `q` makes near each point keep the order of the last coordinate. -/
def KeepsOrder (q : SlicedModel 3 → M) : Prop :=
  ∀ (T : SlicedModel 3 → SlicedModel 3) (x : SlicedModel 3), ContinuousAt T x →
    (∀ᶠ z in 𝓝 x, q (T z) = q z) → SameOrder x (fun z => (T z).2 0) fun z => z.2 0

/-- The charts that are inverse to `q`. -/
def inverseCharts (q : SlicedModel 3 → M) : Set (OpenPartialHomeomorph M (SlicedModel 3)) :=
  {φ | ∀ y ∈ φ.source, q (φ y) = y}

variable {φ ψ : OpenPartialHomeomorph M (SlicedModel 3)}

lemma apply_eq_symm (hφ : φ ∈ inverseCharts q) {z : SlicedModel 3} (hz : z ∈ φ.target) :
    q z = φ.symm z := by
  rw [← hφ _ (φ.map_target hz), φ.right_inv hz]

lemma sameOrder_symm_trans (hq : KeepsOrder q) (hφ : φ ∈ inverseCharts q)
    (hψ : ψ ∈ inverseCharts q) {z : SlicedModel 3} (hz : z ∈ (φ.symm.trans ψ).source) :
    SameOrder z (fun p => ((φ.symm.trans ψ) p).2 0) fun p => p.2 0 := by
  refine hq _ _ ((φ.symm.trans ψ).continuousAt hz) ?_
  filter_upwards [(φ.symm.trans ψ).open_source.mem_nhds hz] with p hp
  exact (hψ _ hp.2).trans (apply_eq_symm hφ hp.1).symm

lemma sameOrder_of_mem_source (hq : KeepsOrder q) (hφ : φ ∈ inverseCharts q)
    (hψ : ψ ∈ inverseCharts q) {y : M} (hyφ : y ∈ φ.source) (hyψ : y ∈ ψ.source) :
    SameOrder y (fun z => (φ z).2 0) fun z => (ψ z).2 0 := by
  have hy : φ y ∈ (φ.symm.trans ψ).source :=
    ⟨φ.map_source hyφ, show φ.symm (φ y) ∈ ψ.source by rwa [φ.left_inv hyφ]⟩
  refine ((sameOrder_symm_trans hq hφ hψ hy).comp (φ.continuousAt hyφ)).symm.trans
    (.of_eventuallyEq ?_)
  filter_upwards [φ.open_source.mem_nhds hyφ] with z hz
  simp [φ.left_inv hz]

/-- **The horizontal planes become the leaves of a foliation.** If the charts inverse to `q` cover
the space and the identifications made by `q` keep the order of the last coordinate, these charts
belong to a foliation with a transverse orientation. -/
theorem exists_isCoorientable [T2Space M] [SecondCountableTopology M] (hq : KeepsOrder q)
    (hcov : ∀ y, ∃ φ ∈ inverseCharts q, y ∈ φ.source) :
    ∃ F : CodimensionFoliation 3 1 M, inverseCharts q ⊆ F.charts ∧ IsCoorientable F := by
  choose c hc hyc using hcov
  have hsub : inverseCharts q ⊆ heightCharts fun y z => (c y z).2 0 := fun φ hφ y hy =>
    sameOrder_of_mem_source hq hφ (hc y) hy (hyc y)
  let A : (horizontal (EuclideanSpace ℝ (Fin (3 - 1))) (EuclideanSpace ℝ (Fin 1))).Atlas M :=
    ⟨inverseCharts q, fun y => ⟨c y, hc y, hyc y⟩,
      fun _ hφ _ hψ => symm_trans_mem_horizontal (hsub hφ) (hsub hψ)⟩
  have hA : inverseCharts q ⊆ A.toManifold.charts := A.charts_subset_charts_toManifold
  refine ⟨A.toManifold, hA, _, hA, fun y => ⟨c y, hc y, hyc y⟩, fun φ hφ ψ hψ z hz => ?_⟩
  obtain ⟨U, hU, h⟩ := (sameOrder_symm_trans hq hφ hψ hz).exists_mem_nhds
  exact ⟨U, hU, fun a ha b hb => (h a ha b hb).2⟩

end Charts

/-! ### Smoothness and the closed transversal -/

section Smooth

variable {M : Type*} [TopologicalSpace M] {q : SlicedModel 3 → M} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M]

/-- Each point of space is a value of a smooth chart inverse to `q`. -/
lemma exists_mem_inverseCharts (hq : IsLocalDiffeomorph 𝓘(ℝ, SlicedModel 3) I ∞ q)
    (x : SlicedModel 3) : ∃ φ ∈ inverseCharts q, q x ∈ φ.source ∧ x ∈ φ.target ∧
      ContMDiffOn I 𝓘(ℝ, SlicedModel 3) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, SlicedModel 3) I ∞ φ.symm φ.target := by
  obtain ⟨Φ, hx, h⟩ := hq x
  set φ := Φ.toOpenPartialHomeomorph
  have hφ (z) (hz : z ∈ φ.source) : q z = φ z := h hz
  refine ⟨φ.symm, fun y hy => ?_, ?_, hx, Φ.contMDiffOn_invFun, Φ.contMDiffOn_toFun⟩
  · rw [hφ _ (φ.map_target hy), φ.right_inv hy]
  · rw [hφ x hx]
    exact φ.map_source hx

variable {F : CodimensionFoliation 3 1 M}

/-- A foliation with the charts inverse to `q` has a smooth chart at each point of space. -/
lemma exists_isC1Chart (hq : IsLocalDiffeomorph 𝓘(ℝ, SlicedModel 3) I ∞ q)
    (hF : inverseCharts q ⊆ F.charts) (x : SlicedModel 3) :
    ∃ φ, IsC1Chart I F φ ∧ q x ∈ φ.source ∧ x ∈ φ.target ∧ ∀ᶠ z in 𝓝 x, φ (q z) = z := by
  obtain ⟨φ, hφ, hx, hx', h₁, h₂⟩ := exists_mem_inverseCharts hq x
  refine ⟨φ, ⟨hF hφ, h₁.of_le (by simp), h₂.of_le (by simp)⟩, hx, hx', ?_⟩
  filter_upwards [φ.open_target.mem_nhds hx'] with z hz
  rw [apply_eq_symm hφ hz, φ.right_inv hz]

lemma isSmoothFoliation [IsManifold I ∞ M] (hq : IsLocalDiffeomorph 𝓘(ℝ, SlicedModel 3) I ∞ q)
    (hsurj : Function.Surjective q) (hF : inverseCharts q ⊆ F.charts) : IsSmoothFoliation I F := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨φ, hφ, hx, -, h⟩ := exists_mem_inverseCharts hq x
  exact ⟨φ, hF hφ, hx, h⟩

/-- The image of a horizontal plane lies in one leaf. -/
lemma mem_leaf (hq : IsLocalDiffeomorph 𝓘(ℝ, SlicedModel 3) I ∞ q)
    (hF : inverseCharts q ⊆ F.charts) (u u' : EuclideanSpace ℝ (Fin (3 - 1)))
    (v : EuclideanSpace ℝ (Fin 1)) : q (u', v) ∈ leaf F (q (u, v)) := by
  refine isPreconnected_univ.induction₂ (fun a b => q (b, v) ∈ leaf F (q (a, v))) (fun a _ => ?_)
    (fun _ _ _ _ _ _ => .trans _ _ _) (fun _ _ _ _ => .symm _ _) (mem_univ u) (mem_univ u')
  rw [nhdsWithin_univ]
  obtain ⟨φ, hφ, ha, ha', h⟩ := exists_isC1Chart hq hF (a, v)
  have hc : Continuous fun b : EuclideanSpace ℝ (Fin (3 - 1)) => ((b, v) : SlicedModel 3) := by
    fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ ha'
  filter_upwards [hc.continuousAt.eventually h,
    hc.continuousAt.eventually (Metric.ball_mem_nhds _ hε),
    (hq.contMDiff.continuous.comp hc).continuousAt.eventually (φ.open_source.mem_nhds ha)]
    with b hb hb' hb''
  refine mem_leaf_of_mem_box hφ.mem_charts hball ha hb'' ?_ ?_ ?_
  · rw [h.self_of_nhds]
    exact Metric.mem_ball_self hε
  · rwa [hb]
  · rw [hb, h.self_of_nhds]

/-- **The vertical axis becomes a closed transversal through all leaves**, if `q` is periodic along
the axis. -/
theorem isTautWithOneTransversal [IsManifold I 1 M]
    (hq : IsLocalDiffeomorph 𝓘(ℝ, SlicedModel 3) I ∞ q) (hsurj : Function.Surjective q)
    (hF : inverseCharts q ⊆ F.charts) {p : ℝ} (hp : p ≠ 0)
    (hper : ∀ t, q (0, coordOne (t + p)) = q (0, coordOne t)) : IsTautWithOneTransversal I F := by
  have hC1 (y : M) : ∃ φ, IsC1Chart I F φ ∧ y ∈ φ.source := by
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨φ, hφ, hx, -⟩ := exists_isC1Chart hq hF x
    exact ⟨φ, hφ, hx⟩
  refine ⟨fun t => q (0, coordOne (p * t)), ?_, fun y => ?_⟩
  · refine (isC1ClosedTransversal_iff hC1).2 ⟨fun t => ?_, fun t => ?_⟩
    · simp only [mul_add, mul_one, hper]
    · have hc : Continuous fun s : ℝ => ((0, coordOne (p * s)) : SlicedModel 3) := by fun_prop
      obtain ⟨φ, hφ, ht, -, h⟩ := exists_isC1Chart hq hF (0, coordOne (p * t))
      have h' := hc.continuousAt.eventually h
      refine ⟨(hq.contMDiff.continuous.comp hc).continuousAt, φ, hφ, ht,
        ContDiffAt.congr_of_eventuallyEq (by fun_prop) h', ?_⟩
      have hd : (fun s => (φ (q (0, coordOne (p * s)))).2 0) =ᶠ[𝓝 t] fun s => p * s := by
        filter_upwards [h'] with s hs
        rw [hs]
        rfl
      rw [hd.deriv_eq]
      simpa using hp
  · obtain ⟨⟨u, v⟩, rfl⟩ := hsurj y
    refine ⟨v 0 / p, ?_⟩
    change q (0, coordOne (p * (v 0 / p))) ∈ _
    rw [mul_div_cancel₀ _ hp, coordOne_apply_zero]
    exact mem_leaf hq hF u 0 v

end Smooth

/-! ### The angle of the second row -/

lemma sin_pos_iff_of_abs_lt {s : ℝ} (h : |s| < π) : 0 < Real.sin s ↔ 0 < s := by
  rw [abs_lt] at h
  refine ⟨fun hs => not_le.1 fun h0 => ?_, fun hs => Real.sin_pos_of_pos_of_lt_pi hs h.2⟩
  exact hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 h.1.le)

/-- **The identifications by a discrete group keep the order of the angle of the second row.** -/
theorem sameOrder_of_mk_eq {X : Type*} [TopologicalSpace X] {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] {Φ : X → SL(2, ℝ)} (hΦ : Continuous Φ) {r θ : X → ℝ} (hθ : Continuous θ)
    (hr : ∀ z, 0 < r z) (h₀ : ∀ z, Φ z 1 0 = -(r z * Real.sin (θ z)))
    (h₁ : ∀ z, Φ z 1 1 = r z * Real.cos (θ z)) {T : X → X} {x : X} (hT : ContinuousAt T x)
    (h : ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (Φ (T z)) : SL(2, ℝ) ⧸ Γ) = QuotientGroup.mk (Φ z)) :
    SameOrder x (θ ∘ T) θ := by
  have hd (z z' : X) : Φ z 1 0 * Φ z' 1 1 - Φ z 1 1 * Φ z' 1 0 =
      r z * r z' * Real.sin (θ z' - θ z) := by
    rw [h₀, h₁, h₀, h₁, Real.sin_sub]
    ring
  -- near `x` the two matrices differ by one element of the group
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℝ), ∀ᶠ z in 𝓝 x, Φ z = Φ (T z) * γ := by
    set c : X → SL(2, ℝ) := fun z => (Φ (T z))⁻¹ * Φ z
    have hc : ContinuousAt c x := (hΦ.continuousAt.comp hT).inv.mul hΦ.continuousAt
    have hmem : ∀ᶠ z in 𝓝 x, c z ∈ Γ := h.mono fun z hz => QuotientGroup.eq.1 hz
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 (isOpen_discrete {(⟨c x, hmem.self_of_nhds⟩ : Γ)})
    have hx : c x ∈ U := (Set.ext_iff.1 hUx ⟨c x, hmem.self_of_nhds⟩).2 rfl
    refine ⟨c x, ?_⟩
    filter_upwards [hmem, hc.eventually (hU.mem_nhds hx)] with z hz hzU
    have hcz : c z = c x := congrArg Subtype.val ((Set.ext_iff.1 hUx ⟨c z, hz⟩).1 hzU)
    rw [← hcz, mul_inv_cancel_left]
  have hclose {u : X → ℝ} (hu : ContinuousAt u x) : ∀ᶠ p in 𝓝 (x, x), |u p.2 - u p.1| < π := by
    have : ContinuousAt (fun p : X × X => |u p.2 - u p.1|) (x, x) :=
      ((hu.comp continuousAt_snd).sub (hu.comp continuousAt_fst)).abs
    exact this.eventually_lt_const (by simpa using Real.pi_pos)
  filter_upwards [continuousAt_fst.eventually hγ, continuousAt_snd.eventually hγ,
    hclose hθ.continuousAt, hclose (hθ.continuousAt.comp hT)] with p h1 h2 h3 h4
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← det_fin_two, γ.det_coe]
  have key : r (T p.1) * r (T p.2) * Real.sin (θ (T p.2) - θ (T p.1)) =
      r p.1 * r p.2 * Real.sin (θ p.2 - θ p.1) := by
    rw [← hd, ← hd, h1, h2]
    simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    linear_combination (Φ (T p.1) 1 1 * Φ (T p.2) 1 0 - Φ (T p.1) 1 0 * Φ (T p.2) 1 1) * hdet
  rw [← sub_pos (b := (θ ∘ T) p.1), ← sub_pos (b := θ p.1), ← sin_pos_iff_of_abs_lt h3,
    ← sin_pos_iff_of_abs_lt h4]
  refine (mul_pos_iff_of_pos_left (mul_pos (hr (T p.1)) (hr (T p.2)))).symm.trans ?_
  rw [Function.comp_apply, Function.comp_apply, key]
  exact mul_pos_iff_of_pos_left (mul_pos (hr p.1) (hr p.2))

end Checks.TautSphere.Descent

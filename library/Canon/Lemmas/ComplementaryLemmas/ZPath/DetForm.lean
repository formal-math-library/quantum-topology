/-
Coorientations given by the derivative of a function.
-/
import Canon.Geometry.Manifold.MorseTheory.ZPath
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Instances.Matrix

/-!
# Coorientations given by functions

A map `G` to `ℝᵏ` that vanishes on a set gives a `k`-form at each point, the determinant of the
derivative of `G`. If the derivative is onto, this form is a coorientation of the set.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k i : ℕ}

/-- The `k`-form `det (L v₁, …, L vₖ)` of a linear map `L` to `ℝᵏ`. -/
def detForm (L : V →L[ℝ] Fin k → ℝ) : V [⋀^Fin k]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap L.toLinearMap

theorem detForm_apply (L : V →L[ℝ] Fin k → ℝ) (v : Fin k → V) :
    detForm L v = Matrix.det (Matrix.of fun j ↦ L (v j)) := rfl

theorem detForm_eq_zero {L : V →L[ℝ] Fin k → ℝ} {v : Fin k → V} {j : Fin k} (h : L (v j) = 0) :
    detForm L v = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero j fun l ↦ congrFun h l

theorem linearIndependent_of_detForm {L : V →L[ℝ] Fin k → ℝ} {e : Fin k → V}
    (h : detForm L e ≠ 0) : LinearIndependent ℝ fun j ↦ L (e j) :=
  Matrix.linearIndependent_rows_of_det_ne_zero h

theorem isCompl_of_detForm {L : V →L[ℝ] Fin k → ℝ} {e : Fin k → V} (h : detForm L e ≠ 0) :
    IsCompl (Submodule.span ℝ (range e)) L.ker := by
  have hli := linearIndependent_of_detForm h
  constructor
  · refine Submodule.disjoint_def.2 fun v hv hk ↦ ?_
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    have := Fintype.linearIndependent_iff.1 hli a (by simpa using hk)
    simp [this]
  · refine Submodule.codisjoint_iff_exists_add_eq.2 fun v ↦ ?_
    have hv : L v ∈ Submodule.span ℝ (range fun j ↦ L (e j)) := by
      rw [hli.span_eq_top_of_card_eq_finrank' (by simp)]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    exact ⟨∑ j, a j • e j, v - ∑ j, a j • e j,
      (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨a, rfl⟩, by simp [ha], add_sub_cancel _ _⟩

/-- A function that vanishes on a set has derivative zero on its tangent cone. -/
theorem apply_eq_zero_of_mem_tangentCone {s : Set V} {z : V} {g : V → W} {g' : V →L[ℝ] W}
    (hg : HasFDerivWithinAt g g' s z) (hs : ∀ w ∈ s, g w = 0) (hz : g z = 0) {v : V}
    (hv : v ∈ tangentConeAt ℝ s z) : g' v = 0 := by
  have h1 := tangentConeAt_mono (show g '' s ⊆ {0} from image_subset_iff.2 hs)
    (hg.mapsTo_tangent_cone hv)
  rw [hz] at h1
  refine tangentConeAt_subset_zero (fun h ↦ ?_) h1
  obtain ⟨y, hy, hy0⟩ := accPt_iff_nhds.1 h univ univ_mem
  exact hy0 hy.2

/-- The velocity of a curve in a set lies in the tangent cone. -/
theorem mem_tangentCone_of_hasDerivAt {s : Set V} {c : ℝ → V} {v : V} {t : ℝ}
    (hc : HasDerivAt c v t) (hs : ∀ᶠ r in 𝓝 t, c r ∈ s) : v ∈ tangentConeAt ℝ s (c t) := by
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ {r | c r ∈ s} t := by
    rw [tangentConeAt_of_mem_nhds hs]
    trivial
  have h2 := tangentConeAt_mono (image_subset_iff.2 fun r hr ↦ hr)
    (hc.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h1)
  simpa using h2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderivWithin_pullbackTransition {α : PathSegment ℝ} (hα : α.lo < α.hi) (t₀ t₁ : ℝ)
    {z : ℝ × F} (hz : z ∈ Icc α.lo α.hi ×ˢ (univ : Set F)) (v : Fin k → ℝ × F) :
    fderivWithin ℝ (pullbackTransition (F := F) (E := Trivial ℝ F) α.toFun t₀ t₁)
      (Icc α.lo α.hi ×ˢ univ) z ∘ v = v := by
  change fderivWithin ℝ id (Icc α.lo α.hi ×ˢ univ) z ∘ v = v
  rw [fderivWithin_id (((uniqueDiffOn_Icc hα).prod uniqueDiffOn_univ) z hz)]
  rfl

/-- The determinant of the derivative of a function that vanishes on `S` is a coorientation. -/
theorem isCoorientationAlongPullback_detForm {α : PathSegment ℝ} (hα : α.lo < α.hi)
    {S : Set (TotalSpace F (Trivial ℝ F))} {G : ℝ × F → Fin k → ℝ}
    {G' : ℝ × F → ℝ × F →L[ℝ] Fin k → ℝ} (hG : ∀ z, HasFDerivAt G (G' z) z) (hG' : Continuous G')
    (hS : ∀ z : ℝ × F, z.1 ∈ Icc α.lo α.hi → pullbackChart α.toFun z.1 z ∈ S →
      G z = 0 ∧ detForm (G' z) ≠ 0) :
    IsCoorientationAlongPullback α S fun z ↦ detForm (G' z) := by
  intro z hz hzS
  refine ⟨⟨(hS z hz hzS).2, fun v ⟨j, hj⟩ ↦ detForm_eq_zero (j := j) ?_⟩, fun v hv ↦ ?_⟩
  · have hle : Submodule.span ℝ (tangentConeAt ℝ
        (pullbackChart α.toFun z.1 ⁻¹' S ∩ Icc α.lo α.hi ×ˢ univ) z) ≤ (G' z).ker :=
      Submodule.span_le.2 fun w hw ↦ apply_eq_zero_of_mem_tangentCone (hG z).hasFDerivWithinAt
        (fun y hy ↦ (hS y hy.2.1 hy.1).1) (hS z hz hzS).1 hw
    exact hle hj
  · have hc : Continuous fun z' ↦ detForm (G' z') v :=
      Continuous.matrix_det (continuous_matrix fun j l ↦
        (continuous_apply l).comp (hG'.clm_apply continuous_const))
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_const.mul hc).continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 hv)))]
      with z' hz' h'
    rw [fderivWithin_pullbackTransition hα _ _ hz'.2]
    exact h'

theorem linearIndependent_append {L : V →L[ℝ] Fin k → ℝ} {M : V →L[ℝ] Fin i → ℝ} {u : Fin k → V}
    {v : Fin i → V} {w : V} (hu : detForm L u ≠ 0) (hv : detForm M v ≠ 0) (hu' : ∀ j, M (u j) = 0)
    (hv' : ∀ j, L (v j) = 0) (hw : w ≠ 0) (hLw : L w = 0) (hMw : M w = 0) :
    LinearIndependent ℝ (Fin.append (Fin.append u v) fun _ : Fin 1 ↦ w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.univ_unique,
    Finset.sum_singleton] at hg
  have h1 := Fintype.linearIndependent_iff.1 (linearIndependent_of_detForm hu) _
    (by simpa [hv', hLw] using congrArg L hg)
  have h2 := Fintype.linearIndependent_iff.1 (linearIndependent_of_detForm hv) _
    (by simpa [hu', hMw] using congrArg M hg)
  have h3 : g (Fin.natAdd (k + i) default) = 0 := by simpa [h1, h2, hw] using hg
  refine Fin.addCases (fun j ↦ Fin.addCases h1 h2 j) fun j ↦ ?_
  rw [Subsingleton.elim j default]
  exact h3

/-- The orientation given by coordinates on a space. -/
def orient (L : V →L[ℝ] Fin k → ℝ) (hk : k = Module.finrank ℝ V) (hL : detForm L ≠ 0) :
    Orientation ℝ V (Fin (Module.finrank ℝ V)) :=
  rayOfNeZero ℝ ((detForm L).domDomCongr (finCongr hk))
    ((AlternatingMap.domDomCongr_eq_zero_iff _ _).not.2 hL)

theorem sign_orient {L : V →L[ℝ] Fin k → ℝ} (hk : k = Module.finrank ℝ V) (hL : detForm L ≠ 0)
    (v : Fin (Module.finrank ℝ V) → V) :
    SignType.sign ((orient L hk hL).someVector v) =
      SignType.sign (detForm L (v ∘ Fin.cast hk)) := by
  obtain ⟨r, hr, h⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero _) _).1
    (orient L hk hL).someVector_ray).exists_pos_right (Module.Ray.someVector_ne_zero _)
    ((AlternatingMap.domDomCongr_eq_zero_iff (finCongr hk) _).not.2 hL)
  rw [h, AlternatingMap.smul_apply, smul_eq_mul, sign_mul, sign_pos hr, one_mul]
  rfl

/-- Normal frames from equations for the tangent spaces of both manifolds. -/
def iiCoorientation {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {ξ : TotalSpace F E → F} {α : PathSegment B} {t₀ : ℝ} {w₀ : F} {p q : Set (TotalSpace F E)}
    {L : ℝ × F →L[ℝ] Fin k → ℝ} {M : ℝ × F →L[ℝ] Fin i → ℝ} (u : Fin k → ℝ × F) (v : Fin i → ℝ × F)
    (mem : pullbackChart α.toFun t₀ (t₀, w₀) ∈ descendingManifold ξ p ∩ ascendingManifold ξ q)
    (hL : Submodule.span ℝ (tangentConeAt ℝ (pullbackChart α.toFun t₀ ⁻¹' descendingManifold ξ p ∩
      Icc α.lo α.hi ×ˢ univ) (t₀, w₀)) = L.ker)
    (hM : Submodule.span ℝ (tangentConeAt ℝ (pullbackChart α.toFun t₀ ⁻¹' ascendingManifold ξ q ∩
      Icc α.lo α.hi ×ˢ univ) (t₀, w₀)) = M.ker)
    (hu : 0 < detForm L u) (hv : 0 < detForm M v) (hu' : ∀ j, M (u j) = 0) (hv' : ∀ j, L (v j) = 0)
    (hki : k + i + 1 = Module.finrank ℝ (ℝ × F))
    (hξ : ((0 : ℝ), -ξ (pullbackChart α.toFun t₀ (t₀, w₀))) ≠ 0)
    (hLξ : L (0, -ξ (pullbackChart α.toFun t₀ (t₀, w₀))) = 0)
    (hMξ : M (0, -ξ (pullbackChart α.toFun t₀ (t₀, w₀))) = 0) :
    IICoorientation ξ α t₀ w₀ p q (detForm L) (detForm M) where
  normalD := u
  normalA := v
  mem := mem
  complD := hL ▸ isCompl_of_detForm hu.ne'
  complA := hM ▸ isCompl_of_detForm hv.ne'
  adaptedD := hM ▸ hu'
  adaptedA := hL ▸ hv'
  posD := hu
  posA := hv
  finrank_eq := hki
  linearIndependent := linearIndependent_append hu.ne' hv.ne' hu' hv' hξ hLξ hMξ

end ComplementaryLemmas.ZPath

/-
Transfer of critical points and fields between the interior of a 3-manifold and the manifold.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# From the interior to a manifold with boundary

Let `ι : X → M` be an open embedding of a boundaryless manifold that is a local diffeomorphism.
Critical points and smooth fields correspond along `ι`, and a chart of `X` gives, after a
translation of the coordinates, a chart of `M` with values in the half space.

## Main results

* `Sutured.isCriticalPoint_comp_iff_of_isLocalDiffeomorph`: critical points correspond.
* `Sutured.isNondegenerateCriticalPoint_two_mul_sub_one`: an affine change of the values keeps
  non-degeneracy.
* `Sutured.contMDiffAt_pushFieldZero`: pushed forward fields are smooth on the range.
* `Sutured.exists_halfSpaceChart`: the translated chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function composed with a differentiable real function keeps its critical points. -/
theorem isCriticalPoint_real_comp {f : M → ℝ} {q : M} (h : Canon.IsCriticalPoint I f q)
    {A : ℝ → ℝ} (hA : DifferentiableAt ℝ A (f q)) :
    Canon.IsCriticalPoint I (fun r => A (f r)) q := by
  refine ⟨hA.mdifferentiableAt.comp q h.1, ?_⟩
  show mfderiv I 𝓘(ℝ, ℝ) (A ∘ f) q = 0
  rw [mfderiv_comp q hA.mdifferentiableAt h.1, h.2]
  exact ContinuousLinearMap.comp_zero _

/-- The values `2 f - 1` have the critical points of `f`. -/
theorem isCriticalPoint_two_mul_sub_one_iff {f : M → ℝ} {q : M} :
    Canon.IsCriticalPoint I (fun r => 2 * f r - 1) q ↔ Canon.IsCriticalPoint I f q := by
  refine ⟨fun h => ?_, fun h => isCriticalPoint_real_comp h (A := fun t => 2 * t - 1) (by fun_prop)⟩
  simpa using isCriticalPoint_real_comp h (A := fun t => (t + 1) / 2) (by fun_prop)

/-- The values `2 f - 1` have non-degenerate critical points where `f` does. -/
theorem isNondegenerateCriticalPoint_two_mul_sub_one {f : M → ℝ} {q : M}
    (h : Canon.IsNondegenerateCriticalPoint I f q) :
    Canon.IsNondegenerateCriticalPoint I (fun r => 2 * f r - 1) q := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, ((contDiff_const (c := (2 : ℝ))).mul contDiff_id |>.sub
    (contDiff_const (c := (1 : ℝ)))).contMDiff.contMDiffAt.comp q h₂,
    isCriticalPoint_two_mul_sub_one_iff.2 h₃, fun u hu => h₄ u fun v => ?_⟩
  have h' : Canon.chartHessian I (fun r => 2 * f r - 1) q =
      (2 : ℝ) • Canon.chartHessian I f q := by
    have hd : fderiv ℝ ((fun r => 2 * f r - 1) ∘ (extChartAt I q).symm) =
        (2 : ℝ) • fderiv ℝ (f ∘ (extChartAt I q).symm) :=
      (funext fun _ => fderiv_sub_const (1 : ℝ)).trans
        (fderiv_const_smul_field (f := f ∘ (extChartAt I q).symm) (2 : ℝ))
    rw [Canon.chartHessian, Canon.chartHessian, hd]
    exact congrFun (fderiv_const_smul_field (f := fderiv ℝ (f ∘ (extChartAt I q).symm)) (2 : ℝ)) _
  have := hu v
  rw [h'] at this
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {ι : X → M}

/-- Critical points correspond along a local diffeomorphism. -/
theorem isCriticalPoint_comp_iff_of_isLocalDiffeomorph
    (hι : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι) {F : M → ℝ} {x : X}
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F (ι x)) :
    Canon.IsCriticalPoint 𝓘(ℝ, E) (F ∘ ι) x ↔ Canon.IsCriticalPoint I F (ι x) := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) I ι x := hι.mdifferentiable (by simp) x
  refine ⟨fun h => ⟨hF, ?_⟩, fun h => ⟨hF.comp x hd, ?_⟩⟩
  · have h0 := h.2
    rw [mfderiv_comp x hF hd] at h0
    ext v
    obtain ⟨u, rfl⟩ := (hι.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    exact DFunLike.congr_fun h0 u
  · rw [mfderiv_comp x hF hd, h.2]
    exact ContinuousLinearMap.zero_comp _

variable [IsManifold I ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A smooth field pushed forward along an injective local diffeomorphism is smooth on its
range. -/
theorem contMDiffAt_pushFieldZero (hι : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι) (hinj : Injective ι)
    {V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) (x : X) :
    ContMDiffAt I I.tangent ∞
      (fun q => (⟨q, Manifold.pushFieldZero ι V q⟩ : TangentBundle I M)) (ι x) := by
  have h : ContMDiff 𝓘(ℝ, E) I.tangent ∞
      ((tangentMap 𝓘(ℝ, E) I ι) ∘ fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) :=
    (hι.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp hV
  refine (h.contMDiffAt.comp (ι x) (hι x).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hι x).localInverse.open_source.mem_nhds
    (hι x).localInverse_mem_source] with q hq
  conv_lhs => rw [← (hι x).localInverse_right_inv hq]
  show (⟨ι _, Manifold.pushFieldZero ι V (ι _)⟩ : TangentBundle I M) = _
  rw [Manifold.pushFieldZero_apply hinj]
  rfl

section HalfSpace

variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- A smooth chart with values in `ℝⁿ`, restricted near a point and translated, is a chart with
values in the half space. -/
theorem exists_halfSpaceChart {e' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (he : ContMDiffOn (𝓡∂ n) (𝓡 n) ∞ e' e'.source)
    (he' : ContMDiffOn (𝓡 n) (𝓡∂ n) ∞ e'.symm e'.target) {p : N} (hp : p ∈ e'.source) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ N, ∃ b : EuclideanSpace ℝ (Fin n),
      p ∈ e.source ∧ e.source ⊆ e'.source ∧ ∀ q ∈ e.source, (e q).1 = e' q + b := by
  set δ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  set c : ℝ := 1 - e' p 0
  have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin n) => y 0 :=
    PiLp.continuous_apply 2 _ 0
  let S : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
    { toFun := fun y => ⟨y + (max (y 0 + c) 0 - y 0) • δ, by simp [δ]⟩
      invFun := fun z => z.1 - c • δ
      source := {y | 0 < y 0 + c}
      target := {z | 0 < z.1 0}
      map_source' := fun y (hy : 0 < y 0 + c) => by simp [δ, max_eq_left hy.le, hy]
      map_target' := fun z hz => by simpa [δ] using hz
      left_inv' := fun y (hy : 0 < y 0 + c) => by simp [max_eq_left hy.le]
      right_inv' := fun z (hz : 0 < z.1 0) => by
        refine Subtype.ext ?_
        have : (z.1 - c • δ) 0 + c = z.1 0 := by simp [δ]
        show z.1 - c • δ + (max ((z.1 - c • δ) 0 + c) 0 - (z.1 - c • δ) 0) • δ = z.1
        rw [this, max_eq_left hz.le, ← this, add_sub_cancel_left, sub_add_cancel]
      open_source := isOpen_lt continuous_const (hc0.add continuous_const)
      open_target := isOpen_lt continuous_const (hc0.comp continuous_subtype_val)
      continuousOn_toFun := (Continuous.subtype_mk
        (f := fun y : EuclideanSpace ℝ (Fin n) => y + (max (y 0 + c) 0 - y 0) • δ)
        (by fun_prop) fun y => by simp [δ]).continuousOn
      continuousOn_invFun := (continuous_subtype_val.sub continuous_const).continuousOn }
  have hS : ∀ y ∈ S.source, (S y).1 = y + c • δ := fun y hy => by
    show y + (max (y 0 + c) 0 - y 0) • δ = _
    rw [max_eq_left (le_of_lt hy), add_sub_cancel_left]
  have hSs : ContMDiffOn (𝓡 n) (𝓡∂ n) ∞ S S.source := by
    refine fun y hy => ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff_target]
    refine ⟨S.continuousAt hy, ?_⟩
    refine ((contDiff_id.add (contDiff_const (c := c • δ))).contMDiff.contMDiffAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [S.open_source.mem_nhds hy] with z hz
    exact hS z hz
  have hSs' : ContMDiffOn (𝓡∂ n) (𝓡 n) ∞ S.symm S.target := by
    exact (((contDiff_id.sub (contDiff_const (c := c • δ))).contMDiff).comp
      (𝓡∂ n).contMDiff).contMDiffOn
  refine ⟨e'.trans S, (e'.trans S).mem_maximalAtlas_of_contMDiffOn ?_ ?_, c • δ, ?_,
    inter_subset_left, fun q hq => hS _ hq.2⟩
  · exact hSs.comp (he.mono inter_subset_left) fun q hq => hq.2
  · exact he'.comp (hSs'.mono inter_subset_left) fun z hz => hz.2
  · exact ⟨hp, show 0 < e' p 0 + c by simp [c]⟩

end HalfSpace

end Sutured

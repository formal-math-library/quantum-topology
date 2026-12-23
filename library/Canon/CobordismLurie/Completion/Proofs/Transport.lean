import Canon.Bordism.Higher.Structured
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# From an inner product on a bundle to bordisms with its structure

The fibres of a real vector bundle are topological vector spaces isomorphic to the model fibre.
A continuous family of positive definite symmetric forms on a bundle of finite rank makes it a
Riemannian bundle with the same fibrewise group, module and topology.  So what holds of the
bordisms with the structure of every Riemannian bundle holds of those with the structure of a
bundle that has a continuous Riemannian metric.

## Main results

* `CobordismLurie.Completion.isTopologicalAddGroup_fiber`
* `CobordismLurie.Completion.continuousConstSMul_fiber`
* `CobordismLurie.Completion.nonempty_continuousRiemannianMetric`
* `CobordismLurie.Completion.pBordStrGamma_of_riemannian`
-/

open CategoryTheory Bundle HigherBord HigherCat
open scoped Bundle

namespace CobordismLurie.Completion

section Fibre

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]

/-- The fibres of a vector bundle are topological groups. -/
theorem isTopologicalAddGroup_fiber (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (x : X) :
    IsTopologicalAddGroup (E x) :=
  let e : E x ≃L[ℝ] F := Trivialization.continuousLinearEquivAt ℝ (trivializationAt F E x) x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  Topology.IsInducing.topologicalAddGroup e.toLinearEquiv.toAddMonoidHom
    e.toHomeomorph.isInducing

/-- The fibres of a vector bundle have continuous scalar multiplication. -/
theorem continuousConstSMul_fiber (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (x : X) :
    ContinuousConstSMul ℝ (E x) :=
  let e : E x ≃L[ℝ] F := Trivialization.continuousLinearEquivAt ℝ (trivializationAt F E x) x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  Topology.IsInducing.continuousConstSMul e.toHomeomorph.isInducing id fun {c y} => e.map_smul c y

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A continuous family of symmetric positive definite forms on a bundle of finite rank is a
continuous Riemannian metric: its unit balls are bounded. -/
theorem nonempty_continuousRiemannianMetric [FiniteDimensional ℝ F]
    (g : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ) (hsymm : ∀ x v w, g x v w = g x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hcont : Continuous fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g x)) :
    Nonempty (ContinuousRiemannianMetric F E) := by
  refine ⟨⟨g, hsymm, hpos, fun x => ?_, hcont⟩⟩
  let e : E x ≃L[ℝ] F := Trivialization.continuousLinearEquivAt ℝ (trivializationAt F E x) x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  rcases subsingleton_or_nontrivial F with hF | hF
  · have : Subsingleton (E x) := e.toEquiv.subsingleton
    exact (Bornology.isVonNBounded_singleton (0 : E x)).subset fun v _ => Subsingleton.elim v 0
  have hq : Continuous fun w : F => g x (e.symm w) (e.symm w) := by
    let B : F →L[ℝ] F →L[ℝ] ℝ :=
      (e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (g x)
    have h : ∀ w, g x (e.symm w) (e.symm w) = B w w := fun w => by simp [B]
    simp only [h]
    fun_prop
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  set c : ℝ := g x (e.symm w₀) (e.symm w₀) with hcdef
  have hc : 0 < c := hpos x _ fun h => by
    have : w₀ = 0 := by simpa using congrArg e h
    simp [this] at hw₀
  refine (((NormedSpace.isVonNBounded_ball ℝ F (1 + c⁻¹)).image
    (e.symm : F →L[ℝ] E x))).subset fun v hv => ?_
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  rw [mem_ball_zero_iff]
  rcases eq_or_ne (e v) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hn : 0 < ‖e v‖ := norm_pos_iff.2 h0
  have hu : ‖e v‖⁻¹ • e v ∈ Metric.sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 : c ≤ g x (e.symm (‖e v‖⁻¹ • e v)) (e.symm (‖e v‖⁻¹ • e v)) := hmin hu
  simp only [map_smul, e.symm_apply_apply, smul_apply, smul_eq_mul] at h1
  have hv' : g x v v < 1 := hv
  have h2 : c * ‖e v‖ ^ 2 < 1 := by
    have h3 : c * ‖e v‖ ^ 2 ≤ g x v v := by
      rw [← le_div_iff₀ (by positivity)]
      refine h1.trans_eq ?_
      field_simp
    exact h3.trans_lt hv'
  rcases le_or_gt ‖e v‖ 1 with hle | hlt
  · linarith [inv_pos.2 hc]
  · have h4 : c * ‖e v‖ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_self_pow₀ hlt.le two_ne_zero) hc.le) h2
    have h5 : ‖e v‖ < c⁻¹ * 1 := (lt_inv_mul_iff₀ hc).2 h4
    linarith

end Fibre

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- What holds of the bordisms with the structure of every Riemannian bundle over `X` holds of
those with the structure of a bundle that has a continuous Riemannian metric. -/
theorem pBordStrGamma_of_riemannian (d : ℕ)
    {Q : (SegalGamma ⥤ NUpleSimplicialSpace.{0} d) → Prop}
    (h : ∀ (E' : X → Type) [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
      [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
      [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
      [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E'],
        Q (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E' n d))
    (G : ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin n)) E) :
    Q (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d) :=
  haveI : ∀ x, IsTopologicalAddGroup (E x) :=
    isTopologicalAddGroup_fiber (EuclideanSpace ℝ (Fin n))
  haveI : ∀ x, ContinuousConstSMul ℝ (E x) := continuousConstSMul_fiber (EuclideanSpace ℝ (Fin n))
  letI : RiemannianBundle E := ⟨G.toRiemannianMetric⟩
  h E

end CobordismLurie.Completion

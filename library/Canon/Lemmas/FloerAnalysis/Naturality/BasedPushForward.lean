/-
The differential of a diffeomorphism carries homologous vector fields to homologous ones.
-/
import Canon.EulerStructure.RelativeVectorField
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Homologous fields under a diffeomorphism

On manifolds without boundary a diffeomorphism `e` carries a field `u` to the field with value
`de (u x)` at `e x`.  Two homologous fields are carried to homologous fields, so the images of
`Spin^c` structures are well defined.
-/

open scoped Manifold ContDiff
open Set

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- If `u'`, `v'` are the images of `u`, `v` under the differential of a diffeomorphism and `u`
is homologous to `v`, then `u'` is homologous to `v'`. -/
theorem Homologous.map_diffeomorph (e : M ≃ₘ⟮I, I⟯ M')
    {u v : ∀ x : M, TangentSpace I x} {u' v' : ∀ x : M', TangentSpace I x}
    (hu : ∀ x, u' (e x) = mfderiv I I e x (u x)) (hv : ∀ x, v' (e x) = mfderiv I I e x (v x))
    (h : Homologous I u v) : Homologous I u' v' := by
  intro x
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨F, hc, hne, hends⟩ := h p
  have hmem : ∀ y ∈ connectedComponent (e p) \ {e p},
      e.symm y ∈ connectedComponent p \ {p} := fun y hy => by
    refine ⟨?_, fun h => hy.2 ?_⟩
    · have := e.symm.continuous.image_connectedComponent_subset (e p) ⟨y, hy.1, rfl⟩
      rwa [e.symm_apply_apply] at this
    · rw [mem_singleton_iff] at h ⊢
      rw [← h, e.apply_symm_apply]
  refine ⟨fun t y => mfderiv I I e (e.symm y) (F t (e.symm y)), ?_, ?_, ?_⟩
  · refine ((e.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
      (hc.comp (f := fun q : ℝ × M' => (q.1, e.symm q.2)) ?_ ?_)).congr fun q _ => ?_
    · exact (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)).continuousOn
    · exact fun q hq => ⟨hq.1, hmem q.2 hq.2⟩
    · show (⟨q.2, mfderiv I I e (e.symm q.2) (F q.1 (e.symm q.2))⟩ : TangentBundle I M') =
        ⟨e (e.symm q.2), mfderiv I I e (e.symm q.2) (F q.1 (e.symm q.2))⟩
      rw [e.apply_symm_apply]
  · intro t ht y hy
    refine ⟨fun h0 => (hne t ht _ (hmem y hy)).1 ?_, fun hb => ?_⟩
    · exact (e.mfderivToContinuousLinearEquiv (by simp) (e.symm y)).map_eq_zero_iff.1 h0
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
      exact absurd hb (notMem_empty y)
  · intro y hy
    obtain ⟨q, rfl⟩ := e.surjective y
    have hq := e.symm_apply_apply q ▸ hmem (e q) hy
    have key : ∀ t, (mfderiv I I e (e.symm (e q)) (F t (e.symm (e q))) : E) =
        mfderiv I I e q (F t q) := fun t =>
      congrArg (fun r : M => (mfderiv I I e r (F t r) : E)) (e.symm_apply_apply q)
    constructor
    · refine (key 0).trans ?_
      rw [(hends q hq).1]
      exact (hu q).symm
    · refine (key 1).trans ?_
      rw [(hends q hq).2]
      exact (hv q).symm

end SmoothEulerStructure

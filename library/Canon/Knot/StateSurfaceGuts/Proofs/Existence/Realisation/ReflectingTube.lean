/-
An oriented 3-manifold holds no tube that comes back reflected.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Reflecting tubes

A tube `ℂ × ℝ` that is unchanged by `(z, t) ↦ (conj z, t + 1)` and is embedded on every window of
length one makes a manifold non-orientable.

## Main results

* `TopManifold.false_of_reflecting_tube`
-/

open Set Topology
open scoped ComplexConjugate

noncomputable section

namespace TopManifold

/-- **No reflecting tube in an oriented manifold.** -/
theorem false_of_reflecting_tube {M : Type} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) (o : Nonempty (Orientation 3 M)) (h : ℂ × ℝ → M)
    (hper : ∀ z t, h (z, t + 1) = h (conj z, t))
    (hemb : ∀ a : ℝ, IsOpenEmbedding fun p : {p : ℂ × ℝ | p.2 ∈ Ioo a (a + 1)} => h p) :
    False := by
  obtain ⟨o⟩ := o
  have hh : IsLocalHomeomorph h := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p =>
    ⟨{q : ℂ × ℝ | q.2 ∈ Ioo (p.2 - 1 / 2) (p.2 - 1 / 2 + 1)},
      (isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show p.2 ∈ Ioo (p.2 - 1 / 2) (p.2 - 1 / 2 + 1) from ⟨by linarith, by linarith⟩),
      hemb _⟩
  let c : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let T : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (c.trans T).trans c.symm
  refine Canon.not_isOrientableManifold_of_reversing_deck (hh.comp c.toHomeomorph.isLocalHomeomorph)
    L ?_ (c.symm (0, 1)) (fun v => ?_)
    (Export.isOrientableManifold_of_orientation (by norm_num) hM o)
  · show LinearMap.det ((c.toLinearEquiv.symm : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      ((T.toLinearEquiv : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ∘ₗ
        (c.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℝ))) < 0
    have hconj := LinearMap.det_conj (T.toLinearEquiv : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) c.toLinearEquiv.symm
    rw [LinearEquiv.symm_symm] at hconj
    rw [hconj, show (T.toLinearEquiv : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) =
      (Complex.conjAe.toLinearMap).prodMap LinearMap.id from rfl, LinearMap.det_prodMap,
      LinearMap.det_id, Complex.det_conjAe]
    norm_num
  · show h (c (L v + c.symm (0, 1))) = h (c v)
    rw [map_add, c.apply_symm_apply]
    show h (c (c.symm (T (c v))) + (0, 1)) = h (c v)
    rw [c.apply_symm_apply]
    show h (conj (c v).1 + 0, (c v).2 + 1) = h (c v)
    rw [add_zero, hper, Complex.conj_conj]

end TopManifold

end

/-
Regular neighbourhoods of curves in an oriented three-manifold are solid tori.
-/
import Canon.EulerStructure.ChargeChernClass
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Neighbourhoods of curves

Coordinates `V (θ, r)` about a simple closed curve, with `r` in the discs transversal to it, come
back to themselves after one turn along the curve up to the identity of the disc, about a solid
torus, or up to a reflection, about a solid Klein bottle.  An oriented manifold has solid tori only.

## Main results

* `FurtherTheory.IsEulerChernClass.IsSolidTorus.exists_turn`: the discs of a solid torus.
* `FurtherTheory.IsEulerChernClass.isSolidTorus_of_orientation`: an oriented manifold has no solid
  Klein bottle.
-/

universe v w

open scoped Manifold ContDiff

namespace FurtherTheory.IsEulerChernClass

variable {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {V : ℝ × ℂ → M}

/-- After one turn along the knot the discs of a solid torus come back to themselves. -/
theorem isSolidTorus_iff : IsSolidTorus I V ↔ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V ∧
    ∀ p q, V p = V q ↔ ∃ k : ℤ, q = (p.1 + k * (2 * Real.pi), ((1 : ℂ ≃ₗᵢ[ℝ] ℂ) ^ k) p.2) := by
  refine and_congr_right fun _ => forall₂_congr fun p q => iff_congr Iff.rfl
    ⟨fun ⟨h, k, hk⟩ => ⟨-k, Prod.ext (by push_cast; linarith) (by simp [h])⟩, fun ⟨k, hk⟩ => ?_⟩
  subst hk
  exact ⟨by simp, -k, by push_cast; ring⟩

/-- One turn about a solid Klein bottle. -/
private theorem hasFDerivAt_turn (p : ℝ × ℂ) :
    HasFDerivAt (fun q : ℝ × ℂ => (q.1 + 2 * Real.pi, Complex.conjLIE q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)) p :=
  (hasFDerivAt_fst.add_const _).prodMk (Complex.conjCLE.hasFDerivAt.comp p hasFDerivAt_snd)

/-- **An oriented manifold has no solid Klein bottle**: going once round it would turn the
orientation over. -/
theorem isSolidTorus_of_orientation [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V) {τ : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hτ : τ = 1 ∨ τ = Complex.conjLIE)
    (hV : ∀ p q, V p = V q ↔ ∃ k : ℤ, q = (p.1 + k * (2 * Real.pi), (τ ^ k) p.2)) :
    IsSolidTorus I V := by
  obtain rfl | rfl := hτ
  · exact isSolidTorus_iff.2 ⟨hd, hV⟩
  exfalso
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℂ) I 1 V := hd.contMDiff.of_le (by simp)
  have hf' : ∀ p, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I V p) := fun p => by
    rw [← (hd p).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hpres := Manifold.Orientation.preserves_comap o V hf hf'
  set o' := o.comap V hf hf'
  set g : ℝ × ℂ → ℝ × ℂ := fun q => (q.1 + 2 * Real.pi, Complex.conjLIE q.2)
  have hg : V ∘ g = V := funext fun q => ((hV q (g q)).2 ⟨1, by simp [g]⟩).symm
  have h := (hpres (g 0)).of_comp_left (hg ▸ hpres 0) (hf.mdifferentiableAt (by simp))
    (hasFDerivAt_turn 0).hasMFDerivAt.mdifferentiableAt
  have hc := Manifold.eq_of_eventually_map_tangentCoordChange_modelSpace _ o'.toFun
    o'.locally_const (g 0) 0
  rcases (Manifold.exists_linearEquiv_mfderiv_map_eq_iff g 0 _ _).1 h with ⟨h, -⟩ | ⟨-, h⟩
  · have hdet : LinearMap.det (fderiv ℝ g 0 : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = -1 := by
      rw [(hasFDerivAt_turn 0).fderiv]
      refine (LinearMap.det_prodMap (LinearMap.id (R := ℝ) (M := ℝ))
        (Complex.conjAe.toLinearMap)).trans ?_
      rw [LinearMap.det_id, one_mul, Complex.det_conjAe]
    rw [hdet] at h
    norm_num at h
  · exact Module.Ray.ne_neg_self _ (hc.symm.trans h)

end FurtherTheory.IsEulerChernClass

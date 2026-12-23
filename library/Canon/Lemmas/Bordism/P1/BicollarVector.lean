/-
Tangent vectors of the two-sided collar of a gluing.
-/
import Canon.Lemmas.Bordism.P1.Gluing

/-!
# Tangent vectors of the two-sided collar of a gluing

The vectors tangent to the two-sided collar of a gluing of bordisms come from the collars of the two
pieces, and so do the values of a p₁-structure on them.

## Main results

* `BordismB.IsGluing.tangentMap_bicollar_left`, `tangentMap_bicollar_right`.
* `BordismB.IsGluing.toFun_bicollar_left`, `toFun_bicollar_right`.
-/

open scoped Manifold ContDiff
open Function Manifold

noncomputable section

namespace BordismB.IsGluing

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- A vector tangent to the two-sided collar on the side of the first piece. -/
theorem tangentMap_bicollar_left {s : ℝ} (hs : s ≤ 0) (y : N.carrier) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂) ⟨(s, y), (a, v)⟩ =
      tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁ (tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₁.outCollar
        ⟨(halfLineMk (-s), y), (EuclideanSpace.single 0 (-a), v)⟩) := by
  let q : EuclideanHalfSpace 1 × N.carrier := (halfLineMk (-s), y)
  have hm := (((P1Cylinder.hasMFDerivAt_halfLineCoord _).comp q (hasMFDerivAt_fst q)).neg).prodMk
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) q)
  have e : tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun p : EuclideanHalfSpace 1 × N.carrier => (-halfLineCoord p.1, p.2))
      ⟨q, (EuclideanSpace.single 0 (-a), v)⟩ = ⟨(s, y), (a, v)⟩ := by
    refine Bundle.TotalSpace.ext (Prod.ext (neg_eq_iff_eq_neg.2
      (halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs))) rfl) (heq_of_eq ?_)
    refine (DFunLike.congr_fun hm.mfderiv _).trans (Prod.ext ?_ rfl)
    show -(EuclideanSpace.single (0 : Fin 1) (-a)) 0 = a
    simp
  rw [← e, ← tangentMap_comp_at _ (h.isLocalDiffeomorph_bicollar.contMDiff.mdifferentiable (by simp)
    _) hm.mdifferentiableAt, ← tangentMap_comp_at _ (h.contMDiff_left.mdifferentiable (by simp) _)
    (W₁.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) q), comp_outCollar_eq]

/-- A vector tangent to the two-sided collar on the side of the second piece. -/
theorem tangentMap_bicollar_right {s : ℝ} (hs : 0 ≤ s) (y : N.carrier) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    tangentMap (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂) ⟨(s, y), (a, v)⟩ =
      tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂ (tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₂.inCollar
        ⟨(halfLineMk s, y), (EuclideanSpace.single 0 a, v)⟩) := by
  let q : EuclideanHalfSpace 1 × N.carrier := (halfLineMk s, y)
  have hm := ((P1Cylinder.hasMFDerivAt_halfLineCoord _).comp q (hasMFDerivAt_fst q)).prodMk
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) q)
  have e : tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun p : EuclideanHalfSpace 1 × N.carrier => (halfLineCoord p.1, p.2))
      ⟨q, (EuclideanSpace.single 0 a, v)⟩ = ⟨(s, y), (a, v)⟩ := by
    refine Bundle.TotalSpace.ext (Prod.ext (halfLineCoord_mk_of_nonneg hs) rfl) (heq_of_eq ?_)
    refine (DFunLike.congr_fun hm.mfderiv _).trans (Prod.ext ?_ rfl)
    show (EuclideanSpace.single (0 : Fin 1) a) 0 = a
    simp
  rw [← e, ← tangentMap_comp_at _ (h.isLocalDiffeomorph_bicollar.contMDiff.mdifferentiable (by simp)
    _) hm.mdifferentiableAt, ← tangentMap_comp_at _ (h.contMDiff_right.mdifferentiable (by simp) _)
    (W₂.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) q), h.comp_inCollar_eq]

variable {δ : P1Lift X.orientation 0}

/-- A p₁-structure along the two-sided collar on the side of the first piece. -/
theorem toFun_bicollar_left {α : P1Lift W₁.orientation 0}
    (hα : ∀ (w : W₁.carrier) (v : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      δ.toFun (j₁ w) (v.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w v.2) = α.toFun w v) {s : ℝ} (hs : s ≤ 0)
    (y : N.carrier) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    δ.toFun (bicollar W₁ W₂ j₁ j₂ (s, y))
        (0, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂) (s, y) v) =
      α.toFun (W₁.outCollar (halfLineMk (-s), y))
        (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₁.outCollar (halfLineMk (-s), y)
          (EuclideanSpace.single 0 (-v.1), v.2)) :=
  (congrArg (fun v : TangentBundle (𝓡∂ 3) X.carrier => δ.toFun v.proj (0, v.2))
    (h.tangentMap_bicollar_left hs y v.1 v.2)).trans (hα _ (0, _))

/-- A p₁-structure along the two-sided collar on the side of the second piece. -/
theorem toFun_bicollar_right {β : P1Lift W₂.orientation 0}
    (hβ : ∀ (w : W₂.carrier) (v : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      δ.toFun (j₂ w) (v.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w v.2) = β.toFun w v) {s : ℝ} (hs : 0 ≤ s)
    (y : N.carrier) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    δ.toFun (bicollar W₁ W₂ j₁ j₂ (s, y))
        (0, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) (bicollar W₁ W₂ j₁ j₂) (s, y) v) =
      β.toFun (W₂.inCollar (halfLineMk s, y))
        (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W₂.inCollar (halfLineMk s, y)
          (EuclideanSpace.single 0 v.1, v.2)) :=
  (congrArg (fun v : TangentBundle (𝓡∂ 3) X.carrier => δ.toFun v.proj (0, v.2))
    (h.tangentMap_bicollar_right hs y v.1 v.2)).trans (hβ _ (0, _))

end BordismB.IsGluing

end

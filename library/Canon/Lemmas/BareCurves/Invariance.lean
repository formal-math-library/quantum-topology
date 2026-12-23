/-
Bare maps that are nearly holomorphic: the parametrisation does not matter.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicDerivative

/-!
# Invariance of nearly holomorphic maps

## Main results

* `SkeinCount.BareMap.IsHolomorphic.apply_turned`: the equation for all tangent vectors.
* `BareCurves.IsNearlyHolomorphic.comp`: maps that are isomorphic to nearly holomorphic maps.
-/

open Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {L : Set X} {u v : BareMap L}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The equation of a holomorphic map for all tangent vectors. -/
theorem _root_.SkeinCount.BareMap.IsHolomorphic.apply_turned {J' : u.carrier → EndoField E X}
    (hu : u.IsHolomorphic J') {p : u.carrier} (hJ : ∀ w, J' p (u.toFun p) (J' p _ w) = -w)
    (w : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p !₂[w 1, -w 0] =
      J' p (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p w) := by
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
  set A : E →L[ℝ] E := J' p (u.toFun p)
  have h1 : D (EuclideanSpace.single 0 1) = A (D (EuclideanSpace.single 1 1)) := hu.2 p
  have h2 : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h3 : !₂[w 1, -w 0] = w 1 • EuclideanSpace.single 0 (1 : ℝ) -
      w 0 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h4 : A (A (D (EuclideanSpace.single 1 1))) = -D (EuclideanSpace.single 1 1) := hJ _
  show D !₂[w 1, -w 0] = A (D w)
  rw [h3, map_sub, map_smul, map_smul, h1]
  conv_rhs => rw [h2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h4]
  module

/-- The clauses of a nearly holomorphic map for the partial derivatives. -/
theorem IsNearlyHolomorphic.apply_single (hu : IsNearlyHolomorphic σ J u) (p : u.carrier) :
    let a : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))
    let b : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
    4 * σ.toFun (u.toFun p) ![a - J _ b, J _ (a - J _ b)] ≤ σ.toFun (u.toFun p) ![b, J _ b] ∧
      σ.toFun (u.toFun p) ![b, J _ b] ≤ 4 * σ.toFun (u.toFun p) ![b, a] := by
  have h := hu.2 p (EuclideanSpace.single 1 1)
  have h1 : !₂[EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1,
      -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0] = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp
  rwa [h1] at h

/-- **The parametrisation** of a nearly holomorphic map does not matter. -/
theorem IsNearlyHolomorphic.comp (hv : IsNearlyHolomorphic σ J v)
    {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : BorderedRiemannSurface.IsBiholomorphism e)
    (h : v.toFun ∘ e = u.toFun) : IsNearlyHolomorphic σ J u := by
  have key : ∀ f : u.carrier → X, v.toFun ∘ e = f → ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f ∧
      ∀ (p : u.carrier) (w : EuclideanSpace ℝ (Fin 2)),
        let a : TangentSpace 𝓘(ℝ, E) (f p) := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p !₂[w 1, -w 0]
        let b : TangentSpace 𝓘(ℝ, E) (f p) := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p w
        4 * σ.toFun (f p) ![a - J _ b, J _ (a - J _ b)] ≤ σ.toFun (f p) ![b, J _ b] ∧
          σ.toFun (f p) ![b, J _ b] ≤ 4 * σ.toFun (f p) ![b, a] := by
    rintro _ rfl
    refine ⟨hv.1.comp e.contMDiff, fun p w => ?_⟩
    obtain ⟨b, hb, hb'⟩ := he.1.exists_mfderiv_turned (e.contMDiff p) w
    rw [mfderiv_comp p (hv.1.mdifferentiable (by simp) _) (e.contMDiff.mdifferentiable (by simp) p)]
    intro a' b'
    have h1 : a' = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p) !₂[b 1, -b 0] :=
      congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p)) hb'
    have h2 : b' = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p) b :=
      congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (e p)) hb
    rw [h1, h2]
    exact hv.2 (e p) b
  exact key _ h

end BareCurves

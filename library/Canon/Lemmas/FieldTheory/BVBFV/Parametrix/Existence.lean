/-
The parametrix of the propagator of abelian BF theory exists.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.CutOffExistence
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.ShiftedImmersion
import Canon.Lemmas.Manifold.AngularForm.Normalisation

/-!
# Existence of the parametrix

On every polarised manifold there is a form on the pairs of points with all the local properties
of a propagator: it is smooth on the blown-up pairs, satisfies both boundary conditions and is
normalised on small spheres, and its differential off the diagonal extends to a closed smooth form
which vanishes near the distinguished parts of the boundary.

## Main results

* `BVBFV.exists_parametrix`: the parametrix.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- **Existence of the parametrix.** -/
theorem exists_parametrix :
    ∃ (η : P.PairForm n) (D : P.PairForm (n + 1)), IsSmoothOnTwoPoints P η ∧
      (∀ q, q.1 ≠ q.2 → (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → η q = 0) ∧
      (∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
        Tendsto (fun r => chartSign P y *
          Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
            (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
          (𝓝[>] 0) (𝓝 1)) ∧
      Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 ∧
      (∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) ∧
      ∀ q, (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) →
        ∀ᶠ q' in 𝓝 q, D q' = 0 := by
  obtain ⟨N, e, s, ε, O, g, he, hs, hinj, hO, hdiag, hOu, hOb, hg, hg0, hg1⟩ :=
    exists_shiftedImmersion P
  let A : AngularForm.Data (𝓡∂ (n + 1)) P.M N :=
    ⟨e, s, he, hs, hinj, P.orientation, g, hg, ε, hg0, hg1⟩
  obtain ⟨η, D, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    exists_parametrix_of_angularForm P he hs.continuous hinj (pr := A.proj)
      A.contMDiff_proj.continuous (fun y u v => A.inner_proj y v u) hO hdiag hOu hOb
      (ψ := A.angular) (fun q hq => A.contDiffWithinAt_angular hq) A.isSmoothForm_thom
      A.extDeriv_thom (fun q hq => A.extDeriv_angular hq) (fun y u h => A.angular_ne_zero h)
      (fun y u h => A.thom_ne_zero h) A.polar A.contDiffOn_polar
      (fun x₀ p hp hw hr => A.polar_eq x₀ ⟨hp, hw⟩ hr 0) fun y _ => A.integral_polar_sphere y
  exact ⟨η, D, h1, h2, h3, h4, h5, h6, h7⟩

end BVBFV

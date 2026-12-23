/-
The quadratic correction as the phase of the other part of the library on a copy.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Copy
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Value
import Canon.Bridge.Proofs.CGP.Torsion.PhaseDual
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Main
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Unique

/-!
# The quadratic correction on a copy

The quadratic correction of a structure is the common value of the discriminant function on all
presentations of the conjugate structure.  Each of them gives on a copy a phase of the other part of the library
with its value, and the phase has one value.  A presentation exists, so the two agree.

## Main results

* `CGP.isSurgeryCorrection_iff_isSpincPhase`: the equivalence.
-/

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace CGP

universe u

open IsQuadraticLinkingValue SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N]

/-- **The quadratic correction is the phase on a copy.** -/
theorem isSurgeryCorrection_iff_isSpincPhase (o : Manifold.Orientation (𝓡 3) M)
    {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsRelativeVectorField (𝓡 3) u)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    {oN : Canon.ManifoldOrientation (𝓡 3) N} (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving oN o.toOther e)
    {cN : Canon.singularHomology 1 N →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hc : ∀ γ : C(Circle, N), cN (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w)
    (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    IsSurgeryCorrection o (mk u hu) w q ↔
      ∃ (F : Canon.SpatialFramedLink)
        (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → N) (s : Fin F.numComponents → ℝ × ℂ → N)
        (k : Fin F.numComponents → ℤ),
        F.toLink.IsSurgeryGluing oN τ ψ s ∧ F.IsSpincPhase oN τ ψ s (pullField e u hu) k cN q := by
  have := Manifold.metrizableSpace (𝓡 3) M
  rw [← Manifold.Orientation.toOther_ofOther oN] at he ⊢
  have key : ∀ {u' : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1} {n : ℕ}
      {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {β : Fin n → ℂ}
      {c : Fin n → ℤ}, IsPresentation o (mk u hu).conj u' Tb φ β c →
      (∀ (x : M) (γ : Path x x),
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) γ u' =
          half (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w)) →
      ∃ (F : Canon.SpatialFramedLink)
        (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → N) (s : Fin F.numComponents → ℝ × ℂ → N)
        (k : Fin F.numComponents → ℤ),
        F.toLink.IsSurgeryGluing (Manifold.Orientation.ofOther oN).toOther τ ψ s ∧
          F.IsSpincPhase (Manifold.Orientation.ofOther oN).toOther τ ψ s (pullField e u hu) k cN
            ((discriminantFunction (framedLinkingMatrix Tb) c β : ℂ) :
              ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
    intro u' n L Tb φ β c hp hhalf
    have hs := hp.isChargeStructure_copy e
      ((Manifold.Orientation.preserves_toOther_iff _ o e).1 he) hu
    obtain ⟨S, s, k, d, hg, hk, hd⟩ := exists_hasCharge_of_isChargeStructure (pullField e u hu) _ hs
    refine ⟨S.link, S.tube, _, s, k, hg, S.isSpincPhase hs.1 hk (hp.coe_two_mul_eq_copy hhalf e hc)
      (exists_sum_two_mul_eq hp.1.1 hp.2.2) fun i => Eq.trans ?_ (hd i)⟩
    exact congrArg _ (Finset.sum_congr rfl fun j _ => (L.linkingMatrix_isSymm _).apply i j)
  constructor
  · rintro ⟨y, hy, ⟨u', n, L, Tb, φ, β, c, hu', hp⟩, hall⟩
    rw [hall u' n L Tb φ β c hu' hp]
    exact key hp fun x γ => hy.evalLoop_eq_half hu' γ
  · rintro ⟨F, τ, ψ, s, k, -, hF⟩
    obtain ⟨y, hy⟩ := exists_isPoincareDual_three o w
    obtain ⟨u', -, hu'⟩ := exists_isPoincareDual_halfHomology hy
    obtain ⟨n, L, Tb, φ, β, c, hp⟩ := exists_isPresentation_of_manifold o (mk u hu).conj u'
    refine ⟨y, hy, ⟨u', n, L, Tb, φ, β, c, hu', hp⟩, fun u'' n' L' Tb' φ' β' c' hu'' hp' => ?_⟩
    obtain ⟨F', τ', ψ', s', k', -, hF'⟩ := key hp' fun x γ => hy.evalLoop_eq_half hu'' γ
    exact hF.unique hF'

end CGP

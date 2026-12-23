/-
The invariant at r = 2 as the refined torsion, from the reading of the torsion on a copy.
-/
import Canon.Bridge.Proofs.CGP.Torsion.ValueField
import Canon.Bridge.Proofs.CGP.Torsion.ValueUnique
import Canon.CGP.ClassCharacter
import Canon.Manifold3.RefinedTorsion
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo.Proofs

/-!
# The torsion, the invariant and the phase from a copy

If on a copy of the manifold the refined torsion is Turaev's torsion, then the torsion, the
invariant and the phase of the copy exist, have one value each, and satisfy the formula.

## Main results

* `CGP.exists_values_of_copy`: the formula from the reading of the torsion.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff
open Topology

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The formula from a copy.**  The torsion is read on the copy in one triangulation of the
manifold after the other; the triangulation, the Euler structure and the homology orientation of
the copy may depend on that choice, the field does not. -/
theorem exists_values_of_copy (hA : WordsAreDrawn 2) (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (hw : w ≠ 0)
    (T : RibbonGraphB.InManifold (WeightModuleB 2) o) (hT : T.support = ∅)
    {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [ConnectedSpace N]
    (oN : Canon.ManifoldOrientation (𝓡 3) N) (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving oN o.toOther e)
    {c : Canon.singularHomology 1 N →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hc₀ : c ≠ 0)
    (hc : ∀ γ : C(Circle, N), c (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w)
    (v : Canon.NonsingularVectorField 3 N) (x : N)
    (hex : ∃ ωM : AlgebraicTopology.HomologyOrientation M,
      Manifold.IsCanonicalHomologyOrientation o ωM ∧
        ∃ (S : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
          (_ : CWComplex.Finite (Set.univ : Set M)) (E : Topology.CWComplex.EulerStructure M),
          SmoothEulerStructure.IsCanonical (𝓡 3) S E σ)
    (hD : ∀ ωM : AlgebraicTopology.HomologyOrientation M,
      Manifold.IsCanonicalHomologyOrientation o ωM →
      ∀ (S : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
        (_ : CWComplex.Finite (Set.univ : Set M)) (E : Topology.CWComplex.EulerStructure M),
        SmoothEulerStructure.IsCanonical (𝓡 3) S E σ →
        ∃ (_ : CWComplex (Set.univ : Set N)) (_ : RelCWComplex.Finite (Set.univ : Set N))
          (K : Canon.SmoothTriangulation 3 N) (E' : Canon.EulerStructure N)
          (η : Canon.HomologyOrientation N),
          K.Corresponds E' v ∧ Canon.IsCanonicalHomologyOrientation oN η ∧
          ∀ t : ℂ, Topology.CWComplex.IsEulerTorsion
              (MonoidAlgebra.lift ℤ ℂ _
                ((Units.coeHom ℂ).comp (classCharacter w))).toRingHom E ωM t ↔
            Canon.IsTuraevTorsion (Canon.phaseCharacter (c.comp (Canon.hurewiczHom x))) E' η t) :
    ∃ τ z q : ℂ,
      (∀ t : ℂ, Manifold3.IsRefinedTorsion o (classCharacter w) σ t ↔ t = τ) ∧
      (∀ x : ℂ, IsReducedValue T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) x ↔ x = z) ∧
      (∀ y : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ),
        (∃ (L : Canon.SpatialFramedLink)
          (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
          (ψ : Canon.SphereThree → N) (s : Fin L.numComponents → ℝ × ℂ → N)
          (k : Fin L.numComponents → ℤ),
          L.toLink.IsSurgeryGluing oN τ ψ s ∧ L.IsSpincPhase oN τ ψ s v k c y) ↔
        y = (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      τ = z * Complex.exp (Real.pi * Complex.I / 2 *
        (1 + ((bettiNumber 1 M).toNat : ℂ) + 4 * q)) := by
  obtain ⟨ω₀, hω₀, S₀, cw₀, fin₀, E₀, hE₀⟩ := hex
  obtain ⟨cwN, finN, K, E', η, hK, hη, -⟩ := hD ω₀ hω₀ S₀ cw₀ fin₀ E₀ hE₀
  obtain ⟨z, q, hz, hq, -⟩ :=
    Canon.turaevTorsion_eq_renormalizedTwo_proved oN K E' v hK η hη x c hc₀
  have key : ∀ ωM : AlgebraicTopology.HomologyOrientation M,
      Manifold.IsCanonicalHomologyOrientation o ωM →
      ∀ (S : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
        (_ : CWComplex.Finite (Set.univ : Set M)) (E : Topology.CWComplex.EulerStructure M),
        SmoothEulerStructure.IsCanonical (𝓡 3) S E σ → ∀ t : ℂ,
        (Topology.CWComplex.IsEulerTorsion (MonoidAlgebra.lift ℤ ℂ _
          ((Units.coeHom ℂ).comp (classCharacter w))).toRingHom E ωM t ↔
          t = z * Complex.exp (Real.pi * Complex.I / 2 *
            (1 + (Module.finrank ℤ (Canon.singularHomology 1 N) : ℂ) + 4 * q))) := by
    intro ωM hωM S cw fin E hE t
    obtain ⟨cwN', finN', K', E'', η', hK', hη', ht⟩ := hD ωM hωM S cw fin E hE
    obtain ⟨z', q', hz', hq', ht'⟩ :=
      Canon.turaevTorsion_eq_renormalizedTwo_proved oN K' E'' v hK' η' hη' x c hc₀
    obtain rfl : z' = z := (hz z').1 ((hz' z').2 rfl)
    have hqq : (QuotientAddGroup.mk q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
        QuotientAddGroup.mk q := (hq _).1 ((hq' _).2 rfl)
    rw [ht t, ht' t, Canon.exp_phase_eq_of_mk_eq _ hqq]
  refine ⟨z * Complex.exp (Real.pi * Complex.I / 2 *
      (1 + (Module.finrank ℤ (Canon.singularHomology 1 N) : ℂ) + 4 * q)),
    z, q, fun t => ⟨?_, ?_⟩, fun x' => ?_, hq, ?_⟩
  · rintro ⟨ωM, hωM, ⟨S, cw, fin, E, hE, ht⟩, -⟩
    exact (key ωM hωM S cw fin E hE t).1 ht
  · rintro rfl
    exact ⟨ω₀, hω₀, ⟨S₀, cw₀, fin₀, E₀, hE₀, (key ω₀ hω₀ S₀ cw₀ fin₀ E₀ hE₀ _).2 rfl⟩,
      fun S cw fin E hE => (key ω₀ hω₀ S cw fin E hE _).2 rfl⟩
  · exact isReducedValue_iff_eq_of_copy (X₀ := ⟨N, oN⟩) e hA he hc hw hT
      (fun z' h => (hz z').1 h) x'
  · rw [toNat_bettiNumber_copy (X₀ := ⟨N, oN⟩) e]

end CGP

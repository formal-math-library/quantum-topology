/-
The torsion at a non-trivial character does not depend on the triangulation.
-/
import Canon.Bridge.Proofs.CGP.CharacterSurjective
import Canon.Bridge.Proofs.CGP.Torsion.EulerCanonical
import Canon.Bridge.Proofs.CGP.Torsion.EulerReading
import Canon.Bridge.Proofs.CGP.Torsion.ValueExists
import Canon.Bridge.Proofs.CGP.Torsion.ValueField
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo.Proofs

/-!
# Torsion at characters of the first homology

For a closed oriented three-manifold the torsion at such a character, if it is not
trivial, is given by the non-semisimple invariant at `r = 2` of a copy of the manifold, so it is
the same for all triangulations and all combinatorial Euler structures corresponding to one smooth
Euler structure.

* `SmoothEulerStructure.exists_forall_isEulerTorsion_iff_of_character`: the independence.
-/

open CategoryTheory AlgebraicTopology Topology Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The torsion at a non-trivial character is independent of the triangulation.**  One number is
the value of the torsion at the character in every triangulation, for every combinatorial Euler
structure that corresponds to `σ`. -/
theorem exists_forall_isEulerTorsion_iff_of_character (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M) (ωM : AlgebraicTopology.HomologyOrientation M)
    (hωM : Manifold.IsCanonicalHomologyOrientation o ωM)
    (χ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →* ℂˣ) (hχ : χ ≠ 1) :
    ∃ τ : ℂ, ∀ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
      (_ : CWComplex.Finite (Set.univ : Set M)) (E : Topology.CWComplex.EulerStructure M),
      IsCanonical (𝓡 3) T E σ → ∀ t : ℂ,
        (Topology.CWComplex.IsEulerTorsion
          (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp χ)).toRingHom E ωM t ↔ t = τ) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨w, rfl⟩ := CGP.classCharacter_surjective χ
  have hw : w ≠ 0 := by
    rintro rfl
    refine hχ (MonoidHom.ext fun g => ?_)
    show CGP.classCharacter.expPi (Multiplicative.ofAdd
      (singularCohomologyB.kronecker ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 0 g.toAdd)) = 1
    rw [map_zero, LinearMap.zero_apply, ofAdd_zero, map_one]
  obtain ⟨X, e, he⟩ := CGP.exists_smallModel o
  obtain ⟨c, hc₀, hc⟩ := CGP.exists_loopClass e hw
  have : ConnectedSpace X.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨x⟩ := (ConnectedSpace.toNonempty : Nonempty X.carrier)
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep σ
  by_cases hex : ∃ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
      (_ : CWComplex.Finite (Set.univ : Set M)) (E : Topology.CWComplex.EulerStructure M),
      IsCanonical (𝓡 3) T E (SmoothEulerStructure.mk u hu)
  swap
  · exact ⟨0, fun T cw fin E hE => absurd ⟨T, cw, fin, E, hE⟩ hex⟩
  obtain ⟨S₀, cw₀, fin₀, E₀, hE₀⟩ := hex
  obtain ⟨cwN, finN, K, E', η, hK, hη, -⟩ :=
    hE₀.exists_torsion_reading (cw := cw₀) (fin := fin₀) o ωM hωM X e he u hu rfl w c hc x
  obtain ⟨z, q, hz, hq, -⟩ :=
    Canon.turaevTorsion_eq_renormalizedTwo_proved X.orientation K E' _ hK η hη x c hc₀
  refine ⟨z * Complex.exp (Real.pi * Complex.I / 2 *
    (1 + (Module.finrank ℤ (Canon.singularHomology 1 X.carrier) : ℂ) + 4 * q)),
    fun S cw fin E hE t => ?_⟩
  obtain ⟨cwN', finN', K', E'', η', hK', hη', ht⟩ :=
    hE.exists_torsion_reading (cw := cw) (fin := fin) o ωM hωM X e he u hu rfl w c hc x
  obtain ⟨z', q', hz', hq', ht'⟩ :=
    Canon.turaevTorsion_eq_renormalizedTwo_proved X.orientation K' E'' _ hK' η' hη' x c hc₀
  obtain rfl : z' = z := (hz z').1 ((hz' z').2 rfl)
  have hqq : (QuotientAddGroup.mk q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      QuotientAddGroup.mk q := (hq _).1 ((hq' _).2 rfl)
  rw [ht t, ht' t, Canon.exp_phase_eq_of_mk_eq _ hqq]

end SmoothEulerStructure

end

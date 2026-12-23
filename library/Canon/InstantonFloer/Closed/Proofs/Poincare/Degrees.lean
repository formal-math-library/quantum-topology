/-
The two degrees at the zero perturbation and the clause of the Poincaré sphere from the open
inputs.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.Assembly
import Canon.InstantonFloer.Closed.Proofs.Compact.ClassContinuation
import Canon.InstantonFloer.Closed.Proofs.Grading.ShiftGap
import Canon.InstantonFloer.Closed.Proofs.Poincare.Clause
import Canon.InstantonFloer.Closed.Proofs.Poincare.GradeBridge
import Canon.InstantonFloer.Closed.Proofs.Poincare.Grades
import Canon.InstantonFloer.Closed.Proofs.Poincare.LinkFlat
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.Manifold.FrameMetric

/-!
# The degrees of the two classes and the clause

At the zero perturbation of the link of `z₀² + z₁³ + z₂⁵`, on frames of the reversed orientation,
there are exactly two irreducible classes and their degrees are `0` and `4`: the grading of a
flat connection is minus its spectral flow on the orientation of the link.  So, as small
perturbations keep classes and degrees, the clause follows when admissible data are residual among
the small ones and their groups agree.

## Main results

* `InstantonFloer.Closed.Poincare.exists_two_degrees`: degrees `0` and `4`.
* `InstantonFloer.Closed.Poincare.floer_clause_of_inputs`: the clause.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open FarTopology.InstantonClosed

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame (-o)}

/-- **Degrees `0` and `4`.** The unperturbed functional of the link has exactly two irreducible
classes, of the degrees `0` and `4`. -/
theorem exists_two_degrees (h : Manifold3.IsBrieskornManifold ![2, 3, 5] M o)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (P : PerturbationFamily e) :
    ∃ a b : IrreducibleCriticalClass P P.zero,
      a ≠ b ∧ (∀ c, c = a ∨ c = b) ∧ HasDegree a 0 ∧ HasDegree b 4 := by
  obtain ⟨g, hg⟩ := Manifold.exists_metric_orthonormal e.isFrame
  obtain ⟨A, B, ⟨hA, hAi, hA0⟩, ⟨hB, hBi, hB4⟩, hne, hall⟩ := exists_two_grades_of_bridge h
    (fun C hC => subsingleton_twistedCohomology_one_link h hM e C hC) P
    fun A hA hflat hirr i hi => isGrade_neg_of_isSpectralFlow hg P hA hirr
      (isNondegenerate_zero_link h P
        ((Set.ext_iff.1 (criticalSet_zero_eq_flat P) A).2 ⟨hA, hflat⟩) hirr)
      (by rwa [Manifold.Orientation.neg_neg])
  set a := IrreducibleCriticalClass.mk (P := P) (π := P.zero) ⟨A, hA, hAi⟩
  set b := IrreducibleCriticalClass.mk (P := P) (π := P.zero) ⟨B, hB, hBi⟩
  have hcov : ∀ c, c = a ∨ c = b := by
    intro c
    obtain ⟨_, ⟨C, hC, hCi⟩, rfl⟩ := c
    rcases hall C hC hCi with ⟨u, hu, hCu⟩ | ⟨u, hu, hCu⟩
    · exact Or.inl (Subtype.ext (Quot.sound ⟨u, hu, hCu⟩).symm)
    · exact Or.inr (Subtype.ext (Quot.sound ⟨u, hu, hCu⟩).symm)
  refine ⟨a, b, fun hab => ?_, hcov, (hasDegree_mk_iff P P.zero _).2 hA0,
    (hasDegree_mk_iff P P.zero _).2 hB4⟩
  exact hne (exists_gauge_of_mk_eq P P.zero hab)

/-- **The clause from the open inputs**, those of the count of Casson's invariant: admissible data
have finitely many classes, orientation data and differentials of degree `-1` (`hadm`), and their
groups agree (`hiso`). -/
theorem floer_clause_of_inputs (h : Manifold3.IsBrieskornManifold ![2, 3, 5] M o)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (P : PerturbationSpace e)
    (hadm : ∀ π : P.Element, IsAdmissible P.toPerturbationFamily π →
      Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
        Nonempty (OrientationData P.toPerturbationFamily π) ∧
        ∀ d : OrientationData P.toPerturbationFamily π,
          (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
            differential d ∘ₗ differential d = 0)
    (hiso : ∀ (π π' : P.Element) (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P.toPerturbationFamily π' →
        ∀ j, Nonempty (gradedHomology d j ≃+ gradedHomology d' j))
    {π : P.Element} (d : OrientationData P.toPerturbationFamily π)
    (hπ : IsAdmissible P.toPerturbationFamily π) {n : ℤ}
    (hsum : ∑ j : ZMod 8, (-1) ^ j.val * (Module.finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
      2 * n) :
    n = -1 ∧ ∀ j : ZMod 8,
      ((j = 1 ∨ j = 5) → Nonempty (gradedHomology d (j + 3) ≃+ ℤ)) ∧
        (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3))) := by
  obtain ⟨a, b, hab, hcov, ha, hb⟩ := exists_two_degrees h hM P.toPerturbationFamily
  obtain ⟨r₀, hr₀, hsmall⟩ := exists_pos_isSmall (P := P.toPerturbationFamily) hM
  have hzero : IsSmall P.toPerturbationFamily P.zero :=
    hsmall P.zero ((norm_zero (E := P.Element)).trans_lt hr₀)
  obtain ⟨r, hr, hkeep⟩ := exists_radius_classEquiv P.toPerturbationFamily hzero
    fun A hA hi => isNondegenerate_zero_link h P.toPerturbationFamily hA hi
  obtain ⟨π₀, hπ₀, hπr⟩ := exists_isAdmissible_near hM P hzero hr
  obtain ⟨-, ⟨d₀⟩, hd⟩ := hadm π₀ hπ₀
  obtain ⟨-, -, Φ, hΦ⟩ := hkeep π₀ hπr
  refine floer_clause_of_twoGenerators (d₀ := d₀) (fun hΦab => hab (Φ.injective hΦab))
    (fun c => ?_) (hΦ a 0 ha) (hΦ b 4 hb) (hd d₀).1 (hiso π π₀ d d₀ hπ hπ₀) hsum
  rcases hcov (Φ.symm c) with hc | hc
  · exact Or.inl (Φ.symm_apply_eq.1 hc)
  · exact Or.inr (Φ.symm_apply_eq.1 hc)

end InstantonFloer.Closed.Poincare

end

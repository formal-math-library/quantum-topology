import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.BelowPath
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Windows
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.ScanTower

/-!
# Scanning is a delooping

For `0 < i < N` scanning along the coordinate `i` is a weak equivalence from the space of
submanifolds confined from `i` on to the loops of that confined from `i + 1` on.

The families bounded below with chains of empty levels lie over those above levels by a Kan
fibration whose fibres change by weak equivalences; sliding maps the diagonals weakly equivalently
to the start of paths ending at members bounded below.  So the families below zero, which come up
as such paths from the empty member, are the homotopy fibre.

## Main results

* `CobordismProgram.Delooping.isWeakEquivalence_scan`
* `CobordismProgram.Delooping.isScanWeakEquivalence`: for submanifolds with a tangential
  structure.
-/

open CategoryTheory Limits Simplicial Opposite Set Filter HomotopicalAlgebra
open CobordismProgram.Submanifolds CobordismProgram.Bisimplicial
open CobordismProgram.Stages (scan axis isMember_scan_confined)
open scoped Topology unitInterval SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} (D : FieldKind (EuclideanSpace ℝ (Fin N))) (i : Fin N) (d : ℕ)

/-- The fibre over the empty family above zero, over the square of slides. -/
theorem zeroFibre_square :
    (pullback.fst ((lowerToUpper D i d).app (op ⦋0⦌)) (zeroVertex D i d) ≫ vertexToDiag _ ≫
        lowerSlide D i d) ≫ (nullClass D i d).startHom (lowerClass D i d) =
      pullback.snd _ _ ≫ (zeroVertex D i d ≫ vertexToDiag _ ≫ upperSlide D i d) := by
  simp only [Category.assoc, lowerSlide_startHom]
  rw [← Category.assoc (vertexToDiag _), vertexToDiag_naturality, Category.assoc,
    pullback.condition_assoc]

/-- **Scanning is a delooping**: along a coordinate `i > 0` it is a weak equivalence from the
submanifolds confined from `i` on to the loops of those confined from `i + 1` on. -/
theorem isWeakEquivalence_scan (hi : 0 < (i : ℕ)) :
    Canon.IsWeakEquivalence ((confinedClass D d (i : ℕ)).pushHom
      ((confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D)) (fun μ u => scan (axis i) u μ)
      fun _ hv => ⟨⟨isMember_scan_confined i hv, fun _ => Stages.scan_zero _ _⟩,
        fun _ => Stages.scan_one _ _⟩) := by
  have := ((nullClass D i d).pathsTo (lowerClass D i d)).kanComplex_space
  have := (nullClass D i d).kanComplex_space
  have hnull := isWeakEquivalence_forgetLevels (isSqueezable_nullClass D i d) (fun _ hv => hv.1)
    (isWeakEquivalence_inclHom_windowClass D d i hi)
  refine isWeakEquivalence_scan_of_belowPath D i d _
    (isWeakEquivalence_belowPath_of_fibre (w := zeroFibre_square D i d) ?_)
  exact isWeakEquivalence_fibre_hoPullback (lowerToUpper D i d) _ (fibration_lowerToUpper D i d)
    (fun θ b => (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_fibre_transition D i d b hi θ))
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_lowerSlide D i d))
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_upperSlide D i d hnull))
    (lowerSlide_startHom D i d)

/-- Scanning submanifolds with a tangential structure is a delooping along every coordinate from
the first on. -/
theorem isScanWeakEquivalence {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) (N : ℕ) : Stages.IsScanWeakEquivalence θ N :=
  fun i hi => isWeakEquivalence_scan _ i d hi

end CobordismProgram.Delooping

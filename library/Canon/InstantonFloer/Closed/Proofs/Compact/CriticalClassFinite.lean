/-
A generic perturbation has finitely many irreducible critical classes and a gap at every critical
point, and an admissible one has finitely many classes in all.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalLimit
import Canon.InstantonFloer.Closed.Proofs.Compact.Isolation
import Canon.InstantonFloer.Closed.Proofs.Trajectory.SliceGap

/-!
# All critical classes

Every critical point of a generic perturbation is non-degenerate, so there are finitely many
irreducible classes and the Hessian has a gap on one-forms at each critical point.  An admissible
one is also small: it has one reducible class, that of the trivial connection, and so finitely many
classes in all.

* `FarTopology.InstantonClosed.finite_irreducibleCriticalClass_of_isGeneric`: finitely many
  irreducible classes.
* `FarTopology.InstantonClosed.finite_criticalClass`: finitely many classes.
* `FarTopology.InstantonClosed.exists_gap_of_isGeneric`: the gaps.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

omit [T2Space M] [CompactSpace M] in
/-- With finitely many irreducible classes a small perturbation has finitely many classes. -/
theorem finite_criticalClass_of_isSmall (hπ : IsSmall P π)
    [Finite (IrreducibleCriticalClass P π)] : Finite (CriticalClass P π) := by
  obtain ⟨r, hr, hsmall⟩ := hπ
  obtain ⟨h0, -, hred⟩ := hsmall π hr
  refine Finite.of_surjective (fun c : IrreducibleCriticalClass P π ⊕ Unit =>
    Sum.elim Subtype.val (fun _ => CriticalClass.mk ⟨0, h0⟩) c) fun c => ?_
  induction c using Quot.ind with
  | mk A =>
    by_cases hirr : IsIrreducible e A.1
    · exact ⟨.inl (IrreducibleCriticalClass.mk ⟨A.1, A.2, hirr⟩), rfl⟩
    · obtain ⟨g, hg, hgA⟩ := hred A.1 A.2 hirr
      exact ⟨.inr (), Quot.sound ⟨g, hg, hgA⟩⟩

/-- **A generic perturbation has finitely many irreducible critical classes**, as its critical
set is compact up to gauge. -/
theorem finite_irreducibleCriticalClass_of_isGeneric [ConnectedSpace M] (hπ : IsGeneric P π) :
    Finite (IrreducibleCriticalClass P π) :=
  finite_irreducibleCriticalClass P π hπ.1 fun A hA => by
    obtain ⟨φ, g, α, hφ, hg, hα, hlim⟩ :=
      exists_subseq_gauge_tendsto P (fun _ => π) π A tendsto_const_nhds hA
    exact ⟨φ, hφ, g, hg, α, hα, hlim⟩

/-- **An admissible perturbation has finitely many critical classes**, the trivial one
included. -/
theorem finite_criticalClass [ConnectedSpace M] (hπ : IsAdmissible P π) :
    Finite (CriticalClass P π) :=
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  finite_criticalClass_of_isSmall P π hπ.1

/-- **The Hessian has a gap on one-forms at every critical point of a generic perturbation.** -/
theorem exists_gap_of_isGeneric (hπ : IsGeneric P π) :
    ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun :=
  fun _ hγ => exists_gap_of_isNondegenerate P hγ.1 (hπ.1 _ hγ)

end FarTopology.InstantonClosed

end

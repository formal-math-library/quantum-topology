/-
Integer laminations parameterise the irreducible diagrams on a marked surface.
-/
import Canon.Lemmas.MarkedSurface.Basis.Bangle
import Canon.Lemmas.MarkedSurface.Basis.Irreducible
import Canon.Lemmas.MarkedSurface.Basis.LaminationIsotopy
import Canon.Lemmas.MarkedSurface.Parallel.Main

/-!
# Integer laminations and irreducible diagrams

Thurston (*A positive basis for surface skein algebras*, Definitions 4.1 and 4.9) lets the bangles
basis consist of all irreducible diagrams, up to ambient isotopy, and parameterises it by integer
laminations: the pair `(a, C)` stands for `a` parallel copies of the curve `C`.  This file proves
that statement for `MarkedSurface.IsIntegerLamination`, `MarkedSurface.LaminationIsotopic`,
`MarkedSurface.IsIrreducible` and `MarkedSurface.bangle`.

## Main results

* `Checks.MarkedSurface.exists_copiesDiagram`: on a compact oriented marked surface no component of
  which is a sphere with exactly one marked point, parallel copies turn the integer laminations up
  to isotopy into the irreducible diagrams up to isotopy, bijectively, and the bangle of a
  lamination is the class of its diagram.
* `Checks.MarkedSurface.image_bangle_integerLaminations`: the bangles are the classes of the
  irreducible diagrams.
-/

open MarkedSurface
open scoped Manifold ContDiff

namespace Checks.MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [CompactSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **Integer laminations are irreducible diagrams.**  On a compact oriented marked surface no
component of which is a sphere with exactly one marked point, choose parallel copies of the curves
of every integer lamination `μ` and let `D μ` be the union of `μ C` copies of each curve `C`.
Then `D μ` is irreducible with the bangle of `μ` as its class; two laminations are isotopic exactly
when their diagrams are; and every irreducible diagram is isotopic to one of the diagrams `D μ`. -/
theorem exists_copiesDiagram (o : Manifold.Orientation I S) (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ P : (Set S →₀ ℕ) → Set S → ℕ → Set S,
      (∀ μ, IsIntegerLamination M μ → IsCopies M μ (P μ) ∧
        IsIrreducible M (copiesDiagram μ (P μ)) ∧
        SkeinAlgebra.mk M (copiesDiagram μ (P μ)) = bangle M μ) ∧
      (∀ μ ν, IsIntegerLamination M μ → IsIntegerLamination M ν → (LaminationIsotopic M μ ν ↔
        AmbientIsotopic M (copiesDiagram μ (P μ)) (copiesDiagram ν (P ν)))) ∧
      ∀ K, IsIrreducible M K → ∃ μ, IsIntegerLamination M μ ∧
        AmbientIsotopic M K (copiesDiagram μ (P μ)) := by
  classical
  have key : ∀ μ : Set S →₀ ℕ, ∃ P : Set S → ℕ → Set S,
      IsIntegerLamination M μ → IsCopies M μ P := by
    intro μ
    by_cases hμ : IsIntegerLamination M μ
    · obtain ⟨P, hP⟩ := hμ.exists_isCopies_of hSM.finite
        (fun hγ hflat _ hW hγW => exists_collar_circle o hSM.finrank_eq_two hγ hflat hW hγW)
        (fun hγ hγc hinj hflat h0 h1 _ _ hW hγW =>
          exists_collar_arc o hSM.finrank_eq_two hγ hγc hinj hflat h0 h1 hW hγW)
        (fun hc hinj hopen => exists_isotopy_of_collar_circle hc hinj hopen)
        (fun hc hend hinj hne hopen => exists_isotopy_of_collar_arc hc hend hinj hne hopen)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨fun _ _ => ∅, fun h => absurd h hμ⟩
  choose P hP using key
  have hD : ∀ μ, IsIntegerLamination M μ → IsIrreducible M (copiesDiagram μ (P μ)) ∧
      bangle M μ = SkeinAlgebra.mk M (copiesDiagram μ (P μ)) :=
    fun μ hμ => (hP μ hμ).isIrreducible_and_bangle_eq hSM.finite hμ
  have hiff := (irreducible_basis hSM hS).2.2
  refine ⟨P, fun μ hμ => ⟨hP μ hμ, (hD μ hμ).1, (hD μ hμ).2.symm⟩, fun μ ν hμ hν => ⟨fun h => ?_,
    fun h => (hP μ hμ).laminationIsotopic hμ hν (hP ν hν) h⟩, fun K hK => ?_⟩
  · rw [← hiff _ _ (hD μ hμ).1 (hD ν hν).1, ← (hD μ hμ).2, ← (hD ν hν).2, h.bangle_eq]
  · obtain ⟨μ, hμ, hKμ⟩ := hK.exists_isIntegerLamination_bangle_eq hSM
    exact ⟨μ, hμ, (hiff _ _ hK (hD μ hμ).1).1 (hKμ.symm.trans (hD μ hμ).2)⟩

/-- The bangles of the integer laminations of a compact oriented marked surface are the classes of
its irreducible diagrams. -/
theorem image_bangle_integerLaminations (o : Manifold.Orientation I S)
    (hSM : IsMarkedSurface I S M) :
    bangle M '' {μ | IsIntegerLamination M μ} = SkeinAlgebra.mk M '' {K | IsIrreducible M K} := by
  obtain ⟨D, hD, -⟩ := exists_parallelDiagram o hSM
  ext x
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨D μ, (hD μ hμ).1, (hD μ hμ).2.symm⟩
  · rintro ⟨K, hK, rfl⟩
    exact hK.exists_isIntegerLamination_bangle_eq hSM

end Checks.MarkedSurface

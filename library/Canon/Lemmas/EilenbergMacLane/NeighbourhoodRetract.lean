import Canon.Lemmas.EilenbergMacLane.Represented
import Canon.Lemmas.FoundationalLemmas.FixedPoints.PairLifting
import Canon.Lemmas.Topology.WeakHomotopyEquivHomeomorph
import Canon.Topology.Homotopy.HCofibration

/-!
# Compact neighbourhood retracts

A compact neighbourhood retract in a Euclidean space has the homotopy type of a CW complex, and the
inclusion of a closed neighbourhood retract in it has the homotopy extension property.

## Main results

* `EilenbergMacLane.hasCWHomotopyType_of_isNbhdRetract`
* `EilenbergMacLane.isHCofibration_of_isNbhdRetract`
-/

open FoundationalLemmas.FixedPoints RealAlgebraic Set Topology
open scoped unitInterval

namespace EilenbergMacLane

variable {ι K : Type} [Fintype ι] [TopologicalSpace K] [CompactSpace K] {e : K → ι → ℝ}

/-- Weak homotopy equivalences lift against a pair of compact neighbourhood retracts. -/
theorem liftsUpToHomotopy_of_isClosedEmbedding {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (he : IsClosedEmbedding e)
    (hK : IsNbhdRetract (range e)) {A : Set K} (hA : IsClosed A) (hAr : IsNbhdRetract (e '' A)) :
    LiftsUpToHomotopy f K A := by
  classical
  exact .of_homeomorph he.isEmbedding.toHomeomorph
    (fun x => (he.injective.mem_set_image (s := A) (a := x)).symm)
    (liftsUpToHomotopy_of_isNbhdRetract hf (isCompact_range he.continuous) (he.isClosedMap A hA)
      (image_subset_range e A) hK hAr)

/-- **A compact neighbourhood retract** in a Euclidean space has the homotopy type of a CW
complex. -/
theorem hasCWHomotopyType_of_isNbhdRetract (he : IsClosedEmbedding e)
    (hK : IsNbhdRetract (range e)) : HasCWHomotopyType K := by
  obtain ⟨T, _, f, hT, hf⟩ := exists_weakHomotopyEquiv K
  obtain ⟨c, Γ, -, h₀, h₁, -⟩ := liftsUpToHomotopy_of_isClosedEmbedding hf he hK isClosed_empty
    (by simpa using isNbhdRetract_empty) ⟨isEmptyElim, continuous_of_discreteTopology⟩ (.id K)
    ⟨fun z => isEmptyElim z.1, continuous_of_discreteTopology⟩ isEmptyElim isEmptyElim
  exact hasCWHomotopyType_of_dominated hT c f
    ⟨⟨Γ.comp .prodSwap, fun x => h₀ x, fun x => h₁ x⟩⟩

/-- **The inclusion of a closed neighbourhood retract** in a compact one has the homotopy extension
property. -/
theorem isHCofibration_of_isNbhdRetract {A : Type} [TopologicalSpace A] {i : C(A, K)}
    (hi : IsClosedEmbedding i) (he : IsClosedEmbedding e) (hK : IsNbhdRetract (range e))
    (hA : IsNbhdRetract (range (e ∘ i))) : i.IsHCofibration := by
  intro Y _ φ H hH
  let r : C(range i, A) := ⟨hi.isEmbedding.toHomeomorph.symm, by fun_prop⟩
  have hr (z : range i) : i (r z) = z :=
    congrArg Subtype.val (hi.isEmbedding.toHomeomorph.apply_symm_apply z)
  obtain ⟨c, Γ, -, -, h₁, h⟩ := liftsUpToHomotopy_of_isClosedEmbedding
    (Homeomorph.refl Y).isWeakHomotopyEquiv he hK hi.isClosed_range (by rwa [← range_comp])
    (H.comp (r.prodMk (.const _ 1))) φ
    (H.comp ⟨fun z => (r z.1, σ z.2), by fun_prop⟩) (fun z => by simp) fun z => by
      simpa [hr] using hH (r z)
  refine ⟨Γ.comp ⟨fun z => (z.1, σ z.2), by fun_prop⟩, fun x => by simpa using h₁ x, fun a t => ?_⟩
  have := h ⟨i a, a, rfl⟩ (σ t)
  have hra : r ⟨i a, a, rfl⟩ = a := hi.injective (hr _)
  simpa [hra] using this

end EilenbergMacLane

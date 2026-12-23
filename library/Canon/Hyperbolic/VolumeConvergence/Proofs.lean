import Canon.Bridge.Proofs.Hyperbolic.Filling.Slopes
import Canon.Bridge.Proofs.Hyperbolic.LongSlopes
import Canon.Bridge.Proofs.Hyperbolic.MarkedTruncation
import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.Continuity
import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.MetricLimit
import Canon.Hyperbolic.VolumeConvergence.Statements
import Canon.Lemmas.Hyperbolic.ConjugateModel

/-!
# Volumes of Dehn fillings along long slopes: proof

The first two claims come from the fillings of a marked truncation, the continuity of volume from
limit groups along ultrafilters.

## Main results

* `Hyperbolic.volume_dehnFilling_near_of_slopeLength_proved`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic

universe u

-- the statement finds the order of sets through chain complete partial orders
attribute [local instance 2000] ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot
attribute [local instance 2100] ENNReal.instPartialOrder

/-- Fillings along long slopes are hyperbolic with nearly the volume of the cusped manifold and
converge geometrically to it, and volume is continuous under geometric convergence.

Route: the published sketch deforms the complete structure
(`Hyperbolic.CompleteStructure.exists_finset_filling`,
`Hyperbolic.CompleteStructure.exists_convergesGeometrically_filling`, with Mostow rigidity for the
structures on a filling). The long slopes avoid the finitely many excluded coefficients, since a
curve has one length at a cusp (`Hyperbolic.exists_length_forall_notMem`). Continuity of volume is
cited there without proof; departing from the thick-thin decomposition, it comes from limit groups
along ultrafilters (`Hyperbolic.IsLimitGroup.tendsto_volume`). -/
theorem volume_dehnFilling_near_of_slopeLength_proved
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {k : ℕ} (_hk : 1 ≤ k) (T : Manifold3.BoundaryTori M k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤)
    (C : Fin k → Set ((𝓡∂ 3).interior M)) (_hC : ∀ i, S.IsCuspNeighbourhood (C i))
    (_hCdisj : Pairwise (Function.onFun Disjoint C)) :
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ), J.Nonempty →
        (∀ j ∈ J, IsCoprime (d j).1 (d j).2 ∧ ∃ ℓ : ℝ, L < ℓ ∧
          S.IsSlopeLength (C j) Subtype.val (T.curve j (d j).1 (d j).2) ℓ) →
        ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
          [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X],
          Manifold3.IsDehnFilling M (fun i : J => Set.range (T.torus i))
            (fun i : J => T.curve i (d i).1 (d i).2) X →
          Nonempty (CompleteStructure ((𝓡∂ 3).interior X)) ∧
            ∀ S' : CompleteStructure ((𝓡∂ 3).interior X),
              S'.volume < S.volume + ENNReal.ofReal ε ∧
                S.volume < S'.volume + ENNReal.ofReal ε) ∧
      (∀ (J : ℕ → Set (Fin k)) (d : ℕ → Fin k → ℤ × ℤ),
        (∀ n, (J n).Nonempty ∧ ∀ j ∈ J n, IsCoprime (d n j).1 (d n j).2) →
        (∀ L : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ j ∈ J n, ∃ ℓ : ℝ, L < ℓ ∧
          S.IsSlopeLength (C j) Subtype.val (T.curve j (d n j).1 (d n j).2) ℓ) →
        ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
          [∀ n, SecondCountableTopology (X n)] [∀ n, ChartedSpace (EuclideanHalfSpace 3) (X n)]
          [∀ n, IsManifold (𝓡∂ 3) ∞ (X n)],
          (∀ n, Manifold3.IsDehnFilling M (fun i : J n => Set.range (T.torus i))
            (fun i : J n => T.curve i (d n i).1 (d n i).2) (X n)) →
          ∃ N : ℕ, (∀ n, Nonempty (CompleteStructure ((𝓡∂ 3).interior (X (N + n))))) ∧
            ∀ (S' : ∀ n, CompleteStructure ((𝓡∂ 3).interior (X (N + n))))
              (x : (𝓡∂ 3).interior M), ∃ x' : ∀ n, (𝓡∂ 3).interior (X (N + n)),
                CompleteStructure.ConvergesGeometrically S' x' S x) ∧
      ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] (Y : Type u) [TopologicalSpace Y]
        (S' : ∀ n, CompleteStructure (X n)) (x' : ∀ n, X n) (S₀ : CompleteStructure Y) (y : Y),
        S₀.volume < ⊤ → CompleteStructure.ConvergesGeometrically S' x' S₀ y →
          Filter.Tendsto (fun n => (S' n).volume) Filter.atTop (nhds S₀.volume) := by
  obtain ⟨c, g, a, b, M₀, e, H, hlift, hm, hl, hslope⟩ :=
    S.exists_markedTruncation T hor hvol
  -- the fillings of `M` are fillings of the truncation
  have hfill := CompleteStructure.exists_filling_homeomorph_boundaryTori T c H hm hl
    IsEmbedding.subtypeVal Subtype.range_coe hslope
  refine ⟨fun ε hε => ?_, fun J d hd hlong X _ _ _ _ _ hX =>
    exists_convergesGeometrically_of_truncation T H hlift (fun J d hd Y => hfill J d hd Y) C J d
      (fun n => (hd n).2) hlong X hX,
    fun X _ Y _ S' x' S₀ y hS₀ hconv => (Filter.tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_⟩
  swap
  · obtain ⟨g, Z, _, T', hlim, hT'⟩ :=
      CompleteStructure.exists_limit_structure S' x' S₀ y hconv 𝒰 h𝒰
    have := hlim.tendsto_volume (hT' ▸ hS₀)
    simpa only [CompleteStructure.conjugate_volume, hT'] using this
  obtain ⟨L, hL0, hL⟩ := exists_length_forall_volume_near_of_truncation T H hlift
    (fun J d hd Y => hfill J d hd Y) C hε
  exact ⟨L, hL0, fun J d _ hd X _ _ _ _ _ hX => hL J d hd X hX⟩

end Hyperbolic

end

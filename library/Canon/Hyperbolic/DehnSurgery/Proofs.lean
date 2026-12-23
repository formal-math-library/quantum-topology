import Canon.Bridge.Proofs.Hyperbolic.Filling.Slopes
import Canon.Bridge.Proofs.Hyperbolic.FillingAssembly
import Canon.Bridge.Proofs.Hyperbolic.MarkedTruncation
import Canon.Hyperbolic.DehnSurgery.Statements

/-!
# Hyperbolic Dehn surgery: proofs

The one-cusped theorem and the finiteness of exceptional slopes, from the marked truncation of the
complete structure of finite volume.

## Main results

* `Hyperbolic.dehnFilling_oneCusp_proved`
* `Hyperbolic.exists_finite_exceptional_slopes_proved`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic

universe u

/-- Hyperbolic Dehn surgery on a one-cusped manifold.

Route: near the complete structure the holonomies are parametrised by the traces of the meridians
(`Canon.IsCuspData.exists_deformedStructures`, Thurston's count of dimensions), and the surgery
coefficients are a chart at infinity (`Canon.CoefficientMap.exists_coefficientChart`). So the
deformed structures realise all coefficients near infinity and complete to the fillings
(`Canon.IsHoroballTruncationBy.exists_deformationFamily_fillings`), which are those of the manifold
(`Hyperbolic.CompleteStructure.exists_filling_homeomorph`). The volumes of the completions are
continuous (`Canon.DeformedEnd.IsDeformationFamily.eventually_measure_near`), and every complete
structure on a filling has the same (`Canon.IsUniformizingGroup.measure_eq_of_cuspCover`, for
Mostow rigidity).
A departure: the decrease of volume uses the natural map of Besson, Courtois and Gallot
(`Canon.volume_lt_of_homeomorph_compl_tubeCores_proved`) in place of straightened simplices and
Gromov's norm. -/
theorem dehnFilling_oneCusp_proved
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (T : Manifold3.BoundaryTori M 1) (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    (∃ F : Finset (ℤ × ℤ), ∀ p q : ℤ, IsCoprime p q → (p, q) ∉ F →
      ∀ (X : Type u) [TopologicalSpace X],
        Manifold3.IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
          (fun _ => T.curve 0 p q) X →
        Nonempty (CompleteStructure X)) ∧
    (∀ p q : ℤ, IsCoprime p q → ∀ (X : Type u) [TopologicalSpace X],
      Manifold3.IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
        (fun _ => T.curve 0 p q) X →
      ∀ S' : CompleteStructure X, S'.volume < S.volume) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p q : ℤ, IsCoprime p q → R < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 →
      ∀ (X : Type u) [TopologicalSpace X],
        Manifold3.IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
          (fun _ => T.curve 0 p q) X →
        ∀ S' : CompleteStructure X, S'.volume < S.volume + ENNReal.ofReal ε ∧
          S.volume < S'.volume + ENNReal.ofReal ε) := by
  obtain ⟨c, g, a, b, M₀, e, H, hlift, hm, hl, hs⟩ :=
    S.exists_markedTruncation T hor hvol
  exact dehnFilling_oneCusp_of_truncation T H hlift
    (CompleteStructure.exists_filling_homeomorph_boundaryTori T c H hm hl IsEmbedding.subtypeVal
      Subtype.range_coe hs)

/-- With finitely many slopes excluded on each cusp every filling is hyperbolic.

Route: the deformations of the complete structure realise all coefficients near infinity, cusps
with the coefficient infinity staying open, and complete to the fillings
(`Canon.IsHoroballTruncationBy.exists_deformationFamily_fillings`), which are those of the manifold
(`Hyperbolic.CompleteStructure.exists_filling_homeomorph_boundaryTori`); the finite sets are those
of the coefficients outside the neighbourhood of infinity that the deformations cover
(`Hyperbolic.CompleteStructure.exists_finset_filling`). -/
theorem exists_finite_exceptional_slopes_proved
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {k : ℕ} (_hk : 1 ≤ k) (T : Manifold3.BoundaryTori M k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    ∃ E : Fin k → Finset (ℤ × ℤ),
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ),
        (∀ i ∈ J, IsCoprime (d i).1 (d i).2 ∧ d i ∉ E i) →
        ∀ (X : Type u) [TopologicalSpace X],
          Manifold3.IsDehnFilling M (fun i : J => Set.range (T.torus i))
            (fun i => T.curve i (d i).1 (d i).2) X →
          ∃ S' : CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ, S'.volume < ⊤ := by
  obtain ⟨c, g, a, b, M₀, e, H, hlift, hm, hl, hs⟩ :=
    S.exists_markedTruncation T hor hvol
  exact exists_finite_exceptional_slopes_of_truncation T H hlift
    (CompleteStructure.exists_filling_homeomorph_boundaryTori T c H hm hl IsEmbedding.subtypeVal
      Subtype.range_coe hs)

end Hyperbolic

end

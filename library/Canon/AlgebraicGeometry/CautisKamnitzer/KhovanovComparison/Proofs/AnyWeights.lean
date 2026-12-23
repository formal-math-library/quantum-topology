/-
The comparison of the Cautis–Kamnitzer invariant with Khovanov homology for any weights.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.DiagramExists
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.AnyWeights

/-!
# The comparison with Khovanov homology for any weights of the two blocks

The cube of the layers, the dots and their exchanges do not see the weights `w` of the first
vectors of the two blocks: two choices differ by a torus that commutes with `z`.  So for every `w`
the cohomology of the kernel of a diagram without ends is the Khovanov homology of its link under
the same regrading.  In particular the weights `![2, 2]` and `![2, 0]` give the same bigraded
space.

## Main results

* `FurtherProofs.KernelWeights.nonempty_bigradedCohomology_equiv_homology`
* `FurtherProofs.KernelWeights.exists_regrading_and_invariance`
-/

open KernelCalculus

noncomputable section

open CautisKamnitzer

open scoped Manifold

attribute [local instance 10000] chartedSpaceSelf

namespace FurtherProofs.KernelWeights

variable (w : Fin 2 → ℤ)

/-- **The cohomology of the kernel of a diagram of a link is the Khovanov homology of any code of
the link**, at the regrading of Cautis and Kamnitzer, which does not depend on the weights. -/
theorem nonempty_bigradedCohomology_equiv_homology {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : CautisKamnitzer.TangleDiagram [] []} {P : Diagram.PD} {o : P.Orientation}
    (hD : D.IsDiagramOf L) (hP : P.IsDiagramOf o L) {N : ℕ} (hN : D.width ≤ N) (i j : ℤ) :
    Nonempty (bigradedCohomology w (tangleKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
      KhovanovB.homology ℂ P o (regrading (i, j)).1 (regrading (i, j)).2) := by
  obtain ⟨o', ho', hD'⟩ := hD
  obtain ⟨hpos, hneg⟩ := card_sign_eq D o' ho'
  obtain ⟨e⟩ := nonempty_bigradedCohomology_tangleKernel w D N hN i j
  obtain ⟨f⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℂ (hD'.planarChain hP)
    (i - j) (-j)
  unfold shiftedBracket at e
  rw [← hpos, ← hneg] at e
  exact ⟨e.trans f⟩

/-- **The comparison with Khovanov homology holds for all weights of the two blocks**: one
regrading, not depending on the weights or the link, carries the cohomology of the kernel of a
diagram of a link to Khovanov homology, and isotopic links have isomorphic cohomology. -/
theorem exists_regrading_and_invariance :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ,
      ∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : CautisKamnitzer.TangleDiagram [] [], D.IsDiagramOf L) ∧
        ∀ (D : CautisKamnitzer.TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ), D.width ≤ N → ∀ i j : ℤ,
            Nonempty (bigradedCohomology w
              (tangleKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : CautisKamnitzer.TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L →
        D'.IsDiagramOf L' → ∀ (N N' : ℕ), D.width ≤ N → D'.width ≤ N' →
          ∀ i j : ℤ, Nonempty (bigradedCohomology w
            (tangleKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
              bigradedCohomology w
                (tangleKernel w D' N' (Nat.zero_le N') (Nat.zero_le N')) i j) := by
  refine ⟨⟨regrading, fun n L => ⟨exists_isDiagramOf L,
      fun D P o hD hP N hN => nonempty_bigradedCohomology_equiv_homology w hD hP hN⟩⟩,
    fun n L L' D D' hLL' hD hD' N N' hN hN' i j => ?_⟩
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link L
  obtain ⟨σ, hσ⟩ := hLL'
  obtain ⟨e⟩ := nonempty_bigradedCohomology_equiv_homology w hD hP hN i j
  obtain ⟨e'⟩ :=
    nonempty_bigradedCohomology_equiv_homology w hD' ((hP.reindex σ).of_isotopic hσ) hN' i j
  exact ⟨e.trans e'.symm⟩

end FurtherProofs.KernelWeights

end

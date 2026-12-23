/-
The comparison with Khovanov homology from the comparison with the bracket of the code.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Khovanov.Homology
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.DiagramExists
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CrossingSigns
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Reidemeister.Assembly

/-!
# The comparison with Khovanov homology from that with the bracket of the code

The regrading is `(i, j) ↦ (i - j, -j)`: weights here are the source's with the sign reversed, and
the source's bidegree `(i, j)` is Khovanov's `(i + j, j)`.  Suppose that for every diagram without
ends the part `(i, j)` of the cohomology of its kernel is the homology of the bracket of the code
of its rows in height `i - j + n₋` and degree `-j - n₊ + 2 n₋`, with the numbers `n₊`, `n₋` of
right- and left-handed crossings.  These numbers are those of the code as directed by the diagram,
so this is Khovanov homology of that code; every other diagram of the link has the same.  This
includes independence of the diagram and of the numbering of the components.

## Main results

* `CautisKamnitzer.regrading`
* `CautisKamnitzer.nonempty_bigradedCohomology_equiv_homology`
* `CautisKamnitzer.exists_regrading_and_invariance_of_bracket`
-/

open scoped Manifold

namespace CautisKamnitzer

open Diagram

/-- The change of gradings `(i, j) ↦ (i - j, -j)`. -/
def regrading : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toFun p := (p.1 - p.2, -p.2)
  invFun p := (p.1 - p.2, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' a p := Prod.ext (by simp; ring) (by simp)

@[simp]
theorem regrading_apply (i j : ℤ) : regrading (i, j) = (i - j, -j) :=
  rfl

/-- The bracket of the code of a diagram without ends, in the bidegree that the cohomology of
its kernel in bidegree `(i, j)` has to match. -/
abbrev shiftedBracket (D : TangleDiagram [] []) (i j : ℤ) : Type :=
  KhovanovB.bracketHomology ℂ (Sliced.toPD D.toSliced) (i - j + numNegative D)
    (-j - numPositive D + 2 * numNegative D)

/-- The hypothesis of this file: the kernel computes the bracket. -/
abbrev HasBracketCohomology : Prop :=
  ∀ (D : TangleDiagram [] []) (N : ℕ), D.width ≤ N → ∀ i j : ℤ,
    Nonempty (bigradedCohomology ![2, 0]
      (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ] shiftedBracket D i j)

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The kernel of a diagram of a link gives the Khovanov homology of every code of the link.** -/
theorem nonempty_bigradedCohomology_equiv_homology (h : HasBracketCohomology)
    {D : TangleDiagram [] []} {P : PD} {o : P.Orientation} (hD : D.IsDiagramOf L)
    (hP : P.IsDiagramOf o L) {N : ℕ} (hN : D.width ≤ N) (i j : ℤ) :
    Nonempty (bigradedCohomology ![2, 0]
      (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
        KhovanovB.homology ℂ P o (regrading (i, j)).1 (regrading (i, j)).2) := by
  obtain ⟨o', ho', hD'⟩ := hD
  obtain ⟨hpos, hneg⟩ := card_sign_eq D o' ho'
  obtain ⟨e⟩ := h D N hN i j
  obtain ⟨f⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℂ (hD'.planarChain hP) (i - j) (-j)
  unfold shiftedBracket at e
  rw [← hpos, ← hneg] at e
  exact ⟨e.trans f⟩

/-- **The whole comparison with Khovanov homology from the bracket.** -/
theorem exists_regrading_and_invariance_of_bracket (h : HasBracketCohomology) :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ,
      ∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : TangleDiagram [] [], D.IsDiagramOf L) ∧
        ∀ (D : TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ), D.width ≤ N → ∀ i j : ℤ,
            Nonempty (bigradedCohomology ![2, 0]
              (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L → D'.IsDiagramOf L' →
        ∀ (N N' : ℕ), D.width ≤ N → D'.width ≤ N' →
          ∀ i j : ℤ, Nonempty (bigradedCohomology ![2, 0]
            (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
              bigradedCohomology ![2, 0]
                (tangleKernel ![2, 0] D' N' (Nat.zero_le N') (Nat.zero_le N')) i j) := by
  refine ⟨⟨regrading, fun n L => ⟨exists_isDiagramOf L,
    fun D P o hD hP N hN i j => nonempty_bigradedCohomology_equiv_homology h hD hP hN i j⟩⟩,
    fun n L L' D D' hLL' hD hD' N N' hN hN' i j => ?_⟩
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link L
  obtain ⟨σ, hσ⟩ := hLL'
  obtain ⟨e⟩ := nonempty_bigradedCohomology_equiv_homology h hD hP hN i j
  obtain ⟨e'⟩ := nonempty_bigradedCohomology_equiv_homology h hD'
    ((hP.reindex σ).of_isotopic hσ) hN' i j
  exact ⟨e.trans e'.symm⟩

end CautisKamnitzer

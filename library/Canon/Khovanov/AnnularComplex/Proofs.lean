/-
The annular grading filters the Khovanov complex: proof.
-/
import Canon.Khovanov.AnnularComplex.Statements
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.EdgeSigns

/-!
# The annular filtration of the Khovanov complex: proof

With any sign assignment the differential is conjugate to the standard one, so it squares to
zero; each of its entries is an entry of the cube of resolutions, so it does not raise the
annular grading.
-/

namespace KhovanovB

-- the order on `ℤ` found where the statement is stated
attribute [local instance high] instLatticeInt Submodule.instPartialOrder
    SemilatticeInf.toPartialOrder

/-- The Khovanov differential with any sign assignment squares to zero and respects the annular
filtration, which increases, exhausts the chains and is bounded.

Route: Roberts's lemma that the differential does not increase `k`, which the source cites, is
`KhovanovB.kDegree_le_of_cubeIncidence_ne_zero`, proved by weights: the alternating sums of the
meetings with the path give every circle `-1`, `0` or `1`
(`Diagram.AnnularPD.circleWeight_arcSign`), and a cube with such weights has entries of annular
degree `0` and `-2` (`KhovanovB.CircleWeight.IsLeeCube.degree_mem`).  The square is zero for any
sign assignment because it is conjugate to the standard one (`KhovanovB.edgeSum_edgeSum`). -/
theorem signedDifferential_mem_annularFiltration_proved (A : Diagram.AnnularPD)
    (σ : (Fin A.toPD.numCrossings → Bool) → Fin A.toPD.numCrossings → ℤ)
    (hσ : IsSignAssignment A.toPD σ) :
    signedDifferential ℤ A.toPD σ ∘ₗ signedDifferential ℤ A.toPD σ = 0 ∧
      (∀ (p : ℤ), ∀ f ∈ annularFiltration ℤ A p,
        signedDifferential ℤ A.toPD σ f ∈ annularFiltration ℤ A p) ∧
      @Monotone ℤ _ instLatticeInt.toSemilatticeInf.toPartialOrder.toPreorder _
        (annularFiltration ℤ A) ∧
      (⨆ p, annularFiltration ℤ A p) = ⊤ ∧
      ∃ a b : ℤ, (∀ p < a, annularFiltration ℤ A p = ⊥) ∧
        ∀ p, b ≤ p → annularFiltration ℤ A p = ⊤ := by
  have h1 : ∀ s c, σ s c * σ s c = 1 := fun s c => by
    rcases hσ.1 s c with h | h <;> rw [h] <;> norm_num
  refine ⟨LinearMap.ext fun f => edgeSum_edgeSum A.toPD.isPlanar σ h1 hσ.2 f, fun p f hf => ?_,
    monotone_annularFiltration A, iSup_annularFiltration A ℤ,
    exists_bounds_annularFiltration A ℤ⟩
  rw [signedDifferential, Matrix.vecMulLinear_apply]
  exact vecMul_mem_annularFiltration A
    (fun x y h => cubeIncidence_ne_zero_of_sum_ne_zero
      (sgn := σ x.state) (by simpa using h)) hf

end KhovanovB

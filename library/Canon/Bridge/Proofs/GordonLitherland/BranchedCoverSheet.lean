/-
The dual cocycles of the discs in the sheets of the branched double cover.
-/
import Canon.Bridge.Proofs.GordonLitherland.BranchedCoverForm
import Canon.Lemmas.GordonLitherland.Branched.SheetCup

/-!
# The dual cocycles of the discs

For a knot off the surface and a sheet of the branched double cover a cocycle takes plus or minus
the linking numbers on the cone classes and is dual to the disc over the knot in that sheet.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology

noncomputable section

namespace Knot.GordonLitherland

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {o : Manifold.Orientation (𝓡∂ 4) M}
  {π : M → EuclideanSpace ℝ (Fin 4)} {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {f : E3 → ℝ}
  (D : BranchFrame F L.carrier f π)

/-- **The dual cocycles of the discs**, evaluated on the cone classes. -/
theorem exists_singularCocycles_of_sheet
    (hπ : Manifold.IsBranchedDoubleCoverOfBall o π (branchSet F f))
    (K : Link (𝓡 3) E3 1) (hK : ∀ t, K 0 t ∉ F) (i : Fin 2) :
    ∃ φ : singularCocyclesB ℤ M ℤ 2,
      (∀ b : C(Circle, F), ContDiff ℝ ∞ (curveOf b) → ∀ y,
        D.IsConeClass
          (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop b)) 1) y →
        singularCocycleEval ℤ 2 φ y =
          (-1) ^ (i : ℕ) * curveLinkingNumber (K 0) (curveOf b)) ∧
      ∀ r < (1 : ℝ), ∀ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
        ∀ μ : singularChain M (2 + 2), Manifold.IsFundamentalCycle o μ →
        ∀ (x : C(ℝ, E3)), (∀ t, x t = K 0 t) → ∀ c, IsDisc F f x c →
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ.1 α) μ =
            Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c) := by
  obtain ⟨φ, hφ, h1, h2⟩ := D.exists_cocycle_of_sheet hπ i hK
  refine ⟨⟨φ, mem_singularCocycles_iff.2 hφ⟩, fun b hb y ⟨c, hc, hy⟩ => ?_,
    fun r hr α hα μ hμ x hx c hc => ?_⟩
  · have hx := isCycle_singularChainLinearEquivFinsupp_symm (D.lift c) (D.boundary_lift hc)
    rw [hy, cycleClass_of_isCycle ℤ 2 _ hx]
    refine (singularCocycleEval_homologyπ ℤ _ _).trans
      ((congrArg (singularChainEval ℤ 2 φ) (iCycles_moduleCatCyclesIso_inv ℤ 2 _ hx)).trans ?_)
    rw [singularChainEval_symm_apply,
      h1 b (curveOf b) (fun _ => rfl) (hb.of_le ENat.LEInfty.out) c hc]
    fin_cases i <;> simp
  · obtain rfl : x = ⟨K 0, (K.contDiff 0).continuous⟩ := ContinuousMap.ext hx
    exact h2 r hr α hα μ hμ c hc

end Knot.GordonLitherland

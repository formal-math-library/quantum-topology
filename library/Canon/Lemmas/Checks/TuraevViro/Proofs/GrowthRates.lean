/-
The growth rates of the Turaev–Viro invariants do not depend on the triangulation.
-/
import Canon.Bridge.Proofs.TuraevViro.ClosedComponents
import Canon.Bridge.Proofs.TuraevViro.InvariantOddStateSum
import Canon.Lemmas.Checks.TuraevViro.Proofs.Independence
import Canon.Lemmas.TuraevViro.OddLevels
import Canon.TuraevViro.GrowthRate

/-!
# The growth rates belong to the manifold

Detcherry and Kalfagianni define the growth rates `LTV(M)` and `lTV(M)` for a compact 3-manifold.
The library reads them off a triangulation of `M`, ideal or not.  All triangulations of `M` give the
same invariants at the odd levels, and so the same growth rates.

## Main results

* `TuraevViro.GluedTetrahedra.invariantOdd_eq_of_triangulations`
* `TuraevViro.GluedTetrahedra.growthRates_eq`
-/

open Filter

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M]

/-- **The invariant of odd level does not depend on the triangulation**: two triangulations of a
compact connected 3-manifold, ideal or not, have one `TV_r(M)`. -/
theorem invariantOdd_eq_of_triangulations (T T' : GluedTetrahedra M) {r : ℕ} (hr : Odd r)
    (hr3 : 3 ≤ r) : T.invariantOdd r = T'.invariantOdd r := by
  have hM' : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_compact
  have hM : TopManifold.IsTopologicalManifold 3 M := .ofOther hM'
  obtain ⟨G, -, hG, -⟩ := TopManifold.exists_push_off_boundary hM
  have : ConnectedSpace ↥(TopManifold.boundary 3 M)ᶜ := isConnected_iff_connectedSpace.1
    ⟨⟨G (Classical.arbitrary M, 1), hG _⟩, TopManifold.isPreconnected_compl_boundary hM⟩
  have hb : T.numClosedComponents = T'.numClosedComponents := by
    rw [numClosedComponents, numClosedComponents, T.truncationTriangles_eq_manifoldBoundary hM',
      T'.truncationTriangles_eq_manifoldBoundary hM']
  let A : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 * r : ℕ)))
    (Complex.exp_ne_zero _)
  have hA : IsPrimitiveRoot A (2 * r) :=
    IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp _ (by omega))
  have hA2 : A ^ 2 = QuantumGroup.turaevViroRoot r := by
    ext
    simp only [A, Units.val_pow_eq_pow_val, Units.val_mk0, QuantumGroup.turaevViroRoot,
      Complex.expPrimitiveRoot, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    field_simp
  rw [T.invariantOdd_eq_two_zpow_mul hr hr3 hA2, T'.invariantOdd_eq_two_zpow_mul hr hr3 hA2, hb]
  exact congrArg _ (turaevViroSO3_eq_of_interior_homeomorph ⟨Homeomorph.refl _⟩ T T' hr hr3 A hA)

/-- **The growth rates do not depend on the triangulation**: they are the numbers `lTV(M)` and
`LTV(M)` of the compact connected 3-manifold. -/
theorem growthRates_eq (T T' : GluedTetrahedra M) :
    T.lowerGrowthRate = T'.lowerGrowthRate ∧ T.upperGrowthRate = T'.upperGrowthRate := by
  have h : levelRate T.invariantOdd =ᶠ[atTop ⊓ 𝓟 {r : ℕ | Odd r}] levelRate T'.invariantOdd :=
    OddLevels.eventually_iff.2 ⟨3, fun r h3 hr => by
      rw [levelRate, levelRate, T.invariantOdd_eq_of_triangulations T' hr h3]⟩
  exact ⟨liminf_congr h, limsup_congr h⟩

end TuraevViro.GluedTetrahedra

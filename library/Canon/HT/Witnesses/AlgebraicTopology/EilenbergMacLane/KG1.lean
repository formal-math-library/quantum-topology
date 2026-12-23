import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

namespace HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1

open Real

/-- The deck group `2πℤ` of `Circle.exp : ℝ → S¹` is infinite cyclic. -/
noncomputable def zmultiplesTwoPiEquivInt : AddSubgroup.zmultiples (2 * π) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * π)) fun m n h => by
      simpa [zmultiplesHom_apply, Real.pi_ne_zero] using h).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom (2 * π)))).symm

/-- `π₁(S¹, x) ≅ ℤ` at every basepoint, via the monodromy of the universal cover
`Circle.exp : ℝ → S¹` (whose deck group is `2πℤ`). -/
noncomputable def fundamentalGroupCircleEquiv (x : Circle) :
    FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  let e : Circle.exp ⁻¹' {x} :=
    ⟨(Circle.exp_surjective x).choose, (Circle.exp_surjective x).choose_spec⟩
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).trans
    (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative zmultiplesTwoPiEquivInt))

/-- The circle `S¹` is a `K(ℤ,1)`: it is path-connected, `π₁(S¹, x) ≅ ℤ` at every basepoint, and
its universal cover `Circle.exp : ℝ → S¹` has contractible total space `ℝ`.

See more: Friedl, Algebraic Topology I–VI, §120.1, example (2) after the Definition (k = 1) (the
circle is the first example of a `K(G,1)`, `K(ℤ,1) = S¹`); Møller, From singular chains to Alexander
Duality, Definition 3.17; Sossinsky, Topology-2, 11.4. -/
theorem isEilenbergMacLaneOne_circle : IsEilenbergMacLaneOne (Multiplicative ℤ) Circle where
  pathConnectedSpace := inferInstance
  nonempty_mulEquiv x := ⟨fundamentalGroupCircleEquiv x⟩
  exists_contractible_cover :=
    ⟨ℝ, inferInstance, Circle.exp, Circle.isCoveringMap_exp, inferInstance⟩

end HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1


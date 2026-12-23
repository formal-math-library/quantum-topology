import Canon.Topology.Homotopy.HSpaces.Basic
import Canon.Topology.Homotopy.HSpaces.Basic.Sanity
import Mathlib.Analysis.Complex.Circle

namespace HT.Witnesses.Topology.Homotopy.HSpaces.Basic

/-- The unit circle `S¹ ⊂ ℂ` as a strict H-space: product `(z, w) ↦ z w`, unit `1`.
Hatcher, Vector Bundles and K-Theory, §2.3, prose (p. 59). -/
noncomputable def circle : StrictHSpace Circle :=
  StrictHSpace.ofContinuousMul Circle

/-- The unit of the model is `1 ∈ S¹`. -/
theorem circle_e : circle.e = 1 := rfl

/-- The model is not degenerate: `S¹` has two distinct points. -/
theorem circle_nontrivial : Nontrivial Circle :=
  ⟨⟨1, Circle.exp Real.pi, fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    norm_num at this⟩⟩

end HT.Witnesses.Topology.Homotopy.HSpaces.Basic


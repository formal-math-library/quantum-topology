import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer.LieGroupAdjoint

universe u

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type u) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- `G` acts on the space `𝔤` by `Ad(g) = LieGroup.adjointRep I g`, the derivative at `1` of
`x ↦ g x g⁻¹`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointSpace_ρ_apply (g : G) (X : GroupLieAlgebra I G) :
    ((adjointSpace I G).ρ g).hom X = adjointRep I g X :=
  rfl

/-- For a commutative Lie group every conjugation is the identity, so `Ad(g) = 1` for each `g`.
Catalogue: ht-con-adjoint-bundle-of-a-principal-bundle. -/
theorem adjointHom_eq_one_of_comm (hG : ∀ a b : G, a * b = b * a) (g : G) :
    adjointHom I G g = 1 := by
  have e : (fun x : G => g * x * g⁻¹) = id := funext fun x => by
    rw [hG g x, mul_assoc, mul_inv_cancel, mul_one, id_eq]
  change mfderiv I I (fun x : G => g * x * g⁻¹) 1 = _
  rw [e, mfderiv_id]
  rfl

end LieGroup


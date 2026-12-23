import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction


universe u

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type u) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

def adjointHom : G →* (GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G) where
  toFun := adjointRep I
  map_one' := by
    have e : (fun x : G => 1 * x * 1⁻¹) = id := funext fun x => by
      simp only [one_mul, inv_one, mul_one, id_eq]
    change mfderiv I I (fun x : G => 1 * x * 1⁻¹) 1 = _
    rw [e, mfderiv_id]
    rfl
  map_mul' g h := by
    have hc (k : G) : MDifferentiable I I (fun x : G => k * x * k⁻¹) :=
      (((contMDiff_const.mul contMDiff_id).mul contMDiff_const :
        ContMDiff I I ∞ fun x : G => k * x * k⁻¹)).mdifferentiable (by simp)
    have e : (fun x : G => g * h * x * (g * h)⁻¹) =
        (fun x : G => g * x * g⁻¹) ∘ (fun x : G => h * x * h⁻¹) := funext fun x => by
      simp only [Function.comp_apply, mul_inv_rev, mul_assoc]
    have h1 : h * 1 * h⁻¹ = 1 := by rw [mul_one, mul_inv_cancel]
    change mfderiv I I (fun x : G => g * h * x * (g * h)⁻¹) 1 =
      (mfderiv I I (fun x : G => g * x * g⁻¹) 1).comp (mfderiv I I (fun x : G => h * x * h⁻¹) 1)
    have hg : HasMFDerivAt I I (fun x : G => g * x * g⁻¹) (h * 1 * h⁻¹)
        (mfderiv I I (fun x : G => g * x * g⁻¹) 1) := by
      rw [h1]
      exact (hc g 1).hasMFDerivAt
    rw [e]
    exact (HasMFDerivAt.comp (x := 1) hg (hc h 1).hasMFDerivAt).mfderiv

def adjointSpace : Action TopCat.{u} G where
  V := TopCat.of (GroupLieAlgebra I G)
  ρ :=
    { toFun g := TopCat.ofHom ⟨adjointHom I G g, (adjointHom I G g).continuous⟩
      map_one' := TopCat.ext fun X => by
        change adjointHom I G 1 X = X
        rw [map_one]
        rfl
      map_mul' g h := TopCat.ext fun X => by
        change adjointHom I G (g * h) X = adjointHom I G g (adjointHom I G h X)
        rw [map_mul]
        rfl }

def adjointBundle (P : Action TopCat.{u} G) : TopCat.{u} :=
  Action.balancedProduct P (adjointSpace I G)

end LieGroup

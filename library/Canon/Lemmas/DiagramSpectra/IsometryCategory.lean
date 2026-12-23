/-
The category of inner product spaces and isometries as a topological category.
-/
import Canon.AlgebraicTopology.Spectrum.Diagram.LinearIsometryEquivCat
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Continuity on the category of inner product spaces

A family of isometries is continuous if its values are, and the value of an isometry at a vector is
continuous in both.  Continuous maps of spaces have the compact-open topology.

## Main results

* `DiagramSpectra.mapTopology`: the topology on the continuous maps of two spaces.
* `DiagramSpectra.continuous_isometry`: families of isometries.
* `DiagramSpectra.continuous_turn`: the rotation by an angle is continuous in the angle.
-/

universe u

open CategoryTheory

namespace DiagramSpectra

/-- The compact-open topology on the continuous maps of two spaces, to be switched on as a local
instance. -/
@[instance_reducible] def mapTopology (A B : TopCat.{u}) : TopologicalSpace (A ⟶ B) :=
  .induced (fun f => f.hom) inferInstance

/-- A morphism of the category of inner product spaces as an isometry. -/
abbrev isometry {V W : LinearIsometryEquivCat.{u}} (f : V ⟶ W) : V.carrier ≃ₗᵢ[ℝ] W.carrier := f

/-- A family of isometries is continuous if its values at each vector are. -/
theorem continuous_isometry {A : Type*} [TopologicalSpace A] {V W : LinearIsometryEquivCat.{u}}
    {F : A → (V ⟶ W)} (h : ∀ x, Continuous fun a => isometry (F a) x) : Continuous F :=
  continuous_induced_rng.2 (continuous_clm_apply.2 h)

/-- The value of an isometry at a vector depends continuously on both. -/
theorem continuous_isometry_apply {V W : LinearIsometryEquivCat.{u}} :
    Continuous fun p : (V ⟶ W) × V.carrier => isometry p.1 p.2 := by
  have h : Continuous fun f : V ⟶ W =>
      ((isometry f).toContinuousLinearEquiv : V.carrier →L[ℝ] W.carrier) := continuous_induced_dom
  exact (h.comp continuous_fst).clm_apply continuous_snd

/-- The rotation of the plane by an angle. -/
noncomputable def turn (t : ℝ) : (⟨ℂ⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨ℂ⟩ :=
  rotation (Circle.exp t)

/-- It is continuous in the angle. -/
theorem continuous_turn : Continuous turn :=
  continuous_isometry fun z : ℂ =>
    (by fun_prop : Continuous fun t : ℝ => (Circle.exp t : ℂ) * z).congr fun _ =>
      (rotation_apply _ _).symm

end DiagramSpectra

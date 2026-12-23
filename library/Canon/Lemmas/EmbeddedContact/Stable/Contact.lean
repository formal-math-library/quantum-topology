/-
Contact forms as stable Hamiltonian structures.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.EmbeddedContact.Stable
import Canon.Lemmas.Manifold3.ReebField

/-!
# Contact forms as stable Hamiltonian structures

A contact form with its exterior derivative, its Reeb field and a compatible almost complex
structure is a stable Hamiltonian structure.

## Main results

* `EmbeddedContact.isStableStructure_of_isContactForm`.
-/

open Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

theorem isReebVector_reebVector (hα : IsContactForm o α) (x : M) :
    IsReebVector α x (FarFloer.Taubes.reebVector α x) :=
  Classical.epsilon_spec (Reeb.existsUnique_isReebVector hα x).exists

/-- A contact form gives a stable Hamiltonian structure. -/
theorem isStableStructure_of_isContactForm (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) :
    IsStableStructure α (Manifold.extDeriv (𝓡 3) α) (FarFloer.Taubes.reebVector α) J where
  isSmoothForm := hα.1
  isSmoothForm_area := hα.1.extDeriv
  contMDiff := by
    rw [show FarFloer.Taubes.reebVector α = Reeb.field hα from
      funext fun x => Reeb.eq_field hα (isReebVector_reebVector hα x)]
    exact Reeb.contMDiff_reebField hα
  isSmoothEndomorphism := hJ.1
  extDeriv_area x := congrFun (Manifold.extDeriv_extDeriv hα.1) x
  form_field x := (isReebVector_reebVector hα x).1
  extDeriv_field x v := (isReebVector_reebVector hα x).2 v
  area_field x v := (isReebVector_reebVector hα x).2 v
  complex_field x := hJ.2.1 x _ (isReebVector_reebVector hα x)
  form_complex := hJ.2.2.1
  complex_complex x v h := (hJ.2.2.2 x v h).1
  area_pos x v h := (hJ.2.2.2 x v h).2

end EmbeddedContact

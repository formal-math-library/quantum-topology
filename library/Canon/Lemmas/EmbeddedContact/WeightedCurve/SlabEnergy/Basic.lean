/-
First lemmas: the energy of thick forms in slabs.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormComponents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SlabMass
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.Manifold3.ReebField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families

/-!
# The energy of thick forms in slabs: first lemmas
-/

open Filter Manifold Manifold3 MeasureTheory Metric Module Set Topology FarFloer.Taubes
open FurtherProofs.InstantonKnot (cylinderFrame)
open scoped ContDiff ENNReal Manifold NNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The product of a one-form and a two-form, as a sum over three vectors. -/
theorem sum_mul_apply (a : Space [⋀^Fin 1]→L[ℝ] ℝ) (η : Space [⋀^Fin 2]→L[ℝ] ℝ)
    (f : Fin 3 → Space) : ∑ k, a (fun _ => f k) * η ![f (k + 1), f (k + 2)] =
      a ![f 0] * η ![f 1, f 2] - a ![f 1] * η ![f 0, f 2] + a ![f 2] * η ![f 0, f 1] := by
  have h0 (i : Fin 3) : a ![f i] = a fun _ => f i := congrArg a (Matrix.vec_single_eq_const _)
  have h1 := Reeb.bilinearForm_swap η (f 0) (f 2)
  rw [h0, h0, h0]
  simp only [← Reeb.bilinearForm_apply]
  rw [Fin.sum_univ_three]
  change _ + _ * Reeb.bilinearForm η (f 2) (f 0) + _ * Reeb.bilinearForm η (f 0) (f 1) = _
  rw [h1, mul_neg, ← sub_eq_add_neg]
  rfl

variable {o : Manifold.Orientation (𝓡 3) M} {X : M → ℝ × Space →L[ℝ] ℝ × Space}

variable [MeasurableSpace M] [BorelSpace M]

/-- The energy of a form that is moved down. -/
theorem slabEnergy_raise (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (a s : ℝ) :
    slabEnergy e α (fun q => τ (raise a q)) s = slabEnergy e α τ (a + s) := by
  refine (intervalIntegral.integral_comp_add_right (a := s) (b := s + 1) (fun t =>
    ∫ y, ∑ k, α y (fun _ => e k y) * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]
      ∂frameVolume e) a).trans ?_
  rw [slabEnergy, add_comm a s, add_right_comm]

end EmbeddedContact

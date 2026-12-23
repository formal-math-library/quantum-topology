/-
The conjugate of a smooth Euler structure on a manifold without boundary.
-/
import Canon.EulerStructure.Opposite

/-!
# Conjugation without boundary

On a manifold without boundary the conjugate of the class of a field is the class of its
negative, and conjugation is an involution.

## Main results

* `SmoothEulerStructure.conj_mk_eq_mk_neg`: `(mk u).conj = mk (-u)`.
* `SmoothEulerStructure.conj_conj_of_boundaryless`: conjugation is an involution.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace.MetrizableSpace M] [BoundarylessManifold I M]

/-- Without boundary the conjugate of the class of a field is the class of its negative. -/
theorem conj_mk_eq_mk_neg {u : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u) :
    (mk u hu).conj = mk (fun x => -u x) hu.neg := by
  have hopp : IsOppositeField I u fun x => -u x := by
    refine ⟨fun _ => 0, fun _ x => -u x, fun x hx => ?_, ?_, fun _ _ x => neg_ne_zero.2 (hu.2.1 x),
      fun _ => ⟨rfl, rfl⟩, fun _ _ x hx => ?_⟩
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
    · exact ((Manifold.continuous_tangent_neg hu.1).comp continuous_snd).continuousOn
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
  exact Quotient.sound ((Classical.choose_spec (exists_isOppositeField hu)).homologous hopp
    (Homologous.of_isRelativeVectorField hu))

/-- Without boundary conjugation is an involution. -/
theorem conj_conj_of_boundaryless (e : SmoothEulerStructure I M) : e.conj.conj = e := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep e
  show (mk u hu).conj.conj = mk u hu
  rw [conj_mk_eq_mk_neg hu, conj_mk_eq_mk_neg hu.neg]
  simp only [neg_neg]

end SmoothEulerStructure

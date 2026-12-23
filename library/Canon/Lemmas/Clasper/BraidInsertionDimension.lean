import Canon.Clasper.PureBraid
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Pure braids are inserted in dimension three only

## Main results

* `Clasper.Link.IsBraidInsertion.finrank_eq`, `Clasper.Link.IsRelatedByBraid.finrank_eq`: a pure
  braid is inserted into a link only in a manifold of dimension three.
* `Clasper.Link.preserves_euclidean_add_const`: translations preserve the orientation of space.
-/

open scoped Manifold ContDiff

namespace Clasper.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- A manifold into which `ℝ³` maps by a map that preserves orientation has dimension three. -/
theorem finrank_eq_three_of_preserves {i : EuclideanSpace ℝ (Fin 3) → M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o i) : Module.finrank ℝ E = 3 := by
  obtain ⟨A, -, -⟩ := ho 0
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := A.finrank_eq
  rw [← h, finrank_euclideanSpace_fin]

/-- A pure braid is inserted into a link only in a manifold of dimension three. -/
theorem IsBraidInsertion.finrank_eq {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (h : γ.IsBraidInsertion o γ' b) : Module.finrank ℝ E = 3 := by
  obtain ⟨-, i, -, -, ho, -⟩ := h
  exact finrank_eq_three_of_preserves ho

/-- Links are related by a pure braid only in a manifold of dimension three. -/
theorem IsRelatedByBraid.finrank_eq {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (h : γ.IsRelatedByBraid o γ' b) : Module.finrank ℝ E = 3 := by
  obtain ⟨γ₀, γ₀', -, -, hins⟩ := h
  exact hins.finrank_eq

/-- A translation of Euclidean space preserves the standard orientation. -/
theorem preserves_euclidean_add_const (v : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (fun x => x + v) := by
  intro x
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [fderiv_add_const, fderiv_fun_id]
  simp [ContinuousLinearMap.det]

end Clasper.Link

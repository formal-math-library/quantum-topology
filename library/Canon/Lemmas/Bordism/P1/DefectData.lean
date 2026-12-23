/-
The Hirzebruch defect of a p₁-structure from adapted tangent data.
-/
import Canon.Lemmas.Bordism.P1.AdaptedConnection

/-!
# The Hirzebruch defect from adapted data

The numbers which are Hirzebruch defects of a p₁-structure are the integrals of the Pontryagin forms
of tangent data adapted to a homotopic smooth p₁-structure minus three times the signatures of the
fillings.  On a given filling the integral depends on the homotopy class of the p₁-structure alone.

## Main results

* `Manifold.TangentData.IsAdapted.integral_form_eq_of_homotopic`: the integral on one filling.
* `BordismB.isHirzebruchDefect_of_isAdapted`, `BordismB.IsHirzebruchDefect.exists_isAdapted`: the
  defects from adapted data.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β : P1Lift o 0} {s : ℝ}

/-- Homotopic p₁-structures have the same defects. -/
theorem IsHirzebruchDefect.of_homotopic [T2Space M] (h : IsHirzebruchDefect β s)
    (hα : α.Homotopic β) : IsHirzebruchDefect α s := by
  obtain ⟨γ, W, n, cov, B, hγ, h⟩ := h
  exact ⟨γ, W, n, cov, B, P1Lift.homotopic_equivalence.trans hα hγ, h⟩

variable [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]

/-- The definition for any measurable structure which is that of the Borel sets. -/
theorem isHirzebruchDefect_iff [T2Space M] : IsHirzebruchDefect α s ↔
    ∃ (β : P1Lift o 0) (W : Bounding (𝓡 3) M o) (n : ℤ)
      (cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x))
      (B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
        TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x),
      α.Homotopic β ∧ IsSmoothP1 β ∧ IsSignature 1 W.orientation n ∧
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ IsSmoothBilinear B ∧
      (∃ ε : ℝ, 0 < ε ∧ IsParallelUpTo W β cov B ε) ∧
      s = integral boundingCorners W.orientation (complexPontryaginForm cov B) - 3 * (n : ℝ) := by
  obtain rfl := ‹BorelSpace BoundingModel›.measurable_eq
  exact Iff.rfl

end BordismB

namespace Manifold.TangentData.IsAdapted

open BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {α β : P1Lift o 0}
  {W : Bounding (𝓡 3) M o} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {D : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × G)}
  {D' : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × G')} {R R' : ℝ}
  {hα : P1Lift.IsSmoothFamily fun _ : ℝ => α} {hβ : P1Lift.IsSmoothFamily fun _ : ℝ => β}

/-- Adapted data have a connection for which the trivialisation is parallel near the boundary. -/
theorem exists_isParallelUpTo (hD : D.IsAdapted hα R) :
    ∃ (cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x))
      (B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
        TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ IsSmoothBilinear B ∧
      IsParallelUpTo W α cov B R :=
  have hcov := D.contMDiffCovariantDerivative_connection
  ⟨_, _, hcov, isSmoothBilinear_differenceField
    (D.turn (mulIFst G)).contMDiffCovariantDerivative_connection hcov, isParallelUpTo_connection hD⟩

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ G'] [MeasurableSpace BoundingModel]
  [BorelSpace BoundingModel]

/-- The integral of the form of adapted data does not depend on the data. -/
theorem integral_form_eq (hR : 0 < R) (hR' : 0 < R') (hD : D.IsAdapted hα R)
    (hD' : D'.IsAdapted hα R') : integral boundingCorners W.orientation D.form =
      integral boundingCorners W.orientation D'.form := by
  obtain ⟨cov, B, hcov, hB, hp⟩ := (hD.congr hα (min_le_left R R')
    fun _ _ => rfl).exists_isParallelUpTo
  rw [← hp.integral_complexPontryaginForm_eq (lt_min hR hR') (hD.congr hα (min_le_left R R')
      fun _ _ => rfl) hcov hB,
    hp.integral_complexPontryaginForm_eq (lt_min hR hR') (hD'.congr hα (min_le_right R R')
      fun _ _ => rfl) hcov hB]

/-- **On one filling the integral of the form of adapted data** depends on the homotopy class of the
p₁-structure alone. -/
theorem integral_form_eq_of_homotopic [T2Space M] (h : α.Homotopic β) (hR : 0 < R) (hR' : 0 < R')
    (hD : D.IsAdapted hα R) (hD' : D'.IsAdapted hβ R') :
    integral boundingCorners W.orientation D.form =
      integral boundingCorners W.orientation D'.form := by
  have := W.compactSpace_boundary
  obtain ⟨K, hK, hK0, hK1⟩ := P1Lift.Smoothing.exists_smooth_path h
    (P1Lift.isSmoothFamily_const_iff.1 hα) (P1Lift.isSmoothFamily_const_iff.1 hβ)
  obtain ⟨m, DK, hDK⟩ := exists_isAdapted W (β := K) hK 1
  obtain ⟨D₁, hD₁, hf⟩ := hDK.exists_isAdapted_of_eq hβ (r := 2 / 3) (by norm_num)
    fun t ht => hK1 t ht.le
  rw [hD.integral_form_eq hR (by norm_num : (0 : ℝ) < 1 / 3)
    (hDK.congr hα (by norm_num) fun t ht => hK0 t ht.le), ← hf]
  exact hD₁.integral_form_eq one_pos hR' hD'

end Manifold.TangentData.IsAdapted

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α : P1Lift o 0}
  {s : ℝ} [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]

/-- **The Hirzebruch defect from adapted data** on any filling. -/
theorem isHirzebruchDefect_of_isAdapted (hα : IsSmoothP1 α) {W : Bounding (𝓡 3) M o} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {D : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × G)} {R : ℝ} (hR : 0 < R)
    (hD : D.IsAdapted (isSmoothFamily_const hα) R) {n : ℤ} (hn : IsSignature 1 W.orientation n) :
    IsHirzebruchDefect α (integral boundingCorners W.orientation D.form - 3 * (n : ℝ)) := by
  obtain ⟨cov, B, hcov, hB, hp⟩ := hD.exists_isParallelUpTo
  refine isHirzebruchDefect_iff.2 ⟨α, W, n, cov, B, P1Lift.homotopic_equivalence.refl α, hα,
    hn, hcov, hB, ⟨R, hR, hp⟩, ?_⟩
  rw [hp.integral_complexPontryaginForm_eq hR hD hcov hB]

/-- **Every Hirzebruch defect comes from adapted data.** -/
theorem IsHirzebruchDefect.exists_isAdapted (h : IsHirzebruchDefect α s) :
    ∃ (β : P1Lift o 0) (hβ : IsSmoothP1 β) (W : Bounding (𝓡 3) M o) (n : ℤ) (m : ℕ)
      (D : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × (Fin m → BoundingModel))),
      α.Homotopic β ∧ IsSignature 1 W.orientation n ∧ D.IsAdapted (isSmoothFamily_const hβ) 1 ∧
      s = integral boundingCorners W.orientation D.form - 3 * (n : ℝ) := by
  obtain ⟨β, W, n, cov, B, hαβ, hβ, hn, hcov, hB, ⟨ε, hε, hp⟩, rfl⟩ := isHirzebruchDefect_iff.1 h
  obtain ⟨m, D, hD⟩ := Manifold.exists_isAdapted W (isSmoothFamily_const hβ) 1
  obtain ⟨m', D', hD'⟩ := Manifold.exists_isAdapted W (isSmoothFamily_const hβ) ε
  exact ⟨β, hβ, W, n, m, D, hαβ, hn, hD, by
    rw [hp.integral_complexPontryaginForm_eq hε hD' hcov hB, hD'.integral_form_eq hε one_pos hD]⟩

end BordismB

end

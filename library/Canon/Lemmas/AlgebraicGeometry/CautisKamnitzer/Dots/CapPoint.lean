/-
The transform of the point by a cap.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLineSheaf
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformUnit

/-!
# The transform of the point by a cap

The transform of the structure sheaf of the point by the kernel of a cap is, in degree zero, the
sheaf of the cap read on `Y_2`: a sheaf on a line without a flat lift in the directions with
`c 0 ≠ c 1`.

## Main results

* `CautisKamnitzer.nonempty_capKernel_point_iso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {N : ℕ} (hn : 2 < N) (w : Fin 2 → ℤ)

/-- **The transform of the point by a cap** is a sheaf on the line in degree zero. -/
theorem nonempty_capKernel_point_iso (U₀ : ChartSet 0) :
    letI := wordOrder 0
    Nonempty (((fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hn.le 2 w)).obj
        (capKernel w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) (0 : Fin 1))).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (unitSheaf (chartDiagram (Nat.zero_le N) 2 w))) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (capLineModule hn 2 w U₀)) := by
  let := wordOrder 0
  let X := chartDiagram (Nat.zero_le N) 2 w
  let Y := chartDiagram (show 0 + 2 ≤ N from hn.le) 2 w
  obtain ⟨e⟩ := nonempty_shiftedSheaf_zero_iso
    (capSheaf (Nat.zero_le N) 2 w (show 0 + 2 ≤ N from hn.le) (0 : Fin 1))
  have hk : capKernel w (Nat.zero_le N) (show 0 + 2 ≤ N from hn.le) (0 : Fin 1) =
      shiftedSheaf (capSheaf (Nat.zero_le N) 2 w (show 0 + 2 ≤ N from hn.le) (0 : Fin 1)) 0 0 := by
    rw [capKernel, Fin.val_zero, Nat.cast_zero, neg_zero]
  rw [hk]
  have f := ((fourierMukai X Y).mapIso e).app
    ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf X))
  have g := fourierMukaiUnitSingleIso X Y
    (capSheaf (Nat.zero_le N) 2 w (show 0 + 2 ≤ N from hn.le) (0 : Fin 1))
  have key : ∀ V : ChartSet 0, Nonempty ((DerivedCategory.singleFunctor Y.Modules 0).obj
      (capLineModule hn 2 w V) ≅
      (DerivedCategory.singleFunctor _ 0).obj (capLineModule hn 2 w U₀)) :=
    fun V => by rw [Subsingleton.elim V U₀]; exact ⟨Iso.refl _⟩
  obtain ⟨h⟩ := key _
  exact ⟨f ≪≫ g ≪≫ h⟩

end CautisKamnitzer

end

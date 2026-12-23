import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Canon.FurtherNotions.CommutativeRingSpectrum

/-!
# The underlying spectrum of a commutative ring spectrum

A ring spectrum `A` has an underlying spectrum: the unit map `S¹ → A₁` and the multiplication give
the structure maps.

## Main definitions

* `FurtherTheory.underlyingSpectrum`: the functor from commutative ring spectra to spectra.
-/

open CategoryTheory

noncomputable section

namespace FurtherTheory

open FurtherNotions

/-- Multiplication with the unit map of the circle is continuous, since it is the structure map of
the spectrum up to a permutation of the coordinates. -/
theorem continuous_unit_mul (A : OrthogonalRing) (n : ℕ) :
    Continuous fun p : OnePoint (Fin 1 → ℝ) × A.X n =>
      A.μ 1 n (n + 1) (Nat.add_comm 1 n) (A.σ 0 1 1 rfl A.ι p.1) p.2 := by
  let g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ := ⟨(finRotate (n + 1)).permMatrix ℝ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul]
    simp⟩
  have h (p : OnePoint (Fin 1 → ℝ) × A.X n) : A.μ 1 n (n + 1) (Nat.add_comm 1 n)
      (A.σ 0 1 1 rfl A.ι p.1) p.2 = A.act (n + 1) g⁻¹ (A.σ n 1 (n + 1) rfl p.2 p.1) := by
    rw [A.σ_eq_μ n, A.central n g rfl, ← A.act_mul, inv_mul_cancel, A.act_one]
  simp only [h]
  exact (A.continuous_act (n + 1)).comp (continuous_const.prodMk
    ((A.continuous_σ n 1 (n + 1) rfl).comp (continuous_snd.prodMk continuous_fst)))

/-- The functor that sends a commutative orthogonal ring spectrum `A` to the spectrum with the same
spaces `A_n`, whose structure maps `S¹ ∧ A_n → A_{n+1}` multiply with the unit map `S¹ → A₁`.

See more: hss-symmetric-spectra p.7, schwede-symmetric-spectra p.12
Convention: the spectrum of topological spaces under a commutative orthogonal ring spectrum; the group actions are ignored and the circle stands on the left. -/
def underlyingSpectrum : CommutativeRingSpectrum ⥤ SequentialSpectrum.{0} where
  obj A :=
    { space := A.obj.X
      base := A.obj.base
      structMap n := ⟨fun p => A.obj.μ 1 n (n + 1) (Nat.add_comm 1 n)
          (A.obj.σ 0 1 1 rfl A.obj.ι (SymmetricSpectrum.circleCoord.1 p.1)) p.2,
        (continuous_unit_mul A.obj n).comp
          ((SymmetricSpectrum.circleCoord.1.continuous.comp continuous_fst).prodMk
            continuous_snd)⟩
      structMap_zero n x := by
        refine (congrArg (fun v => A.obj.μ 1 n _ _ (A.obj.σ 0 1 1 rfl A.obj.ι v) x)
          SymmetricSpectrum.circleCoord.2.1).trans ?_
        rw [A.obj.σ_infty]
        exact (A.obj.μ_base 1 n _ _ (A.obj.base 1) x).1
      structMap_one n x := by
        refine (congrArg (fun v => A.obj.μ 1 n _ _ (A.obj.σ 0 1 1 rfl A.obj.ι v) x)
          SymmetricSpectrum.circleCoord.2.2).trans ?_
        rw [A.obj.σ_infty]
        exact (A.obj.μ_base 1 n _ _ (A.obj.base 1) x).1
      structMap_base n t := (A.obj.μ_base 1 n _ _ _ (A.obj.base n)).2 }
  map φ :=
    { app n := ⟨φ.hom.f n, φ.hom.continuous_f n⟩
      app_base := φ.hom.f_base
      app_structMap n t x := by
        refine (φ.hom.f_μ 1 n (n + 1) _ _ x).trans ?_
        rw [φ.hom.f_σ, φ.hom.f_ι]
        rfl }

end FurtherTheory

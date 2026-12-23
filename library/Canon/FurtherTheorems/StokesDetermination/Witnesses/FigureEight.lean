/-
The Stokes matrices of the figure-eight knot are determined by their constant terms.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightPair
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Stokes matrices of the figure-eight knot

Garoufalidis, Gu and Mariño give the Stokes matrices of the figure-eight knot as products of
constant matrices and of matrices of values of two solutions of a q-difference equation.  Among the
products of this form they are determined by their constant terms, as the conjecture says.

* `FurtherTheorems.StokesDetermination.Witnesses.stokesMatrices_determined`: the example.
-/

open FurtherTheorems.StateIntegral.FigureEight

open scoped Matrix

namespace FurtherTheorems.StokesDetermination.Witnesses

/-- A product of a matrix of numbers with matrices of power series on both sides is determined by
its constant term if those of the outer factors are invertible. -/
theorem eq_iff_constantCoeff {u v M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)}
    (hu : IsUnit (u.map PowerSeries.constantCoeff)) (hv : IsUnit (v.map PowerSeries.constantCoeff))
    (J : Matrix (Fin 2) (Fin 2) ℂ) :
    M = u * J.map PowerSeries.C * vᵀ ↔
      M.map PowerSeries.constantCoeff =
          (u * J.map PowerSeries.C * vᵀ).map PowerSeries.constantCoeff ∧
        ∃ c : Matrix (Fin 2) (Fin 2) ℂ, M = u * c.map PowerSeries.C * vᵀ := by
  refine ⟨fun h => ⟨by rw [h], J, h⟩, fun ⟨h, c, hc⟩ => ?_⟩
  subst hc
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map, Function.comp_def,
    PowerSeries.constantCoeff_C, Matrix.map_id'] at h
  have := hu.mul_left_cancel (((Matrix.isUnit_transpose _).2 hv).mul_right_cancel h)
  rw [this]

/-- **Example.** The Stokes matrices of the figure-eight knot, as Garoufalidis, Gu and Mariño give
them, are determined by their constant terms `(1 3; 0 1)` and `(1 0; -3 1)` and by the fundamental
solutions.  Here `W` are the solutions that extend their `G⁰` and `G¹`, and `W'` are the
corresponding ones at `q⁻¹`. -/
theorem stokesMatrices_determined {W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ}
    (hW : ∀ k, W 0 (pair k 0) = seriesZero k ∧ W 1 (pair k 0) = seriesOne k)
    (hW' : ∀ k, W' 0 (pair k 0) = seriesZero (-k) ∧ W' 1 (pair k 0) = seriesOne (-k)) :
    let rows (W : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ) (a : Fin 2 → (Bool → ℤ) →₀ ℤ) :
        Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      Matrix.of fun σ i => Finsupp.linearCombination ℤ (W i) (a σ)
    let c (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map HahnSeries.C
    let w : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := fundamentalMatrix (-1)
    ∃ (a b a' b' : Fin 2 → (Bool → ℤ) →₀ ℤ) (Splus Sminus : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)),
      Splus.map (HahnSeries.ofPowerSeries ℤ ℂ) =
        c !![0, 1; 1, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![0, -1; 1, 2] ∧
      Sminus.map (HahnSeries.ofPowerSeries ℤ ℂ) =
        c !![-1, -1; 0, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![1, 0; -2, 1] ∧
      Splus.map PowerSeries.constantCoeff = !![1, 3; 0, 1] ∧
      Sminus.map PowerSeries.constantCoeff = !![1, 0; -3, 1] ∧
      (∀ M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ), M = Splus ↔
        M.map PowerSeries.constantCoeff = Splus.map PowerSeries.constantCoeff ∧
          ∃ d, M.map (HahnSeries.ofPowerSeries ℤ ℂ) = rows W' a * c d * (rows W b)ᵀ) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ), M = Sminus ↔
        M.map PowerSeries.constantCoeff = Sminus.map PowerSeries.constantCoeff ∧
          ∃ d, M.map (HahnSeries.ofPowerSeries ℤ ℂ) = rows W a' * c d * (rows W' b')ᵀ := by
  intro rows c w
  obtain ⟨s, hs, hs₀⟩ := exists_map_eq_fundamentalMatrix
  have hinj : Function.Injective fun M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) =>
      M.map (HahnSeries.ofPowerSeries ℤ ℂ) :=
    Matrix.map_injective HahnSeries.ofPowerSeries_injective
  -- the integral combinations of parameters that give `A w`
  let e (k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) (σ : Fin 2) : (Bool → ℤ) →₀ ℤ :=
    Finsupp.single (pair k 0) (A σ 0) + Finsupp.single (pair 0 0) (A σ 1)
  let u (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ) :=
    (A.map (Int.cast : ℤ → ℂ)).map PowerSeries.C * s
  have hc (d : Matrix (Fin 2) (Fin 2) ℂ) :
      (d.map PowerSeries.C).map (HahnSeries.ofPowerSeries ℤ ℂ) = c d := by
    simp only [c, Matrix.map_map, Function.comp_def, HahnSeries.ofPowerSeries_C]
  have hu (A : Matrix (Fin 2) (Fin 2) ℤ) :
      (u A).map (HahnSeries.ofPowerSeries ℤ ℂ) = c (A.map Int.cast) * w := by
    simp only [u, Matrix.map_mul, hc, hs, w]
  have hr (A : Matrix (Fin 2) (Fin 2) ℤ) :
      rows W (e (-1) A) = c (A.map Int.cast) * w ∧ rows W' (e 1 A) = c (A.map Int.cast) * w := by
    constructor <;> ext1 σ i <;> fin_cases i <;>
      simp [rows, e, c, w, fundamentalMatrix, Matrix.mul_apply, hW, hW']
  have key (A B : Matrix (Fin 2) (Fin 2) ℤ) (J : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsUnit A)
      (hB : IsUnit B) : ∃ S : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ),
      S.map (HahnSeries.ofPowerSeries ℤ ℂ) =
        c (A.map Int.cast) * w * c J * wᵀ * c (B.map Int.cast)ᵀ ∧
      S.map PowerSeries.constantCoeff = A.map Int.cast * !![0, -2; 1, 1] * J *
        (B.map Int.cast * !![0, -2; 1, 1])ᵀ ∧
      ∀ M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ), M = S ↔
        M.map PowerSeries.constantCoeff = S.map PowerSeries.constantCoeff ∧
          ∃ d, M.map (HahnSeries.ofPowerSeries ℤ ℂ) =
            c (A.map Int.cast) * w * c d * (c (B.map Int.cast) * w)ᵀ := by
    have hu₀ (A : Matrix (Fin 2) (Fin 2) ℤ) :
        (u A).map PowerSeries.constantCoeff = A.map Int.cast * !![0, -2; 1, 1] := by
      simp only [u, Matrix.map_mul, hs₀, Matrix.map_map, Function.comp_def,
        PowerSeries.constantCoeff_C]
    have hunit {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsUnit A) :
        IsUnit ((u A).map PowerSeries.constantCoeff) := by
      rw [hu₀]
      refine (hA.map (Int.castRingHom ℂ).mapMatrix).mul ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
      norm_num [Matrix.det_fin_two]
    have hmap (d : Matrix (Fin 2) (Fin 2) ℂ) :
        (u A * d.map PowerSeries.C * (u B)ᵀ).map (HahnSeries.ofPowerSeries ℤ ℂ) =
          c (A.map Int.cast) * w * c d * (c (B.map Int.cast) * w)ᵀ := by
      simp only [Matrix.map_mul, Matrix.transpose_map, hu, hc]
    refine ⟨u A * J.map PowerSeries.C * (u B)ᵀ, ?_, ?_, fun M => ?_⟩
    · rw [hmap, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc, c, Matrix.transpose_map]
    · simp only [Matrix.map_mul, Matrix.transpose_map, hu₀, Matrix.map_map, Function.comp_def,
        PowerSeries.constantCoeff_C, Matrix.map_id']
    · rw [eq_iff_constantCoeff (hunit hA) (hunit hB)]
      refine and_congr_right fun _ => exists_congr fun d => ?_
      rw [← hmap, hinj.eq_iff]
  have hlit (a b a' b' : ℤ) : (!![a, b; a', b'] : Matrix (Fin 2) (Fin 2) ℤ).map
      (Int.cast : ℤ → ℂ) = !![(a : ℂ), b; a', b'] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hlit' (a b a' b' : ℂ) :
      (!![a, b; a', b'] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = !![a, a'; b, b'] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨Splus, h₁, h₂, h₃⟩ := key !![0, 1; 1, 1] !![0, 1; -1, 2] !![0, 1 / 2; 1 / 2, 0]
    ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_fin_two]))
    ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_fin_two]))
  obtain ⟨Sminus, h₁', h₂', h₃'⟩ := key !![-1, -1; 0, 1] !![1, -2; 0, 1] !![0, 1 / 2; 1 / 2, 0]
    ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_fin_two]))
    ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [Matrix.det_fin_two]))
  refine ⟨e 1 !![0, 1; 1, 1], e (-1) !![0, 1; -1, 2], e (-1) !![-1, -1; 0, 1],
    e 1 !![1, -2; 0, 1], Splus, Sminus, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁, hlit, hlit, hlit']
    norm_num
  · rw [h₁', hlit, hlit, hlit']
    norm_num
  · rw [h₂]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [h₂']
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rwa [(hr _).1, (hr _).2]
  · rwa [(hr _).1, (hr _).2]

end FurtherTheorems.StokesDetermination.Witnesses

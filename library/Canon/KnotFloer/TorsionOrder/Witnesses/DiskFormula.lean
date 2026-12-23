/-
The differential of minus knot Floer homology by its counts of holomorphic disks.
-/
import Canon.KnotFloer.TorsionCobordism.Statements.MinusHomology.Sanity

/-!
# The disk formula for the differential of minus knot Floer homology

On a doubly pointed Heegaard diagram of a knot the differential of `CFK⁻` sends a generator `x` to
the sum of the `v^{n_z(φ)} · y` over the holomorphic disks `φ` of Maslov index one from `x` to `y`
with `n_w(φ) = 0`.  Here this is written with the counts of the disks themselves.

## Main results

* `RefinedNotions.KnotFloer.isRelativeGrading_of_isGrading`: gradings of the diagram with the
  basepoints in the other order give relative gradings.
* `RefinedNotions.KnotFloer.coeff_differential_eq_finsum`: the coefficients of the differential.
-/

open HeegaardFloer MixedLemmas.KnotFloer

open scoped Manifold ContDiff

namespace RefinedNotions.KnotFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Gradings of the diagram with the basepoints in the order `z`, `w` give relative gradings of the
diagram with the basepoints in the order `w`, `z`. -/
theorem isRelativeGrading_of_isGrading (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}
    (hMA : IsGrading a b (fun _ : Fin 1 => z) (fun _ : Fin 1 => w) J id M A) :
    IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z
      (fun x => M x - 2 * ⌊A x 0⌋) fun x => -⌊A x 0⌋ := by
  have hM := hMA.1
  have hA := hMA.2.1
  have key : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (nw nz : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk a b w φ nw →
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ nz →
        ⌊A x 0⌋ - ⌊A y 0⌋ = nw - nz := fun x y φ nw nz hw hz => by
    have h1 : A x 0 = A y 0 + ((nw - nz : ℤ) : ℚ) := by
      have := hA x y φ 0 (fun _ => nz) (fun _ => nw) (fun _ _ => hz) fun _ _ => hw
      rw [alexanderDifference, Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _,
        Fin.sum_univ_one] at this
      push_cast
      linarith
    rw [h1, Int.floor_add_intCast]
    ring
  refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩
  · obtain ⟨m, hm, -⟩ := (KnotFilteredSanity.IsDiagramOf.existsUnique_hasClassMultiplicity h φ).2
    have h1 := hM x y φ μ (fun _ => m) hμ fun _ => hm
    rw [maslovDifference, Fin.sum_univ_one] at h1
    have h2 := key x y φ n m hn hm
    dsimp only
    linarith
  · have h2 := key x y φ nw nz hw hz
    dsimp only
    linarith

/-- **The disk formula.**  On a diagram of a knot with relative gradings, the coefficient of
`v^k · y` in the differential of `CFK⁻` at `x` is the number modulo two of the holomorphic disks `φ`
from `x` to `y` of Maslov index one with `n_w(φ) = 0` and `n_z(φ) = k`. -/
theorem coeff_differential_eq_finsum (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {M A : ↥(torus a ∩ torus b) → ℤ}
    (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A)
    (x y : ↥(torus a ∩ torus b)) (k : ℕ) :
    (IsMinusHomology.differential a b w z J (Finsupp.single x 1) y).coeff (Finsupp.single 0 k) =
      ∑ᶠ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
        (_ : IsMaslovIndex a b φ 1 ∧ FloerAnalysis.IsClassMultiplicity a b w φ 0 ∧
          FloerAnalysis.IsClassMultiplicity a b z φ k),
        ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b)
          (x : SymmetricProductSpace S d) y φ).ncard : ZMod 2) := by
  rw [IsMinusHomology.coeff_differential J h hMA, diskCount]
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · exact (@finsum_eq_if _ _ _ (.isTrue hφ) _).symm
  · exact (@finsum_eq_if _ _ _ (.isFalse hφ) _).symm

end RefinedNotions.KnotFloer

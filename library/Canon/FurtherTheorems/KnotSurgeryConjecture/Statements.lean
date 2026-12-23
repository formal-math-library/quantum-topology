import Canon.Bridge.Proofs.WRT.PresentationDeterminant
import Canon.EulerStructure.Charge
import Canon.GukovManolescu.KnotSurgery
import Canon.GukovManolescu.PlumbedComplement
import Canon.GukovManolescu.PlumbedKnot
import Canon.GukovManolescu.Zhat
import Canon.Knot.Framing
import Canon.FurtherTheorems.KnotSurgeryConjecture
import Canon.FurtherTheorems.PlumbedSurgery
import Canon.FurtherTheorems.SurgeryNumber

/-!
# The surgery conjecture of Gukov and Manolescu: statement

The q-series of a surgery on a knot of the 3-sphere are Laplace transforms of the two-variable
series of the knot.
-/

open scoped ContDiff Manifold

open GukovManolescu

namespace FurtherTheorems.KnotSurgeryConjecture

/-- **The surgery conjecture** (Gukov–Manolescu).  Every knot `K` of the 3-sphere has a two-variable
series `F_K(x, q)` with the following property.  For all coprime `p ≠ 0` and `r ≥ 1` there are a
sign `ε` and a rational number `d` such that the surgery `M = S³_{p/r}(K)` has
`Ẑ_σ(M) = ε q^d L^{(a)}_{p/r} [(x^{1/(2r)} - x^{-1/(2r)}) F_K(x, q)]`
for every spinᶜ structure `σ` and its number `a` in `ℤ + (r + 1) / 2`, if the right-hand side is
well defined.  The spinᶜ structures enter as smooth Euler structures, which are the isomorphism
classes of Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`.

The series `F_K` depends on `K` alone and serves all coefficients `p/r`; the series `Ẑ_σ` depend on
`M` alone and serve all knots of which `M` is a surgery.  For a knot with a negative definite
plumbing `F_K` is the series of the plumbing, and for a manifold with a weakly negative definite
plumbing the `Ẑ_σ` are those of the plumbing.

Catalogue: qt-thm-w-part-gukov-manolescu-fk-1
See more: gukov-manolescu-two-variable-series p.3; gukov-manolescu-two-variable-series p.6
See more: gukov-manolescu-two-variable-series p.7; gukov-manolescu-two-variable-series p.4
Convention: the source conjectures the invariants `F_K` and `Ẑ_a` and defines them by plumbings only, so the conjecture is that they exist: one `F_K` per knot and one `Ẑ` per manifold, with the expected properties and the values of the plumbings, that obey all surgery formulas at once. `ε` and `d` serve all `a`, as in the source's theorem for plumbings. -/
theorem exists_coeff_eq_laplaceCoeff :
    ∃ F : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
        ℤ → HahnSeries ℚ ℚ,
      (∀ K, IsTwoVariableSeries K (F K)) ∧
      (∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (U : Knot.Tube K) (s : ℕ) (Γ : Plumbing.Graph s) (v : Fin s) (m : ℤ),
        U.IsZeroFramed → Γ.IsNegativeDefinite →
        FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s)
          (Manifold.sphereOrientation 3) U →
        F K = PlumbedSurgery.knotSeries (Γ.attachChain v ![m]) (Fin.last s)) ∧
      ∀ (M : Type) [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M), Manifold3.IsRationalHomologySphere (𝓡 3) M →
        ∃ Z, IsHomologicalBlocks o Z ∧
          (∀ (s : ℕ) (Γ : Plumbing.Graph s)
            (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s)
            (V : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
            (a : Fin s → ℤ) (σ : SmoothEulerStructure (𝓡 3) M),
            Γ.IsWeaklyNegativeDefinite → Γ.IsPlumbingPresentation V o φ →
            Manifold3.IsChargeStructure o V φ (fun i => a i + 1) σ →
            ∀ e : ℚ, (Z (Quot.mk _ σ)).coeff e = Γ.zhatCoeff a e) ∧
          ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
            (p : ℤ) (r : ℕ) (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
            p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) → IsKnotSurgery K p r o ψ →
            ∃ (ε : ℤˣ) (d : ℚ), ∀ (σ : SmoothEulerStructure (𝓡 3) M) (a : ℚ),
              SurgeryNumber.IsSurgeryNumber K p r o ψ σ a →
              IsLaplaceDefined p r a (surgerySeries r (F K)) →
              ∀ e : ℚ, (Z (Quot.mk _ σ)).coeff e = ((ε : ℤ) : ℚ) *
                laplaceCoeff p r a (surgerySeries r (F K)) (e - d) :=
  sorry

end FurtherTheorems.KnotSurgeryConjecture

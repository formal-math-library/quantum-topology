import Canon.Algebra.Lie.YangBaxter.Trichotomy
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

open TensorProduct Module Filter Set

namespace LieAlgebra

/-- The trichotomy of Belavin and Drinfeld: a nondegenerate solution of the classical Yang–Baxter
equation near the origin extends meromorphically to the plane, and there it is elliptic, or one gauge
step leads from it to a rational function of an exponential, or one leads to a rational function.

Catalogue: qt-thm-w-belavindrinfeld-trichotomy-nondegenerate-cybe-so
First proved or stated (we believe): Belavin, Drinfeld (1982), Solutions of the classical Yang–Baxter equation for simple Lie algebras. -/
theorem belavinDrinfeld_trichotomy {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (h0 : (0 : ℂ) ∈ U) (r : ℂ → g ⊗[ℂ] g) (hr : IsDifferenceYangBaxterSolution r U)
    (hnd : IsNondegenerateOn r U) :
    ∃ R : ℂ → g ⊗[ℂ] g, IsMeromorphicMapOn R univ ∧ r =ᶠ[codiscreteWithin U] R ∧
      ((∃ (ω₁ ω₂ : ℂ) (A₁ A₂ : g ≃ₗ⁅ℂ⁆ g), LinearIndependent ℝ ![ω₁, ω₂] ∧
          (fun u => R (u + ω₁)) =ᶠ[codiscrete ℂ]
            (fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (R u)) ∧
          (fun u => R (u + ω₂)) =ᶠ[codiscrete ℂ]
            (fun u => LinearMap.rTensor g (A₂ : g →ₗ[ℂ] g) (R u))) ∨
        (∃ (k : ℂ) (f : ℂ → g ⊗[ℂ] g), k ≠ 0 ∧ IsRationalMap f ∧
          IsGaugeStep R fun u => f (Complex.exp (k * u))) ∨
        ∃ f : ℂ → g ⊗[ℂ] g, IsRationalMap f ∧ IsGaugeStep R f) :=
  sorry

/-- A nondegenerate solution on the whole plane whose poles form a lattice of rank two exists only
for the special linear algebras.

Catalogue: qt-thm-w-elliptic-non-degenerate-cybe-solutions-force-g-s
First proved or stated (we believe): Belavin, Drinfeld (1982), Solutions of the classical Yang–Baxter equation for simple Lie algebras. -/
theorem exists_equiv_sl_of_elliptic {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] (r : ℂ → g ⊗[ℂ] g)
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ)
    (ω₁ ω₂ : ℂ) (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hpoles : poleSet r = AddSubgroup.closure {ω₁, ω₂}) :
    ∃ n : ℕ, 2 ≤ n ∧ Nonempty (g ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin n) ℂ) :=
  sorry

end LieAlgebra

end

/-
The Drinfeld–Kohno theorem at a complex parameter.
-/
import Canon.KZ.Monodromy
import Canon.Lie.Casimir
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.QuantumDeformation
import Canon.QuantumGroup.RMatrixBraiding
import Canon.RootSystem.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Drinfeld–Kohno at a complex parameter

Off the rational multiples of `π i` the KZ monodromy on a tensor power of a module is equivalent
to the action of the R-matrix on the tensor power of its quantum deformation.
-/

open scoped TensorProduct

open QuantumGroup

namespace Export

/-- **Drinfeld–Kohno theorem.** Let `C` be a Cartan datum of finite type whose symmetrisers have
greatest common divisor `1` and `𝔤` its semisimple complex Lie algebra, with Chevalley generators
`b`.  Let `ħ` be no rational multiple of `π i`, let `n ≥ 1`, `V` a finite-dimensional `𝔤`-module
and `W` a module of the quantum group at `q = exp (ħ / 2)`, `q = s ^ D` with `D` the determinant
of the Cartan matrix, that is a quantum deformation of `V`.

The standard Casimir tensor `t` exists and is the only one: the Casimir tensor of a nondegenerate
symmetric invariant form `B` with `d i * B (e i) (f i) = 1`.  The KZ equations of `t` at `ħ` have
a monodromy representation on `V^{⊗n}`, the universal R-matrix with Cartan factor
`exp ((ħ / 2) (μ, ν))` gives a braiding of `W ⊗ W`, and for each such representation `ρ` and
braiding `c` there is a linear isomorphism `V^{⊗n} → W^{⊗n}` that carries every `ρ (σ i)` to `c`
on the factors `i` and `i + 1`.

Catalogue: qt-thm-w-export-exists-intertwiner-complex
Convention: `𝔤` is any semisimple Lie algebra with Chevalley generators of Cartan matrix `C.cartan i j = α_j (h i)`, by Serre's theorem the algebra of the datum; of a braiding of the category only its component on `W ⊗ W` is used, so any map given there by the R-matrix is allowed. -/
theorem exists_intertwiner_kzMonodromy_rMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H)
    (C : CartanDatum ι) (hA : ∀ i j, C.cartan i j = b.A j i) (hC : C.IsFiniteType)
    (hd : Finset.univ.gcd C.d = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] (ħ : ℂ)
    (hħ : ∀ r : ℚ, ħ ≠ (Real.pi : ℂ) * Complex.I * r) {n : ℕ} (hn : 1 ≤ n)
    (s : ℂˣ) (hs : (s : ℂ) = Complex.exp (ħ / (2 * C.index)))
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) W]
    [IsScalarTower ℂ (Uq ℂ (s ^ C.index) (RootDatum.rootLattice C)) W]
    (ρW : Uq ℂ (s ^ C.index) (RootDatum.rootLattice C) →ₐ[ℂ] Module.End ℂ (ℂ ⊗[ℂ] V))
    (hW : ∃ hq, IsQuantumDeformation b V C hA (s ^ C.index) hq ρW)
    (χ : (ℂ ⊗[ℂ] V) ≃ₗ[ℂ] W) (hχ : ∀ a x, χ (ρW a x) = a • χ x) :
    ∃ t : g ⊗[ℂ] g,
      (∃ B : LinearMap.BilinForm ℂ g, B.IsSymm ∧ B.lieInvariant g ∧ B.Nondegenerate ∧
        (∀ i, (C.d i : ℂ) * B (b.e i) (b.f i) = 1) ∧ LieAlgebra.casimirTensor B = t) ∧
      (∀ B : LinearMap.BilinForm ℂ g, B.IsSymm → B.lieInvariant g → B.Nondegenerate →
        (∀ i, (C.d i : ℂ) * B (b.e i) (b.f i) = 1) → LieAlgebra.casimirTensor B = t) ∧
      (∃ ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ, KZ.IsMonodromyRep V ħ t n ρ) ∧
      (∃ c : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W, IsRMatrixBraiding C s c) ∧
      ∀ ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ, KZ.IsMonodromyRep V ħ t n ρ →
        ∀ c : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W, IsRMatrixBraiding C s c →
          ∃ e : (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^n W, ∀ i : Fin (n - 1),
            e.toLinearMap ∘ₗ (ρ (Braid.BraidGroup.σ i)).val =
              TensorPower.adjacentOperator ℂ W n i c ∘ₗ e.toLinearMap :=
  sorry

end Export

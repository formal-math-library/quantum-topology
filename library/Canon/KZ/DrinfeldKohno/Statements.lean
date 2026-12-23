import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PowerSeries.Exp
import Canon.Braid.Basic
import Canon.KZ.Monodromy
import Canon.Lie.Casimir
import Canon.Lie.RootLength
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.DefiningForm
import Canon.QuantumGroup.Deformation
import Canon.QuantumGroup.HadicDeformation
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.RMatrixBraiding

/-!
# The Drinfeld–Kohno theorem

The monodromy representation of the Knizhnik–Zamolodchikov equations of a simple Lie algebra is
isomorphic to the representation of the braid group given by the R-matrix of the quantum group.
-/

open scoped TensorProduct

open PowerSeries ModuleCat

namespace KZ

/-- **Drinfeld–Kohno theorem.** Let `𝔤` be a simple complex Lie algebra of finite dimension,
`V` a `𝔤`-module of finite dimension and `n ≥ 1`. Then `𝔤` has Chevalley generators `b`, a
Cartan datum `C` and a form `B` that is the invariant form defining the quantum group of `C`
(`C` has the Cartan matrix of `𝔤`, and the simple roots have the square lengths `2 d i` in
`B`, the short ones `2`); and for all such `b`, `C` and `B`, with `t` the Casimir tensor of
`B`, the following holds.

For a complex number `ħ` outside `πiℚ`, with `q = exp (ħ / 2) = s ^ D`: `q` is not a root of
unity (`hq`, with which the deformation `V_q` is formed); the modules of the quantum group have
an R-matrix braiding `c` on `V_q ⊗ V_q`; the Knizhnik–Zamolodchikov equations of `t` have a
monodromy representation `ρ` of the braid group on `V^{⊗n}`; the operators `c` on two
neighbouring factors are the values on the Artin generators of a representation `ρ_q` on
`V_q^{⊗n}`; and `ρ` is isomorphic to `ρ_q`.

For formal `ℏ` the quantum group is the h-adic quantum group over `ℂ⟦ℏ⟧` at `q = exp (ℏ / 2)`,
with the simple roots of `𝔤`: these roots and the form are those of a symmetrizable Cartan
matrix (`QuantumGroup.IsCartanForm`). The module `V` has a deformation, a weight representation of
finite rank over `ℂ⟦ℏ⟧` whose reduction modulo `ℏ` is `V`. For every deformation `M` of `V`: the
tensor square of `M` has an R-matrix braiding `c`; the Knizhnik–Zamolodchikov equations of `t`
have a monodromy representation `ρ` on `V^{⊗n}[[ℏ]]`; the operators `c` on two neighbouring
factors are the values on the Artin generators of a representation `ρ_q` on the tensor power
`M^{⊗n}` over `ℂ⟦ℏ⟧`; and `ρ` is isomorphic to `ρ_q` over `ℂ⟦ℏ⟧`: in some basis of `M^{⊗n}` over
`ℂ⟦ℏ⟧` the matrices of `ρ_q` are the matrices of power series that `ρ` has in a basis of
`V^{⊗n}`.

Catalogue: qt-thm-drinfeld-kohno-theorem
Convention: `b` is Mathlib's `LieAlgebra.Basis`: Chevalley generators `h i`, `e i`, `f i` of `𝔤`, Cartan subalgebra `H`, `b.A i j = α_i (h j)`. For formal `ℏ` the form on the dual of `H` is half the form induced by `B`: the parameter `exp X` of `QuantumGroup.HadicWeightRep` is then `q = exp (ℏ / 2)`, `X = ℏ`.
First proved or stated (we believe): Kohno (1987), Monodromy representations of braid groups and Yang–Baxter equations [special cases]; Drinfeld (1989), Quasi-Hopf algebras [formal parameter]; Kazhdan, Lusztig (1993, 1994), Tensor structures arising from affine Lie algebras [complex parameters]. -/
theorem drinfeld_kohno {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] (n : ℕ) (hn : 1 ≤ n) :
    (∃ (r : ℕ) (H : LieSubalgebra ℂ g) (b : LieAlgebra.Basis (Fin r) H)
        (C : QuantumGroup.CartanDatum (Fin r)) (B : LinearMap.BilinForm ℂ g),
        QuantumGroup.IsDefiningForm b C B) ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {H : LieSubalgebra ℂ g}
      (b : LieAlgebra.Basis ι H) (C : QuantumGroup.CartanDatum ι)
      (B : LinearMap.BilinForm ℂ g) (hB : QuantumGroup.IsDefiningForm b C B),
      (∀ (ħ : ℂ) (s : ℂˣ), (∀ r : ℚ, ħ ≠ Real.pi * Complex.I * r) →
        (s : ℂ) = Complex.exp (ħ / (2 * C.index)) →
        ∃ (hq : ∀ m : ℕ, m ≠ 0 → (s ^ C.index) ^ m ≠ 1)
          (c : Module.End ℂ
            (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq ⊗[ℂ]
              QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)),
          QuantumGroup.IsRMatrixBraiding C s c ∧
          ∃ (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ)
            (ρq : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n
              (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)))ˣ)
            (φ : (⨂[ℂ]^n V) ≃ₗ[ℂ]
              ⨂[ℂ]^n (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)),
            IsMonodromyRep V ħ (LieAlgebra.casimirTensor B) n ρ ∧
            (∀ i, (ρq (Braid.BraidGroup.σ i)).val = TensorPower.adjacentOperator ℂ _ n i c) ∧
            ∀ β, φ.toLinearMap ∘ₗ (ρ β).val = (ρq β).val ∘ₗ φ.toLinearMap) ∧
      ∃ (_ : QuantumGroup.IsCartanForm ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp),
        (∃ (M : QuantumGroup.HadicWeightRep ⊤ ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp)
          (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), M.IsDeformation b V π) ∧
        ∀ (M : QuantumGroup.HadicWeightRep ⊤ ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp)
          (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), M.IsDeformation b V π →
          ∃ c : QuantumGroup.HadicWeightRep.Hom (M.tensorObj M) (M.tensorObj M),
            QuantumGroup.HadicWeightRep.IsRMatrixBraiding c ∧
            ∃ (ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ)
              (ρq : Braid.BraidGroup n →* (Module.End ℂ⟦X⟧ (⨂[ℂ⟦X⟧]^n M.M))ˣ)
              (m : ℕ) (e : Module.Basis (Fin m) ℂ (⨂[ℂ]^n V))
              (u : Module.Basis (Fin m) ℂ⟦X⟧ (⨂[ℂ⟦X⟧]^n M.M)),
              IsFormalMonodromyRep V (LieAlgebra.casimirTensor B) n ρ ∧
              (∀ i, (ρq (Braid.BraidGroup.σ i)).val =
                TensorPower.adjacentOperator ℂ⟦X⟧ M.M n i c.hom) ∧
              ∀ β x y, LinearMap.toMatrix u u (ρq β).val x y =
                PowerSeries.mk fun j =>
                  LinearMap.toMatrix e e (PowerSeries.coeff j (ρ β).val) x y := sorry

end KZ

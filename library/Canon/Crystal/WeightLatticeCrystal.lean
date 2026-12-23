/-
Crystal bases and Kashiwara's operators for the quantum group of a weight lattice.
-/
import Canon.Crystal.CrystalBasis
import Canon.QuantumGroup.IntegrableModule

/-!
# Crystal bases over the quantum group of a weight lattice

Let `W` be a weight lattice on `P` of a Cartan datum.  Its quantum group `U_q(𝔤)` over `ℚ(q)` has
the generators `E_i`, `F_i` and `q ^ h`, `h` in `P* = Hom (P, ℤ)`, with `t_i = q ^ (d_i h_i)`: it
is `QuantumGroup.Uq` for the lattice data `W.torusDatum`.  The notions for the modules over a
quantum group are named here for this one, the setting of Kashiwara's theorem.

## Main definitions

* `QuantumGroup.WeightLattice.kashiwaraE W M i`, `QuantumGroup.WeightLattice.kashiwaraF W M i`:
  the operators `ẽ_i`, `f̃_i` of a module `M`.
* `QuantumGroup.WeightLattice.IsCrystalBasis W M L B`: `(L, B)` is a crystal basis of `M`.
-/

namespace QuantumGroup

namespace WeightLattice

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
variable (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) M]

/-- Kashiwara's operator `f̃_i` of a module `M` over the quantum group `U_q(𝔤)` of the weight
lattice `W`, whose torus consists of the `q ^ h`, `h` in `Hom (P, ℤ)`: it is
`QuantumGroup.Uq.kashiwaraF` for this quantum group, so on an integrable module it sends
`F_i^(n) u` to `F_i^(n+1) u` for a vector `u` killed by `E_i` of a weight `ν` with
`n ≤ ⟨h_i, ν⟩`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: defined on every module, with the default `0` of `Uq.kashiwaraF` where the decomposition into strings fails; this never happens on an integrable module. -/
noncomputable def kashiwaraF (i : I) : Module.End (RatFunc ℚ) M :=
  Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i

/-- Kashiwara's operator `ẽ_i` of a module `M` over the quantum group `U_q(𝔤)` of the weight
lattice `W`, whose torus consists of the `q ^ h`, `h` in `Hom (P, ℤ)`: it is
`QuantumGroup.Uq.kashiwaraE` for this quantum group, so on an integrable module it sends
`F_i^(n) u` to `F_i^(n-1) u` for a vector `u` killed by `E_i` of a weight `ν` with
`n ≤ ⟨h_i, ν⟩`, the value being `0` for `n = 0`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: defined on every module, with the default `0` of `Uq.kashiwaraE` where the decomposition into strings fails; this never happens on an integrable module. -/
noncomputable def kashiwaraE (i : I) : Module.End (RatFunc ℚ) M :=
  Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum M i

/-- `(L, B)` is a crystal basis at `q = 0` of the module `M` over the quantum group `U_q(𝔤)` of
the weight lattice `W`: the conditions of `QuantumGroup.IsCrystalBasis` for the torus of the
elements `q ^ h`, `h` in `Hom (P, ℤ)`.  So `L` is a free lattice over the functions regular at
`0`, `B` is a `ℚ`-basis of `L / q L`, both are stable under the operators `ẽ_i`, `f̃_i` and
compatible with the weight spaces of this torus, and `f̃_i b = b'` if and only if `ẽ_i b' = b`
on `B`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: stated for every module, `ẽ_i`, `f̃_i` acting on representatives in `L`; the sources take integrable modules. -/
def IsCrystalBasis [Module ℚ M] (L : Submodule Crystal.regularAtZero M)
    (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) : Prop :=
  QuantumGroup.IsCrystalBasis W.torusDatum M L B

end WeightLattice

end QuantumGroup

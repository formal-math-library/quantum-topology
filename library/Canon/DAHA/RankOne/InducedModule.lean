/-
Modules over the crossed product induced from modules over the symmetric part of the quantum torus.
-/
import Canon.DAHA.RankOne.Localization
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.IsTensorProduct

/-!
# The nonsymmetric module of a module over the symmetric part of the quantum torus

A module `M` over `A_q^{ℤ/2}` gives the left `A_q ⋊ ℤ/2`-module `A_q ⊗ M`, the tensor product
over `A_q^{ℤ/2}`, with the involution acting on the first factor; then it is localised at nonzero
polynomials in `X`.

## Main definitions

* `DAHA.RankOne.InducedModule ρ`: the nonsymmetric module.
* `DAHA.RankOne.toInducedModule ρ`: the map `m ↦ 1 ⊗ m`.
* `DAHA.RankOne.IsNonsymmetricModule ρ η`: `η` makes a module a nonsymmetric module of `M`.
* `DAHA.RankOne.IsFreeOverX q N`: freeness over the Laurent polynomials in `X`.
* `DAHA.RankOne.IsCoefficientExtension q' ψ`: change of coefficients of such modules.
* `DAHA.RankOne.LocalizedInducedModule ρ`: its localisation, a module over `D_q`.
* `DAHA.RankOne.localizationMap q N`: the map of a module into its localisation.
-/

open Skein
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

/-- The relations of the nonsymmetric module inside `(A_q ⋊ ℤ/2) ⊗ M`: a symmetric element
passes to the second factor, and `s` at the right of the first factor is removed.  The quotient by
them is the tensor product of `A_q` and `M` over `A_q^{ℤ/2}`, on which `A_q ⋊ ℤ/2` acts through the
first factor: `DAHA.RankOne.exists_torus_tensor_quotient_inducedRelations`.

See more: berest-samuelson-double-affine-hecke p.6
Convention: these relations define the tensor product over A_q^{ℤ/2} ⋊ ℤ/2, with s trivial on M; the submodule is that generated over A_q ⋊ ℤ/2. -/
def inducedRelations : Submodule (CrossedProduct R q) (CrossedProduct R q ⊗[R] M) :=
  Submodule.span (CrossedProduct R q)
    ({x | ∃ (b : CrossedProduct R q) (w : QuantumTorus.symmetricSubalgebra q detForm) (m : M),
        x = (b * ofTorus q w) ⊗ₜ[R] m - b ⊗ₜ[R] ρ w m} ∪
      {x | ∃ (b : CrossedProduct R q) (m : M), x = (b * s q) ⊗ₜ[R] m - b ⊗ₜ[R] m})

/-- The nonsymmetric module of a module `M` over the symmetric part of the quantum torus, the
action being `ρ`: the tensor product of `A_q` and `M` over `A_q^{ℤ/2}`, as a left module over
`A_q ⋊ ℤ/2`. It is presented as the tensor product of `A_q ⋊ ℤ/2` and `M` in which symmetric
elements pass to `M` and `s` acts trivially on `M`; the two agree, with the action of `A_q ⋊ ℤ/2` on
the first factor, by `DAHA.RankOne.exists_torus_tensor_quotient_inducedRelations`. Balanced maps
from `A_q × M` to an abelian group factor through it, in exactly one way
(`Checks.existsUnique_inducedModule_of_torus_balanced`). Over a `ℚ`-algebra in which `q⁴ - 1` is
invertible, the modules over `A_q ⋊ ℤ/2` with symmetric part `M` are exactly its copies
(`DAHA.RankOne.isNonsymmetricModule_iff_existsUnique_linearEquiv`).

See more: berest-samuelson-double-affine-hecke p.6
Convention: (A_q ⋊ ℤ/2) ⊗ M over A_q^{ℤ/2} ⋊ ℤ/2, with s trivial on M; this is A_q ⊗ M over A_q^{ℤ/2}, as A_q ⋊ ℤ/2 = A_q ⊕ A_q s. -/
abbrev InducedModule : Type _ :=
  (CrossedProduct R q ⊗[R] M) ⧸ inducedRelations ρ

/-- The map `m ↦ 1 ⊗ m` into the nonsymmetric module; its values are fixed by `s`, and over a
`ℚ`-algebra it identifies the module with the symmetric part of its nonsymmetric module
(`DAHA.RankOne.isNonsymmetricModule_inducedModule`). If `q⁴ - 1` is invertible, every map that
identifies `M` with the symmetric part of a module over `A_q ⋊ ℤ/2` is this one, up to exactly one
isomorphism (`DAHA.RankOne.isNonsymmetricModule_iff_existsUnique_linearEquiv`).

See more: berest-samuelson-double-affine-hecke p.6 -/
def toInducedModule : M →ₗ[R] InducedModule ρ :=
  ((inducedRelations ρ).mkQ.restrictScalars R).comp (TensorProduct.mk R (CrossedProduct R q) M 1)

/-- The linear map `η` makes the module `N` over `A_q ⋊ ℤ/2` a nonsymmetric module of the module
`M` over the symmetric part `A_q^{ℤ/2}`, the action being `ρ`: it is an isomorphism of `M` onto
`e N` as modules over `A_q^{ℤ/2}`. Where `q⁴ - 1` is invertible, `N` is then `A_q ⊗ M`, by exactly
one isomorphism compatible with `η`, and the copies of `A_q ⊗ M` are its only nonsymmetric modules
(`DAHA.RankOne.isNonsymmetricModule_iff_existsUnique_linearEquiv`). The module `A_q ⊗ M` is one for
every `q` (`DAHA.RankOne.isNonsymmetricModule_inducedModule`), and the comparison is
`DAHA.RankOne.exists_inducedModule_comparison`.

See more: berest-samuelson-double-affine-hecke p.6
See more: berest-samuelson-double-affine-hecke p.35
Convention: for any module M over any ℚ-algebra and any unit q; it singles out one module, A_q ⊗ M, wherever q⁴ - 1 is invertible, the source's hypothesis; otherwise N can differ from A_q ⊗ M by modules killed by q⁴ - 1, as a lift free over X does for formal q. -/
def IsNonsymmetricModule [Algebra ℚ R] {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] [Module R N] [IsScalarTower R (CrossedProduct R q) N]
    (η : M →ₗ[R] N) : Prop :=
  Function.Injective η ∧ (∀ x, x ∈ LinearMap.range η ↔ symmetrizer q • x = x) ∧
    ∀ w m, η (ρ w m) = ofTorus q w • η m

variable (q) in
/-- The module `N` over the crossed product is free as a module over the Laurent polynomials
in `X`. Each element of `N` is then a sum `∑ f i (X) • b i` in exactly one way, for some family `b`
of elements (`DAHA.RankOne.isFreeOverX_iff_existsUnique_sum`), and `N` embeds into its localisation
(`DAHA.RankOne.localizationMap_injective`).

See more: berest-samuelson-double-affine-hecke p.42
Convention: Laurent polynomials over the coefficient ring. -/
def IsFreeOverX (N : Type*) [AddCommGroup N] [Module (CrossedProduct R q) N] : Prop :=
  letI : Module (LaurentPolynomial R) N := Module.compHom N (evalX q).toRingHom
  Module.Free (LaurentPolynomial R) N

/-- The map `ψ` exhibits `N'` as the module obtained from `N` by extending the coefficients from
`R` to the algebra `S`: `q'` is the image of `q`, the map is a base change and it commutes
with `X`, `Y` and `s`, the scalars of both modules being those of their crossed products. So `N'` is
the tensor product `S ⊗ N` with `X`, `Y` and `s` acting on the second factor:
`DAHA.RankOne.isCoefficientExtension_iff_exists_linearEquiv`. Such a module exists
(`DAHA.RankOne.exists_isCoefficientExtension`).

See more: berest-samuelson-double-affine-hecke p.42
Convention: the inverses of X and Y then commute with ψ as well. -/
def IsCoefficientExtension {S : Type*} [CommRing S] [Algebra R S] (q' : Sˣ) {N N' : Type*}
    [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
    [IsScalarTower R (CrossedProduct R q) N]
    [AddCommGroup N'] [Module (CrossedProduct S q') N'] [Module S N'] [Module R N']
    [IsScalarTower S (CrossedProduct S q') N'] [IsScalarTower R S N'] (ψ : N →ₗ[R] N') : Prop :=
  IsBaseChange S ψ ∧ (∀ x, ψ (X q • x) = X q' • ψ x) ∧ (∀ x, ψ (Y q • x) = Y q' • ψ x) ∧
    (∀ x, ψ (s q • x) = s q' • ψ x) ∧ algebraMap R S (q : R) = q'

variable [IsDomain R]

/-- The localisation of the nonsymmetric module at nonzero polynomials in `X`, a module over
`D_q`. It is the extension of scalars of the nonsymmetric module to `D_q`: a map of that module into
a module over `D_q` which respects the action extends to it in exactly one way
(`Checks.existsUnique_localizedInducedModule`).

See more: berest-samuelson-double-affine-hecke p.7
Convention: the module of left fractions m / f(X), which is the extension of scalars to D_q. -/
abbrev LocalizedInducedModule : Type _ :=
  OreLocalization (polynomialsInX q) (InducedModule ρ)

variable (q) in
/-- The localisation map `m ↦ m / 1` of a module over the crossed product at nonzero polynomials
in `X`. It kills what a nonzero polynomial in `X` kills, and it is universal among the maps into
modules over `D_q`: `DAHA.RankOne.localizationMap_isUniversal`. As a module over the Laurent
polynomials in `X` the target is the localisation at the nonzero ones, in the sense of Mathlib's
`IsLocalizedModule` (`DAHA.RankOne.exists_isLocalizedModule_localizationMap`).

See more: berest-samuelson-double-affine-hecke p.7 -/
def localizationMap (N : Type*) [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
    [IsScalarTower R (CrossedProduct R q) N] :
    N →ₗ[R] OreLocalization (polynomialsInX q) N where
  toFun x := x /ₒ 1
  map_add' _ _ := OreLocalization.add_oreDiv.symm
  map_smul' r x := (OreLocalization.smul_oreDiv_one r x).symm

end DAHA.RankOne

end

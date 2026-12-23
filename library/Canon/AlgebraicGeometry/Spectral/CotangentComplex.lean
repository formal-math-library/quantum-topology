import Canon.AlgebraicGeometry.Spectral.MappingSpace
import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.AlgebraicTopology.Quasicategory.TangentBundle
import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.Ideal.Operations

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace CategoryTheory

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  [HasShift C ℤ]

/-- An object `N` is *annihilated by a power of `I`*: for some `n`, every `x ∈ Iⁿ` acts on `N` by
zero, `x • 𝟙 N = 0`. These objects generate the `I`-nilpotent modules under colimits.
See more: Lurie, Elliptic Cohomology II, p. 160, prose (in the proof of Theorem 3.5.1).
Catalogue: ht-def-i-rational-module-or-complex. -/
def IsAnnihilatedByIdealPow (I : Ideal R) (N : C) : Prop :=
  ∃ n : ℕ, ∀ x ∈ I ^ n, x • 𝟙 N = 0

/-- An object `M` (an `A`-module, `R = π₀A`, or a complex over `R`) is *`I`-rational*: it vanishes
after `I`-completion. Defined as the equivalent condition that `M` is `I`-local: every map
`N ⟶ M⟦k⟧`, `k ∈ ℤ`, from an object `N` annihilated by a power of `I` is zero.
See more: Lurie, Elliptic Cohomology II, p. 160, prose (in the proof of Theorem 3.5.1).
Catalogue: ht-def-i-rational-module-or-complex. -/
def IsIdealRational (I : Ideal R) (M : C) : Prop :=
  ∀ N : C, IsAnnihilatedByIdealPow I N → ∀ (k : ℤ) (f : N ⟶ M⟦k⟧), f = 0

end CategoryTheory

namespace ComplementaryLemmas.CotangentComplex

open SSet

noncomputable section

variable {C T Z : SSet.{u}} (τ : T ⟶ (ihom Δ[1]).obj C) (p : Z ⟶ C)

/-- The derivations of a functor `Z` on `C`, given as a left fibration `p : Z ⟶ C`.  Here `τ` sends
a module `N` over `A` to its square-zero extension `A ⊕ N ⟶ A`, and a derivation with values in `N`
is an arrow of `Z` over `A ⊕ N ⟶ A`: a point of the fibre of `Z(A ⊕ N) ⟶ Z(A)`. -/
abbrev derivations : SSet.{u} :=
  pullback τ ((ihom Δ[1]).map p)

/-- The point `η ∈ Z(A)` at which a derivation is taken, the target of its arrow. -/
def derivations.point : derivations τ p ⟶ Z :=
  pullback.snd _ _ ≫ evalAt Z (stdSimplex.obj₀Equiv.symm 1)

/-- A derivation `d` at `η`, with values in `L`, is universal if it is an initial object of the
derivations at `η`: then `L` corepresents the functor `N ↦ fib_η(Z(A ⊕ N) ⟶ Z(A))`. -/
def IsUniversalDerivation (d : (derivations τ p) _⦋0⦌) : Prop :=
  ∃ v : (fiber (derivations.point τ p) ((derivations.point τ p).app _ d)) _⦋0⦌,
    (pullback.fst _ _ : fiber (derivations.point τ p) _ ⟶ _).app _ v = d ∧ IsHomInitial _ v

/-- The functor `Z` has a connective cotangent complex: there is a universal derivation at every
point `η ∈ Z(A)`, say with values in `L_η`, and these are compatible with base change, `L_η ⊗_A B`
being the one of the image of `η` in `Z(B)`.

All modules `N` over `A` are allowed here, with `A ⊕ N = A ⊕ τ_{≥0} N`.  In the source `N` is
connective and `L_η` is bounded below; a connective `L_η` has the property for all `N`, and an
`L_η` with the property for all `N` is connective. -/
structure HasConnectiveCotangentComplex : Prop where
  exists_isUniversalDerivation (η : Z _⦋0⦌) :
    ∃ d, (derivations.point τ p).app _ d = η ∧ IsUniversalDerivation τ p d
  isUniversalDerivation_of_isCocartesianEdge (e : (derivations τ p) _⦋1⦌) :
    IsCocartesianEdge (derivations.point τ p) e →
      IsUniversalDerivation τ p ((derivations τ p).δ 1 e) →
        IsUniversalDerivation τ p ((derivations τ p).δ 0 e)

/-- The modules over `A`: the fibre at `A` of `T`. -/
abbrev modulesOver (A : C _⦋0⦌) : SSet.{u} :=
  fiber (τ ≫ evalAt C (stdSimplex.obj₀Equiv.symm 1)) A

/-- The connective modules over `A`: those `L` with only the zero map to each `N` with
`A ⊕ N = A`. -/
def connectiveModules (A : C _⦋0⦌) : (modulesOver τ A).Subcomplex :=
  fullSubcomplex _ fun L => ∀ N : (modulesOver τ A) _⦋0⦌,
    IsEquivalenceEdge (yonedaEquiv (homOfVertex ((pullback.fst _ _ ≫ τ).app _ N))) →
      IsContractible (homSpace _ L N)

/-- The connective modules over `A` without homotopy groups above degree `n`. -/
def truncatedModules (A : C _⦋0⦌) (n : ℕ) : (connectiveModules τ A : SSet.{u}).Subcomplex :=
  fullSubcomplex _ fun L => IsTruncatedObject n _ L

/-- A connective module `L` (an object of `T` over some `A`) is almost perfect if for every `n` it
has a truncation `L ⟶ τ_{≤n} L`, and `τ_{≤n} L` is a compact object of the `n`-truncated connective
modules. -/
def IsAlmostPerfect (L : T _⦋0⦌) : Prop :=
  ∃ v : (modulesOver τ ((τ ≫ evalAt C (stdSimplex.obj₀Equiv.symm 1)).app _ L)) _⦋0⦌,
    (pullback.fst _ _ : modulesOver τ _ ⟶ _).app _ v = L ∧
    ∀ n : ℕ, ∃ t : (comma (const v : Δ[0] ⟶ _)
        ((truncatedModules τ _ n).ι ≫ (connectiveModules τ _).ι)) _⦋0⦌,
      IsHomInitial _ t ∧
        IsCardinalCompact Cardinal.aleph0.{w} ((comma.toProd _ _ ≫ snd _ _).app _ t)

end

end ComplementaryLemmas.CotangentComplex

namespace AlgebraicGeometry.Spectral

open ComplementaryLemmas.CotangentComplex

/-- The setting of the proof of Lemma 3.2.11, for a connective `E∞`-ring `R` and `Λ = ℤ/Nℤ`: the
∞-category `CAlg^cn_R` with its tangent bundle, which gives the modules `N` over an algebra `A` and
the square-zero extensions `A ⊕ N ⟶ A`, and the ∞-category `Mod_Λ^cn`.  Any two presentable
∞-categories are allowed in their place.
See more: Lurie, Elliptic Cohomology II, §3.2, unnumbered (inside the proof of Lemma 3.2.11).
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
structure BimoduleContext where
  /-- The ∞-category `CAlg^cn_R`. -/
  algebras : SSet.{u}
  /-- The ∞-category of pairs of an object `A` of `CAlg^cn_R` and a module `N` over it. -/
  algebraModules : SSet.{u}
  /-- The square-zero extensions `(A, N) ↦ (A ⊕ N ⟶ A)`. -/
  squareZero : algebraModules ⟶ (ihom Δ[1]).obj algebras
  isTangentBundle : SSet.IsTangentBundle.{w} algebras squareZero
  /-- The ∞-category `Mod_Λ^cn`. -/
  modules : SSet.{u}
  isPresentable_modules : SSet.IsPresentable.{w} modules

namespace BimoduleContext

variable (K : BimoduleContext.{w, u})

/-- The connective `Λ`-bimodules `M`, each given as the functor `V ↦ M ⊗_Λ V` on `Mod_Λ^cn`: these
are the functors that preserve small colimits.
See more: Lurie, Elliptic Cohomology II, §3.2, unnumbered (inside the proof of Lemma 3.2.11).
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
abbrev Bimodule : Type u :=
  {F : K.modules ⟶ K.modules // SSet.PreservesSmallColimits.{w} F}

/-- The functor `Z_M = Map_Λ(M ⊗_Λ X, Y) : CAlg^cn_R → Ŝ`, `A ↦ Map(M ⊗_Λ X_A, Y_A)`,
unstraightened over `CAlg^cn_R`, with its projection `Z_M → Spec R`.
See more: Lurie, Elliptic Cohomology II, §3.2, unnumbered (inside the proof of Lemma 3.2.11).
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
noncomputable abbrev mappingProj (X Y : K.algebras ⟶ K.modules) (M : K.Bimodule) :
    SSet.relativeMappingSpace (X ≫ M.1) Y ⟶ K.algebras :=
  SSet.relativeMappingSpace.proj _ _

/-- A connective `Λ`-bimodule `M` is *weakly good* (for `X, Y : CAlg^cn_R → Mod_Λ^cn`) if
`Z_M → Spec R` has a connective cotangent complex `L_{Z_M/Spec R}`.
See more: Lurie, Elliptic Cohomology II, §3.2, unnumbered (inside the proof of Lemma 3.2.11).
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
def IsWeaklyGood (X Y : K.algebras ⟶ K.modules) (M : K.Bimodule) : Prop :=
  HasConnectiveCotangentComplex K.squareZero (K.mappingProj X Y M)

/-- A connective `Λ`-bimodule `M` is *good* if it is weakly good and `L_{Z_M/Spec R}` is almost
perfect: so is its value `L_η` at every point `η` of `Z_M`.
See more: Lurie, Elliptic Cohomology II, §3.2, unnumbered (inside the proof of Lemma 3.2.11).
Catalogue: ht-def-weakly-good-and-good-bimodule-proof-local-terminology. -/
def IsGood (X Y : K.algebras ⟶ K.modules) (M : K.Bimodule) : Prop :=
  K.IsWeaklyGood X Y M ∧ ∀ d, IsUniversalDerivation K.squareZero (K.mappingProj X Y M) d →
    IsAlmostPerfect.{w} K.squareZero ((pullback.fst _ _ : derivations _ _ ⟶ _).app _ d)

end BimoduleContext

end AlgebraicGeometry.Spectral

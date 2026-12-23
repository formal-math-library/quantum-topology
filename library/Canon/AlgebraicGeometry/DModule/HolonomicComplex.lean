import Canon.AlgebraicGeometry.DModule.DirectImage
import Canon.AlgebraicGeometry.DModule.InverseImage
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Basic

noncomputable section

open CategoryTheory

universe u w

namespace Algebra

section Holonomic

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- A holonomic `D_X`-module (`X = Spec A` equidimensional: `dim A/p = dim A` for every minimal
prime `p`): finitely generated, with `Ext^j_{D_X}(M, D_X) = 0` for all `j ≠ dim X` (Krull
dimension of `A`; for `X = ∅`, all `Ext` vanish).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 137.
See more: Bernstein, *Algebraic theory of D-modules*, §1, unnumbered.
Catalogue: rt-def-holonomic-complex-dx-modules-triangulated-subcategory-d-b-ho. -/
def IsHolonomicDModule (_hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A)
    (M : ModuleCat.{u} (diffOp k A)) : Prop :=
  Module.Finite (diffOp k A) M ∧ ∀ j : ℕ, (j : WithBot ℕ∞) ≠ ringKrullDim A →
    Subsingleton (Abelian.Ext.{u} M (ModuleCat.of (diffOp k A) (diffOp k A)) j)

variable [HasDerivedCategory.{w} (ModuleCat.{u} (diffOp k A))]

/-- `D_X`-complexes up to quasi-isomorphism: the `K` in `D(M_L(D_X))` with `K.IsGE a`, `K.IsLE b`
for some `a`, `b` (Mathlib's `t.bounded`, the essential image of the bounded complexes).
See more: Bernstein, *Algebraic theory of D-modules*, §1.7, unnumbered.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.2, unnumbered.
Catalogue: rt-def-derived-category-d-modules. -/
def dModuleBounded : ObjectProperty (DerivedCategory (ModuleCat.{u} (diffOp k A))) :=
  DerivedCategory.TStructure.t.bounded

/-- The derived category `D(D_X)`: the full subcategory on `dModuleBounded`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.7, unnumbered.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.2, unnumbered.
Catalogue: rt-def-derived-category-d-modules. -/
abbrev DModuleDerivedCategory : Type _ := (dModuleBounded k A).FullSubcategory

/-- `D^coh(D_X)`: `D_X`-complexes whose `H^i` are coherent (finitely generated, `X` affine).
See more: Bernstein, *Algebraic theory of D-modules*, §2.6, unnumbered.
Catalogue: rt-def-coherent-d-x-complex-d-coh. -/
def dModuleCoh : ObjectProperty (DerivedCategory (ModuleCat.{u} (diffOp k A))) := fun K =>
  dModuleBounded k A K ∧ ∀ i : ℤ, Module.Finite (diffOp k A)
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (diffOp k A)) i).obj K)

/-- `D^b_hol(D_X)`: the `D_X`-complexes all of whose cohomology modules are holonomic
(`X = Spec A` equidimensional).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 137.
See more: Bernstein, *Algebraic theory of D-modules*, §1, unnumbered.
Catalogue: rt-def-holonomic-complex-dx-modules-triangulated-subcategory-d-b-ho. -/
def dModuleHol (hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A) :
    ObjectProperty (DerivedCategory (ModuleCat.{u} (diffOp k A))) := fun K =>
  dModuleBounded k A K ∧ ∀ i : ℤ, IsHolonomicDModule k A hA
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (diffOp k A)) i).obj K)

end Holonomic

section Pullback

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (φ : B →ₐ[k] A) [HasDerivedCategory.{u} (ModuleCat.{u} (diffOp k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (diffOp k B))]

/-- `φ^! = φ^L[dim Y − dim X] : D(D_X) ⥤ D(D_Y)` for `φ : Y = Spec A → X = Spec B`, with
`φ^L = Lφ^*` the unbounded `leftDerivedInverseImage φ` (`φ^* M = D_{Y→X} ⊗_{D_X} M`) and `dY`,
`dX` the Krull dimensions of `A`, `B`. `Y` and `X` are equidimensional (`dim A/p = dim A` for every
minimal prime `p`, likewise for `B`), so `dY − dX` is the relative dimension on every component.
See more: Bernstein, *Algebraic theory of D-modules*, §1.8, unnumbered.
Catalogue: rt-con-exceptional-inverse-image-d-modules. -/
def exceptionalInverseImage
    (_hA : ∀ p ∈ minimalPrimes A, ringKrullDim (A ⧸ p) = ringKrullDim A)
    (_hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B)
    (dY dX : ℕ) (_hY : ringKrullDim A = dY) (_hX : ringKrullDim B = dX)
    [((inverseImage φ).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{u} (diffOp k B)) (.up ℤ))] :
    DerivedCategory (ModuleCat.{u} (diffOp k B)) ⥤ DerivedCategory (ModuleCat.{u} (diffOp k A)) :=
  leftDerivedInverseImage φ ⋙ shiftFunctor _ ((dY : ℤ) - dX)

end Pullback

section TwoTerm

variable {k B C : Type u} [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  (ξ : diffOp k C)

/-- `T ⊗_{O_Z} W → W`, `ξ ⊗ w ↦ ξ w`, through `T = O_Z · ξ ≅ O_Z` (`ξ` along the fibres of `p₁`),
linear over the centraliser of `ξ` in `D_Z` (containing `O_X`, `U(𝔤)` when they commute with `ξ`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §3, unnumbered
(p. 53, prose before Lemma 3.11).
Catalogue: rt-con-two-term-complex-c-z-x-computing. -/
def relativeDeRhamDifferential (W : ModuleCat.{u} (diffOp k C)) :
    (ModuleCat.restrictScalars (Subring.centralizer {ξ}).subtype).obj W ⟶
      (ModuleCat.restrictScalars (Subring.centralizer {ξ}).subtype).obj W :=
  ModuleCat.ofHom
    { toFun := fun m => (ξ • (m : W) : W)
      map_add' := fun m m' => smul_add ξ (m : W) m'
      map_smul' := fun s m => by
        change ξ • ((s : diffOp k C) • (m : W)) = (s : diffOp k C) • ξ • (m : W)
        rw [smul_smul, smul_smul, s.2 ξ (Set.mem_singleton ξ)] }

/-- `0 → T ⊗_{O_Z} W → W → 0` in degrees `-1, 0`: the relative de Rham complex of
`p₁ : Z = Spec C → X = Spec B`, for `ξ` the image in `D_Z` of a derivation `D` of `C` vanishing on
`p₁(B)` (`p₁`-vertical) that is a basis of the vertical derivations (`T_{Z|X} = O_Z · ξ ≅ O_Z`:
every vertical derivation is `c • D`, and `c • D = 0` only for `c = 0`; so `p₁` has relative
dimension `1`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §3, unnumbered
(p. 53, prose before Lemma 3.11).
Catalogue: rt-con-two-term-complex-c-z-x-computing. -/
def relativeDeRham (p₁ : B →ₐ[k] C) (_hξ : ∃ D : Derivation k C C, D.toDiffOp = ξ ∧
      (∀ b, D (p₁ b) = 0) ∧
      (∀ D' : Derivation k C C, (∀ b, D' (p₁ b) = 0) → ∃ c : C, D' = c • D) ∧
      ∀ c : C, c • D = 0 → c = 0)
    (W : ModuleCat.{u} (diffOp k C)) :
    CochainComplex (ModuleCat.{u} (Subring.centralizer {ξ})) ℤ :=
  HomologicalComplex.double (relativeDeRhamDifferential ξ W)
    (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1))

/-- `C_{Z|X}(V) = [T_{Z|X} ⊗ p₂⁺V → p₂⁺V]` for `p₁, p₂ : Z = Spec C → X = Spec B`, `ξ` a
basis of `T_{Z|X}` as in `relativeDeRham`; `H^0 = Isα(V)`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §3, unnumbered
(p. 53, prose before Lemma 3.11).
Catalogue: rt-con-two-term-complex-c-z-x-computing. -/
abbrev twoTermComplex (p₁ : B →ₐ[k] C) (hξ : ∃ D : Derivation k C C, D.toDiffOp = ξ ∧
      (∀ b, D (p₁ b) = 0) ∧
      (∀ D' : Derivation k C C, (∀ b, D' (p₁ b) = 0) → ∃ c : C, D' = c • D) ∧
      ∀ c : C, c • D = 0 → c = 0)
    (p₂ : B →ₐ[k] C) (V : ModuleCat.{u} (diffOp k B)) :
    CochainComplex (ModuleCat.{u} (Subring.centralizer {ξ})) ℤ :=
  relativeDeRham ξ p₁ hξ ((ModuleCat.balancedTensor (diffOpAlong p₂)).obj V)

end TwoTerm

end Algebra

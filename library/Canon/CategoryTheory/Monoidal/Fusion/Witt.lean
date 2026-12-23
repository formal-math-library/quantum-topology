import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided
import Canon.CategoryTheory.Monoidal.Fusion.ExactPair
import Canon.CategoryTheory.Monoidal.Fusion.FusionCat
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory
import Canon.CategoryTheory.Monoidal.AlgebraObject.RepA
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.CategoryTheory.Monoidal.Symmetric.Super

noncomputable section

universe w v u v₂ u₂ u₃

namespace CategoryTheory

open _root_.CategoryTheory.MonObj

open MonoidalCategory Limits MonoidalLeftAction MonoidalRightAction BimoduleAction
  Functor.LaxLeftLinear Functor.LaxRightLinear

section Etale

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An *étale algebra*: a commutative separable algebra (`μ` has an `A`-bimodule section).
Regime: `C` is any braided monoidal category, with no linearity, rigidity or fusion asked; EGNO
states the notion in a braided fusion category.
Connectedness is not asked: when `C` is also monoidal preadditive with biproducts, `𝟙 ⊕ 𝟙`
and the zero algebra are étale (not proved here).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.1, p. 263, prose, unnumbered.
Catalogue: qt-def-tale-algebra. -/
structure MonObj.IsEtale {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] : Prop where
  /-- `A` is commutative. -/
  isCommMonObj : IsCommMonObj A
  /-- `A` is separable (`MonObj.IsSeparable`): `μ` splits as a map of `A`-bimodules. -/
  exists_section : MonObj.IsSeparable A

variable (k : Type w) [Field k]

variable (C) [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] in
/-- `C` is *completely anisotropic*: `C` is fusion over `k`, and the unit `𝟙 → A` of every
connected étale algebra is iso. ⸤Non-trivial étale⸥ is read for connected algebras
(`dim Hom(𝟙, A) = 1`), as in DMNO, which this EGNO page
does not print (`𝟙 ⊕ 𝟙` is étale). `k` is any field; EGNO takes fields algebraically closed.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.1, p. 263, prose, unnumbered.
Catalogue: qt-def-completely-anisotropic-braided-fusion-category. -/
def BraidedCategory.IsCompletelyAnisotropic : Prop :=
  IsFusionCategory k C ∧
    ∀ (A : C) [MonObj A], IsEtale A → Module.finrank k (𝟙_ C ⟶ A) = 1 → IsIso η[A]

variable [Preadditive C] [Linear k C] in
/-- A *maximal étale algebra*: connected étale, every algebra mono to a connected étale is iso.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.1, p. 263, prose, unnumbered.
Catalogue: qt-con-passing-from-a-braided-fusion-category-to-its-completely-ani. -/
def MonObj.IsMaximalEtale (A : C) [MonObj A] : Prop :=
  IsEtale A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1 ∧ ∀ (B : C) [MonObj B], IsEtale B →
    Module.finrank k (𝟙_ C ⟶ B) = 1 → ∀ f : A ⟶ B, IsMonHom f → Mono f → IsIso f

variable [Preadditive C] [Linear k C] in
/-- The *completely anisotropic representative* `C⁰_A`: local modules over a maximal étale `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.1, p. 263, prose, unnumbered.
Catalogue: qt-con-passing-from-a-braided-fusion-category-to-its-completely-ani. -/
abbrev MonObj.AnisotropicRepresentative (A : C) [MonObj A] (_ : IsMaximalEtale k A) : Type _ :=
  LocalMod A

end Etale

section Core

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C] [Preadditive C] [Linear ℂ C] {G : Type u₃} [Group G] [Finite G]

/-- `A` is the function algebra of a *maximal Tannakian* `ι : Rep(G) ⥤ C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.3, unnumbered.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered.
Catalogue: qt-def-core-of-a-braided-fusion-category-2. -/
def BraidedCategory.IsMaximalTannakian (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A] :
    Prop :=
  IsFunctionAlgebra ι A ∧ ∀ (G' : Type u₃) [Group G'] [Finite G'] (ι' : FDRep ℂ G' ⥤ C)
    [ι'.Braided] (A' : C) [MonObj A'], IsFunctionAlgebra ι' A' →
      (∀ V, ι'.essImage (ι.obj V)) → ∀ V', ι.essImage (ι'.obj V')

/-- The *core*: local modules over `A = Fun(G)` of a maximal Tannakian `E`, `C⁰_A = (E')_G`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.3, unnumbered.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.2, unnumbered.
Catalogue: qt-def-core-of-a-braided-fusion-category-2. -/
abbrev BraidedCategory.Core (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A]
    (h : IsMaximalTannakian ι A) : Type _ :=
  BosonCondensation ι A h.1

end Core

/-- A *non-degenerate braided fusion category*: a braided fusion category with `C' = Vec`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.1, p. 262, prose, unnumbered.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 6.3.
Catalogue: qt-def-witt-equivalence-2. -/
structure NondegenerateBraidedFusionCat (k : Type w) [Field k] extends FusionCat.{w, v, u} k where
  /-- The braiding. -/
  [braided : BraidedCategory carrier]
  /-- `C' = Vec`: every transparent simple object is isomorphic to `𝟙`. -/
  nondegenerate (X : carrier) : Simple X → BraidedCategory.IsTransparent X → Nonempty (X ≅ 𝟙_ _)

/-- The braiding of a non-degenerate braided fusion category, as an instance. -/
instance NondegenerateBraidedFusionCat.instBraidedCategory {k : Type w} [Field k]
    (C : NondegenerateBraidedFusionCat.{w, v, u} k) : BraidedCategory C.carrier :=
  C.braided

section OneSided

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (M : Type u₂)
  [Category.{v₂} M] [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleAction C C M]

/-- `φ : m ⊙ᵣ c ≅ c ⊙ₗ m` makes the `C`-bimodule `M` one-sided: compatible with `c_{c,c'}`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.2, prose.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.4, unnumbered.
Catalogue: qt-def-picard-group-of-a-braided-fusion-category. -/
def BimoduleAction.IsBraidedOneSidedBy
    (φ : MonoidalRightAction.curriedAction C M ≅ MonoidalLeftAction.curriedAction C M) : Prop :=
  (∀ (m : M) (c c' : C), (αᵣ m c c').hom ≫ ((φ.app c').app (m ⊙ᵣ c)).hom ≫
      c' ⊴ₗ ((φ.app c).app m).hom = ((φ.app (c ⊗ c')).app m).hom ≫ (β_ c c').hom ⊵ₗ m ≫
        (αₗ c' c m).hom) ∧ ∀ (c : C) (m : M) (d : C), (middleAssoc c m d).hom ≫
      c ⊴ₗ ((φ.app d).app m).hom ≫ (αₗ c d m).inv ≫ (β_ c d).hom ⊵ₗ m ≫ (αₗ d c m).hom =
        ((φ.app d).app (c ⊙ₗ m)).hom

/-- A `C`-bimodule `M` is *one-sided*, a bimodule via the braiding: some `φ` is compatible.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.2, prose.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §4.4, unnumbered.
Catalogue: qt-def-picard-group-of-a-braided-fusion-category. -/
def BimoduleAction.IsBraidedOneSided : Prop :=
  ∃ φ : MonoidalRightAction.curriedAction C M ≅ MonoidalLeftAction.curriedAction C M,
    IsBraidedOneSidedBy C M φ

end OneSided

section BrauerPicard

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable {k C} in
/-- *Equivalence* of invertible `C`-bimodule categories: a linear bimodule equivalence.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.2, p. 263, prose, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §1, unnumbered (p. 3).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 4.5.
Catalogue: qt-def-brauer-picard-group. -/
def PicardObj.BimoduleEquivalent (M N : PicardObj.{w, v, u, v₂, u₂} k C) : Prop :=
  ∃ (F : M.carrier ⥤ N.carrier) (_ : F.Linear k) (_ : F.LeftLinear C) (_ : F.RightLinear C),
    F.IsEquivalence ∧ ∀ (c : C) (m : M.carrier) (d : C), μₗ F c m ⊵ᵣ d ≫ μᵣ F (c ⊙ₗ m) d ≫
      F.map (middleAssoc c m d).hom = (middleAssoc c (F.obj m) d).hom ≫ c ⊴ₗ μᵣ F m d ≫
        μₗ F c (m ⊙ᵣ d)

end BrauerPicard

/-- An integral matrix `Z` is *modular invariant* for `(S, T)`: it commutes with `S` and `T`.
This follows the wider reading on p. 263, which asks only that `Z` commute with `S` and `T`:
no sign condition and no unit entry, so `0`, `-1` and `-Z` qualify and the invariants are
closed under sums and products. EGNO's definition at §8.27.11, p. 272 asks more: nonnegative
entries and diagonal entry `1` at the unit object; that strict form is
`Matrix.IsStrictModularInvariant`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.1, p. 263, prose, unnumbered.
Catalogue: qt-def-modular-invariant-2. -/
def _root_.Matrix.IsModularInvariant {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℂ)
    (Z : Matrix ι ι ℤ) : Prop :=
  Commute (Z.map ((↑) : ℤ → ℂ)) S ∧ Commute (Z.map ((↑) : ℤ → ℂ)) T

namespace RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)] [Fintype (SimpleClass C)]

/-- A *modular invariant* of a modular category: integral, commuting with `S̃` and `T = diag θ⁻¹`.
The wider gloss of p. 263, as `Matrix.IsModularInvariant`; the strict form of §8.27.11, p. 272
(nonnegative entries, entry `1` at the class of `𝟙`) is
`RibbonCategory.IsStrictModularInvariant`, declared in
`Canon.CategoryTheory.Monoidal.Fusion.Witt.StrictModularInvariant`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.1, p. 263, prose, unnumbered.
Catalogue: qt-def-modular-invariant-2. -/
def IsModularInvariant (Z : Matrix (SimpleClass C) (SimpleClass C) ℤ) : Prop :=
  Matrix.IsModularInvariant (sMatrix C) (inverseTwistMatrix C) Z

end RibbonCategory

end CategoryTheory

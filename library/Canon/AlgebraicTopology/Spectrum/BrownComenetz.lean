import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.GroupTheory.Torsion

universe v u

open CategoryTheory MonoidalCategory Opposite MonObj

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The Brown–Comenetz dual of the sphere spectrum: a spectrum representing the
cohomology theory `X ↦ I^0(X) = Hom(π_0 X, ℚ/ℤ)`, i.e. an object `I` with an isomorphism of
abelian groups `[X, I] ≅ Hom([𝕊, X], ℚ/ℤ)` natural in `X` (the torsion dual of `π_0 X`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 10.5.
See more: Schwede, Symmetric spectra, Example 5.20.
Catalogue: ht-def-brown-comenetz-duality. -/
structure BrownComenetzDual where
  /-- The spectrum `I = I_{ℚ/ℤ}`. -/
  obj : C
  /-- The representation `[X, I] ≅ Hom(π_0 X, ℚ/ℤ)`. -/
  equiv (X : C) : (X ⟶ obj) ≃+ CharacterModule (𝟙_ C ⟶ X)
  /-- Naturality in `X`: for `f : X → Y` and `g : Y → I`, the character of `f ≫ g` is the
  character of `g` precomposed with `π_0 f`. -/
  equiv_comp {X Y : C} (f : X ⟶ Y) (g : Y ⟶ obj) (x : 𝟙_ C ⟶ X) :
    equiv X (f ≫ g) x = equiv Y g (x ≫ f)

variable {C}

namespace BrownComenetzDual

section Dual

variable [MonoidalClosed C] (D : BrownComenetzDual C)

/-- The Brown–Comenetz dual `I(X) = F(X, I)` of a spectrum `X`, the function spectrum into the
Brown–Comenetz dual `I` of the sphere, as a contravariant functor of `X`; its homotopy is
`π_{-n} I(X) = I^n(X) = Hom(π_n X, ℚ/ℤ)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 10.5.
See more: Schwede, Symmetric spectra, Example 5.20.
Catalogue: ht-def-brown-comenetz-duality. -/
def dual : Cᵒᵖ ⥤ C :=
  MonoidalClosed.internalHom.flip.obj D.obj

end Dual

section Module

variable [BraidedCategory C] [MonoidalClosed C] (D : BrownComenetzDual C)

/-- The `R`-module structure on the Brown–Comenetz dual `I(M) = F(M, I)` of a left `R`-module
`M` over a monoid `R` (a ring spectrum): the action `R ∧ F(M, I) → F(M, I)`,
`(r · φ)(m) = φ(r m)`, adjoint to `M ∧ (R ∧ F(M, I)) ≅ (M ∧ R) ∧ F(M, I) → (R ∧ M) ∧ F(M, I) →
M ∧ F(M, I) → I` (associator, braiding, action of `R` on `M`, evaluation). It is a left action
when `R` is commutative, as in the sources.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 10.5.
See more: Schwede, Symmetric spectra, Example 5.20.
Catalogue: ht-def-brown-comenetz-duality. -/
def dualSMul (R M : C) [MonObj R] [ModObj R M] :
    R ⊗ (ihom M).obj D.obj ⟶ (ihom M).obj D.obj :=
  MonoidalClosed.curry ((α_ M R ((ihom M).obj D.obj)).inv ≫
    ((β_ M R).hom ≫ γ[R, M]) ▷ (ihom M).obj D.obj ≫ (ihom.ev M).app D.obj)

end Module

end BrownComenetzDual

end CategoryTheory

namespace AddCommGroup

/-- The Ext `p`-completion `Ext(ℤ/p^∞, B)` of an abelian group `B`, for a prime `p`: the first
Ext group, in the category of `ℤ`-modules, out of the Prüfer group `ℤ/p^∞` (the `p`-primary part
of `ℚ/ℤ`, lifted to the universe of `B`). For finitely generated `B` it is the `p`-adic
completion `B^∧_p`.
See more: Schwede, Symmetric spectra, Remark 9.12.
Catalogue: ht-def-ext-p-completion. -/
abbrev extPCompletion (p : ℕ) [Fact p.Prime] (B : Type u) [AddCommGroup B] : Type u :=
  Abelian.Ext.{u}
    (ModuleCat.of ℤ (ULift.{u} (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) p)))
    (ModuleCat.of ℤ B) 1

end AddCommGroup

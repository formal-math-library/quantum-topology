import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Quotient

universe v u

open CategoryTheory

/-- A ring `R` is (quasi-)Frobenius when a right `R`-module is projective if and only if it is
injective. Right modules over `R` are modules over `Rᵐᵒᵖ`; the test modules range over the
universe of `R`, which contains the regular module `R_R`.

See more: Schwede, Symmetric spectra, Exercise E.IV.13 (Modules over Frobenius rings), p. 412.
See more: Lenstra, Algorithms in algebraic number theory (Bull. AMS), §2.7, unnumbered.
Catalogue: ht-def-frobenius-ring. -/
class IsQuasiFrobeniusRing (R : Type u) [Ring R] : Prop where
  /-- A right `R`-module is projective if and only if it is injective. -/
  projective_iff_injective :
    ∀ M : ModuleCat.{u} Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ M ↔ Module.Injective Rᵐᵒᵖ M

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- Two morphisms `f g : M ⟶ N` of right `R`-modules are (stably) homotopic when `f - g` factors
through a projective right `R`-module.

See more: Schwede, Symmetric spectra, Exercise E.IV.13 (Modules over Frobenius rings), p. 412.
Catalogue: ht-con-stable-module-category. -/
def stableHomRel : HomRel (ModuleCat.{v} Rᵐᵒᵖ) := fun M N f g =>
  ∃ (P : ModuleCat.{v} Rᵐᵒᵖ) (_ : Module.Projective Rᵐᵒᵖ P) (a : M ⟶ P) (b : P ⟶ N),
    f - g = a ≫ b

variable {R} in
/-- A morphism `f : M ⟶ N` of right `R`-modules is a stable equivalence when there is
`g : N ⟶ M` with `f ≫ g` stably homotopic to `𝟙 M` and `g ≫ f` stably homotopic to `𝟙 N`.

See more: Schwede, Symmetric spectra, Exercise E.IV.13 (Modules over Frobenius rings), p. 412.
Catalogue: ht-con-stable-module-category. -/
def IsStableEquivalence {M N : ModuleCat.{v} Rᵐᵒᵖ} (f : M ⟶ N) : Prop :=
  ∃ g : N ⟶ M, stableHomRel R (f ≫ g) (𝟙 M) ∧ stableHomRel R (g ≫ f) (𝟙 N)

end ModuleCat

/-- The stable module category `S(Mod-R)`: its objects are the right `R`-modules and its
morphisms are the stable homotopy classes of `R`-linear maps (two maps being identified when their
difference factors through a projective module). Schwede takes `R` Frobenius, where this is the
homotopy category of the stable cofibration category of monomorphisms and stable equivalences.

See more: Schwede, Symmetric spectra, Exercise E.IV.13 (Modules over Frobenius rings), p. 412.
Catalogue: ht-con-stable-module-category. -/
def StableModuleCat (R : Type u) [Ring R] : Type _ :=
  CategoryTheory.Quotient (ModuleCat.stableHomRel.{v} R)

namespace StableModuleCat

variable (R : Type u) [Ring R]

/-- The stable module category is a category: the quotient category of `Mod-R` by stable
homotopy.

See more: Schwede, Symmetric spectra, Exercise E.IV.13 (Modules over Frobenius rings), p. 412.
Catalogue: ht-con-stable-module-category. -/
instance : Category (StableModuleCat.{v} R) :=
  inferInstanceAs (Category (CategoryTheory.Quotient (ModuleCat.stableHomRel.{v} R)))

/-- The quotient functor `Mod-R ⥤ S(Mod-R)`, the identity on objects and sending a linear map to
its stable homotopy class.

See more: Schwede, Symmetric spectra, Exercise E.IV.13 (Modules over Frobenius rings), p. 412.
Catalogue: ht-con-stable-module-category. -/
def quotient : ModuleCat.{v} Rᵐᵒᵖ ⥤ StableModuleCat.{v} R :=
  CategoryTheory.Quotient.functor (ModuleCat.stableHomRel.{v} R)

end StableModuleCat

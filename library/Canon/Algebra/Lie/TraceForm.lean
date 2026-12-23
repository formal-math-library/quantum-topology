import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Category.ModuleCat.Basic

universe u v w

section LieModuleCat

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The category `𝔤-mod` of modules over a Lie algebra `L`, realised as the category of left
modules (with carriers in `Type w`) over the universal enveloping algebra `U(L)`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, Preface §1.2,
unnumbered, p. xii.
Catalogue: rt-def-category-modules-lie-algebra. -/
abbrev LieModuleCat : Type _ :=
  ModuleCat.{w} (UniversalEnvelopingAlgebra R L)

/-- The `U(L)`-module structure on a Lie module `M`: `U(L)` acts through the algebra morphism
`U(L) → End(M)` extending `x ↦ ⁅x, ·⁆`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, Preface §1.2,
unnumbered, p. xii.
Catalogue: rt-def-category-modules-lie-algebra. -/
noncomputable abbrev LieModule.universalEnvelopingModule (M : Type w) [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] : Module (UniversalEnvelopingAlgebra R L) M :=
  Module.compHom M (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)).toRingHom

/-- A Lie module `M` regarded as an object of `𝔤-mod`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, Preface §1.2,
unnumbered, p. xii.
Catalogue: rt-def-category-modules-lie-algebra. -/
noncomputable abbrev LieModuleCat.of (M : Type w) [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] : LieModuleCat R L :=
  letI := LieModule.universalEnvelopingModule R L M
  ModuleCat.of (UniversalEnvelopingAlgebra R L) M

end LieModuleCat

namespace LieAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A *Chevalley involution* of `L` relative to a subalgebra `H` (in the source a Cartan
subalgebra `𝔥₀` of a semisimple `𝔤`): a Lie algebra automorphism `ι` with `ι ∘ ι = id` and
`ι h = -h` for `h ∈ H`. Consequently `ι` carries each root space `𝔤_α` to `𝔤_{-α}`.

See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 95,
unnumbered.
Catalogue: rt-con-chevalley-involution. -/
structure IsChevalleyInvolution (H : LieSubalgebra R L) (ι : L ≃ₗ⁅R⁆ L) : Prop where
  /-- `ι` is an involution. -/
  involutive : ∀ x, ι (ι x) = x
  /-- `ι` acts as `-1` on `H`. -/
  apply_eq_neg : ∀ h ∈ H, ι h = -h

end LieAlgebra

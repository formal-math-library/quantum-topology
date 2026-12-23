/-
The functor from extended Calabi–Yau categories to open theories.
-/
import Canon.ChainFactorization.TCFT
import Canon.Lemmas.ChainFactorization.OpenPresentation.CalabiYauModule

/-!
# From extended categories to open theories

The module of an extended category is an open theory, naturally in the category, and this keeps
quasi-isomorphisms.

## Main definitions

* `ChainFactorization.calabiYauToOpenTCFT`: the functor.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The functor that sends an extended category to its open theory. -/
@[reducible]
def calabiYauToOpenTCFT : UnitalExtendedCalabiYau.{u, u, u} K L d ⥤ OpenTCFT K d L where
  obj Φ := ⟨calabiYauModule Φ, isHSplit_calabiYauModule Φ⟩
  map f := ObjectProperty.homMk (calabiYauModuleMap f)

/-- The functor keeps quasi-isomorphisms. -/
theorem isHomotopical_calabiYauToOpenTCFT :
    (calabiYauToOpenTCFT K d L).IsHomotopical UnitalExtendedCalabiYau.quasiIso
      (theoryQuasiIso K (Open K d L)) :=
  fun _ _ _ hf _ => hf _

end ChainFactorization

end

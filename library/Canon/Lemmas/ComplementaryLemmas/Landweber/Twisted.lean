/-
The additive formal group of an invertible module is Landweber exact.
-/
import Canon.Lemmas.ComplementaryLemmas.Landweber.Additive
import Canon.Lemmas.ComplementaryLemmas.Landweber.NilpotentHom
import Mathlib.RingTheory.PicardGroup

/-!
# The additive formal group of an invertible module

An invertible module is free of rank one over the localizations at elements that generate the unit
ideal, so over a `ℚ`-algebra its additive formal group is Landweber exact.
-/

universe u

open FormalGroup

namespace ComplementaryLemmas.Landweber

/-- The formal group of an invertible module over a `ℚ`-algebra is Landweber exact. -/
theorem isLandweberExactGroup_nilpotentHomFunctor (R : Type u) [CommRing R] [Algebra ℚ R]
    (L : Type u) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    IsLandweberExactGroup (nilpotentHomFunctor (.of R) L) := by
  obtain ⟨s, hs, h⟩ := Module.Invertible.exists_finset_free_localization R L
  refine ⟨s, hs, fun f hf ↦ ⟨⟨𝔾ₐ⟩, ?_, isLandweberFlat_additive⟩⟩
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (h f hf)
  exact hasCoordinateLaw_nilpotentHomFunctor L ((IsLocalizedModule.isBaseChange (.powers f)
    (Localization.Away f) (LocalizedModule.mkLinearMap _ L)).equiv ≪≫ₗ e)

end ComplementaryLemmas.Landweber

import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Data.ZMod.Basic

namespace CategoryTheory.BimoduleBasicCanonicalAlgebraWidening

open MonoidalCategory

/-- The tensor functor `T = extendScalars : ModuleCat ℤ ⥤ ModuleCat (ZMod 4)` along the
quotient map `ℤ → ZMod 4` is a left adjoint, with right adjoint restriction of scalars.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.9, pdf p. 17.

Catalogue: rt-con-canonical-algebra-representing-tensor-functor-fusion-categor. -/
scoped instance extendScalars_isLeftAdjoint :
    (ModuleCat.extendScalars (Int.castRingHom (ZMod 4))).IsLeftAdjoint :=
  ⟨_, ⟨ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod 4))⟩⟩

/-- The canonical algebra of extension of scalars `ModuleCat ℤ ⥤ ModuleCat (ZMod 4)`, built by the
module's `Functor.canonicalAlgebra`: an algebra in `ModuleCat ℤ`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.9, pdf p. 17.
Catalogue: rt-con-canonical-algebra-representing-tensor-functor-fusion-categor. -/
noncomputable def canonicalAlgebraZMod4 : Mon (ModuleCat.{0} ℤ) :=
  (ModuleCat.extendScalars (Int.castRingHom (ZMod 4))).canonicalAlgebra

/-- The canonical algebra of extension of scalars `ModuleCat ℤ ⥤ ModuleCat (ZMod 4)` is `ZMod 4`
restricted to `ℤ`, up to isomorphism of `ℤ`-modules; the statement records only that it has four
elements.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.9, pdf p. 17.
Catalogue: rt-con-canonical-algebra-representing-tensor-functor-fusion-categor. -/
theorem card_canonicalAlgebraZMod4 : Nat.card canonicalAlgebraZMod4.X = 4 := by
  let e := ((Adjunction.ofIsLeftAdjoint (ModuleCat.extendScalars (Int.castRingHom (ZMod 4)))
    ).rightAdjointUniq (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod 4)))).app
      (𝟙_ (ModuleCat.{0} (ZMod 4)))
  refine (Nat.card_congr e.toLinearEquiv.toEquiv).trans ?_
  change Nat.card (ZMod 4) = 4
  simp

/-- The source's standing assumption fails of the target `ModuleCat (ZMod 4)`: the endomorphism
`2` of its unit object is neither zero nor invertible, whereas in a fusion category every
endomorphism of the unit is a scalar of the ground field, so every nonzero one is invertible.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.9, pdf p. 17.
Catalogue: rt-con-canonical-algebra-representing-tensor-functor-fusion-categor. -/
theorem exists_endo_tensorUnit_ne_zero_not_isIso :
    ∃ f : 𝟙_ (ModuleCat.{0} (ZMod 4)) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4)), f ≠ 0 ∧ ¬ IsIso f := by
  refine ⟨(2 : ZMod 4) • 𝟙 _, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg
      (fun g : 𝟙_ (ModuleCat.{0} (ZMod 4)) ⟶ 𝟙_ (ModuleCat.{0} (ZMod 4)) => g.hom (1 : ZMod 4)) h
    change (2 : ZMod 4) • (1 : ZMod 4) = 0 at h1
    exact absurd h1 (by decide)
  · have hinj := (ModuleCat.mono_iff_injective
      ((2 : ZMod 4) • 𝟙 (𝟙_ (ModuleCat.{0} (ZMod 4))))).1 inferInstance
    have h2 : ((2 : ZMod 4) • 𝟙 (𝟙_ (ModuleCat.{0} (ZMod 4)))).hom (2 : ZMod 4) =
        ((2 : ZMod 4) • 𝟙 (𝟙_ (ModuleCat.{0} (ZMod 4)))).hom (0 : ZMod 4) := by
      change (2 : ZMod 4) • (2 : ZMod 4) = (2 : ZMod 4) • (0 : ZMod 4)
      decide
    exact absurd (hinj h2) (show ¬ ((2 : ZMod 4) = 0) by decide)

end CategoryTheory.BimoduleBasicCanonicalAlgebraWidening

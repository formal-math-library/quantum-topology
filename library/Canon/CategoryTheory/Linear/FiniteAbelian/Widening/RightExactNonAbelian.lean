import Canon.CategoryTheory.Linear.FiniteAbelian
import Mathlib.Algebra.Category.ModuleCat.Basic

namespace CategoryTheory.RightExactNonAbelian

open CategoryTheory Limits

/-- The full subcategory of `ModuleCat ℚ` on the nonzero `ℚ`-vector spaces, with the
preadditive and `ℚ`-linear structures inherited from `ModuleCat ℚ`.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, with Warning 2.2.1,
pdf p. 38.
Catalogue: qt-def-linear-functor-right-exact-convention. -/
abbrev NonzeroSpaces : Type 1 :=
  ObjectProperty.FullSubcategory fun X : ModuleCat.{0} ℚ => Nontrivial X

/-- The identity functor of the category of nonzero `ℚ`-vector spaces is right-exact
`ℚ`-linear. The category is not degenerate: it holds `ℚ`, `ℚ²`, and every nonzero space.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, with Warning 2.2.1,
pdf p. 38.
Catalogue: qt-def-linear-functor-right-exact-convention. -/
theorem isRightExactLinear_id_nonzeroSpaces : (𝟭 NonzeroSpaces).IsRightExactLinear ℚ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The category of nonzero `ℚ`-vector spaces has no initial object: the endomorphisms of an
initial object would all agree, so its identity would be zero, which a nonzero space forbids.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, with Warning 2.2.1,
pdf p. 38.
Catalogue: qt-def-linear-functor-right-exact-convention. -/
theorem not_hasInitial_nonzeroSpaces : ¬ HasInitial NonzeroSpaces := fun _ => by
  let I : NonzeroSpaces := ⊥_ NonzeroSpaces
  have := I.property
  obtain ⟨x, hx⟩ := exists_ne (0 : I.obj)
  have h0 : (𝟙 I : I ⟶ I) = 0 := initial.hom_ext _ _
  have h1 := congrArg (fun f : I ⟶ I => ((ObjectProperty.ι _).map f).hom x) h0
  simp at h1
  exact hx h1

/-- The category of nonzero `ℚ`-vector spaces does not have finite colimits (the empty colimit,
an initial object, is missing); in particular it is not abelian, the print's standing setting.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, with Warning 2.2.1,
pdf p. 38.
Catalogue: qt-def-linear-functor-right-exact-convention. -/
theorem not_hasFiniteColimits_nonzeroSpaces : ¬ HasFiniteColimits NonzeroSpaces := fun _ =>
  not_hasInitial_nonzeroSpaces inferInstance

/-- No abelian structure exists on the category of nonzero `ℚ`-vector spaces: an abelian category
has finite colimits.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, with Warning 2.2.1,
pdf p. 38.
Catalogue: qt-def-linear-functor-right-exact-convention. -/
theorem isEmpty_abelian_nonzeroSpaces : IsEmpty (Abelian NonzeroSpaces) :=
  ⟨fun A => by
    let := A
    exact not_hasFiniteColimits_nonzeroSpaces inferInstance⟩

end CategoryTheory.RightExactNonAbelian

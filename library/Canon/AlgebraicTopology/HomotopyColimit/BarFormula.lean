import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.CategoryTheory.Localization.HomotopicalCategory
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅ v u

open CategoryTheory Limits MorphismProperty Opposite HomotopicalAlgebra

namespace SSet

/-- The simplicial `Iᵒᵖ`-diagram `i ↦ B((i↓I)ᵒᵖ)`, the nerve of the opposite of the under
category `Under i`; a map `i ⟶ i'` acts by precomposition `(i'↓I) ⥤ (i↓I)`. Dugger calls `i↓I`
the overcategory of `i`.
See more: Dugger, A primer on homotopy colimits, §9.13, unnumbered.
Catalogue: ht-not-notation-b-i-for-the-overcategory-classifying-space-diagram. -/
def underNerveDiagram (I : Type v) [Category.{v} I] : Iᵒᵖ ⥤ SSet.{v} :=
  Under.mapFunctor I ⋙ Cat.opFunctor ⋙ nerveFunctor

end SSet

namespace TopCat

/-- Dugger's `B_I`: the `Iᵒᵖ`-diagram of spaces `i ↦ B(i↓I)ᵒᵖ = |B((i↓I)ᵒᵖ)|`, the weight in the
bar formula `hocolim_I D = D ⊗_I B_I`. Dugger calls `i↓I` (Mathlib's `Under i`) the overcategory
of `i`.
See more: Dugger, A primer on homotopy colimits, §9.13, unnumbered.
Catalogue: ht-not-notation-b-i-for-the-overcategory-classifying-space-diagram. -/
noncomputable def underClassifyingDiagram (I : Type v) [Category.{v} I] :
    Iᵒᵖ ⥤ TopCat.{max v u} :=
  SSet.underNerveDiagram I ⋙ SSet.uliftFunctor.{u, v} ⋙ SSet.toTop

end TopCat

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {M : Type u₃} [Category.{v₃} M] [CategoryWithWeakEquivalences M]
  {HC : Type u₄} [Category.{v₄} HC] {HD : Type u₅} [Category.{v₅} HD]
  (LC : (C ⥤ M) ⥤ HC) (LD : (D ⥤ M) ⥤ HD)
  [LC.IsLocalization ((weakEquivalences M).functorCategory C)]
  (K : C ⥤ D)

/-- `(F', α)` is a homotopy left Kan extension along `K` at total level: `F' : Ho(M^C) ⥤ Ho(M^D)`
with `α : LC ⋙ F' ⟶ Lan_K ⋙ LD` is a total left derived functor of `Lan_K ⋙ LD` for the
objectwise weak equivalences of `M^C`; `LC` and `LD` are localizations of `M^C` and `M^D` at the
objectwise weak equivalences. Riehl's `hoLan_K := 𝕃Lan_K` is a point-set derived functor, rendered
by `IsPointSetHomotopyLeftKanExtension`. Ordinary `C`, `D`, `K`; Assumptions 9.2.5 not assumed;
`Q` and the bar formula not rendered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.11.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3 with Propositions 22.2-22.3; Malkiewich, Spectra and stable homotopy theory
(auxiliary; the standard notion is `IsPointSetHomotopyLeftKanExtension`).
Catalogue: ht-con-homotopy-kan-extension. -/
def IsHomotopyLeftKanExtension [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
    [∀ F : C ⥤ M, K.HasLeftKanExtension F] (F' : HC ⥤ HD) (α : LC ⋙ F' ⟶ K.lan ⋙ LD) : Prop :=
  F'.IsLeftDerivedFunctor α ((weakEquivalences M).functorCategory C)

/-- `(F', α)` is a homotopy right Kan extension along `K` at total level: `α : Ran_K ⋙ LD ⟶ LC ⋙ F'`
makes `F'` a total right derived functor of `Ran_K ⋙ LD`. Riehl's `hoRan_K := ℝRan_K` is a
point-set derived functor, rendered by `IsPointSetHomotopyRightKanExtension`. Ordinary `C`, `D`,
`K`; Assumptions 9.2.5 not assumed; `R` and the cobar formula not rendered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.11.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3 with Proposition 22.3; Lurie, Higher Topos Theory, arXiv:math/0608040 (auxiliary; the
standard notion is `IsPointSetHomotopyRightKanExtension`).
Catalogue: ht-con-homotopy-kan-extension. -/
def IsHomotopyRightKanExtension [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
    [∀ F : C ⥤ M, K.HasRightKanExtension F] (F' : HC ⥤ HD) (α : K.ran ⋙ LD ⟶ LC ⋙ F') : Prop :=
  F'.IsRightDerivedFunctor α ((weakEquivalences M).functorCategory C)

/-- Point-set homotopy left Kan extension along `K` (Riehl's `hoLan_K F := 𝕃Lan_K F`): a functor
`LF : M^C ⥤ M^D` with `l : LF ⟶ Lan_K` is a left derived functor of `Lan_K` in the sense of
Definition 2.1.19. `LF` is homotopical (it sends objectwise weak equivalences of `M^C` to
objectwise weak equivalences of `M^D`), and the functor `Ho(M^C) ⥤ Ho(M^D)` induced by
`LF ⋙ LD`, with `fac ≫ LD l`, is a total left derived functor of `Lan_K ⋙ LD`
(`IsHomotopyLeftKanExtension`). Ordinary `C`, `D`, `K` (`V = Set`); Assumptions 9.2.5 not
assumed; `Q` and the bar formula `B(D(K-,-), C, QF)` not rendered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.11.
See more: Malkiewich, Spectra and stable homotopy theory; Riehl, Homotopical categories,
arXiv:1904.00886.
Catalogue: ht-con-homotopy-kan-extension. -/
def IsPointSetHomotopyLeftKanExtension
    [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
    [∀ F : C ⥤ M, K.HasLeftKanExtension F] (LF : (C ⥤ M) ⥤ (D ⥤ M)) (l : LF ⟶ K.lan) : Prop :=
  ∃ h : (weakEquivalences M).functorCategory C ≤
      ((weakEquivalences M).functorCategory D).inverseImage LF,
    IsHomotopyLeftKanExtension LC LD K
      (Localization.lift (LF ⋙ LD) (fun _ _ _ hf ↦ Localization.inverts LD _ _ (h _ hf)) LC)
      ((Localization.fac (LF ⋙ LD) (fun _ _ _ hf ↦ Localization.inverts LD _ _ (h _ hf))
        LC).hom ≫ whiskerRight l LD)

/-- Point-set homotopy right Kan extension along `K` (Riehl's `hoRan_K F := ℝRan_K F`): a functor
`RF : M^C ⥤ M^D` with `r : Ran_K ⟶ RF` is a right derived functor of `Ran_K` in the sense dual to
Definition 2.1.19. `RF` is homotopical, and the functor `Ho(M^C) ⥤ Ho(M^D)` induced by
`RF ⋙ LD`, with `LD r ≫ fac⁻¹`, is a total right derived functor of `Ran_K ⋙ LD`
(`IsHomotopyRightKanExtension`). Ordinary `C`, `D`, `K` (`V = Set`); Assumptions 9.2.5 not
assumed; `R` and the cobar formula `C(D(-,K-), C, RF)` not rendered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.11.
See more: Riehl, Homotopical categories, arXiv:1904.00886; Loregian, This is the (co)end, my only
(co)friend, arXiv:1501.02503, Definition 7.48.
Catalogue: ht-con-homotopy-kan-extension. -/
def IsPointSetHomotopyRightKanExtension
    [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
    [∀ F : C ⥤ M, K.HasRightKanExtension F] (RF : (C ⥤ M) ⥤ (D ⥤ M)) (r : K.ran ⟶ RF) : Prop :=
  ∃ h : (weakEquivalences M).functorCategory C ≤
      ((weakEquivalences M).functorCategory D).inverseImage RF,
    IsHomotopyRightKanExtension LC LD K
      (Localization.lift (RF ⋙ LD) (fun _ _ _ hf ↦ Localization.inverts LD _ _ (h _ hf)) LC)
      (whiskerRight r LD ≫
        (Localization.fac (RF ⋙ LD) (fun _ _ _ hf ↦ Localization.inverts LD _ _ (h _ hf))
          LC).inv)

/-- The homotopy left Kan extension at total level, `Ho(M^C) ⥤ Ho(M^D)`: the chosen total left
derived functor of `Lan_K ⋙ LD`, when it exists; the image on homotopy categories of Riehl's
point-set `hoLan_K = 𝕃Lan_K`. Ordinary `C`, `D`, `K`; Assumptions 9.2.5 not assumed; `Q` and the
bar formula `B(D(K-,-), C, QF)` not rendered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.11.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3 with Propositions 22.2-22.3; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-con-homotopy-kan-extension. -/
noncomputable def homotopyLeftKanExtension
    [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
    [∀ F : C ⥤ M, K.HasLeftKanExtension F]
    [(K.lan ⋙ LD).HasLeftDerivedFunctor ((weakEquivalences M).functorCategory C)] : HC ⥤ HD :=
  (K.lan ⋙ LD).totalLeftDerived LC ((weakEquivalences M).functorCategory C)

/-- The homotopy right Kan extension at total level, `Ho(M^C) ⥤ Ho(M^D)`: the chosen total right
derived functor of `Ran_K ⋙ LD`, when it exists; the image on homotopy categories of Riehl's
point-set `hoRan_K = ℝRan_K`. Ordinary `C`, `D`, `K`; Assumptions 9.2.5 not assumed; `R` and the
cobar formula `C(D(-,K-), C, RF)` not rendered.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.11.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3 with Propositions 22.2-22.3; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-con-homotopy-kan-extension. -/
noncomputable def homotopyRightKanExtension
    [LD.IsLocalization ((weakEquivalences M).functorCategory D)]
    [∀ F : C ⥤ M, K.HasRightKanExtension F]
    [(K.ran ⋙ LD).HasRightDerivedFunctor ((weakEquivalences M).functorCategory C)] : HC ⥤ HD :=
  (K.ran ⋙ LD).totalRightDerived LC ((weakEquivalences M).functorCategory C)

end CategoryTheory.Functor

import Canon.CategoryTheory.Monoidal.Fusion.Centralizer
import Canon.CategoryTheory.Monoidal.Fusion.ProjectiveCentralizer.BalancedFunctor

noncomputable section

universe w v u v₁ u₁

namespace CategoryTheory

open MonoidalCategory Limits

namespace BraidedCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The `λ`-centralizing subcategory `D_λ` of a fixed object `X`: the full subcategory of objects
`Y` whose double braiding with `X` is the scalar `λ ∈ kˣ`, `c_{Y,X} ∘ c_{X,Y} = λ · id_{X ⊗ Y}`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Lemma 3.15, statement
(construction of Dλ).
Catalogue: qt-def-centralizing-subcategory. -/
def scalarCentralizer (X : C) (c : kˣ) : ObjectProperty C :=
  fun Y => (β_ X Y).hom ≫ (β_ Y X).hom = (c : k) • 𝟙 (X ⊗ Y)

/-- `X` and `Y` *projectively centralize* each other: every simple subobject `S` of `X` and every
simple subobject `T` of `Y` have a scalar double braiding, `c_{T,S} ∘ c_{S,T} = λ · id_{S ⊗ T}` for
some `λ ∈ kˣ`. For simple `X` and `Y` this is the scalar condition on `X ⊗ Y` itself.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 3.19.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 8.22.4.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 3.18.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 8.22.3.
Catalogue: qt-def-projective-centralizer. -/
def ProjectivelyCentralizes (X Y : C) : Prop :=
  ∀ (S T : C) [Simple S] [Simple T] (i : S ⟶ X) [Mono i] (j : T ⟶ Y) [Mono j],
    ∃ c : kˣ, (β_ S T).hom ≫ (β_ T S).hom = (c : k) • 𝟙 (S ⊗ T)

/-- The projective centralizer of a full subcategory `D`: the full subcategory of objects that
projectively centralize every object of `D`; for `D = {X}`, the projective centralizer of `X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 3.19.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 8.22.4.
Catalogue: qt-def-projective-centralizer. -/
def projectiveCentralizer (D : ObjectProperty C) : ObjectProperty C :=
  fun Y => ∀ ⦃X : C⦄, D X → ProjectivelyCentralizes k X Y

end BraidedCategory

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The automorphism `α(X)` of the identity functor attached to an invertible object `X`
(`coev_X` an isomorphism): on `Y` it is `Y ≅ Y ⊗ X ⊗ X*` (by `coev_X`), then
`c_{X,Y} c_{Y,X} ⊗ id_{X*}`, then back to `Y` by the inverse of `coev_X`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §3.3.4, unnumbered
(p.28).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, p. 249, unnumbered (equation 8.95).
Catalogue: qt-con-automorphism-of-the-identity-functor-associated-to-an-invert. -/
def invertibleObjectAut (X : C) [HasRightDual X] [IsIso (η_ X Xᘁ)] : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun Y => (ρ_ Y).symm ≪≫ whiskerLeftIso Y (asIso (η_ X Xᘁ)) ≪≫ (α_ Y X Xᘁ).symm ≪≫
      whiskerRightIso (β_ Y X ≪≫ β_ X Y) Xᘁ ≪≫ α_ Y X Xᘁ ≪≫
      whiskerLeftIso Y (asIso (η_ X Xᘁ)).symm ≪≫ ρ_ Y)
    (fun {Y Y'} f => by
      have h : f ▷ X ≫ ((β_ Y' X).hom ≫ (β_ X Y').hom) =
          ((β_ Y X).hom ≫ (β_ X Y).hom) ≫ f ▷ X := by
        simp only [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
      simp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, asIso_hom, asIso_inv, Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
      simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
      rw [← whisker_exchange_assoc, rightUnitor_naturality])

end BraidedCategory

namespace MonoidalCategory.GroupGrading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C]

open scoped Classical in
/-- The projection `p_g(X) : X → X` onto the `C_g`-component of `X`: along a decomposition
`X ≅ ⊕ Yᵢ` into homogeneous objects, the identity on the summands of degree `g` and zero on the
others.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §9.9, equation (9.16).
Catalogue: qt-con-modification-of-a-symmetric-braiding-by-the-grading-sign. -/
def projection {G : Type w} [Group G] (γ : GroupGrading G C) (g : G) (X : C) : X ⟶ X :=
  @Classical.epsilon (X ⟶ X) ⟨𝟙 X⟩ fun p => ∃ (s : Finset G) (Y : s → C) (e : X ≅ ⨁ Y),
    (∀ i : s, γ.component i (Y i)) ∧
      p = e.hom ≫ biproduct.map (fun i => if (i : G) = g then 𝟙 (Y i) else 0) ≫ e.inv

/-- The modified braiding of a `ℤ/2ℤ`-graded braided category `C = C₁ ⊕ C₋₁`:
`c^mod_{X,Y} = (−1)^{mn} c_{X,Y}` for `X ∈ C_{(−1)^m}`, `Y ∈ C_{(−1)^n}`, extended additively, i.e.
`c^mod_{X,Y} = c_{X,Y} ∘ (id − 2 p₋(X) ⊗ p₋(Y))` with `p₋` the projection onto the odd part.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §9.9, equation (9.16).
Catalogue: qt-con-modification-of-a-symmetric-braiding-by-the-grading-sign. -/
def modifiedBraiding [BraidedCategory C] (γ : GroupGrading ℤˣ C) (X Y : C) : X ⊗ Y ⟶ Y ⊗ X :=
  (𝟙 (X ⊗ Y) - (2 : ℤ) • (γ.projection (-1) X ⊗ₘ γ.projection (-1) Y)) ≫ (β_ X Y).hom

end MonoidalCategory.GroupGrading

namespace MonoidalCategory

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- NSD: `C` has a non-self-dual simple object, a simple `X` not isomorphic to its dual `X*`.
See more: Rowell–Stong–Wang, On classification of modular tensor categories, Remark 5.1(5).
Catalogue: qt-not-nsd-non-self-dual-abbreviation-for-table-3. -/
def HasNonSelfDualSimple : Prop := ∃ X : C, Simple X ∧ IsEmpty (X ≅ Xᘁ)

end MonoidalCategory

end CategoryTheory

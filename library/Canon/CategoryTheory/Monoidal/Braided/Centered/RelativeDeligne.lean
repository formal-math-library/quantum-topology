import Canon.CategoryTheory.Monoidal.Braided.Centered.ModuleCategory
import Canon.CategoryTheory.Monoidal.Braided.Centered.BraidedLift
import Canon.RingTheory.Bialgebra.RepresentationCategory
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Canon.CategoryTheory.Monoidal.Fusion.Braided

universe w v u u₁ v₁

namespace CategoryTheory

open MonoidalCategory

/-- In a symmetric monoidal category every object is transparent: `β_{Y,X} ∘ β_{X,Y} = 𝟙`. So a
functor into a symmetric category, such as the fibre functor `Rep(G) → Vect`, maps into the
Müger centre, and the Müger clause of `Pr.RelativeDeligneTensorProduct` asks nothing of it.

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7; Rowell–Wang, Mathematics of topological quantum computing,
§2.4.2, p. 12.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem BraidedCategory.IsTransparent.of_symmetricCategory {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [SymmetricCategory C] (X : C) : BraidedCategory.IsTransparent X :=
  fun Y => SymmetricCategory.symmetry X Y

namespace Pr

open Limits BraidedCategory

variable {k : Type w} [CommRing k] {A C D : Pr.{w, v, u} k} [MonoidalCategory A]
  [SymmetricCategory A] [IsTensorCategory k A] [MonoidalCategory C] [BraidedCategory C]
  [IsTensorCategory k C] [MonoidalCategory D] [BraidedCategory D] [IsTensorCategory k D]

attribute [local instance] CentralAlgebraStructure.ofBraided_isRightModuleCategory
  CentralAlgebraStructure.ofBraided_isLeftModuleCategory

/-- The *relative Deligne tensor product* `D ⊠_A C` of the notation `Vect ⊗_{Rep(G)} Rep_q(G)`:
for a symmetric tensor category `A` in `Pr k` and braided functors `ω : A ⥤ D`, `F : A ⥤ C` into
braided tensor categories, each a 1-morphism of `Pr k` and each mapping into the Müger centre
(`ω a` and `F a` transparent), a relative Deligne–Kelly tensor product of `D` (a right module
over `A` through `ω`) and `C` (a left module over `A` through `F`), balanced over `A` through
the braided lifts `CentralAlgebraStructure.ofBraided`, with its tensor-category structure
(`Pr.BalancedTensorStructure`). Its object is `toBalancedTensorStructure.tensor.pt`, its
universal balanced functor `toBalancedTensorStructure.tensor.ι`.
Regime: `A`, `C`, `D` and the product in one `Pr.{w, v, u} k`, `k` any commutative ring (the
print: a field of characteristic zero, `A = Rep(G)`, `D = Vect`, `ω` the fibre functor,
`C = Rep_q(G)`, `F = Fr^*`). A structure of data; the two Müger fields are `Prop`s, so the type
is empty when `F` leaves the Müger centre (`isEmpty_of_not_isTransparent_right`). Wider
than the print: any such `A`, `ω`, `F`. The Müger clause on `ω` is not printed; it holds of
itself for a symmetric `D` such as `Vect` (`nonempty_iff_of_symmetricCategory`).
Not claimed: existence of the product; uniqueness up to equivalence; the braiding or ribbon
structure on it; the print's instance (which needs `Rep_q(G)` with Lusztig's braiding, pinned by
GJS p. 18, `σ = q^{-(µ,ν)} Θ`, and `Fr^*` braided).
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, Theorem 3.2, pdf p. 18; §1.4, pdf p. 7.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26,
pdf p. 26; Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
structure RelativeDeligneTensorProduct (ω : A ⥤ D) [ω.Braided] [ω.Additive] [ω.Linear k]
    [PreservesColimitsOfSize.{v, v} ω] (F : A ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{v, v} F] where
  /-- The functor `ω` maps into the Müger centre of `D` (not printed: the print states the
  condition for `Fr^*` alone; for a symmetric `D` such as `Vect` it holds of itself).
  See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and
  multiplicative quiver varieties, §1.4, pdf p. 7.
  Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
  isTransparent_left (a : A) : IsTransparent (ω.obj a)
  /-- The functor `F` maps into the Müger centre of `C` (the print's condition on `Fr^*`).
  See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and
  multiplicative quiver varieties, §1.4, pdf p. 7.
  Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
  isTransparent_right (a : A) : IsTransparent (F.obj a)
  /-- The relative tensor product `D ⊠_A C` with its tensor structure.
  See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26,
  pdf p. 26; Definition-Proposition 3.6, pdf p. 37.
  Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
  toBalancedTensorStructure :
    BalancedTensorStructure (CentralAlgebraStructure.ofBraided ω).functor
      (CentralAlgebraStructure.ofBraided F).functor

namespace RelativeDeligneTensorProduct

variable {ω : A ⥤ D} [ω.Braided] [ω.Additive] [ω.Linear k] [PreservesColimitsOfSize.{v, v} ω]
  {F : A ⥤ C} [F.Braided] [F.Additive] [F.Linear k] [PreservesColimitsOfSize.{v, v} F]

/-- The relative product exists exactly when both functors map into the Müger centre and a
balanced tensor structure exists over their braided lifts.

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7; Theorem 3.2, pdf p. 18.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem nonempty_iff :
    Nonempty (RelativeDeligneTensorProduct ω F) ↔
      (∀ a, IsTransparent (ω.obj a)) ∧ (∀ a, IsTransparent (F.obj a)) ∧
        Nonempty (BalancedTensorStructure (CentralAlgebraStructure.ofBraided ω).functor
          (CentralAlgebraStructure.ofBraided F).functor) :=
  ⟨fun ⟨P⟩ => ⟨P.isTransparent_left, P.isTransparent_right, ⟨P.toBalancedTensorStructure⟩⟩,
    fun ⟨hω, hF, ⟨B⟩⟩ => ⟨⟨hω, hF, B⟩⟩⟩

/-- If some `F a` is not transparent (`F` leaves the Müger centre), there is no relative
product: the print forms `Vect ⊗_{Rep(G)} Rep_q(G)` for a functor into the Müger centre.

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem isEmpty_of_not_isTransparent_right (a : A) (h : ¬ IsTransparent (F.obj a)) :
    IsEmpty (RelativeDeligneTensorProduct ω F) :=
  ⟨fun P => h (P.isTransparent_right a)⟩

/-- GJS p. 7, for a product `P`: the braiding `σ_{F a, c}` and the inverse braiding
`σ_{c, F a}⁻¹` coincide.

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem braiding_hom_eq_inv_right (P : RelativeDeligneTensorProduct ω F) (a : A) (c : C) :
    (β_ (F.obj a) c).hom = (β_ c (F.obj a)).inv := by
  simpa using congrArg (· ≫ (β_ c (F.obj a)).inv) (P.isTransparent_right a c)

/-- For a product `P`, the half-braiding of the central structure on `C`, `β_{F a, c}`, equals
`β_{c, F a}⁻¹`.

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7; Brochier–Jordan–Snyder, On dualizability of braided tensor
categories, Conventions (a) after Definition-Proposition 3.2, pdf p. 35.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem ofBraided_halfBraiding_eq_inv (P : RelativeDeligneTensorProduct ω F) (a : A) (c : C) :
    (((CentralAlgebraStructure.ofBraided F).functor.obj a).2.β c).hom =
      (β_ c (F.obj a)).inv :=
  P.braiding_hom_eq_inv_right a c

end RelativeDeligneTensorProduct

section Symmetric

variable {A C D : Pr.{w, v, u} k} [MonoidalCategory A] [SymmetricCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [BraidedCategory C] [IsTensorCategory k C]
  [MonoidalCategory D] [SymmetricCategory D] [IsTensorCategory k D]
  {ω : A ⥤ D} [ω.Braided] [ω.Additive] [ω.Linear k] [PreservesColimitsOfSize.{v, v} ω]
  {F : A ⥤ C} [F.Braided] [F.Additive] [F.Linear k] [PreservesColimitsOfSize.{v, v} F]

/-- For a symmetric `D` (the print's `Vect`), the relative product exists exactly when `F` maps
into the Müger centre (the print's condition on `Fr^*`) and a balanced tensor structure exists:
the Müger clause on `ω` asks nothing more in the print's regime.

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7; Theorem 3.2, pdf p. 18.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem RelativeDeligneTensorProduct.nonempty_iff_of_symmetricCategory :
    Nonempty (RelativeDeligneTensorProduct ω F) ↔
      (∀ a, IsTransparent (F.obj a)) ∧
        Nonempty (BalancedTensorStructure (CentralAlgebraStructure.ofBraided ω).functor
          (CentralAlgebraStructure.ofBraided F).functor) :=
  RelativeDeligneTensorProduct.nonempty_iff.trans
    ⟨fun h => h.2, fun h => ⟨fun a => IsTransparent.of_symmetricCategory (ω.obj a), h⟩⟩

end Symmetric

end Pr

end CategoryTheory

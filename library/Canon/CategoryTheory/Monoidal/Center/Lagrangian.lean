import Canon.CategoryTheory.Monoidal.Fusion.Centralizer
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Dual
import Canon.CategoryTheory.Monoidal.Fusion.Pointed
import Canon.CategoryTheory.Monoidal.Braided.AbelianCohomology
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RepresentationTheory.FDRep

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

attribute [local instance] endofunctorMonoidalCategory

variable (k : Type w) [CommRing k] (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M]
  (C : Type u₂) [Category.{v₂} C] [Preadditive C] [Linear k C]

/-- An *action* of a monoidal category `M` on a `k`-linear category `C`: a monoidal functor
`F : M ⥤ End(C)` into the `k`-linear endofunctors of `C`, with `End(C)` monoidal under
composition, `(F ⊗ G)(X) = F(G(X))` (Mathlib's `(C ⥤ C)ᴹᵒᵖ`); `V ⊗ X` denotes `F(V)(X)`.
More general than the source: `k` is any commutative ring and `C` only preadditive; DGNO's
k-linear category is additive (§1.1, p. 2).
The definition is given in DGNO §4.1.1, p. 33. The order of composition is the one of p. 33,
where the tensor product of `End(C)` is composition of functors: `F(V ⊗ W) ≅ F(W) ⋙ F(V)`,
that is `(V ⊗ W) ⊗ X ≅ V ⊗ (W ⊗ X)` (`EndofunctorAction.actTensorIso`, `actTensorIso_app`).
p. 34's `F_g ∘ F_h ≃ F_gh` confirms this order. Actions are the monoidal functors into the full
monoidal subcategory of `(C ⥤ C)ᴹᵒᵖ` on the additive `k`-linear endofunctors, Mathlib's
`F ⊗ G = F ⋙ G` reversed to the composition of the source by `ᴹᵒᵖ`
(`EndofunctorAction.equivMonoidalFunctor`, by `ObjectProperty.lift` and `ι`).
The further property `EndofunctorAction.IsLinear` is not part of this structure.

See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.1.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
structure EndofunctorAction where
  /-- The monoidal functor `F : M ⥤ End(C)`. -/
  toFunctor : M ⥤ (C ⥤ C)ᴹᵒᵖ
  /-- `F` is a monoidal functor. -/
  [monoidal : toFunctor.Monoidal]
  /-- Each `F(V) = V ⊗ -` is additive. -/
  additive (V : M) : (toFunctor.obj V).unmop.Additive
  /-- Each `F(V) = V ⊗ -` is `k`-linear (so `F` lands in the `k`-linear endofunctors). -/
  linear (V : M) : letI := additive V; (toFunctor.obj V).unmop.Linear k

attribute [instance] EndofunctorAction.monoidal EndofunctorAction.additive EndofunctorAction.linear

variable {k M C}

/-- The endofunctor `V ⊗ - = F(V)` of an action; `V ⊗ X` is `(A.act V).obj X`.
It is the image of `V` under the functor of the action, read back in `C ⥤ C` via `unmop`.
Here it is defined for every action, not only k-linear ones, and `k` is any
commutative ring: statements that need a k-linear action carry `EndofunctorAction.IsLinear`, and
statements that need `k` an algebraically closed field of characteristic 0 carry that themselves.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.1.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
abbrev EndofunctorAction.act (A : EndofunctorAction k M C) (V : M) : C ⥤ C :=
  (A.toFunctor.obj V).unmop

/-- `M` acts `k`-linearly: `M` is `k`-linear and `F : M ⥤ End(C)` is `k`-linear on morphisms,
stated componentwise: `F(a • f + g)_X = a • F(f)_X + F(g)_X`. That the tensor product of `M` is
`k`-linear in each variable (`MonoidalPreadditive M`, `MonoidalLinear k M`), part of DGNO's
⸤`k`-linear monoidal category⸥, is not carried here: a user that needs it carries it, and `k` a
field.
`k` is any commutative ring; DGNO's `k` is an algebraically closed field of characteristic 0.
Its identification with additivity and `k`-linearity of `F : M ⥤ (C ⥤ C)ᴹᵒᵖ`, for the pointwise
structure on `(C ⥤ C)ᴹᵒᵖ`, is `EndofunctorAction.isLinear_iff_additive_linear`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.1.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
def EndofunctorAction.IsLinear [Preadditive M] [Linear k M] (A : EndofunctorAction k M C) : Prop :=
  ∀ {V W : M} (a : k) (f g : V ⟶ W) (X : C), (A.toFunctor.map (a • f + g)).unmop.app X =
    a • (A.toFunctor.map f).unmop.app X + (A.toFunctor.map g).unmop.app X

/-- The action `V ⊙ₗ X = F(V)(X)` (Mathlib's `MonoidalLeftAction`) of an `EndofunctorAction`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.1.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
abbrev EndofunctorAction.toMonoidalLeftAction (A : EndofunctorAction k M C) :
    MonoidalLeftAction M C := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop A.toFunctor

end MonoidalCategory

variable (k : Type w) [CommRing k] (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M]
  (A₁ : Type u₂) [Category.{v₂} A₁] [Preadditive A₁] [Linear k A₁]
  (A₂ : Type u₃) [Category.{v₃} A₂] [Preadditive A₂] [Linear k A₂]

/-- A *module functor* `A₁ → A₂` between categories with an action of `M`: a `k`-linear functor
`F` with isomorphisms `f_{V,X} : F(V ⊗ X) ≅ V ⊗ F(X)`, natural in `V` and `X`, compatible with the
associativity constraint and, in the code, the unit constraint: a `ModuleFunctor` (Mathlib's
`Functor.LeftLinear`, whose `μₗ` is `f⁻¹`) whose functor is `k`-linear. The unit clause is
derived from the associativity law together with naturality and the invertibility of `f`
(`PrintedModuleFunctor.unitality`). The type is kept wide:
the actions are any `MonoidalLeftAction` (an `EndofunctorAction` gives one by
`EndofunctorAction.toMonoidalLeftAction`); each `V ⊗ -` need not be k-linear or additive; k is
any commutative ring; `A₁` and `A₂` are `Preadditive` and `k`-linear, and no biproducts are
asked.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.1.1, unnumbered.
Catalogue: qt-def-module-functor. -/
structure LinearModuleFunctor [MonoidalLeftAction M A₁] [MonoidalLeftAction M A₂] extends
    ModuleFunctor M A₁ A₂ where
  /-- The functor `F` is additive. -/
  [additive : toFunctor.Additive]
  /-- The functor `F` is `k`-linear. -/
  [linear : toFunctor.Linear k]

attribute [instance] LinearModuleFunctor.additive LinearModuleFunctor.linear

/-- A *central functor* from a braided category `B` to a monoidal category `C`: a braided functor
`B ⥤ Z(C)`, `Z(C)` with the braiding of DGNO (`reverseBraiding` on Mathlib's `Center C`).
Convention: DGNO's braiding of `Z(C)` is the reverse of Mathlib's; for symmetric `B` both agree.
Orientation: DGNO's object `(Z, c_{-,Z})`, `c_{U,Z} : U ⊗ Z → Z ⊗ U`, is `(Z, β)` in `Center C`
with `β_U = c_{U,Z}⁻¹`; the braiding `Y ⊗ Z → Z ⊗ Y` used here is `c_{Y,Z}`, the inverse of the
half-braiding of `Z` at `Y`. It differs from Mathlib's default braiding on `Center C` (the
half-braiding of `Y` at `Z`). DGNO §2.10 (p. 17) fixes the braiding of the centre in this way;
this decides for `reverseBraiding` against Mathlib's default
(`CentralFunctorSanity.not_exists_toFunctor_eq_ofBraided`); for a symmetric `B`, the case of a
tensor category over a symmetric category, both braidings of the centre give the same notion
(`CentralFunctorSanity.exists_mk_iff_of_symmetric`).
Wider than the print: `B` and `C` are any braided monoidal and any monoidal category, with no
linear structure, where DGNO's are tensor categories over a field `k` and their tensor functors
are `k`-linear. Between `k`-linear categories linearity is a further property of the functor to
the centre, or of the functor `B ⥤ C` under it, which is the same
(`CentralFunctorSanity.additive_linear_iff_forget`); a statement about DGNO's notion asks for it.
The embedding of a braided category in its centre has it
(`CentralFunctorSanity.embedding_map_smul_add`), the functor constant at the unit object has not
(`CentralFunctorSanity.not_additive_constUnit`).
BJS's σ : F(X) ⊗ Y → Y ⊗ F(X) runs as Mathlib's β, opposite to both half-braidings of
Prop. 2.36 (β_{−,x}, β⁻¹_{x,−}); (a) prints no compatibility.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.15.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Conventions (a),
  p. 35.
Catalogue: qt-def-central-functor. -/
structure CentralFunctor (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
    (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C] where
  /-- The functor `B ⥤ Z(C)`, braided for DGNO's braiding on `Z(C)`. -/
  toFunctor : B ⥤ Center C
  /-- The functor is braided for DGNO's braiding `reverseBraiding (Center C)` on `Z(C)`. -/
  braided : letI : BraidedCategory (Center C) := reverseBraiding (Center C); toFunctor.Braided

namespace ObjectProperty

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

/-- A *Lagrangian subcategory* `E ⊂ D`: a Tannakian subcategory (a tensor subcategory that is
`IsTannakian`, i.e. braided `k`-linearly equivalent to `Rep(G)`, `G` a finite group) equal to its
centralizer `E′`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.57.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 9.13.4.
Catalogue: qt-def-lagrangian-subcategory. -/
structure IsLagrangian (E : ObjectProperty D) : Prop where
  /-- `E` is a tensor subcategory: it contains `𝟙` and is closed under `⊗`. -/
  isMonoidal : E.IsMonoidal
  /-- `E` is Tannakian: braided `k`-linearly equivalent to `Rep(G)` for a finite group `G`. -/
  isTannakian : letI := isMonoidal; IsTannakian k E.FullSubcategory
  /-- `E′ = E`: `E` equals its centralizer in `D`. -/
  centralizer_eq : BraidedCategory.centralizer E = E

end ObjectProperty

end CategoryTheory

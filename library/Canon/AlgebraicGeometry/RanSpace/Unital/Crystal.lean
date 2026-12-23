import Canon.AlgebraicGeometry.RanSpace.Crystal
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

variable {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂})
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]

/-- A *unital crystal of categories* `C^{loc,untl}` over the categorical prestack `Y` (over
`Y = Ran^untl`, a crystal of categories over `Ran` with a unital structure): categories `C(S, y)`
over `∫Y` with `D-mod(S)`-actions and `D`-linear transitions; an arrow `x₁ ⊆ x₂` of `Y(S)` acts
by the insertion of the unit `ins.unit_{x₁⊆x₂} : C(S, x₁) → C(S, x₂)` (`UnitalCrystal.insUnit`),
which need not be invertible. Higher coherences and base change are not recorded.
See more: GLC II (Kac–Moody localization and the FLE), §11.0.2, unnumbered, p. 118.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
structure UnitalCrystal (Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}) where
  /-- `(S, y) ↦ C(S, y)`; an arrow of `Y(S)` goes to `ins.unit`. -/
  cat : Grothendieck Y ⥤ Cat.{v₂, u₂}
  /-- The `D-mod(S)`-module structure of `C(S, y)`: a monoidal left action of `D-mod(S)`. -/
  act (i : Grothendieck Y) : MonoidalLeftAction (D.obj i.base) (cat.obj i)
  /-- `C(φ)(M · c) ≅ φ^! M · C(φ)(c)`. -/
  actMap {i j : Grothendieck Y} (φ : i ⟶ j) :
    (D.map φ.base).toFunctor.prod (cat.map φ).toFunctor ⋙ leftActionFunctor (act j) ≅
      leftActionFunctor (act i) ⋙ (cat.map φ).toFunctor

namespace UnitalCrystal

variable {D} {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (C : UnitalCrystal D Y)

/-- The insertion of the unit `ins.unit_{x₁⊆x₂} : C(S, x₁) → C(S, x₂)` along an arrow
`α : x₁ → x₂` of `Y(S)` (for `Y = Ran^untl`, `x₁ ⊆ x₂`), the transition of `C` along `α`.
See more: GLC II (Kac–Moody localization and the FLE), §11.0.2, unnumbered, p. 118.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
def insUnit {S : 𝒜ᵒᵖ} {x₁ x₂ : Y.obj S} (α : x₁ ⟶ x₂) :
    C.cat.obj ⟨S, x₁⟩ ⥤ C.cat.obj ⟨S, x₂⟩ :=
  (C.cat.map ((Grothendieck.ι Y S).map α)).toFunctor

/-- The unital crystal underlying a crystal of categories `CrystalOfCategories`, which has
base change and coherence in addition.
See more: GLC II (Kac–Moody localization and the FLE), §11.0.2, unnumbered, p. 118.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
def ofCrystal [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]
    (C : CrystalOfCategories D Y) : UnitalCrystal D Y :=
  ⟨C.cat, C.act, C.actMap⟩

variable (D Y) in
/-- The unit crystal `D-mod_Y`, `C(S, y) = D-mod(S)`, every `ins.unit_α` the identity.
See more: GLC II (Kac–Moody localization and the FLE), §H.1.1, p. 415.
Catalogue: rt-def-lax-sections-crystal-categories-unital-ran-space. -/
abbrev unit [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal] : UnitalCrystal D Y where
  cat := Grothendieck.forget Y ⋙ D
  act i := selfLeftAction (D.obj i.base)
  actMap φ := ComplementaryLemmas.ModuleAction.unitLineator (D.map φ.base).toFunctor

/-- The category of *lax sections* of the crystal `C` over `Y`: an object is a family of
`c_{S,y} ∈ C(S, y)` with a map `ins.unit_α(c_{S,x₁}) → c_{S,x₂}` for every arrow `α` of `Y(S)` and
isomorphisms along pullbacks. For the unit crystal it is `D-mod(Y)`.
See more: GLC II (Kac–Moody localization and the FLE), §H.1.1, p. 415.
Catalogue: rt-def-lax-sections-crystal-categories-unital-ran-space. -/
abbrev LaxSections : Type _ := LaxGlobalSections C.cat

/-- The *standing right-adjoint assumption*: for every test affine `S` and every arrow
`α : x₁ → x₂` of `Y(S)`, `ins.unit_α : C(S, x₁) → C(S, x₂)` has a continuous (filtered
colimit preserving) right adjoint.
See more: GLC II (Kac–Moody localization and the FLE), §H.1.4, p. 416.
Catalogue: rt-def-standing-right-adjoint-assumption-crystal-categories-ran-unt. -/
def RightAdjointAssumption : Prop :=
  ∀ ⦃S : 𝒜ᵒᵖ⦄ ⦃x₁ x₂ : Y.obj S⦄ (α : x₁ ⟶ x₂),
    ∃ R : C.cat.obj ⟨S, x₂⟩ ⥤ C.cat.obj ⟨S, x₁⟩,
      Nonempty (C.insUnit α ⊣ R) ∧ PreservesFilteredColimits R

/-- The property of a lax section `c` of being *independent*: for every arrow `α : x₁ → x₂` of
`Y(S)`, the adjunction map `c_{S,x₁} → ins.unit_α^R(c_{S,x₂})`, transpose of the structure map
`ins.unit_α(c_{S,x₁}) → c_{S,x₂}`, is an isomorphism (for any right adjoint of `ins.unit_α`).
Defined under the standing assumption `_hC`.
See more: GLC II (Kac–Moody localization and the FLE), §H.1.6-H.1.7, p. 417.
Catalogue: rt-def-independent-category-crystal-categories-ran-untl. -/
def independent (_hC : C.RightAdjointAssumption) : ObjectProperty C.LaxSections :=
  fun c => ∀ ⦃S : 𝒜ᵒᵖ⦄ ⦃x₁ x₂ : Y.obj S⦄ (α : x₁ ⟶ x₂)
    (R : C.cat.obj ⟨S, x₂⟩ ⥤ C.cat.obj ⟨S, x₁⟩) (adj : C.insUnit α ⊣ R),
    IsIso (adj.homEquiv _ _ (c.obj.map ((Grothendieck.ι Y S).map α)))

/-- The *independent category* of the crystal `C`: the full subcategory of the independent lax
sections.
See more: GLC II (Kac–Moody localization and the FLE), §H.1.6-H.1.7, p. 417.
Catalogue: rt-def-independent-category-crystal-categories-ran-untl. -/
abbrev IndependentCategory (hC : C.RightAdjointAssumption) : Type _ :=
  (C.independent hC).FullSubcategory

end UnitalCrystal

namespace Ran

/-- The points of `Ran(Σ)`, the non-empty finite subsets of `Σ`
(`Prestack.nonemptyFiniteSubsets.obj Σ`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §D.4.2, unnumbered, p. 427.
Catalogue: rt-def-independent-opens. -/
abbrev Points (M : Type u) : Type u := Prestack.nonemptyFiniteSubsets.obj M

variable {M : Type u}

/-- The *support* of `U ⊆ Ran(Σ)`: the union `⋃_{x ∈ U} x ⊆ Σ` of the finite subsets in `U`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §D.4.2, unnumbered, p. 427.
Catalogue: rt-def-independent-opens. -/
def support (U : Set (Points M)) : Set M := ⋃ x ∈ U, x.1

/-- `U, V ⊆ Ran(Σ)` are *independent* if their supports are disjoint.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §D.4.2, unnumbered, p. 427.
Catalogue: rt-def-independent-opens. -/
def Independent (U V : Set (Points M)) : Prop := Disjoint (support U) (support V)

/-- The union map `U × V → Ran(Σ)`, `(x, y) ↦ x ∪ y`; for independent `U, V` it identifies
`U × V` with `U ⋆ V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §D.4.2, unnumbered, p. 427.
Catalogue: rt-def-independent-opens. -/
def starMap (U V : Set (Points M)) : U × V → Points M :=
  fun p => ⟨p.1.1.1 ∪ p.2.1.1, p.1.1.2.1.union p.2.1.2.1, p.1.1.2.2.inl⟩

/-- `U ⋆ V ⊆ Ran(Σ)`, the image of the union map `U × V → Ran(Σ)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §D.4.2, unnumbered, p. 427.
Catalogue: rt-def-independent-opens. -/
def star (U V : Set (Points M)) : Set (Points M) := Set.range (starMap U V)

end Ran

end AlgebraicGeometry

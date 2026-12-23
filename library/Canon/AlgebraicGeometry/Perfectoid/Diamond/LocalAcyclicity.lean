import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.SheafTheory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

universe w u v u₂ v₂

open CategoryTheory Opposite Limits MonoidalCategory

namespace CategoryTheory.Functor

open Limits.CategoricalPullback

variable {C : Type u} [Category.{v} C]

/-- A functor `F : 𝒞 ⥤ 𝒟` acts on isomorphisms: `(a, b, φ : a ≅ b) ↦ (F a, F b, F φ)`, on the
categories `𝟭 ⊡ 𝟭` of isomorphisms (objects `(a, b, a ≅ b)`, morphisms commuting squares).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
@[simps]
def isoCatMap {𝒞 𝒟 : Type v} [Category.{v} 𝒞] [Category.{v} 𝒟] (F : 𝒞 ⥤ 𝒟) :
    (𝟭 𝒞) ⊡ (𝟭 𝒞) ⥤ (𝟭 𝒟) ⊡ (𝟭 𝒟) where
  obj x := ⟨F.obj x.fst, F.obj x.snd, F.mapIso x.iso⟩
  map φ := ⟨F.map φ.fst, F.map φ.snd, by
    simpa only [Functor.id_map, Functor.id_obj, Functor.mapIso_hom, ← F.map_comp] using
      congrArg F.map φ.w⟩

/-- The presheaf of categories of isomorphisms of `S`: over `T`, the triples `(a, b, φ : a ≅ b)` in
`S(T)` with the commuting squares as morphisms (Mathlib's categorical pullback `𝟭 ⊡ 𝟭`). The
`Cat`-valued analogue of `S.isos`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
def isosCat (S : Cᵒᵖ ⥤ Cat.{v, v}) : Cᵒᵖ ⥤ Cat.{v, v} where
  obj T := Cat.of ((𝟭 (S.obj T)) ⊡ (𝟭 (S.obj T)))
  map h := (isoCatMap (S.map h).toFunctor).toCatHom
  map_id T := by
    rw [S.map_id]
    rfl
  map_comp h h' := by
    rw [S.map_comp]
    rfl

/-- Source and target `(a, b, φ) ↦ (a, b)` of the isomorphisms of `S`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
noncomputable def isosCatEnds (S : Cᵒᵖ ⥤ Cat.{v, v}) : S.isosCat ⟶ S ⨯ S :=
  prod.lift { app _ := (π₁ _ _).toCatHom } { app _ := (π₂ _ _).toCatHom }

/-- The 2-fibre product `X ×_S Y` of `f : X → S` and `g : Y → S`: over `T`, the triples
`(x, y, α : f x ≅ g y)`, a morphism `(x, y, α) → (x', y', α')` being `(φ : x → x', ψ : y → y')`
with `α' ∘ f φ = g ψ ∘ α`. It is the pullback of `(f, g) : X × Y → S × S` along the ends of the
isomorphisms of `S`, as `Functor.fiber` is. For `S` discrete (a diamond) it is the strict pullback;
for a stack it is not (for `f = g : * → [*/G]` it is `G`, the strict pullback a point).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
noncomputable abbrev fiberProduct {X Y S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (g : Y ⟶ S) :
    Cᵒᵖ ⥤ Cat.{v, v} :=
  pullback S.isosCatEnds (prod.map f g)

/-- The projection `X ×_S Y → X` of the 2-fibre product.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
noncomputable def fiberProductFst {X Y S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (g : Y ⟶ S) :
    fiberProduct f g ⟶ X :=
  pullback.snd _ _ ≫ prod.fst

/-- The projection `X ×_S Y → Y` of the 2-fibre product.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.1.
Catalogue: nt-def-universally-locally-acyclic-ula-complex. -/
noncomputable def fiberProductSnd {X Y S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (g : Y ⟶ S) :
    fiberProduct f g ⟶ Y :=
  pullback.snd _ _ ≫ prod.snd

end CategoryTheory.Functor

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

/-- The relative Verdier dual `D_{X/S}(A) = RHom_Λ(A, Rf^!Λ)`, contravariant in `A`, where
`Rf^!` is the right adjoint of the given `Rf_! : D(X) → D(S)`. `RHom_Λ` is the internal hom of
`D(X)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 119, prose
(§IV.2.3.1).
Catalogue: nt-def-relative-verdier-duality. -/
noncomputable def relativeVerdierDual {X S : Cᵒᵖ ⥤ Cat.{v, v}} [MonoidalCategory (D X)]
    [MonoidalClosed (D X)] [MonoidalCategory (D S)] (lowerShriek : D X ⥤ D S)
    [lowerShriek.IsLeftAdjoint] : (D X)ᵒᵖ ⥤ D X :=
  MonoidalClosed.internalHom.flip.obj (lowerShriek.rightAdjoint.obj (𝟙_ (D S)))

end AlgebraicGeometry.Perfectoid.PerfdData

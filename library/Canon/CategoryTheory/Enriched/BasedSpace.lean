import Canon.AlgebraicTopology.SimplicialCategory.Diagrams
import Canon.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Enriched.Basic

universe w u u₁ u₂

open CategoryTheory MonoidalCategory Simplicial

namespace CategoryTheory

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

/-- An *enriched functor* `Y : J → V` from a `V`-category `J` to the base: an object `Y(a)` of `V`
for every object `a`, and action maps `Y(a) ⊗ J(a, b) → Y(b)`, so that identities act as identities
and a composite acts as the two actions in turn. For `V` the based spaces these are based continuous
maps `Y(a) ∧ J(a, b) → Y(b)`.

See more: schwede-symmetric-spectra p.171
Convention: any monoidal category `V` takes the place of based spaces with the smash product, and the action is from the right. -/
structure EnrichedDiagram (J : Type u₁) [EnrichedCategory V J] where
  /-- The value `Y(a)`. -/
  obj : J → V
  /-- The action `Y(a) ⊗ J(a, b) → Y(b)`. -/
  act (a b : J) : obj a ⊗ (a ⟶[V] b) ⟶ obj b
  /-- `Id_a` acts as the identity. -/
  act_id (a : J) : obj a ◁ eId V a ≫ act a a = (ρ_ (obj a)).hom
  /-- Acting by a composite is acting twice. -/
  act_comp (a b c : J) : obj a ◁ eComp V a b c ≫ act a c =
    (α_ (obj a) _ _).inv ≫ act a b ▷ (b ⟶[V] c) ≫ act b c

namespace EnrichedDiagram

variable {V} {J : Type u₁} [EnrichedCategory V J]

/-- A *morphism* `f : Y → Z` of enriched functors: maps `f(a) : Y(a) → Z(a)` in `V` for which
`act ≫ f(b) = (f(a) ⊗ id) ≫ act` on every `Y(a) ⊗ J(a, b)`.

See more: schwede-symmetric-spectra p.171 -/
@[ext] structure Hom (Y Z : EnrichedDiagram V J) where
  /-- The component `f(a) : Y(a) → Z(a)`. -/
  app (a : J) : Y.obj a ⟶ Z.obj a
  /-- Compatibility with the actions. -/
  comm (a b : J) : Y.act a b ≫ app b = app a ▷ (a ⟶[V] b) ≫ Z.act a b

/-- A composite of morphisms is compatible with the actions. -/
theorem Hom.comm_comp {Y Z W : EnrichedDiagram V J} (f : Hom Y Z) (g : Hom Z W) (a b : J) :
    Y.act a b ≫ f.app b ≫ g.app b = (f.app a ≫ g.app a) ▷ (a ⟶[V] b) ≫ W.act a b := by
  simp only [reassoc_of% f.comm, g.comm, comp_whiskerRight, Category.assoc]

/-- The category of enriched functors `J → V` and their morphisms. -/
instance : Category (EnrichedDiagram V J) where
  Hom := Hom
  id Y :=
    { app _ := 𝟙 _
      comm _ _ := by simp only [Category.comp_id, id_whiskerRight, Category.id_comp] }
  comp f g :=
    { app a := f.app a ≫ g.app a
      comm a b := Hom.comm_comp f g a b }

/-- Components of the identity.
See more: Schwede, Symmetric spectra, Definition 7.40.
Catalogue: ht-def-enriched-functor-5. -/
@[simp] lemma id_app (Y : EnrichedDiagram V J) (a : J) : Hom.app (𝟙 Y) a = 𝟙 _ := rfl
/-- Components of a composite.
See more: Schwede, Symmetric spectra, Definition 7.40.
Catalogue: ht-def-enriched-functor-5. -/
@[simp] lemma comp_app {Y Z W : EnrichedDiagram V J} (f : Y ⟶ Z) (g : Z ⟶ W) (a : J) :
    Hom.app (f ≫ g) a = Hom.app f a ≫ Hom.app g a := rfl
/-- Morphisms are determined by components.
See more: Schwede, Symmetric spectra, Definition 7.40.
Catalogue: ht-def-enriched-functor-5. -/
@[ext] lemma hom_ext {Y Z : EnrichedDiagram V J} {f g : Y ⟶ Z}
    (h : ∀ a, Hom.app f a = Hom.app g a) : f = g :=
  Hom.ext (funext h)

variable {J' : Type u₂} [EnrichedCategory V J']

/-- A morphism stays compatible with the actions after restriction along `α`. -/
theorem Hom.comm_restriction (α : EnrichedFunctor V J J') {Y Z : EnrichedDiagram V J'}
    (f : Y ⟶ Z) (i i' : J) :
    (Y.obj (α.obj i) ◁ α.map i i' ≫ Y.act _ _) ≫ Hom.app f (α.obj i') =
      Hom.app f (α.obj i) ▷ (i ⟶[V] i') ≫ Z.obj (α.obj i) ◁ α.map i i' ≫ Z.act _ _ := by
  rw [Category.assoc, Hom.comm, whisker_exchange_assoc]

/-- Restriction `α^* : V^{J'} → V^J` along an enriched functor `α : J → J'`: `(α^* Y)(i) = Y(α i)`,
acted on through `α : J(i, i') → J'(α i, α i')`.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, 'Homotopy Kan extensions').
Catalogue: ht-con-two-sided-bar-construction-7. -/
def restriction (α : EnrichedFunctor V J J') : EnrichedDiagram V J' ⥤ EnrichedDiagram V J where
  obj Y :=
    { obj i := Y.obj (α.obj i)
      act i i' := Y.obj (α.obj i) ◁ α.map i i' ≫ Y.act _ _
      act_id i := by rw [← whiskerLeft_comp_assoc, α.map_id, Y.act_id]
      act_comp i i' i'' := by
        rw [← whiskerLeft_comp_assoc, α.map_comp, whiskerLeft_comp_assoc, Y.act_comp,
          comp_whiskerRight, Category.assoc, tensorHom_def, whiskerLeft_comp_assoc,
          associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_inv_naturality_middle_assoc] }
  map f :=
    { app i := Hom.app f (α.obj i)
      comm i i' := Hom.comm_restriction α f i i' }

variable (V J) in
/-- The forgetful functor `U : V^J → V^{ob J}`, `Y ↦ (Y(a))_a`.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, 'Homotopy Kan extensions').
Catalogue: ht-con-two-sided-bar-construction-7. -/
def forget : EnrichedDiagram V J ⥤ (Discrete J ⥤ V) where
  obj Y := Discrete.functor Y.obj
  map f := Discrete.natTrans fun a => Hom.app f a.as

variable (V J) in
/-- The comonad `FU` on `V^J` of the free `J`-functor `F ⊣ U`; `FU Y = ⋁_a Y(a) ∧ J(a, -)`.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, 'Homotopy Kan extensions').
Catalogue: ht-con-two-sided-bar-construction-7. -/
noncomputable abbrev freeComonad [(forget V J).IsRightAdjoint] : Comonad (EnrichedDiagram V J) :=
  (Adjunction.ofIsRightAdjoint (forget V J)).toComonad

/-- The enriched left Kan extension `L_α : V^J → V^{J'}`, left adjoint to `α^*`.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, 'Homotopy Kan extensions').
Catalogue: ht-con-two-sided-bar-construction-7. -/
noncomputable abbrev leftInduction (α : EnrichedFunctor V J J')
    [(restriction α).IsRightAdjoint] : EnrichedDiagram V J ⥤ EnrichedDiagram V J' :=
  (restriction α).leftAdjoint

/-- The two-sided bar construction `B_•(α, J, X)`, a simplicial object of enriched functors
`J' → V`: `B_k ≅ L_α (FU)^{k+1} X = ⋁_{i₀,…,i_k} X(i₀) ⊗ J(i₀, i₁) ⊗ ⋯ ⊗ J(i_{k-1}, i_k) ⊗
F^{J'}_{α i_k}`; faces are `L_α` of the counit of `FU` at each layer (the action on `X`,
composition in `J`, the coaction of `J'` through `α`), degeneracies `L_α` of its comultiplication.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, after Example 4.10).
Catalogue: ht-con-two-sided-bar-construction-7. -/
structure TwoSidedBar (α : EnrichedFunctor V J J') [(forget V J).IsRightAdjoint]
    [(restriction α).IsRightAdjoint] (X : EnrichedDiagram V J) where
  /-- The simplicial object `B_•(α, J, X)`. -/
  toSimplicial : SimplicialObject (EnrichedDiagram V J')
  /-- `B_n ≅ L_α (FU)ⁿ⁺¹ X`. -/
  iso (n : ℕ) : toSimplicial _⦋n⦌ ≅ (leftInduction α).obj ((freeComonad V J).barObj X (n + 1))
  /-- The faces are `L_α` of `Comonad.barFace`. -/
  δ_eq (n : ℕ) (k : Fin (n + 2)) : toSimplicial.δ k = (iso (n + 1)).hom ≫
    (leftInduction α).map ((freeComonad V J).barFace X (n + 1) k) ≫ (iso n).inv
  /-- The degeneracies are `L_α` of `Comonad.barDegeneracy`. -/
  σ_eq (n : ℕ) (k : Fin (n + 1)) : toSimplicial.σ k = (iso n).hom ≫
    (leftInduction α).map ((freeComonad V J).barDegeneracy X n k) ≫ (iso (n + 1)).inv

end EnrichedDiagram

variable {V} in
/-- An enriched functor `α : J → J'` is *fully faithful* if every map of hom-objects
`α : J(i, j) → J'(α i, α j)` is an isomorphism of `V` (for `V = T`: a homeomorphism).
See more: Schwede, Symmetric spectra, p. 172, unnumbered, before Proposition 7.46.
Catalogue: ht-def-fully-faithful-functor-4. -/
def EnrichedFunctor.IsFullyFaithful {J : Type u₁} [EnrichedCategory V J] {J' : Type u₂}
    [EnrichedCategory V J'] (α : EnrichedFunctor V J J') : Prop :=
  ∀ i j : J, IsIso (α.map i j)

end CategoryTheory

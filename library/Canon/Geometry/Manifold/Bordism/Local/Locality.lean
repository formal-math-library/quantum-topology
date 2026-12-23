import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Functor.FunctorHom
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Locality of geometric structures: simplicial presheaves on `FEmb_d^Δ` and on `FEmbCart_d`

Following Grady–Pavlov, *The geometric cobordism hypothesis*, Section 3.3, this file sets up

* `CategoryTheory.SimplicialCopresheaf`: simplicially enriched presheaves, with their tensoring
  over simplicial sets, mapping spaces and Čech-local objects;
* `StructuredManifoldSite.FEmbDelta`: the simplicially enriched site `FEmb_d^Δ`;
* `StructuredManifoldSite.FEmbCart`, `StructuredManifoldSite.FEmbCart.goodOpenCover`: the site
  `FEmbCart_d` of trivial projections with its good open covers, and its enriched form
  `StructuredManifoldSite.FEmbCartDelta`;
* `StructuredManifoldSite.GeometricStructure.flcWeakEquivalences`: the weak equivalences of the
  fiberwise locally constant localization;
* `StructuredManifoldSite.GeometricStructure.deltaLocalization`: the functor `C_d = ρ L` with its
  unit.

## Implementation notes

In `FEmbCart.goodOpenCover` the phrase "a finite intersection is isomorphic to an object of the
site" is read as follows: the intersection `W` of the images, with the projection of `X`
restricted to it, is a trivial projection over the image of its base; that is, `W` is the image of
the total space of an object `Z` of the site under a morphism `g : Z ⟶ X` that is an open
embedding of total spaces and of bases.
-/

open CategoryTheory Limits Opposite SimplicialPresheaf MonoidalCategory

noncomputable section

namespace CategoryTheory

variable {C : Type} [EnrichedCategory SSet.{0} C]

/-- `SSet`-functors `C → SSet`; with `C = Dᵒᵖ` this is `PSh_Δ(D)`, morphisms simplicially natural.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
structure SimplicialCopresheaf (C : Type) [EnrichedCategory SSet.{0} C] where
  /-- The underlying `SSet`-enriched functor. -/
  toEnrichedFunctor : EnrichedFunctor SSet.{0} C SSet.{0}

namespace SimplicialCopresheaf

/-- A simplicially natural transformation `F ⟶ G` of `SSet`-functors: maps `F X ⟶ G X` making the
enriched square `C(X, Y) → [F X, G Y]` commute on the whole hom-object (its vertices give the
ordinary naturality, used by `SimplicialCopresheaf.restrictUnderlying`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
@[ext] structure Hom (F G : SimplicialCopresheaf C) where
  /-- The component `F X ⟶ G X`. -/
  app (X : C) : F.toEnrichedFunctor.obj X ⟶ G.toEnrichedFunctor.obj X
  /-- The enriched naturality square on the hom-object `C(X, Y)`. -/
  comm (X Y : C) : F.toEnrichedFunctor.map X Y ≫
      eHomWhiskerLeft SSet.{0} (F.toEnrichedFunctor.obj X) (app Y) =
    G.toEnrichedFunctor.map X Y ≫ eHomWhiskerRight SSet.{0} (app X) (G.toEnrichedFunctor.obj Y)

/-- `PSh_Δ` is a category under componentwise composition of simplicial transformations.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
instance : Category (SimplicialCopresheaf C) where
  Hom F G := SimplicialCopresheaf.Hom F G
  id F := ⟨fun _ => 𝟙 _, fun X Y => by rw [eHomWhiskerLeft_id, eHomWhiskerRight_id]⟩
  comp α β := ⟨fun X => α.app X ≫ β.app X, fun X Y => by
    rw [eHomWhiskerLeft_comp, eHomWhiskerRight_comp, ← Category.assoc, α.comm,
      Category.assoc, ← eHom_whisker_exchange SSet.{0} (α.app X) (β.app Y), ← Category.assoc,
      β.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- Morphisms of `PSh_Δ` are determined by their components.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
@[ext] theorem hom_ext {F G : SimplicialCopresheaf C} {α β : F ⟶ G}
    (h : ∀ X, α.app X = β.app X) : α = β :=
  Hom.ext (funext h)

/-- Restriction `ρ` along `ι : C' → D` (to the underlying category): `ψ` acts by the vertex `ι(ψ)`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def restrictUnderlying {C' D : Type} [Category.{0} C'] [EnrichedCategory SSet.{0} D]
    (ι : C' ⥤ ForgetEnrichment SSet.{0} D) : SimplicialCopresheaf Dᵒᵖ ⥤ (C'ᵒᵖ ⥤ SSet.{0}) where
  obj F := (ι.op ⋙ (forgetEnrichmentOppositeEquivalence SSet.{0} D).inverse) ⋙
    (F.toEnrichedFunctor.forget ⋙ ForgetEnrichment.equivFunctor SSet.{0} SSet.{0})
  map α :=
    { app _ := α.app _
      naturality _ _ v := by
        let w := (ι.op ⋙ (forgetEnrichmentOppositeEquivalence SSet.{0} D).inverse).map v
        ext n x
        have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (α.comm _ _) n)
          ((ForgetEnrichment.homTo SSet.{0} w).app n PUnit.unit)
        exact ConcreteCategory.congr_hom (Functor.HomObj.congr_app h' n (𝟙 n)) x }

/-- The enriched representable `C(−, X)`, acting on `C(Y₂, Y₁)` by enriched precomposition.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def representable (X : C) : SimplicialCopresheaf Cᵒᵖ where
  toEnrichedFunctor :=
  { obj Y := (Y.unop ⟶[SSet.{0}] X)
    map Y₁ Y₂ := (Functor.functorHomEquiv _ _ _).symm
      ((Functor.homObjEquiv _ _ _).symm ((β_ _ _).hom ≫ eComp SSet.{0} Y₂.unop Y₁.unop X))
    map_id Y := by
      ext n u
      apply Functor.functorHom_ext
      intro m θ
      ext y
      have hn : (Y.unop ⟶[SSet.{0}] Y.unop).map θ ((eId SSet.{0} Y.unop).app n u) =
          (eId SSet.{0} Y.unop).app m u :=
        (ConcreteCategory.congr_hom ((eId SSet.{0} Y.unop).naturality θ) u).symm
      change (eComp SSet.{0} _ _ X).app m (show ((Y.unop ⟶[SSet.{0}] Y.unop) ⊗
        (Y.unop ⟶[SSet.{0}] X)).obj m from ((Y.unop ⟶[SSet.{0}] Y.unop).map θ
          ((eId SSet.{0} Y.unop).app n u), y)) = y
      rw [hn]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{0} Y.unop X) m) y
    map_comp Y₁ Y₂ Y₃ := by
      ext n ⟨a, b⟩
      apply Functor.functorHom_ext
      intro m θ
      ext y
      let a' : (Y₂.unop ⟶[SSet.{0}] Y₁.unop).obj n := a
      let b' : (Y₃.unop ⟶[SSet.{0}] Y₂.unop).obj n := b
      have hn : (Y₃.unop ⟶[SSet.{0}] Y₁.unop).map θ
          ((eComp SSet.{0} Y₃.unop Y₂.unop Y₁.unop).app n
            ((b', a') : ((Y₃.unop ⟶[SSet.{0}] Y₂.unop) ⊗ (Y₂.unop ⟶[SSet.{0}] Y₁.unop)).obj n)) =
          (eComp SSet.{0} Y₃.unop Y₂.unop Y₁.unop).app m
            (((Y₃.unop ⟶[SSet.{0}] Y₂.unop).map θ b', (Y₂.unop ⟶[SSet.{0}] Y₁.unop).map θ a') :
              ((Y₃.unop ⟶[SSet.{0}] Y₂.unop) ⊗ (Y₂.unop ⟶[SSet.{0}] Y₁.unop)).obj m) :=
        (ConcreteCategory.congr_hom
          ((eComp SSet.{0} Y₃.unop Y₂.unop Y₁.unop).naturality θ)
          ((b', a') : ((Y₃.unop ⟶[SSet.{0}] Y₂.unop) ⊗ (Y₂.unop ⟶[SSet.{0}] Y₁.unop)).obj n)).symm
      change (eComp SSet.{0} _ _ X).app m
        (((Y₃.unop ⟶[SSet.{0}] Y₁.unop).map θ ((eComp SSet.{0} Y₃.unop Y₂.unop Y₁.unop).app n
          ((b', a') : ((Y₃.unop ⟶[SSet.{0}] Y₂.unop) ⊗ (Y₂.unop ⟶[SSet.{0}] Y₁.unop)).obj n)), y) :
          ((Y₃.unop ⟶[SSet.{0}] Y₁.unop) ⊗ (Y₁.unop ⟶[SSet.{0}] X)).obj m) = _
      rw [hn]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (e_assoc SSet.{0} Y₃.unop Y₂.unop Y₁.unop X) m)
        (((Y₃.unop ⟶[SSet.{0}] Y₂.unop).map θ b', ((Y₂.unop ⟶[SSet.{0}] Y₁.unop).map θ a', y)) :
          ((Y₃.unop ⟶[SSet.{0}] Y₂.unop) ⊗ (Y₂.unop ⟶[SSet.{0}] Y₁.unop) ⊗
            (Y₁.unop ⟶[SSet.{0}] X)).obj m) }

end SimplicialCopresheaf

end CategoryTheory

namespace SSet

/-- `[A, B] → [A ⊗ K, B ⊗ K]`, `h ↦ h ⊗ K`: the `SSet`-enrichment of `− ⊗ K`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def tensorRightHom (K A B : SSet.{0}) : EnrichedCategory.Hom (V := SSet.{0}) A B ⟶
    EnrichedCategory.Hom (V := SSet.{0}) (A ⊗ K) (B ⊗ K) where
  app n := ↾fun h => ⟨fun m θ => h.app m θ ▷ K.obj m, fun f θ => by
    ext ⟨a, k⟩
    have e := ConcreteCategory.congr_hom (h.naturality f θ) a
    exact Prod.ext e rfl⟩
  naturality _ _ _ := by
    ext h
    apply Functor.functorHom_ext
    intro m θ
    rfl

/-- `− ⊗ K` preserves enriched identities.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
theorem eId_tensorRightHom (K A : SSet.{0}) :
    eId SSet.{0} A ≫ tensorRightHom K A A = eId SSet.{0} (A ⊗ K) := by
  ext n u
  apply Functor.functorHom_ext
  intro m θ
  rfl

/-- `− ⊗ K` preserves enriched composition.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
theorem eComp_tensorRightHom (K A B E : SSet.{0}) :
    eComp SSet.{0} A B E ≫ tensorRightHom K A E =
      (tensorRightHom K A B ⊗ₘ tensorRightHom K B E) ≫ eComp SSet.{0} _ _ _ := by
  ext n ⟨h, h'⟩
  apply Functor.functorHom_ext
  intro m θ
  rfl

/-- `h ⊗ K` followed by `B ◁ g` equals `A ◁ g` followed by `h ⊗ K'`, on hom-objects.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
theorem tensorRightHom_whiskerLeft {K K' : SSet.{0}} (g : K ⟶ K') (A B : SSet.{0}) :
    tensorRightHom K A B ≫ eHomWhiskerLeft SSet.{0} (A ⊗ K) (B ◁ g) =
      tensorRightHom K' A B ≫ eHomWhiskerRight SSet.{0} (A ◁ g) (B ⊗ K') := by
  ext n h
  apply Functor.functorHom_ext
  intro m θ
  rfl

/-- `− ⊗ K` commutes with postcomposition on hom-objects.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
theorem tensorRightHom_eHomWhiskerLeft (K A : SSet.{0}) {B B' : SSet.{0}} (g : B ⟶ B') :
    tensorRightHom K A B ≫ eHomWhiskerLeft SSet.{0} (A ⊗ K) (g ▷ K) =
      eHomWhiskerLeft SSet.{0} A g ≫ tensorRightHom K A B' := by
  ext n h
  apply Functor.functorHom_ext
  intro m θ
  rfl

/-- `− ⊗ K` commutes with precomposition on hom-objects.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
theorem tensorRightHom_eHomWhiskerRight (K : SSet.{0}) {A A' : SSet.{0}} (g : A ⟶ A')
    (B : SSet.{0}) : tensorRightHom K A' B ≫ eHomWhiskerRight SSet.{0} (g ▷ K) (B ⊗ K) =
      eHomWhiskerRight SSet.{0} g B ≫ tensorRightHom K A B := by
  ext n h
  apply Functor.functorHom_ext
  intro m θ
  rfl

end SSet

namespace CategoryTheory

variable {C : Type} [EnrichedCategory SSet.{0} C]

namespace SimplicialCopresheaf

/-- `F ⊗ K` for `K ∈ sSet`: objectwise `F X ⊗ K`, hom-objects acting on the `F` factor.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def tensorObj (F : SimplicialCopresheaf C) (K : SSet.{0}) : SimplicialCopresheaf C where
  toEnrichedFunctor :=
  { obj X := F.toEnrichedFunctor.obj X ⊗ K
    map X Y := F.toEnrichedFunctor.map X Y ≫ SSet.tensorRightHom K _ _
    map_id X := by rw [← Category.assoc, F.toEnrichedFunctor.map_id, SSet.eId_tensorRightHom]
    map_comp X Y Z := by
      rw [← Category.assoc, F.toEnrichedFunctor.map_comp, Category.assoc,
        SSet.eComp_tensorRightHom, ← Category.assoc, tensorHom_comp_tensorHom] }

/-- `K ↦ F ⊗ K`, functorial in `K ∈ sSet`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def tensor (F : SimplicialCopresheaf C) : SSet.{0} ⥤ SimplicialCopresheaf C where
  obj K := F.tensorObj K
  map g := ⟨fun X => F.toEnrichedFunctor.obj X ◁ g, fun X Y => by
    dsimp [tensorObj]
    rw [Category.assoc, Category.assoc, SSet.tensorRightHom_whiskerLeft]⟩
  map_id K := hom_ext fun X => MonoidalCategory.whiskerLeft_id _ _
  map_comp g g' := hom_ext fun X => MonoidalCategory.whiskerLeft_comp _ _ _

/-- `f ⊗ K : F ⊗ K ⟶ G ⊗ K` for `f : F ⟶ G`, natural in `K`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def tensorMap {F G : SimplicialCopresheaf C} (f : F ⟶ G) : F.tensor ⟶ G.tensor where
  app K := ⟨fun X => f.app X ▷ K, fun X Y => by
    dsimp [tensor, tensorObj]
    rw [Category.assoc, Category.assoc, SSet.tensorRightHom_eHomWhiskerLeft,
      SSet.tensorRightHom_eHomWhiskerRight, ← Category.assoc, f.comm, Category.assoc]⟩
  naturality K K' g := hom_ext fun X => whisker_exchange _ _

/-- The simplicial mapping space `Map(F, Z)` of `PSh_Δ`, `n ↦ (F ⊗ Δ[n] ⟶ Z)`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def mappingSpace (F Z : SimplicialCopresheaf C) : SSet.{0} :=
  (SSet.stdSimplex ⋙ F.tensor).op ⋙ yoneda.obj Z

/-- Precomposition `Map(G, Z) ⟶ Map(F, Z)` with `f : F ⟶ G`, `g ↦ (f ⊗ Δ[n]) ≫ g`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def mappingSpacePrecomp {F G : SimplicialCopresheaf C} (f : F ⟶ G) (Z : SimplicialCopresheaf C) :
    G.mappingSpace Z ⟶ F.mappingSpace Z :=
  Functor.whiskerRight (NatTrans.op (Functor.whiskerLeft SSet.stdSimplex (tensorMap f)))
    (yoneda.obj Z)

/-- Injective fibrancy in `PSh_Δ`: `Z → ⊤` lifts against objectwise monomorphisms that are
objectwise weak equivalences, lifts taken among simplicially natural transformations.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def IsInjectivelyFibrant (Z : SimplicialCopresheaf C) : Prop :=
  ∀ ⦃A B : SimplicialCopresheaf C⦄ (i : A ⟶ B), (∀ X, Mono (i.app X)) →
    (∀ X, SSet.weakEquivalences (i.app X)) → ∀ g : A ⟶ Z, ∃ h : B ⟶ Z, i ≫ h = g

/-- Local objects of `PSh_Δ(D)_Čech` for a precoverage `K` on `C'` and `ι : C' → D` bijective on
objects: injectively fibrant, with `ρ Z` an ∞-sheaf for `K`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def IsCechLocal {C' D : Type} [SmallCategory C'] [EnrichedCategory SSet.{0} D]
    (ι : C' ⥤ ForgetEnrichment SSet.{0} D) (K : Precoverage C') (Z : SimplicialCopresheaf Dᵒᵖ) :
    Prop :=
  Z.IsInjectivelyFibrant ∧ IsInfinitySheaf K ((restrictUnderlying ι).obj Z)

/-- Weak equivalences of `PSh_Δ(D)_Čech`: `Map(f, Z)` a weak equivalence for every local `Z`
(every object is objectwise cofibrant, so no replacement is needed).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def cechWeakEquivalences {C' D : Type} [SmallCategory C'] [EnrichedCategory SSet.{0} D]
    (ι : C' ⥤ ForgetEnrichment SSet.{0} D) (K : Precoverage C') :
    MorphismProperty (SimplicialCopresheaf Dᵒᵖ) :=
  fun _ _ f => ∀ Z, IsCechLocal ι K Z → SSet.weakEquivalences (mappingSpacePrecomp f Z)

end SimplicialCopresheaf

/-- The tensoring `Y ⊠̃ X = p*(Y) × X` over `PSh_Δ(Cart)`, `p : Cart × Γ × Δ^ι → Cart` projecting.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.8), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-cart-d-over-psh-cart-via-the-projection. -/
def SmoothMultisimplicialPresheaf.cartTensor (ι : Type) : (CartesianSpaceᵒᵖ ⥤ SSet.{0}) ⥤
    SmoothMultisimplicialPresheaf ι ⥤ SmoothMultisimplicialPresheaf ι :=
  (Functor.whiskeringLeft _ _ SSet.{0}).obj (Prod.fst _ _ ⋙ Prod.fst _ _) ⋙ curriedTensor _

end CategoryTheory

namespace StructuredManifoldSite

variable (S : StructuredManifoldSite) (d : ℕ)

/-- `FEmb_d^Δ`: `n`-simplices of `FEmb_d^Δ(X, Y)` the `(u : U → U', t : T × ∆̄^n → T')` restricting
along every `l : L → ∆̄^n` to fiberwise open embeddings (`j(∆̄^n)`-points of `FEmb_d-bar`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.4.
Catalogue: qt-def-the-site-femb-d-with-simplicially-enriched-hom-objects. -/
abbrev FEmbDelta (j : S.CartesianEmbedding) : Type :=
  TransportEnrichment ((Functor.whiskeringLeft _ _ Type).obj
    (ExtendedSimplex.cosimplicial ⋙ j.toFunctor).op : (S.Cᵒᵖ ⥤ Type) ⥤ SSet.{0}) (FEmbBar S d)

/-- The enriched representable `FEmb_d^Δ(−, X)`, an object of `PSh_Δ(FEmb_d^Δ)`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
abbrev FEmb.deltaRepresentable (j : S.CartesianEmbedding) (X : S.FEmb d) :
    SimplicialCopresheaf (FEmbDelta S d j)ᵒᵖ :=
  SimplicialCopresheaf.representable (C := FEmbDelta S d j) X

/-- The trivial projections, the objects of `FEmbCart`: the objects of `FEmb_d` isomorphic to a
projection `ι(D) × U → U` onto the second factor, for a manifold `D` diffeomorphic to `ℝ^d` and
a cartesian `U`. An isomorphism is one of arrows of `StMan`: isomorphisms of total spaces and of
bases that commute with the two projections.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.2.
Catalogue: qt-def-the-site-fembcart-d-of-trivial-fiberwise-projections. -/
def FEmb.trivialProjection : ObjectProperty (S.FEmb d) := fun X =>
  ∃ (D : SmallSmoothManifoldCat) (U : S.C), D.IsDiffeomorphicEuclidean d ∧ S.cartesian U ∧
    Nonempty (X.arrow ≅ Arrow.mk (prod.snd : S.embedding.obj D ⨯ U ⟶ U))

/-- The category of the site `FEmbCart_d`: the full subcategory of `FEmb_d` on the trivial
projections. Its topology is the one generated by `FEmbCart.goodOpenCover`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.2.
Catalogue: qt-def-the-site-fembcart-d-of-trivial-fiberwise-projections. -/
abbrev FEmbCart : Type := (FEmb.trivialProjection S d).FullSubcategory

/-- The good open covers of an object `X` of `FEmbCart`: the families of morphisms into `X` that
are an open cover of the total space of `X` in which every finite intersection of members is
empty or isomorphic to an object of `FEmbCart`.

An open cover of the total space is a family whose maps of total spaces are open embeddings with
images covering it; nothing is asked of the maps of bases. The intersection of finitely many
members is the intersection `W` of their images, with the projection of `X`. It is isomorphic to
an object `Z` of `FEmbCart` when `W` is the image of `Z` under a morphism `g : Z ⟶ X` that is an
open embedding of total spaces and of bases: `g` is then an isomorphism from the trivial
projection `Z` to `W` over the image of the base of `Z`, an open part of the base of `X`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.19 -/
def FEmbCart.goodOpenCover : Precoverage (S.FEmbCart d) where
  coverings X := {R | ((∀ ⦃Y : S.FEmbCart d⦄ (f : Y ⟶ X), R f →
        IsOpenEmbedding f.hom.hom.hom.left) ∧
      ∀ x : S.reduction.obj X.obj.obj.obj.left, ∃ (Y : S.FEmbCart d) (f : Y ⟶ X), R f ∧
        x ∈ Set.range (S.reduction.map f.hom.hom.hom.left)) ∧
    ∀ (k : ℕ) (Y : Fin (k + 1) → S.FEmbCart d) (f : ∀ i, Y i ⟶ X), (∀ i, R (f i)) →
      (⋂ i, Set.range (S.reduction.map (f i).hom.hom.hom.left)) = ∅ ∨
        ∃ (Z : S.FEmbCart d) (g : Z ⟶ X), IsOpenEmbedding g.hom.hom.hom.left ∧
          IsOpenEmbedding g.hom.hom.hom.right ∧
          Set.range (S.reduction.map g.hom.hom.hom.left) =
            ⋂ i, Set.range (S.reduction.map (f i).hom.hom.hom.left)}

/-- `FEmbCartDelta S d j`, the simplicially enriched version of `S.FEmbCart d`: objects of
`S.FEmbCart d`, hom-objects of `FEmb_d^Δ`, site `goodOpenCover`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.5.
Catalogue: qt-def-the-site-fembcart-d. -/
def FEmbCartDelta (_j : S.CartesianEmbedding) : Type := S.FEmbCart d

/-- `FEmbCartDelta S d j` as the full `SSet`-enriched subcategory of `FEmb_d^Δ` on the objects of
`S.FEmbCart d`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.5.
Catalogue: qt-def-the-site-fembcart-d. -/
instance FEmbCartDelta.instEnrichedCategory (j : S.CartesianEmbedding) :
    EnrichedCategory SSet.{0} (FEmbCartDelta S d j) where
  Hom X Y := EnrichedCategory.Hom (V := SSet.{0}) (C := FEmbDelta S d j) X.obj Y.obj
  id X := eId (C := FEmbDelta S d j) SSet.{0} X.obj
  comp X Y Z := eComp (C := FEmbDelta S d j) SSet.{0} X.obj Y.obj Z.obj
  id_comp X Y := EnrichedCategory.id_comp (C := FEmbDelta S d j) X.obj Y.obj
  comp_id X Y := EnrichedCategory.comp_id (C := FEmbDelta S d j) X.obj Y.obj
  assoc W X Y Z := EnrichedCategory.assoc (C := FEmbDelta S d j) W.obj X.obj Y.obj Z.obj

/-- The flc localizers `(ℝ^d × U → ℝ^d × U, id_U)`: maps of trivial projections, base map iso.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
def FEmb.flcGenerators : MorphismProperty (S.FEmb d) := fun X Y f =>
  FEmb.trivialProjection S d X ∧ FEmb.trivialProjection S d Y ∧ IsIso f.hom.hom.right

variable {S d} in
/-- Fibrant objects of `PSh_Δ(FEmb_d)_{Čech,flc}`: Čech-local, `Map(y f, Z)` a weak equivalence.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
def GeometricStructure.IsFlcLocal (Z : S.GeometricStructure d) : Prop :=
  Z.IsLocal ∧ ∀ ⦃X Y : S.FEmb d⦄ (f : X ⟶ Y), FEmb.flcGenerators S d f →
    SSet.weakEquivalences (mappingSpacePrecomp
      (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) Z)

/-- Weak equivalences of `PSh_Δ(FEmb_d)_{Čech,flc}`: `Map(f, Z)` a weak equivalence, `Z` flc-local.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.1.
Catalogue: qt-def-the-ech-local-and-fiberwise-locally-constant-model-structure. -/
def GeometricStructure.flcWeakEquivalences : MorphismProperty (S.GeometricStructure d) :=
  fun _ _ f => ∀ Z : S.GeometricStructure d, Z.IsFlcLocal →
    SSet.weakEquivalences (mappingSpacePrecomp f Z)

/-- The base-space functor `b : FEmb_d → StCart`, `(M → U) ↦ U`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.7), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-femb-d-over-psh-cart-via-the-base-space. -/
def FEmb.base : S.FEmb d ⥤ S.StCart :=
  ObjectProperty.lift S.cartesian (wideSubcategoryInclusion _ ⋙ ObjectProperty.ι _ ⋙
    Arrow.rightFunc) fun X => X.obj.property.2

/-- Open covers of `StCart` (the site of `PSh_Δ(StCart)_Čech`): open embeddings of `StMan` whose
generated sieve covers in `StMan`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.7), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-femb-d-over-psh-cart-via-the-base-space. -/
def StCart.precoverage : Precoverage S.StCart where
  coverings U := {R | (∀ ⦃V⦄ (f : V ⟶ U), R f → IsOpenEmbedding f.hom) ∧
    Sieve.generate (R.map (ObjectProperty.ι S.cartesian)) ∈ S.topology U.obj}

/-- The tensoring `Y ⊠ X = b*(Y) × X` of `PSh_Δ(FEmb_d)` over `PSh_Δ(StCart)`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, equation (5.0.7), p. 56.
Catalogue: qt-con-the-tensoring-of-psh-femb-d-over-psh-cart-via-the-base-space. -/
def GeometricStructure.tensor :
    (S.StCartᵒᵖ ⥤ SSet.{0}) ⥤ S.GeometricStructure d ⥤ S.GeometricStructure d :=
  (Functor.whiskeringLeft _ _ SSet.{0}).obj (FEmb.base S d).op ⋙ curriedTensor _

/-- The functor `FEmb_d → FEmb_d^Δ` (to the underlying category): `ψ ↦` the constant vertex.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def FEmb.toDelta (j : S.CartesianEmbedding) :
    S.FEmb d ⥤ ForgetEnrichment SSet.{0} (FEmbDelta S d j) where
  obj X := ForgetEnrichment.of SSet.{0} X
  map {X Y} ψ := ForgetEnrichment.homOf SSet.{0} (show NatTrans _ _ from
    { app n := ↾fun _ => FEmb.toBarPoint ψ _
      naturality n m θ := by
        ext; exact FEmb.BarPoint.ext rfl (by
          show prod.fst ≫ ψ.hom.hom.left = prod.map (𝟙 _) _ ≫ prod.fst ≫ ψ.hom.hom.left
          rw [prod.map_fst_assoc, Category.id_comp]) })
  map_id X := by apply NatTrans.ext; funext n; ext; exact FEmb.BarPoint.ext rfl (Category.comp_id _)
  map_comp ψ ψ' := by
    apply NatTrans.ext; funext n; ext x
    exact FEmb.BarPoint.ext rfl (by
      show prod.fst ≫ ψ.hom.hom.left ≫ ψ'.hom.hom.left =
        prod.lift (prod.fst ≫ ψ.hom.hom.left) prod.snd ≫ prod.fst ≫ ψ'.hom.hom.left
      rw [prod.lift_fst_assoc, Category.assoc])

/-- The functor `S.FEmbCart d ⥤ FEmbCartDelta S d j`, restricting `FEmb.toDelta` (`ρ` of (3.3.8)
restricts along it).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def FEmbCart.toDelta (j : S.CartesianEmbedding) :
    S.FEmbCart d ⥤ ForgetEnrichment SSet.{0} (FEmbCartDelta S d j) where
  obj X := ForgetEnrichment.of SSet.{0} X
  map ψ := (FEmb.toDelta S d j).map ψ.hom
  map_id X := (FEmb.toDelta S d j).map_id X.obj
  map_comp ψ ψ' := (FEmb.toDelta S d j).map_comp ψ.hom ψ'.hom

/-- `ρ : PSh_Δ(FEmb_d^Δ) → PSh_Δ(FEmb_d)`, restriction along `FEmb_d → FEmb_d^Δ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
abbrev FEmb.deltaRestriction (j : S.CartesianEmbedding) :
    SimplicialCopresheaf (FEmbDelta S d j)ᵒᵖ ⥤ S.GeometricStructure d :=
  SimplicialCopresheaf.restrictUnderlying (FEmb.toDelta S d j)

/-- Local objects of `PSh_Δ(FEmb_d^Δ)_Čech`: injectively fibrant, `ρ Z` an `FEmb_d` ∞-sheaf.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
abbrev FEmb.IsDeltaLocal (j : S.CartesianEmbedding) (Z : SimplicialCopresheaf (FEmbDelta S d j)ᵒᵖ) :
    Prop :=
  SimplicialCopresheaf.IsCechLocal (FEmb.toDelta S d j) (FEmb.precoverage S d) Z

/-- Weak equivalences of `PSh_Δ(FEmb_d^Δ)_Čech`: `Map(f, Z)` a weak equivalence, `Z` local.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
abbrev FEmb.deltaWeakEquivalences (j : S.CartesianEmbedding) :
    MorphismProperty (SimplicialCopresheaf (FEmbDelta S d j)ᵒᵖ) :=
  SimplicialCopresheaf.cechWeakEquivalences (FEmb.toDelta S d j) (FEmb.precoverage S d)

/-- Local objects of the Čech localisation of simplicial presheaves on `FEmbCartDelta S d j`:
injectively fibrant, a `goodOpenCover` ∞-sheaf.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
abbrev FEmbCart.IsDeltaLocal (j : S.CartesianEmbedding)
    (Z : SimplicialCopresheaf (FEmbCartDelta S d j)ᵒᵖ) : Prop :=
  SimplicialCopresheaf.IsCechLocal (FEmbCart.toDelta S d j) (FEmbCart.goodOpenCover S d) Z

/-- Weak equivalences of the Čech localisation of simplicial presheaves on
`FEmbCartDelta S d j`: `Map(f, Z)` a weak equivalence for every local `Z`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
abbrev FEmbCart.deltaWeakEquivalences (j : S.CartesianEmbedding) :
    MorphismProperty (SimplicialCopresheaf (FEmbCartDelta S d j)ᵒᵖ) :=
  SimplicialCopresheaf.cechWeakEquivalences (FEmbCart.toDelta S d j) (FEmbCart.goodOpenCover S d)

variable (j : S.CartesianEmbedding) [(FEmb.deltaRestriction S d j).IsRightAdjoint]

/-- The adjunction `L ⊣ ρ`, `L` Mathlib's `leftAdjoint` (the simplicial left Kan extension).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.7.
Catalogue: qt-def-the-adjunction-l-between-psh-femb-d-ech-flc-and-psh-femb-d-e. -/
def FEmb.deltaAdjunction :
    (FEmb.deltaRestriction S d j).leftAdjoint ⊣ FEmb.deltaRestriction S d j :=
  Adjunction.ofIsRightAdjoint _

/-- `C_d = ρLQ`, with `Q = 𝟭`: every object of `PSh_Δ(FEmb_d)_Čech` is (injectively) cofibrant,
that structure localising the injective model structure (Definition 3.3.1, p. 19). Not claimed:
a cofibrant replacement for projective structures (compare the proof of Prop. 3.3.10, p. 20).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.9.
Catalogue: qt-def-the-derived-unit-c-d-lq-and-the-map-x-c-d-x. -/
def GeometricStructure.deltaLocalization : S.GeometricStructure d ⥤ S.GeometricStructure d :=
  (FEmb.deltaRestriction S d j).leftAdjoint ⋙ FEmb.deltaRestriction S d j

/-- The derived unit `X → C_d X`, the unit of `L ⊣ ρ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 3.3.9.
Catalogue: qt-def-the-derived-unit-c-d-lq-and-the-map-x-c-d-x. -/
def GeometricStructure.deltaLocalizationUnit : 𝟭 _ ⟶ GeometricStructure.deltaLocalization S d j :=
  (FEmb.deltaAdjunction S d j).unit

end StructuredManifoldSite

end

import Canon.AlgebraicTopology.Quasicategory.Cosmos.HomotopyTwoCategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

universe u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory HomotopicalAlgebra

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.HomotopyTwoCategory

/-- The action of `Fun(K, −)` on functor spaces: `Fun(Y, Z) ⟶ Fun(Fun(K, Y), Fun(K, Z))`, the
transpose of composition `Fun(K, Y) ⊗ Fun(Y, Z) ⟶ Fun(K, Z)`. -/
noncomputable def funMap (K Y Z : SSet.{u}) :
    (EnrichedCategory.Hom (V := SSet.{u}) Y Z) ⟶
      EnrichedCategory.Hom (V := SSet.{u}) (EnrichedCategory.Hom (V := SSet.{u}) K Y)
        (EnrichedCategory.Hom (V := SSet.{u}) K Z) :=
  MonoidalClosed.curry (eComp SSet.{u} K Y Z)

/-- The simplicial functor `Fun(K, −) : sSet ⟶ sSet`, the cotensor `(−)^K`. -/
noncomputable def funFunctor (K : SSet.{u}) : EnrichedFunctor SSet.{u} SSet.{u} SSet.{u} where
  obj Y := EnrichedCategory.Hom (V := SSet.{u}) K Y
  map Y Z := funMap K Y Z
  map_id Y := by
    ext k a
    apply Functor.functorHom_ext
    intro d f
    ext χ
    apply Functor.functorHom_ext
    intro e g
    ext y
    rfl
  map_comp Y Z W := by
    ext k a
    apply Functor.functorHom_ext
    intro d f
    ext χ
    apply Functor.functorHom_ext
    intro e g
    ext y
    rfl

/-- The underlying functor of `Fun(K, −)` acts on morphisms as `ihom K`. -/
theorem funFunctor_toFunctor_map (K : SSet.{u}) {Y Z : SSet.{u}} (p : Y ⟶ Z) :
    (funFunctor K).toFunctor.map p = (ihom K).map p := by
  ext k χ
  apply Functor.functorHom_ext
  intro e g
  ext y
  rfl

/-- The underlying functor of `Fun(K, −)` is `ihom K`. -/
theorem funFunctor_toFunctor (K : SSet.{u}) : (funFunctor K).toFunctor = ihom K :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ p ↦ by rw [funFunctor_toFunctor_map]; rfl)

/-- `Fun(K, −)` carries simplicially enriched limits of `sSet` to enriched limits. -/
theorem funFunctor_isEnrichedLimit (K : SSet.{u}) {J : Type*} [Category J] {G : J ⥤ SSet.{u}}
    (c : Cone G) (hc : IsEnrichedLimit c) :
    IsEnrichedLimit ((funFunctor K).toFunctor.mapCone c) := by
  rw [funFunctor_toFunctor]
  obtain ⟨h⟩ := hc.isLimit
  exact ⟨⟨isLimitOfPreserves (ihom K) h⟩,
    fun x ↦ ⟨isLimitOfPreserves (ihom x) (isLimitOfPreserves (ihom K) h)⟩⟩

section Curry

variable (K X Z : SSet.{u})

/-- Uncurrying `Fun(X, Fun(K, Z)) ⟶ Fun(K ⊗ X, Z)`. -/
def uncurryHom :
    EnrichedCategory.Hom (V := SSet.{u}) X (EnrichedCategory.Hom (V := SSet.{u}) K Z) ⟶
      EnrichedCategory.Hom (V := SSet.{u}) (K ⊗ X) Z where
  app k := ↾fun φ =>
    { app e g := ↾fun yx => (φ.app e g yx.2).app e (𝟙 e) yx.1
      naturality := by
        intro e e' h g
        ext ⟨y, x⟩
        have h1 := ConcreteCategory.congr_hom (φ.naturality h g) x
        have h2 := ConcreteCategory.congr_hom ((φ.app e g x).naturality h (𝟙 e)) y
        change (φ.app e' (g ≫ h) (X.map h x)).app e' (𝟙 e') (K.map h y) =
          Z.map h ((φ.app e g x).app e (𝟙 e) y)
        rw [show φ.app e' (g ≫ h) (X.map h x) = _ from h1]
        change (φ.app e g x).app e' (h ≫ 𝟙 e') (K.map h y) = _
        rw [Category.comp_id]
        dsimp at h2
        rw [Category.id_comp] at h2
        exact h2 }
  naturality k l f := by
    ext φ
    apply Functor.functorHom_ext
    intro e g
    ext yx
    rfl

/-- Currying `Fun(K ⊗ X, Z) ⟶ Fun(X, Fun(K, Z))`. -/
def curryHom :
    EnrichedCategory.Hom (V := SSet.{u}) (K ⊗ X) Z ⟶
      EnrichedCategory.Hom (V := SSet.{u}) X (EnrichedCategory.Hom (V := SSet.{u}) K Z) where
  app k := ↾fun ψ =>
    { app e g := ↾fun x =>
        { app e' g' := ↾fun y => ψ.app e' (g ≫ g') ⟨y, (X.map g' x : X.obj e')⟩
          naturality := by
            intro e' e'' h g'
            ext y
            have h1 := ConcreteCategory.congr_hom (ψ.naturality h (g ≫ g'))
              (⟨y, (X.map g' x : X.obj e')⟩ : K.obj e' × X.obj e')
            change ψ.app e'' (g ≫ g' ≫ h) (K.map h y, X.map (g' ≫ h) x) =
              Z.map h (ψ.app e' (g ≫ g') ⟨y, (X.map g' x : X.obj e')⟩)
            rw [← Category.assoc, Functor.map_comp_apply]
            exact h1 }
      naturality := by
        intro e e' h g
        ext x
        apply Functor.functorHom_ext
        intro e'' g''
        ext y
        change ψ.app e'' ((g ≫ h) ≫ g'') (y, X.map g'' (X.map h x)) =
          ψ.app e'' (g ≫ h ≫ g'') (y, X.map (h ≫ g'') x)
        rw [Category.assoc, Functor.map_comp_apply] }
  naturality k l f := by
    ext ψ
    apply Functor.functorHom_ext
    intro e g
    ext x
    apply Functor.functorHom_ext
    intro e' g'
    ext y
    change ψ.app e' ((f ≫ g) ≫ g') _ = ψ.app e' (f ≫ g ≫ g') _
    rw [Category.assoc]

/-- Currying is an isomorphism `Fun(X, Fun(K, Z)) ≅ Fun(K ⊗ X, Z)`. -/
theorem isIso_uncurryHom : IsIso (uncurryHom K X Z) := by
  refine ⟨⟨curryHom K X Z, ?_, ?_⟩⟩
  · ext k φ
    apply Functor.functorHom_ext
    intro e g
    ext x
    apply Functor.functorHom_ext
    intro e' g'
    ext y
    have h1 := ConcreteCategory.congr_hom (φ.naturality g' g) x
    change (φ.app e' (g ≫ g') (X.map g' x)).app e' (𝟙 e') y = (φ.app e g x).app e' g' y
    rw [show φ.app e' (g ≫ g') (X.map g' x) = _ from h1]
    change (φ.app e g x).app e' (g' ≫ 𝟙 e') y = _
    rw [Category.comp_id]
  · ext k ψ
    apply Functor.functorHom_ext
    intro e g
    ext ⟨y, x⟩
    change ψ.app e (g ≫ 𝟙 e) (y, X.map (𝟙 e) x) = ψ.app e g (y, x)
    rw [Category.comp_id, Functor.map_id_apply]

end Curry

/-- The cotensor comparison of `Fun(K, A^U)` at `X` is that of `A^U` at `K ⊗ X`, conjugated by
currying. -/
theorem cotensorComparison_funFunctor (K U A : SSet.{u}) (T : Cotensor U A) (X : SSet.{u}) :
    cotensorComparison SSet.{u} (T.counit ≫ (funFunctor K).map T.obj A) X ≫
        (ihom U).map (uncurryHom K X A) =
      uncurryHom K X T.obj ≫ cotensorComparison SSet.{u} T.counit (K ⊗ X) := by
  ext k φ
  apply Functor.functorHom_ext
  intro d f
  ext a
  apply Functor.functorHom_ext
  intro e g
  ext ⟨y, x⟩
  refine Eq.trans (?_ : _ = (T.counit.app d a).app e (g ≫ 𝟙 e)
    ((φ.app e (f ≫ g) x).app e (𝟙 e) y)) ?_
  · rfl
  · rw [Category.comp_id]
    rfl

/-- `Fun(K, −)` preserves cotensors. -/
theorem funFunctor_isIso_cotensorComparison (K U A : SSet.{u}) (T : Cotensor U A)
    (X : SSet.{u}) :
    IsIso (cotensorComparison SSet.{u} (T.counit ≫ (funFunctor K).map T.obj A) X) := by
  have h1 := T.isIso_comparison (K ⊗ X)
  have h2 := isIso_uncurryHom K X T.obj
  have h3 := isIso_uncurryHom K X A
  have : IsIso (cotensorComparison SSet.{u} (T.counit ≫ (funFunctor K).map T.obj A) X ≫
      (ihom U).map (uncurryHom K X A)) := by
    rw [cotensorComparison_funFunctor]
    exact IsIso.comp_isIso' h2 h1
  have h4 : IsIso ((ihom U).map (uncurryHom K X A)) :=
    ((ihom U).mapIso (@asIso _ _ _ _ (uncurryHom K X A) h3)).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h4 this

open scoped SSet.modelCategoryQuillen in
/-- With the Kan fibrations as isofibrations, `Fun(K, −) : sSet ⟶ sSet` is cosmological. -/
theorem funFunctor_isCosmological (K : SSet.{u}) : (funFunctor K).IsCosmological where
  map_fibration p hp := by
    have : Fibration p := hp
    rw [funFunctor_toFunctor_map]
    exact (inferInstance : Fibration ((ihom K).map p))
  preserves_product _ _ c hc := funFunctor_isEnrichedLimit K c hc
  preserves_pullback _ _ c hc := funFunctor_isEnrichedLimit K c hc
  preserves_tower _ _ c hc := funFunctor_isEnrichedLimit K c hc
  preserves_cotensor U A T X := funFunctor_isIso_cotensorComparison K U A T X

open scoped SSet.modelCategoryQuillen in
/-- The arrow functor `A ↦ A^{Δ[1]} = Fun(Δ[1], A)` of simplicial sets, with the Kan fibrations
as isofibrations, is a cosmological functor: the `sSet` analogue of Riehl–Verity, *Elements of
∞-Category Theory*, Proposition 1.3.4 (iii) (the simplicial cotensor `(−)^U` at `U = Δ[1]`,
pdf p. 42), not an instance of it, since `sSet` with the Kan fibrations is not an ∞-cosmos (not
quasi-categorically enriched). -/
theorem arrowFunctor_isCosmological : (funFunctor (Δ[1] : SSet.{0})).IsCosmological :=
  funFunctor_isCosmological _

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.HomotopyTwoCategory

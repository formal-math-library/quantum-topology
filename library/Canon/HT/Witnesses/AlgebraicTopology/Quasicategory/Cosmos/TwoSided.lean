import Canon.AlgebraicTopology.Quasicategory.Cosmos.TwoSided
import Canon.AlgebraicTopology.Quasicategory.Cosmos.TwoSided.Sanity

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra InfinityCosmos

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.TwoSided

section SSetCotensor

open Functor

/-- Restriction in `Map(X, Y)` along `g : d ⟶ e` precomposes the index with `g`. -/
theorem functorHom_map_app {X Y : SSet.{v}} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{v}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

/-- Functoriality of a simplicial set on elements. -/
theorem sSet_map_comp_apply (X : SSet.{v}) {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : X.obj a) : X.map (f ≫ g) x = X.map g (X.map f x) := by
  simp

/-- A simplicial set sends identities to identities, on elements. -/
theorem sSet_map_id_apply (X : SSet.{v}) {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  simp

section Cotensor

variable (K Y : SSet.{v})

/-- the counit `K ⟶ Map([K, Y], Y)` of the cotensor of `Y` by `K` in `sSet`: evaluation
at a simplex of `K`. -/
def cotensorCounit :
    K ⟶ EnrichedCategory.Hom (V := SSet.{v}) (EnrichedCategory.Hom (V := SSet.{v}) K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ↾fun χ => χ.app d (𝟙 d) (K.map f a)
      naturality := by
        intro d e g f
        ext χ
        have h := ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        dsimp at h ⊢
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = _
        rw [Category.comp_id, sSet_map_comp_apply, ← h, Category.id_comp] }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext χ
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [sSet_map_comp_apply]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` exchanges arguments. -/
theorem cotensorComparison_apply (X : SSet.{v}) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d f a).app e g x) =
      (φ.app e (f ≫ g) x).app e (𝟙 e) (K.map g a) :=
  rfl

variable {K Y} in
/-- An element of `Map(X, [K, Y])` is recovered from its image under the cotensor comparison. -/
theorem cotensorComparison_recover (X : SSet.{v}) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{v}) X
      (EnrichedCategory.Hom (V := SSet.{v}) K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    (φ.app e h x).app d' g' b =
      ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d' (h ≫ g') b).app d'
        (𝟙 d') (X.map g' x)) := by
  have h1 := ConcreteCategory.congr_hom (φ.naturality g' h) x
  dsimp at h1
  change _ = (φ.app d' ((h ≫ g') ≫ 𝟙 d') (X.map g' x)).app d' (𝟙 d') (K.map (𝟙 d') b)
  rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_cotensorComparison (X : SSet.{v}) :
    IsIso (cotensorComparison SSet.{v} (cotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro e h'
    ext x
    apply functorHom_ext
    intro d' g'
    ext b
    exact (cotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => (ψ.app d' (h' ≫ g') b).app d' (𝟙 d') (X.map g' x)) h).trans
        (cotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    refine ⟨
      { app e h := ↾fun x =>
          { app d' g' := ↾fun b => (ψ.app d' (h ≫ g') b).app d' (𝟙 d') (X.map g' x)
            naturality := ?_ }
        naturality := ?_ }, ?_⟩
    · intro d' d'' g'' g'
      ext b
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
      have h2 := ConcreteCategory.congr_hom ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
        (X.map g' x)
      dsimp at h1 h2
      change (ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'') (X.map (g' ≫ g'') x) = _
      rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id, sSet_map_comp_apply]
      rw [Category.id_comp] at h2
      exact h2
    · intro e e' g h
      ext x
      apply functorHom_ext
      intro d' g'
      ext b
      change (ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d') (X.map g' (X.map g x)) =
        (ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d') (X.map (g ≫ g') x)
      rw [Category.assoc, sSet_map_comp_apply]
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e) (X.map (𝟙 e) x) = _
      rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- the cotensor `Y^K = [K, Y]` in `sSet` over itself. -/
def cotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

end SSetCotensor

section Comma

variable {A B D : SSet.{v}} (P : ArrowObject A) (f : B ⟶ A) (g : D ⟶ A)

/-- the comma `Hom_A(f, g)` of `D --g--> A <--f-- B` in `sSet`: the pullback of
`(p₁, p₀) : A^𝟚 ⟶ A × A` along `g × f`. -/
noncomputable abbrev commaObj : SSet.{v} :=
  pullback (lift P.cod P.dom) (g ⊗ₘ f)

/-- Characterisation: the comma square of `Hom_A(f, g)` is a pullback. -/
theorem isPullback_comma :
    IsPullback (pullback.fst _ _ : commaObj P f g ⟶ _)
      (lift (pullback.snd _ _ ≫ fst D B) (pullback.snd _ _ ≫ snd D B))
      (lift P.cod P.dom) (g ⊗ₘ f) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  exact IsPullback.of_hasPullback _ _

/-- Characterisation: `[X, -]` carries `lift f g` to `lift [X, f] [X, g]`, up to the product
comparison. -/
theorem ihom_map_lift_comp_prodComparison (X : SSet.{v}) {Z A₁ A₂ : SSet.{v}} (f : Z ⟶ A₁)
    (g : Z ⟶ A₂) :
    (ihom X).map (lift f g) ≫ prodComparison (ihom X) A₁ A₂ =
      lift ((ihom X).map f) ((ihom X).map g) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      lift_fst, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      lift_snd, lift_snd]

/-- The pullback `Hom_A(f, g)` is a comma in the simplicially enriched sense: every
`Map(X, -) = [X, -]` carries it to a pullback. -/
theorem isComma_commaObj :
    IsComma P f g (pullback.fst _ _ : commaObj P f g ⟶ _) (pullback.snd _ _ ≫ fst D B)
      (pullback.snd _ _ ≫ snd D B) := by
  intro X
  have h := (isPullback_comma P f g).map (ihom X)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (prodComparisonIso (ihom X) _ _)
    (prodComparisonIso (ihom X) _ _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
  · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
  · exact prodComparison_natural (ihom X) g f

end Comma

section Constant

variable {J : SSet.{v}} {A : SSet.{v}}

/-- The cotensor comparison sends the name of `δ : X ⟶ A^J` to the transpose of the whiskered
counit. -/
theorem eHomEquiv_comp_cotensorComparison {X : SSet.{v}} (AJ : Cotensor J A) (δ : X ⟶ AJ.obj) :
    eHomEquiv SSet δ ≫ cotensorComparison SSet AJ.counit X =
      MonoidalClosed.curry ((ρ_ J).hom ≫ AJ.counit ≫ eHomWhiskerRight SSet δ A) := by
  rw [cotensorComparison, ← MonoidalClosed.curry_natural_left, eHomWhiskerRight,
    ← braiding_leftUnitor, Category.assoc]
  congr 1

/-- Every cotensor `A^J` has a constant diagram map `Δ : A ⟶ A^J`, by its universal property. -/
theorem exists_isConstantDiagram (AJ : Cotensor J A) :
    ∃ δ : A ⟶ AJ.obj, IsConstantDiagram AJ δ := by
  have := AJ.isIso_comparison A
  refine ⟨(eHomEquiv SSet).symm (MonoidalClosed.curry ((ρ_ J).hom ≫
    SSet.const (homEquiv' A A (𝟙 A))) ≫ inv (cotensorComparison SSet AJ.counit A)), ?_⟩
  refine (cancel_epi (ρ_ J).hom).1 (MonoidalClosed.curry_injective ?_)
  rw [← eHomEquiv_comp_cotensorComparison, Equiv.apply_symm_apply, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- The constant-arrow map `Δ : A ⟶ A^𝟚` is a section of both evaluations. -/
theorem isConstantDiagram_comp_ev {P : ArrowObject A} {δ : A ⟶ P.obj}
    (h : IsConstantDiagram P δ) (i : Fin 2) : δ ≫ P.ev i = 𝟙 A := by
  apply (homEquiv' A A).injective
  have h' := congrArg (fun f => f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) h
  have hc : homEquiv' A A (δ ≫ P.ev i) = (eHomWhiskerRight SSet δ A).app _
      (P.counit.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) := by
    show (eHomEquiv SSet (δ ≫ P.ev i)).app _ PUnit.unit = _
    rw [← eHomEquiv_comp_eHomWhiskerRight]
    show (eHomWhiskerRight SSet δ A).app _ (homEquiv' P.obj A (P.ev i)) = _
    rw [ArrowObject.ev, Equiv.apply_symm_apply]
  rw [hc]
  refine h'.trans ?_
  have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  simp [SSet.const_app, h0]

end Constant

section Represented

variable {X A B : SSet.{v}} (a : X ⟶ A) (b : X ⟶ B)

/-- The right represented comma `Hom_B(B, b)` of `b : X ⟶ B` in `sSet`. -/
noncomputable def rightComma : RepresentedComma b where
  arr := cotensor Δ[1] B
  obj := commaObj (cotensor Δ[1] B) (𝟙 B) b
  φ := pullback.fst _ _
  leg := pullback.snd _ _ ≫ fst X B
  proj := pullback.snd _ _ ≫ snd X B
  isRightRepresentation := isComma_commaObj _ _ _

/-- The two-sided fibration `Hom_A(a, A) ×_X Hom_B(B, b) ↠ A × B` represented by a span
`A ←a– X –b→ B` of simplicial sets (Riehl–Verity, Definition 7.3.1): the left representation
`Hom_A(a, A)` and the right represented comma `Hom_B(B, b)` are strict pullbacks of the arrow
objects `[Δ¹, A]`, `[Δ¹, B]`, and their fibre product over `X` is the pullback of simplicial
sets. -/
noncomputable def represented : RepresentedTwoSidedFibration a b where
  arrA := cotensor Δ[1] A
  left := commaObj (cotensor Δ[1] A) a (𝟙 A)
  φ := pullback.fst _ _
  p₁ := pullback.snd _ _ ≫ fst A X
  p₀ := pullback.snd _ _ ≫ snd A X
  isLeftRepresentation := isComma_commaObj _ _ _
  right := rightComma b
  obj := pullback (pullback.snd _ _ ≫ snd A X : commaObj (cotensor Δ[1] A) a (𝟙 A) ⟶ X)
    (rightComma b).leg
  π₁ := pullback.fst _ _
  π₀ := pullback.snd _ _
  isPullback := IsPullback.of_hasPullback _ _

/-- The represented two-sided fibration carries the canonical element `(⌜id_a⌝, ⌜id_b⌝)`
(Riehl–Verity, Definition 7.3.1): the section of the projection to `X` whose components are the
identity 2-cells `Δa`, `Δb`, with `Δ` the constant-arrow maps into `[Δ¹, A]`, `[Δ¹, B]`. -/
theorem represented_exists_isCanonicalElement :
    ∃ e : X ⟶ (represented a b).obj, (represented a b).IsCanonicalElement e := by
  obtain ⟨δA, hA⟩ := exists_isConstantDiagram (cotensor Δ[1] A)
  obtain ⟨δB, hB⟩ := exists_isConstantDiagram (cotensor Δ[1] B)
  have hA0 := isConstantDiagram_comp_ev hA 0
  have hA1 := isConstantDiagram_comp_ev hA 1
  have hB0 := isConstantDiagram_comp_ev hB 0
  have hB1 := isConstantDiagram_comp_ev hB 1
  let eL : X ⟶ commaObj (cotensor Δ[1] A) a (𝟙 A) :=
    pullback.lift (a ≫ δA) (lift a (𝟙 X)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [ArrowObject.cod, hA1]
      · simp [ArrowObject.dom, hA0])
  let eR : X ⟶ commaObj (cotensor Δ[1] B) (𝟙 B) b :=
    pullback.lift (b ≫ δB) (lift (𝟙 X) b) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [ArrowObject.cod, hB1]
      · simp [ArrowObject.dom, hB0])
  have hL₁ : eL ≫ pullback.fst _ _ = a ≫ δA := pullback.lift_fst _ _ _
  have hL₂ : eL ≫ pullback.snd _ _ = lift a (𝟙 X) := pullback.lift_snd _ _ _
  have hR₁ : eR ≫ pullback.fst _ _ = b ≫ δB := pullback.lift_fst _ _ _
  have hR₂ : eR ≫ pullback.snd _ _ = lift (𝟙 X) b := pullback.lift_snd _ _ _
  have w : eL ≫ pullback.snd _ _ ≫ snd A X = eR ≫ (rightComma b).leg := by
    change _ = eR ≫ pullback.snd _ _ ≫ fst X B
    rw [reassoc_of% hL₂, reassoc_of% hR₂, lift_snd, lift_fst]
  refine ⟨pullback.lift eL eR w, ?_, δA, δB, hA, hB, ?_, ?_⟩
  · exact (pullback.lift_fst_assoc eL eR w _).trans
      ((reassoc_of% hL₂) (snd A X) |>.trans (lift_snd _ _))
  · exact (pullback.lift_fst_assoc eL eR w _).trans hL₁
  · exact (pullback.lift_snd_assoc eL eR w _).trans hR₁

end Represented

section Quasicategories

/-- The isofibrations of the ∞-cosmos of quasi-categories: the Joyal fibrations. -/
instance joyalFibrationsInst : CategoryWithFibrations SSet.{0} := ⟨SSet.joyalFibrations⟩

/-- The vertex `i` of `Δ[1]`. -/
noncomputable def vert (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.δ (1 - i))

/-- Model (Riehl–Verity, Definition 7.3.1, in the ∞-cosmos of quasi-categories): the two-sided
fibration `Hom_{Δ¹}(0, Δ¹) × Hom_{Δ¹}(Δ¹, 1) ↠ Δ¹ × Δ¹` represented by the span
`Δ¹ ←0– Δ⁰ –1→ Δ¹` of the two vertices of the walking arrow: the product of the coslice `0/Δ¹`
and the slice `Δ¹/1`, with arrow objects `[Δ¹, Δ¹]` and all commas strict pullbacks.
Catalogue: ht-def-two-sided-fibration-represented-by-a-and-b. -/
noncomputable def representedVertices : RepresentedTwoSidedFibration (vert 0) (vert 1) :=
  represented (vert 0) (vert 1)

/-- The canonical element `(⌜id_0⌝, ⌜id_1⌝) : Δ⁰ ⟶ (0/Δ¹) × (Δ¹/1)` of `representedVertices`,
lying over `(0, 1) : Δ⁰ ⟶ Δ¹ × Δ¹`. -/
theorem representedVertices_canonicalElement :
    ∃ e : (Δ[0] : SSet.{0}) ⟶ representedVertices.obj,
      representedVertices.IsCanonicalElement e ∧
        e ≫ representedVertices.leftLeg = vert 0 ∧ e ≫ representedVertices.rightLeg = vert 1 := by
  obtain ⟨e, he⟩ := represented_exists_isCanonicalElement (vert 0) (vert 1)
  exact ⟨e, he, TwoSidedSanity.isCanonicalElement_over _ he⟩

end Quasicategories

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.TwoSided

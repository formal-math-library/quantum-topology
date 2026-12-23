import Canon.AlgebraicTopology.Quasicategory.Cosmos.Yoneda

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra InfinityCosmos

namespace PrecompositionWidening

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The cotensor comparison sends the name of `δ : X ⟶ A^U` to the transpose of the whiskered
counit. -/
theorem eHomEquiv_comp_cotensorComparison {U : SSet.{v}} {A X : C} (T : Cotensor U A)
    (δ : X ⟶ T.obj) :
    eHomEquiv SSet δ ≫ cotensorComparison SSet T.counit X =
      MonoidalClosed.curry ((ρ_ U).hom ≫ T.counit ≫ eHomWhiskerRight SSet δ A) := by
  rw [cotensorComparison, ← MonoidalClosed.curry_natural_left, eHomWhiskerRight,
    ← braiding_leftUnitor, Category.assoc]
  congr 1

/-- Every `U ⟶ Fun(X, A)` is the whiskered counit of a map `X ⟶ A^U`. -/
theorem cotensor_exists_lift {U : SSet.{v}} {A X : C} (T : Cotensor U A)
    (c : U ⟶ sHom X A) : ∃ δ : X ⟶ T.obj, T.counit ≫ eHomWhiskerRight SSet δ A = c := by
  have := T.isIso_comparison X
  refine ⟨(eHomEquiv SSet).symm (MonoidalClosed.curry ((ρ_ U).hom ≫ c) ≫
    inv (cotensorComparison SSet T.counit X)), ?_⟩
  refine (cancel_epi (ρ_ U).hom).1 (MonoidalClosed.curry_injective ?_)
  rw [← eHomEquiv_comp_cotensorComparison, Equiv.apply_symm_apply, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- An isomorphism `m` is an equivalence: `m_*` has the inverse `(m⁻¹)_*`. -/
theorem isEquivalence_of_isIso {Q₁ Q₂ : C} (m : Q₁ ⟶ Q₂) [IsIso m] : IsEquivalence m := by
  intro X
  refine ⟨eHomWhiskerLeft SSet X (inv m), ?_, ?_⟩
  · rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]
    exact ⟨Iso.refl _⟩
  · rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]
    exact ⟨Iso.refl _⟩

end General

section Comma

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

/-- The counit `K ⟶ Map([K, Y], Y)` of the cotensor of `Y` by `K` in simplicial sets:
evaluation at a simplex of `K`. -/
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

/-- The cotensor `Y^K = [K, Y]` in simplicial sets over themselves. -/
def cotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

variable {E B : SSet.{v}} (p : E ⟶ B)

/-- The comma `Hom_B(B, p)` of a map `p : E ⟶ B` of simplicial sets, the pullback of
`(p₁, p₀) : [Δ¹, B] ⟶ B × B` along `p × 𝟙`. -/
noncomputable abbrev commaObj : SSet.{v} :=
  pullback (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
    (p ⊗ₘ 𝟙 B)

/-- The comma square of `Hom_B(B, p)` is a pullback. -/
theorem isPullback_comma :
    IsPullback (pullback.fst _ _ : commaObj p ⟶ _)
      (lift (pullback.snd _ _ ≫ fst E B) (pullback.snd _ _ ≫ snd E B))
      (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
      (p ⊗ₘ 𝟙 B) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  exact IsPullback.of_hasPullback _ _

/-- `[X, -]` carries `lift f g` to `lift [X, f] [X, g]`, up to the product comparison. -/
theorem ihom_map_lift_comp_prodComparison (X : SSet.{v}) {Z A₁ A₂ : SSet.{v}} (f : Z ⟶ A₁)
    (g : Z ⟶ A₂) :
    (ihom X).map (lift f g) ≫ prodComparison (ihom X) A₁ A₂ =
      lift ((ihom X).map f) ((ihom X).map g) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      lift_fst, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      lift_snd, lift_snd]

/-- The pullback `commaObj p` with its legs is a right representation `Hom_B(B, p)` of `p`: a
comma in every `Map(X, -) = [X, -]`. -/
theorem isRightRepresentation_comma :
    IsRightRepresentation (cotensor Δ[1] B) p (pullback.fst _ _ : commaObj p ⟶ _)
      (pullback.snd _ _ ≫ fst _ _) (pullback.snd _ _ ≫ snd _ _) := by
  intro X
  have h := (isPullback_comma p).map (ihom X)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (prodComparisonIso (ihom X) _ _)
    (prodComparisonIso (ihom X) _ _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
  · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
  · exact prodComparison_natural (ihom X) p (𝟙 _)

end Comma

section Empty

/-- Every map of simplicial sets as an isofibration (a choice of the ambient class, local to
this file). -/
abbrev allFibrations : CategoryWithFibrations SSet.{0} := ⟨⊤⟩

attribute [local instance] allFibrations

/-- Every map is an isofibration for `allFibrations`. -/
theorem fibration_all {X Y : SSet.{0}} (f : X ⟶ Y) : Fibration f := ⟨trivial⟩

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

/-- A simplicial set with a map into the empty one is initial. -/
def isInitialOfHomEmpty {Y : SSet.{0}} (g : Y ⟶ emptySSet) : IsInitial Y :=
  IsInitial.ofUniqueHom
    (fun Z => { app := fun n => ↾fun y => PEmpty.elim (g.app n y)
                naturality := fun _ _ _ => by ext y; exact PEmpty.elim (g.app _ y) })
    (fun _ _ => by ext n y; exact PEmpty.elim (g.app n y))

/-- The empty simplicial set is initial. -/
def isInitialEmpty : IsInitial emptySSet := isInitialOfHomEmpty (𝟙 _)

/-- The empty simplicial set is not terminal: `Δ[0]` has no map into it. -/
theorem not_isTerminal_emptySSet : IsEmpty (IsTerminal emptySSet) :=
  ⟨fun h => PEmpty.elim (SSet.yonedaEquiv (h.from Δ[0]))⟩

/-- The generalized element `∅ ⟶ Δ[1]` of `Δ[1]`: the unique map out of the empty (initial)
simplicial set. -/
def emptyElt : emptySSet ⟶ (Δ[1] : SSet.{0}) := isInitialEmpty.to _

/-- The represented comma `Hom_{Δ¹}(Δ¹, b)` of `b : ∅ ⟶ Δ¹`, as a pullback. -/
noncomputable def emptyComma : RepresentedComma emptyElt where
  arr := cotensor Δ[1] Δ[1]
  obj := commaObj emptyElt
  φ := pullback.fst _ _
  leg := pullback.snd _ _ ≫ fst _ _
  proj := pullback.snd _ _ ≫ snd _ _
  isRightRepresentation := isRightRepresentation_comma emptyElt

/-- The comma `Hom_{Δ¹}(Δ¹, b)` over the empty simplicial set is initial. -/
noncomputable def isInitialEmptyComma : IsInitial emptyComma.obj :=
  isInitialOfHomEmpty emptyComma.leg

/-- A map `[Δ¹, Hom_{Δ¹}(Δ¹, b)] ⟶ [Δ¹, Δ¹]` exists, induced by the domain projection, chosen
through
the universal property of the cotensor. -/
theorem exists_arrMap : ∃ g : (cotensor Δ[1] emptyComma.obj).obj ⟶ (cotensor Δ[1] Δ[1]).obj,
    (cotensor Δ[1] Δ[1]).counit ≫ eHomWhiskerRight SSet g Δ[1] =
      (cotensor Δ[1] emptyComma.obj).counit ≫
        eHomWhiskerLeft SSet (cotensor Δ[1] emptyComma.obj).obj emptyComma.proj :=
  cotensor_exists_lift _ _

/-- The arrow object of `Hom_{Δ¹}(Δ¹, b)` is initial: it maps to the comma by its domain. -/
noncomputable def isInitialArrE : IsInitial (cotensor Δ[1] emptyComma.obj).obj :=
  isInitialOfHomEmpty (ArrowObject.dom (cotensor Δ[1] emptyComma.obj) ≫ emptyComma.leg)

/-- The right comma `Hom_{Δ¹}(Δ¹, p₀)` of the domain projection `p₀` of `Hom_{Δ¹}(Δ¹, b)`,
with the internal-hom arrow objects. -/
noncomputable def emptyRightComma : RightComma emptyComma.proj where
  arrE := cotensor Δ[1] emptyComma.obj
  arrB := cotensor Δ[1] Δ[1]
  arrMap := exists_arrMap.choose
  isCotensorMap := exists_arrMap.choose_spec.symm
  dom_comm := isInitialArrE.hom_ext _ _
  cod_comm := isInitialArrE.hom_ext _ _
  obj := commaObj emptyComma.proj
  φ := pullback.fst _ _
  q₁ := pullback.snd _ _ ≫ fst _ _
  q₀ := pullback.snd _ _ ≫ snd _ _
  isRightRepresentation := isRightRepresentation_comma emptyComma.proj

/-- The point `⌜f⌝ : Δ[0] ⟶ [Δ¹, Δ¹]` named by the identity of `Δ¹`. -/
noncomputable def idArrow : (Δ[0] : SSet.{0}) ⟶ (cotensor Δ[1] Δ[1]).obj :=
  MonoidalClosed.curry (fst _ _)

/-- An initial object `E`, with `T` terminal and a point `g : T ⟶ B`, is the pullback of any
`p` along any point: the square with the identity on top is a pullback. -/
theorem isPullback_id_of_isInitial {E B T : SSet.{0}} (hE : IsInitial E) (hT : IsTerminal T)
    (p : E ⟶ B) (g : T ⟶ B) : IsPullback (𝟙 E) (hT.from E) p g :=
  IsPullback.of_isLimit (c := PullbackCone.mk (𝟙 E) (hT.from E) (hE.hom_ext _ _))
    (PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun _ => Category.comp_id _)
      (fun _ => hT.hom_ext _ _) (fun _ _ h _ => by simpa using h))

/-- Every arrow out of a simplicial set with a map into the empty one is cartesian, for every
isofibration (here every map). -/
theorem isCartesianArrow_of_hom_empty {E B X : SSet.{0}} (p : E ⟶ B) (P : ArrowObject E)
    (ψ : X ⟶ P.obj) (e : X ⟶ emptySSet) : IsCartesianArrow p P ψ := by
  refine ⟨fibration_all p, fun D Q₁ Q₂ u₁ v₁ u₂ v₂ m _ _ _ _ => ?_⟩
  have h₁ := isInitialOfHomEmpty (u₁ ≫ e)
  have h₂ := isInitialOfHomEmpty (u₂ ≫ e)
  have : IsIso m := ⟨⟨h₂.to _, h₁.hom_ext _ _, h₂.hom_ext _ _⟩⟩
  exact ⟨fibration_all m, isEquivalence_of_isIso m⟩

/-- Witness (1): at the generalized element `b : ∅ ⟶ Δ[1]`, whose domain is not terminal, the
predicate `IsPrecomposition` holds, with every map of simplicial sets an isofibration
(`allFibrations`, a local instance), with `⌜f⌝` the point named by the identity of `Δ¹`, both
fibres the comma itself with its identity, and `f^*` the identity. Degenerate: the comma and
both fibres are empty. -/
theorem isPrecomposition_emptyElt :
    emptyComma.IsPrecomposition emptyRightComma SSet.stdSimplex.isTerminalObj₀ idArrow
      (𝟙 emptyComma.obj) (𝟙 emptyComma.obj) (𝟙 emptyComma.obj) :=
  ⟨isPullback_id_of_isInitial isInitialEmptyComma _ _ _,
    isPullback_id_of_isInitial isInitialEmptyComma _ _ _,
    isInitialEmptyComma.to _,
    isCartesianArrow_of_hom_empty _ _ _ emptyComma.leg,
    isInitialEmptyComma.hom_ext _ _, isInitialEmptyComma.hom_ext _ _,
    isInitialEmptyComma.hom_ext _ _⟩

/-- The domain of the generalized element `emptyElt` is not terminal, so `b` is not an element
`1 → B` as the source's standing assumption asks. -/
theorem emptyElt_domain_not_terminal : IsEmpty (IsTerminal emptySSet) :=
  not_isTerminal_emptySSet

end Empty

end PrecompositionWidening

import Canon.CategoryTheory.Localization.Enriched.DiagramCategory.TwoSidedBar

universe w v u

namespace HomotopicalAlgebra.TwoSidedBarSanity

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

/-- The simplicial bar construction `B_•(D(−, d), D, F)` with the tensor `K₀ × −`. -/
noncomputable abbrev vertexBar {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D) :
    SimplicialObject Type :=
  SimplicialObject.twoSidedBar ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙
    curriedTensor Type) (yoneda.obj d ⋙ SimplicialObject.const Type) F

/-- The diagram `([m], [n]) ↦ Δ[n]₀ × B_m` whose coend is `B(D, D, F)(d)`. -/
noncomputable abbrev vertexBarDiagram {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ Type :=
  vertexBar F d ⋙ ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙
    curriedTensor Type).flip ⋙ (Functor.whiskeringLeft SimplexCategory SSet Type).obj
      SSet.stdSimplex

/-- The chain `d⃗` of a simplex of `B_•(D(−, d), D, F)`. -/
noncomputable def vertexBarChain {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D)
    (n : SimplexCategoryᵒᵖ) : (vertexBar F d).obj n ⟶ ComposableArrows D n.unop.len :=
  Limits.Sigma.desc fun e ↦ ↾fun _ ↦ e

/-- `θ^*` on `B_•(D(−, d), D, F)` restricts the chain along `θ`. -/
theorem vertexBarChain_map {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D)
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (vertexBar F d).map θ ≫ vertexBarChain F d m =
      vertexBarChain F d n ≫ ↾fun e ↦ θ.unop.toOrderHom.monotone.functor ⋙ e :=
  Limits.Sigma.hom_ext _ _ fun e ↦ by
    dsimp only [vertexBar, SimplicialObject.twoSidedBar, vertexBarChain]
    rw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc,
      Limits.Sigma.ι_desc_assoc]
    rfl

/-- The object of `D` at which the weight vertex sits in the chain. -/
noncomputable def vertexBarObj {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D) :
    coend (vertexBarDiagram F d) ⟶ D :=
  coend.desc (fun j ↦ ↾fun y ↦
      (vertexBarChain F d (op j) y.2).obj ((SSet.stdSimplex.objEquiv y.1).toOrderHom 0))
    (fun i j f ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, b⟩ ↦ by
      have := ConcreteCategory.congr_hom (vertexBarChain_map F d f.op) b
      change (vertexBarChain F d (op i) ((vertexBar F d).map f.op b)).obj
          ((SSet.stdSimplex.objEquiv v).toOrderHom 0) =
        (vertexBarChain F d (op j) b).obj
          ((SSet.stdSimplex.objEquiv (SSet.stdSimplex.map f |>.app (op ⦋0⦌) v)).toOrderHom 0)
      exact congrArg (fun c : ComposableArrows D i.len ↦
        c.obj ((SSet.stdSimplex.objEquiv v).toOrderHom 0)) this)

/-- The `0`-simplex `(e, g : e ⟶ d, x)` of `B(D, D, F)(d)`. -/
noncomputable def vertexBarPoint {D : Type} [SmallCategory D] (F : D ⥤ Type) (d e : D)
    (g : e ⟶ d) (x : F.obj e) : coend (vertexBarDiagram F d) :=
  coend.ι (vertexBarDiagram F d) ⦋0⦌
    ((SSet.stdSimplex.objEquiv.symm (𝟙 _),
        Limits.Sigma.ι (fun e' : ComposableArrows D 0 ↦
          ((yoneda.obj d ⋙ SimplicialObject.const Type).prod F ⋙ Functor.uncurry.obj
            ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)).obj
              (op (e'.obj (Fin.last _)), e'.obj 0)) (ComposableArrows.mk₀ e) (g, x)) :
      (SSet.stdSimplex.{0}.obj ⦋0⦌).obj (op ⦋0⦌) × (vertexBar F d).obj (op ⦋0⦌))

/-- The chain of the summand `d⃗` is `d⃗`. -/
theorem vertexBarChain_ι {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D)
    (n : SimplexCategoryᵒᵖ) (e : ComposableArrows D n.unop.len)
    (y : (e.obj (Fin.last _) ⟶ d) × F.obj (e.obj 0)) :
    vertexBarChain F d n (Limits.Sigma.ι (fun e' : ComposableArrows D n.unop.len ↦
      ((yoneda.obj d ⋙ SimplicialObject.const Type).prod F ⋙ Functor.uncurry.obj
        ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)).obj
          (op (e'.obj (Fin.last _)), e'.obj 0)) e y) = e := by
  unfold vertexBarChain
  exact ConcreteCategory.congr_hom (Limits.Sigma.ι_desc (fun e ↦ ↾fun _ ↦ e) e) _

/-- The point `(e, g, x)` sits at `e`. -/
theorem vertexBarObj_point {D : Type} [SmallCategory D] (F : D ⥤ Type) (d e : D)
    (g : e ⟶ d) (x : F.obj e) : vertexBarObj F d (vertexBarPoint F d e g x) = e := by
  unfold vertexBarObj vertexBarPoint
  refine (ConcreteCategory.congr_hom
    (coend.ι_desc (F := vertexBarDiagram F d) _ _ ⦋0⦌) _).trans ?_
  exact congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0)
    (vertexBarChain_ι F d (op ⦋0⦌) (ComposableArrows.mk₀ e) (g, x))

/-- The augmentation `B_n(D(−, d), D, F) → F(d)`, `(d⃗, g, x) ↦ F(d₀ → dₙ → d)(x)`. -/
noncomputable def vertexBarLevelAug {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D)
    (n : SimplexCategoryᵒᵖ) : (vertexBar F d).obj n ⟶ F.obj d :=
  Limits.Sigma.desc fun e ↦ ↾fun y ↦
    F.map (e.map (homOfLE (Fin.zero_le _)) ≫ (y.1 : e.obj (Fin.last _) ⟶ d)) y.2

/-- The levelwise augmentation is a map to the constant simplicial object. -/
theorem vertexBarLevelAug_map {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D)
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (vertexBar F d).map θ ≫ vertexBarLevelAug F d m = vertexBarLevelAug F d n :=
  Limits.Sigma.hom_ext _ _ fun e ↦ by
    dsimp only [vertexBar, SimplicialObject.twoSidedBar, vertexBarLevelAug]
    rw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    change F.map (_ ≫ _ ≫ (y.1 : e.obj (Fin.last _) ⟶ d)) (F.map _ y.2) =
      F.map (_ ≫ (y.1 : e.obj (Fin.last _) ⟶ d)) y.2
    rw [← Functor.map_comp_apply, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun h ↦ F.map (h ≫ (y.1 : e.obj (Fin.last _) ⟶ d)) y.2) ?_
    change (e.map _ ≫ e.map _) ≫ e.map _ = e.map _
    rw [← e.map_comp, ← e.map_comp]
    rfl

/-- The augmentation `ε : B(D, D, F)(d) → F(d)` (tensor `K₀ × −`). -/
noncomputable def vertexBarAugApp {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D) :
    coend (vertexBarDiagram F d) ⟶ F.obj d :=
  coend.desc (fun j ↦ ↾fun y ↦ vertexBarLevelAug F d (op j) y.2)
    (fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun y ↦
      ConcreteCategory.congr_hom (vertexBarLevelAug_map F d f.op) y.2)

/-- The levelwise augmentation is natural in `d`. -/
theorem vertexBarLevelAug_naturality {D : Type} [SmallCategory D] (F : D ⥤ Type) {d d' : D}
    (k : d ⟶ d') (n : SimplexCategoryᵒᵖ) :
    (SimplicialObject.twoSidedBarMap
        ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)
        (Functor.whiskerRight (yoneda.map k) (SimplicialObject.const Type)) (𝟙 F)).app n ≫
      vertexBarLevelAug F d' n = vertexBarLevelAug F d n ≫ F.map k :=
  Limits.Sigma.hom_ext _ _ fun e ↦ by
    dsimp only [SimplicialObject.twoSidedBarMap, vertexBarLevelAug]
    erw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    change F.map (_ ≫ ((y.1 : e.obj (Fin.last _) ⟶ d) ≫ k)) y.2 =
      F.map k (F.map (_ ≫ (y.1 : e.obj (Fin.last _) ⟶ d)) y.2)
    rw [← Functor.map_comp_apply, Category.assoc]

/-- The levelwise augmentation is natural in `F`. -/
theorem vertexBarLevelAug_naturality_left {D : Type} [SmallCategory D] {F G : D ⥤ Type}
    (α : F ⟶ G) (d : D) (n : SimplexCategoryᵒᵖ) :
    (SimplicialObject.twoSidedBarMap
        ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)
        (Functor.whiskerRight (yoneda.map (𝟙 d)) (SimplicialObject.const Type)) α).app n ≫
      vertexBarLevelAug G d n = vertexBarLevelAug F d n ≫ α.app d :=
  Limits.Sigma.hom_ext _ _ fun e ↦ by
    dsimp only [SimplicialObject.twoSidedBarMap, vertexBarLevelAug]
    erw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    change G.map (_ ≫ ((y.1 : e.obj (Fin.last _) ⟶ d) ≫ 𝟙 d)) (α.app _ y.2) =
      α.app d (F.map (_ ≫ (y.1 : e.obj (Fin.last _) ⟶ d)) y.2)
    rw [Category.comp_id]
    exact (NatTrans.naturality_apply α _ _).symm

/-- `vertexBarAugApp` on the summand `j`. -/
@[reassoc]
theorem ι_vertexBarAugApp {D : Type} [SmallCategory D] (F : D ⥤ Type) (d : D)
    (j : SimplexCategory) :
    coend.ι (vertexBarDiagram F d) j ≫ vertexBarAugApp F d =
      ↾fun y ↦ vertexBarLevelAug F d (op j) y.2 :=
  coend.ι_desc _ _ j

/-- The augmentation `ε : B(D, D, −) ⟶ 𝟭` (tensor `K₀ × −`). -/
noncomputable def vertexBarAug {D : Type} [SmallCategory D] :
    SimplicialObject.barResolution (D := D)
      ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type) ⟶ 𝟭 _ where
  app F :=
    { app d := vertexBarAugApp F d
      naturality d d' k := coend.hom_ext fun j ↦ by
        dsimp only [SimplicialObject.barResolution]
        erw [coend.ι_map_assoc, ι_vertexBarAugApp, ι_vertexBarAugApp_assoc]
        refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
        exact ConcreteCategory.congr_hom (vertexBarLevelAug_naturality F k (op j)) y.2 }
  naturality F G α := NatTrans.ext (funext fun d ↦ coend.hom_ext fun j ↦ by
    dsimp only [SimplicialObject.barResolution]
    erw [coend.ι_map_assoc, ι_vertexBarAugApp, ι_vertexBarAugApp_assoc]
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    exact ConcreteCategory.congr_hom (vertexBarLevelAug_naturality_left α d (op j)) y.2)

/-- Distinguishes: for the walking arrow `0 ⟶ 1`, `T(K, Y) = K₀ × Y`, any homotopical structure
on `Set` and any deformations, the resolution of the one-point diagram has two distinct points
at `1` (the `0`-simplices at the objects `0` and `1`), where the identity resolution has one. -/
theorem TwoSidedBarHomotopicalStructure.exists_ne_bar_obj_walkingArrow :
    ∀ [HomotopicalCategory Type] (Q : LeftDeformation Type) (R : RightDeformation Type)
      (S : TwoSidedBarHomotopicalStructure (Fin 2)
        ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type) Q R),
      ∃ x y : (S.bar.obj ((Functor.const (Fin 2)).obj PUnit)).obj 1, x ≠ y := by
  intro _ Q R S
  let F : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj PUnit
  let e := (S.barIso.app F).app 1
  let B := ((SimplicialObject.barResolution
    ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)).obj F).obj 1
  let p₀ : B := vertexBarPoint F 1 0 (homOfLE (by decide)) PUnit.unit
  let p₁ : B := vertexBarPoint F 1 1 (𝟙 _) PUnit.unit
  let o : B ⟶ Fin 2 := vertexBarObj F 1
  refine ⟨e.inv p₀, e.inv p₁, fun h ↦ ?_⟩
  have h' := congrArg (fun z ↦ o (e.hom z)) h
  simp only [Iso.inv_hom_id_apply] at h'
  have h₀ : o p₀ = 0 := vertexBarObj_point F 1 0 _ _
  have h₁ : o p₁ = 1 := vertexBarObj_point F 1 1 _ _
  exact absurd (h₀.symm.trans (h'.trans h₁)) (by decide)

/-- Near miss: the identity resolution, which is a bar structure with a free resolution for every
`(Q, R)`, is not tied to `B(D, D, −)` (walking arrow, `T(K, Y) = K₀ × Y`). -/
theorem TwoSidedBarHomotopicalStructure.not_exists_bar_eq_id_walkingArrow :
    ∀ [HomotopicalCategory Type] (Q : LeftDeformation Type) (R : RightDeformation Type),
      ¬ ∃ S : TwoSidedBarHomotopicalStructure (Fin 2)
        ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type) Q R,
        S.bar = 𝟭 _ := by
  intro _ Q R ⟨S, hS⟩
  obtain ⟨x, y, hxy⟩ := TwoSidedBarHomotopicalStructure.exists_ne_bar_obj_walkingArrow Q R S
  revert x y
  rw [hS]
  exact fun x y hxy ↦ hxy (Subsingleton.elim (α := PUnit) x y)

/-- Characterisation: the left deformation of a tied bar structure is `B(D, D, Q−)`, up to the
isomorphism `barIso` whiskered by the pointwise `Q`. -/
theorem TwoSidedBarHomotopicalStructure.leftDeformation_functor_iso {D : Type w}
    [SmallCategory D] {M : Type u} [Category.{v} M] [HomotopicalCategory M]
    [HasCoproducts.{w} M] [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H]
    {T : SSet.{w} ⥤ M ⥤ M} {Q : LeftDeformation M} {R : RightDeformation M}
    (S : TwoSidedBarHomotopicalStructure D T Q R) :
    Nonempty (S.leftDeformation.functor ≅
      (Q.pointwise D).functor ⋙ SimplicialObject.barResolution T) :=
  ⟨Functor.isoWhiskerLeft (Q.pointwise D).functor S.barIso⟩

/-- The weak equivalences of `Set` with `Ho Set = {∅ ⟶ *}`: the maps `f : X ⟶ Y` with
`Y` nonempty only if `X` is. -/
def nonemptyEquivalences : MorphismProperty Type := fun X Y _ => Nonempty Y → Nonempty X

/-- `Set` with its (−1)-truncated homotopy theory is homotopical. -/
@[instance_reducible]
def setHomotopical : HomotopicalCategory Type where
  weakEquivalences := fun _ _ p => nonemptyEquivalences p
  isMultiplicative :=
    { id_mem := fun _ h => h
      comp_mem := fun _ _ hXY hYZ hZ => hXY (hYZ hZ) }
  twoOutOfSix := ⟨fun p q _ hpq hqr =>
    ⟨fun ⟨b⟩ => hpq ⟨q b⟩,
      fun hZ => let ⟨a⟩ := hpq hZ; ⟨p a⟩,
      fun hT => let ⟨b⟩ := hqr hT; ⟨q b⟩,
      fun hT => let ⟨b⟩ := hqr hT; hpq ⟨q b⟩⟩⟩

attribute [local instance 1000] setHomotopical

/-- The identity left deformation of `Set` (every set is cofibrant). -/
def idLeftDeformation : LeftDeformation Type where
  functor := 𝟭 _
  ι := 𝟙 _
  weakEquivalence_ι_app _ := fun h => h

/-- The identity right deformation of `Set` (every set is fibrant). -/
def idRightDeformation : RightDeformation Type where
  functor := 𝟭 _
  ι := 𝟙 _
  weakEquivalence_ι_app _ := fun h => h

/-- The bar `Set`-homotopical structure on `WalkingSpan ⥤ Set` tied to the two-sided bar
construction `B(D, D, −)` for the tensor `T(K, Y) = K₀ × Y`, with its augmentation
`(d⃗, g, x) ↦ F(d₀ → dₙ → d)(x)`, for the identity deformations of `Set` with its (−1)-truncated
homotopy theory (the augmentation at `F` is onto: `x ↦ (d, 𝟙_d, x)`).

Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
noncomputable def setSpanTwoSidedBar_prepWitness :
    TwoSidedBarHomotopicalStructure WalkingSpan
      ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)
      idLeftDeformation idRightDeformation where
  bar := SimplicialObject.barResolution
    ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌) ⋙ curriedTensor Type)
  augmentation := vertexBarAug
  weakEquivalence_augmentation_app F := (weakEquivalences_functorCategory_iff WalkingSpan _).2
    fun d ⟨x⟩ ↦ ⟨vertexBarPoint F d d (𝟙 d) x⟩
  barIso := Iso.refl _

end HomotopicalAlgebra.TwoSidedBarSanity

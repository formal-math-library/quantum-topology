import Canon.AlgebraicTopology.SimplicialCategory.Functor
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

universe v u u₁ u₂

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

namespace CategoryTheory.SimplicialFunctorSanity

section EnrichedLevel

/-- `C ⥤ C_0` is bijective on morphisms: `C_0` is the underlying category of `C`. -/
theorem toLevel_zero_map_bijective {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (x y : C) : Function.Bijective ((toLevel C (op ⦋0⦌)).map : (x ⟶ y) → _) :=
  (homEquiv' x y).bijective

/-- In `2[A]_•`, the category at level `n` has `2[A]_n(0, 1) = A_n` (the `n`-simplices). -/
theorem simplicialObject_twoObjects_hom (A : SSet.{v}) (n : SimplexCategoryᵒᵖ) :
    ((show ((simplicialObject (TwoObjects A)).obj n : Type) from false) ⟶
      (show ((simplicialObject (TwoObjects A)).obj n : Type) from true)) = A.obj n :=
  rfl

end EnrichedLevel

section Functor

variable {C : Type u₁} [EnrichedCategory SSet.{v} C] {D : Type u₂} [EnrichedCategory SSet.{v} D]

/-- The levelwise functors of a simplicial functor commute with the simplicial operators:
`θ^* ∘ F_n = F_m ∘ θ^*`. -/
theorem level_comp_levelMap (F : SimplicialFunctor C D) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    SimplicialFunctor.level F n ⋙ levelMap D θ = levelMap C θ ⋙ SimplicialFunctor.level F m :=
  Functor.hext (fun _ => rfl) fun x y f =>
    heq_of_eq (NatTrans.naturality_apply (F.map x y) θ f).symm

/-- The levelwise functors of the identity simplicial functor are identities. -/
theorem level_id (n : SimplexCategoryᵒᵖ) :
    SimplicialFunctor.level (EnrichedFunctor.id SSet.{v} C) n = 𝟭 (EnrichedLevel C n) :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The `n`-simplex components `α_x` of a simplicial natural transformation are natural for the
levelwise functors: `F_n(f) ≫ α_y = α_x ≫ G_n(f)` in `D_n`. -/
theorem naturality_level {F G : SimplicialFunctor C D} (α : SimplicialNatTrans F G)
    (n : SimplexCategoryᵒᵖ) {x y : C} (f : (show EnrichedLevel C n from x) ⟶ (show EnrichedLevel C n from y)) :
    @CategoryStruct.comp (EnrichedLevel D n) _ (F.obj x) (F.obj y) (G.obj y)
        ((SimplicialFunctor.level F n).map f) ((α.app y).app n PUnit.unit) =
      @CategoryStruct.comp (EnrichedLevel D n) _ (F.obj x) (G.obj x) (G.obj y)
        ((α.app x).app n PUnit.unit) ((SimplicialFunctor.level G n).map f) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality x y) n) ⟨PUnit.unit, f⟩

/-- Conversely, vertices `a_x ∈ D(Fx, Gx)₀` whose `n`-simplex components are natural for the
levelwise functors `F_n, G_n` at every level `n` form a simplicial natural transformation. -/
theorem exists_simplicialNatTrans_of_level {F G : SimplicialFunctor C D}
    (a : ∀ x : C, 𝟙_ SSet.{v} ⟶ (F.obj x ⟶[SSet.{v}] G.obj x))
    (h : ∀ (n : SimplexCategoryᵒᵖ) {x y : C}
      (f : (show EnrichedLevel C n from x) ⟶ (show EnrichedLevel C n from y)),
      @CategoryStruct.comp (EnrichedLevel D n) _ (F.obj x) (F.obj y) (G.obj y)
          ((SimplicialFunctor.level F n).map f) ((a y).app n PUnit.unit) =
        @CategoryStruct.comp (EnrichedLevel D n) _ (F.obj x) (G.obj x) (G.obj y)
          ((a x).app n PUnit.unit) ((SimplicialFunctor.level G n).map f)) :
    ∃ α : SimplicialNatTrans F G, ∀ x, α.app x = a x :=
  ⟨{ app := a, naturality := fun x y => by ext n ⟨⟨⟩, f⟩; exact h n f }, fun _ => rfl⟩

/-- Over a simplicial category with no objects there is exactly one simplicial natural
transformation between any two simplicial functors. -/
theorem simplicialNatTrans_of_isEmpty [IsEmpty C] (F G : SimplicialFunctor C D) :
    Nonempty (SimplicialNatTrans F G) ∧ Subsingleton (SimplicialNatTrans F G) :=
  ⟨⟨{ app := fun x => isEmptyElim x, naturality := fun x => isEmptyElim x }⟩,
    ⟨fun α β => by cases α; cases β; congr; funext x; exact isEmptyElim x⟩⟩

end Functor

section Diagrams

open Enriched.FunctorCategory Limits

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {I : Type v} [SmallCategory I]

/-- Levelwise description of `Map(X, Y)` in `C^I`: through the projections of the end
`enrichedHom`, its `n`-simplices are the natural transformations `X ⋙ toLevel C n ⟶ Y ⋙ toLevel C n`
(families of `n`-simplices of `C(Xi, Yi)` natural for the degenerate images of `X(u)`, `Y(u)`). -/
theorem diagramCategory_hom_obj_equiv (X Y : I ⥤ C) (n : SimplexCategory) :
    ∃ e : (EnrichedCategory.Hom (V := SSet.{v}) (C := DiagramCategory C I) X Y).obj (op n) ≃
        (X ⋙ toLevel C (op n) ⟶ Y ⋙ toLevel C (op n)),
      ∀ s i, (e s).app i = (enrichedHomπ SSet.{v} X Y i).app (op n) s := by
  refine ⟨{ toFun := fun s =>
              { app := fun i => (enrichedHomπ SSet.{v} X Y i).app (op n) s
                naturality := fun i j u => ?_ }
            invFun := fun α => SSet.yonedaEquiv
              (end_.lift (fun i => SSet.yonedaEquiv.symm (α.app i)) fun i j u => ?_)
            left_inv := fun s => ?_
            right_inv := fun α => ?_ }, fun _ _ => rfl⟩
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (enrichedHom_condition SSet.{v} X Y u) (op n)) s).symm
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
    exact congr_arg SSet.yonedaEquiv.symm (α.naturality u).symm
  · apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine end_.hom_ext fun i => ?_
    rw [end_.lift_π, SSet.yonedaEquiv_symm_comp]
    rfl
  · ext i
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congr_arg SSet.yonedaEquiv (end_.lift_π _ _ i)).trans (Equiv.apply_symm_apply _ _))

/-- For `I` the terminal category, `Map(x, y)` in `C^I` is `C(x, y)`: the projection of the end
is bijective on `n`-simplices. -/
theorem diagramCategory_const_bijective (x y : C) (n : SimplexCategory) :
    Function.Bijective (fun s : (EnrichedCategory.Hom (V := SSet.{v})
        (C := DiagramCategory C (Discrete PUnit.{v + 1}))
        ((Functor.const (Discrete PUnit.{v + 1})).obj x)
        ((Functor.const (Discrete PUnit.{v + 1})).obj y)).obj (op n) =>
      (enrichedHomπ SSet.{v} _ _ ⟨⟨⟩⟩).app (op n) s) := by
  let X := (Functor.const (Discrete PUnit.{v + 1})).obj x ⋙ toLevel C (op n)
  let Y := (Functor.const (Discrete PUnit.{v + 1})).obj y ⋙ toLevel C (op n)
  obtain ⟨e, he⟩ := diagramCategory_hom_obj_equiv (C := C)
    ((Functor.const (Discrete PUnit.{v + 1})).obj x)
    ((Functor.const (Discrete PUnit.{v + 1})).obj y) n
  refine ⟨fun s t h => e.injective (NatTrans.ext (funext fun i =>
      (he s i).trans (h.trans (he t i).symm))), fun g =>
    ⟨e.symm (Discrete.natTrans (F := X) (G := Y) fun _ => g), ?_⟩⟩
  exact (he _ _).symm.trans (by rw [Equiv.apply_symm_apply]; rfl)

/-- A natural transformation `τ : X ⟶ Y`, as a vertex of `Map(X, Y)` in `C^I`, has the vertices
`τ_i ∈ C(Xi, Yi)₀` as its components. -/
theorem diagramCategory_eHomEquiv_π {X Y : I ⥤ C} (τ : X ⟶ Y) (i : I) :
    eHomEquiv SSet.{v} (C := DiagramCategory C I) τ ≫ enrichedHomπ SSet.{v} X Y i =
      eHomEquiv SSet.{v} (τ.app i) :=
  homEquiv_apply_π SSet.{v} τ i

end Diagrams

section Powered

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A non-example: `2[∅]` (objects `0, 1`, no morphisms between them) has no initial object, so it
is not simplicially powered (a tensor `∅ ⊗ X` would be initial). -/
theorem not_simpliciallyPowered_twoObjects_empty :
    ¬ SimpliciallyPowered (ForgetEnrichment SSet.{v}
      (TwoObjects ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{v + 1}))) := by
  intro h
  let K : SSet.{v} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{v + 1}
  let m := ForgetEnrichment.of SSet.{v} (C := TwoObjects K) false
  let T := (h.toTensored.nonempty_tensor K m).some
  let t : TwoObjects K := ForgetEnrichment.to SSet.{v} T.obj
  let n := ForgetEnrichment.of SSet.{v} (C := TwoObjects K) !t
  let e : K ⟶ (m ⟶[SSet.{v}] n) :=
    { app _ := TypeCat.ofHom fun x => PEmpty.elim x
      naturality _ _ _ := by ext x; exact PEmpty.elim x }
  let w : 𝟙_ SSet.{v} ⟶ (ihom K).obj (m ⟶[SSet.{v}] n) :=
    MonoidalClosed.curry (CartesianMonoidalCategory.fst K (𝟙_ SSet.{v}) ≫ e)
  have x := ((w ≫ (T.homIso n).inv).app (op ⦋0⦌) PUnit.unit)
  change (EnrichedCategory.Hom (V := SSet.{v}) (C := TwoObjects K) t !t).obj (op ⦋0⦌) at x
  revert x
  cases t <;> exact fun x => PEmpty.elim x

/-- Dugger's axiom: in a simplicially powered category, `C(X ⊗ K, Y) ≅ C(X, F(K, Y))` for a tensor
`X ⊗ K` and a cotensor `F(K, Y)`. -/
theorem simpliciallyPowered_homIso [SimpliciallyPowered C] (K : SSet.{v}) (X Y : C) :
    ∃ (T : EnrichedTensor SSet.{v} K X) (P : EnrichedCotensor SSet.{v} K Y),
      Nonempty ((T.obj ⟶[SSet.{v}] Y) ≅ (X ⟶[SSet.{v}] P.obj)) :=
  ⟨(EnrichedCategory.Tensored.nonempty_tensor K X).some,
    (EnrichedCategory.Cotensored.nonempty_cotensor K Y).some, ⟨EnrichedTensor.homIsoCotensor _ _⟩⟩

end Powered

section Two

variable (A : SSet.{v})

/-- `2[A](0, 1) = A`. -/
theorem twoObjects_hom_zero_one :
    EnrichedCategory.Hom (V := SSet.{v}) (C := TwoObjects A) false true = A :=
  rfl

/-- `2[A](1, 0)` is empty: it has no `n`-simplices. -/
theorem isEmpty_twoObjects_hom_one_zero (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((EnrichedCategory.Hom (V := SSet.{v}) (C := TwoObjects A) true false).obj n) :=
  ⟨fun x => PEmpty.elim x⟩

/-- `2[A](0, 0)` is a point: it has at most one `n`-simplex. -/
theorem subsingleton_twoObjects_hom_zero_zero (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{v}) (C := TwoObjects A) false false).obj n) :=
  ⟨fun _ _ => rfl⟩

/-- `2[f]` is `f` on `2[A](0, 1)`. -/
theorem twoObjects_map_zero_one {B : SSet.{v}} (f : A ⟶ B) :
    (TwoObjects.map f).map false true = f :=
  rfl

/-- `2[𝟙 A]` is the identity simplicial functor of `2[A]`. -/
theorem twoObjects_map_id : TwoObjects.map (𝟙 A) = EnrichedFunctor.id SSet.{v} (TwoObjects A) := by
  change EnrichedFunctor.mk _ _ _ _ = EnrichedFunctor.mk _ _ _ _
  congr 1
  funext i j
  cases i <;> cases j <;> rfl

end Two

end CategoryTheory.SimplicialFunctorSanity

open CategoryTheory MonoidalCategory Functor

namespace HT.Witnesses.AlgebraicTopology.SimplicialCategory.Functor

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

section Tensor

variable (K X : SSet.{v})

/-- The unit `K ⟶ Map(X, X × K)` of the tensor of `K` and `X` in `sSet`: an `k`-simplex `a`
goes to the map `x ↦ (x, a)` (restricted along the index). -/
def tensorUnit : K ⟶ EnrichedCategory.Hom (V := SSet.{v}) X (X ⊗ K) where
  app k := ↾fun a =>
    { app := fun d f => ↾fun x => (x, K.map f a)
      naturality := by
        intro d e g f
        ext x
        exact Prod.ext rfl (sSet_map_comp_apply K f g a) }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext x
    exact Prod.ext rfl (sSet_map_comp_apply K f g a).symm

/-- The tensor comparison `Map(X × K, Y) ⟶ [K, Map(X, Y)]` is currying, on elements. -/
theorem tensorComparison_apply (Y : SSet.{v}) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((tensorComparison SSet.{v} (tensorUnit K X) Y).app k φ).app d f a).app e g x) =
      φ.app e (f ≫ g) (x, K.map g a) :=
  rfl

/-- The tensor comparison `Map(X × K, Y) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_tensorComparison (Y : SSet.{v}) :
    IsIso (tensorComparison SSet.{v} (tensorUnit K X) Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro d f
    ext ⟨x, a⟩
    have := congrArg (fun ψ => (ψ.app d f a).app d (𝟙 d) x) h
    simp [tensorComparison_apply] at this
    exact this
  · intro ψ
    refine ⟨{ app := fun d f => ↾fun p => (ψ.app d f p.2).app d (𝟙 d) p.1, naturality := ?_ }, ?_⟩
    · intro d e g f
      ext ⟨x, a⟩
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      have h2 := ConcreteCategory.congr_hom ((ψ.app d f a).naturality g (𝟙 d)) x
      dsimp at h1 h2 ⊢
      change ((ψ.app e (f ≫ g)) (K.map g a)).app e (𝟙 e) (X.map g x) = _
      rw [h1, functorHom_map_app, Category.comp_id]
      rw [Category.id_comp] at h2
      exact h2
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change ((ψ.app e (f ≫ g)) (K.map g a)).app e (𝟙 e) x = _
      rw [h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The tensor `K ⊗ X = X × K` in `sSet` over itself. -/
def tensor : EnrichedTensor SSet.{v} K X where
  obj := X ⊗ K
  unit := tensorUnit K X
  isIso_comparison := isIso_tensorComparison K X

end Tensor

section Cotensor

variable (K Y : SSet.{v})

/-- The counit `K ⟶ Map([K, Y], Y)` of the cotensor of `Y` by `K` in `sSet`: evaluation at a
simplex of `K`. -/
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

/-- The cotensor `Y^K = [K, Y]` in `sSet` over itself. -/
def cotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

/-- The category of simplicial sets, with Mathlib's simplicial structure, is simplicially
powered: tensored by `K ⊗ X = X × K` and cotensored by `Y^K = [K, Y]` (Dugger, *A primer on
homotopy colimits*, Definition 16.3; Riehl, *Categorical homotopy theory*, Example 3.7.5). -/
theorem simpliciallyPowered_sSet : SimplicialCategory.SimpliciallyPowered SSet.{v} where
  nonempty_tensor K X := ⟨tensor K X⟩
  nonempty_cotensor K Y := ⟨cotensor K Y⟩

end HT.Witnesses.AlgebraicTopology.SimplicialCategory.Functor


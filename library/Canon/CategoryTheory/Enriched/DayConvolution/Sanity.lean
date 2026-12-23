import Canon.CategoryTheory.Enriched.DayConvolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Topology.Category.TopCat.Monoidal

universe w u u₁

open CategoryTheory MonoidalCategory Limits EnrichedCopresheaf
open scoped MonoidalClosed

namespace CategoryTheory.DayConvolutionSanity

/-- For `V = Type` (unit a point) the underlying set of `X` is `X` itself. -/
theorem underlyingSet_type (X : Type u) :
    Nonempty ((MonoidalCategory.underlyingSet (Type u)).obj X ≃ X) :=
  ⟨{ toFun := fun (f : 𝟙_ (Type u) ⟶ X) => f PUnit.unit
     invFun := fun x => (↾fun _ => x : 𝟙_ (Type u) ⟶ X)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The underlying set of an internal hom `[A, B]` is the hom-set `V(A, B)`. -/
theorem underlyingSet_ihom {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
    (A B : V) : Nonempty ((MonoidalCategory.underlyingSet V).obj ((ihom A).obj B) ≃ (A ⟶ B)) :=
  ⟨MonoidalClosed.curryHomEquiv'.symm⟩

/-- For `V = Top` (unit a point) the underlying set of `X` is the set of points of `X`. -/
theorem underlyingSet_topCat (X : TopCat.{u}) :
    Nonempty ((MonoidalCategory.underlyingSet TopCat.{u}).obj X ≃ X) :=
  ⟨{ toFun := fun (f : 𝟙_ TopCat.{u} ⟶ X) => f (PUnit.unit : TopCat.of PUnit.{u + 1})
     invFun := fun x => TopCat.ofHom ⟨fun _ => x, continuous_const⟩
     left_inv := fun (f : 𝟙_ TopCat.{u} ⟶ X) => by
       exact ConcreteCategory.hom_ext _ _ fun y =>
         congrArg f (Subsingleton.elim (α := PUnit.{u + 1}) y _)
     right_inv := fun _ => rfl }⟩

/-- For `V = Ab` (as `ℤ`-modules, unit `ℤ`) the underlying set of `M` is the set of
elements of `M`. -/
theorem underlyingSet_moduleCat_int (M : ModuleCat.{0} ℤ) :
    Nonempty ((MonoidalCategory.underlyingSet (ModuleCat.{0} ℤ)).obj M ≃ M) :=
  ⟨{ toFun := fun (f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ M) => f.hom (1 : ℤ)
     invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M x)
     left_inv := fun (f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ M) => by
       exact ModuleCat.hom_ext (LinearMap.ext_ring (LinearMap.toSpanSingleton_apply_one _ _ _))
     right_inv := fun x => LinearMap.toSpanSingleton_apply_one ℤ M x }⟩

section Initial

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {D : Type u₁} [EnrichedCategory V D]

/-- `A ⊗ B` is initial when `A` is (`B ⊗ -` is a left adjoint; braided `V`). -/
theorem isInitial_tensor_left [BraidedCategory V] {A : V} (hA : IsInitial A) (B : V) :
    Nonempty (IsInitial (A ⊗ B)) := by
  have := (ihom.adjunction B).leftAdjoint_preservesColimits.{0, 0}
  exact ⟨(IsInitial.isInitialObj (tensorLeft B) A hA).ofIso (β_ B A)⟩

/-- An object of `D*` with initial values is initial: the components out of it are unique and
`V`-natural because `X(d) ⊗ D(d, e)` is initial. -/
theorem isInitial_of_isInitial_obj [BraidedCategory V] (X : EnrichedCopresheaf V D)
    (hX : ∀ d, Nonempty (IsInitial (X.obj d))) : Nonempty (IsInitial X) := by
  have h := fun d => (hX d).some
  refine ⟨IsInitial.ofUniqueHom (fun Z => Hom.mk (fun d => (h d).to _) (fun d e => ?_))
    (fun Z f => Hom.ext (funext fun d => (h d).hom_ext _ _))⟩
  exact (isInitial_tensor_left (h d) _).some.hom_ext _ _

/-- Initial objects of `D*` are objectwise initial: they are isomorphic to the constant
`V`-functor at `∅`. -/
theorem isInitial_obj_of_isInitial [HasInitial V] [BraidedCategory V] {X : EnrichedCopresheaf V D}
    (hX : IsInitial X) (d : D) : Nonempty (IsInitial (X.obj d)) := by
  let E : EnrichedCopresheaf V D :=
    { obj := fun _ => ⊥_ V
      map := fun d e => MonoidalClosed.curry ((isInitial_tensor_left initialIsInitial _).some.to _)
      map_id := fun d => MonoidalClosed.uncurry_injective
        ((isInitial_tensor_left initialIsInitial _).some.hom_ext _ _)
      map_comp := fun d e f => MonoidalClosed.uncurry_injective
        ((isInitial_tensor_left initialIsInitial _).some.hom_ext _ _) }
  obtain ⟨hE⟩ := isInitial_of_isInitial_obj E (fun _ => ⟨initialIsInitial⟩)
  let e := hX.uniqueUpToIso hE
  exact ⟨initialIsInitial.ofIso ⟨e.inv.app d, e.hom.app d,
    by rw [← comp_app, e.inv_hom_id, id_app], by rw [← comp_app, e.hom_inv_id, id_app]⟩⟩

/-- The two naturality conditions match under `curry'`: Mathlib's `𝟙_ V`-graded one (curried,
through `eComp`) and that of `D*` (uncurried actions). -/
theorem curry'_naturality_iff [BraidedCategory V] {K x x' y y' : V} (φ : K ⟶ (ihom x).obj x')
    (ψ : K ⟶ (ihom y).obj y') (a : x ⟶ y) (b : x' ⟶ y') :
    ((β_ (𝟙_ V) K).hom ≫ (φ ⊗ₘ MonoidalClosed.curry' b) ≫ MonoidalClosed.comp x x' y' =
      (MonoidalClosed.curry' a ⊗ₘ ψ) ≫ MonoidalClosed.comp x y y') ↔
    (a ▷ K ≫ MonoidalClosed.uncurry ψ = MonoidalClosed.uncurry φ ≫ b) := by
  rw [tensorHom_def, tensorHom_def', Category.assoc, Category.assoc,
    MonoidalClosed.whiskerLeft_curry'_comp, MonoidalClosed.curry'_whiskerRight_comp,
    rightUnitor_naturality_assoc, braiding_rightUnitor_assoc,
    leftUnitor_naturality_assoc, cancel_epi, ← MonoidalClosed.uncurry_injective.eq_iff,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq, eq_comm]

/-- The bijection between morphisms of `D*` and Mathlib's `𝟙_ V`-graded `V`-natural
transformations: components transposed along `curry'`. -/
noncomputable def homEquivGradedNatTrans [BraidedCategory V] (X Y : EnrichedCopresheaf V D) :
    (X ⟶ Y) ≃ GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V)) (X : EnrichedFunctor V D V) Y where
  toFun f :=
    { app := fun d => MonoidalClosed.curry' (f.app d)
      naturality := fun d e =>
        (curry'_naturality_iff (X.map d e) (Y.map d e) (f.app d) (f.app e)).2 (f.naturality d e) }
  invFun g := Hom.mk (fun d => MonoidalClosed.uncurry' (g.app d)) (fun d e => by
    have := g.naturality d e
    rw [← MonoidalClosed.curry'_uncurry' (g.app d), ← MonoidalClosed.curry'_uncurry' (g.app e)]
      at this
    exact (curry'_naturality_iff (X.map d e) (Y.map d e) _ _).1 this)
  left_inv f := Hom.ext (funext fun d => MonoidalClosed.uncurry'_curry' _)
  right_inv g := GradedNatTrans.ext (funext fun d => MonoidalClosed.curry'_uncurry' _)

/-- Agreement with Mathlib: for braided `V`, morphisms of `D*` are exactly Mathlib's
`𝟙_ V`-graded `V`-natural transformations `GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V))`
(components transposed along `curry'`, the two naturality conditions matched). -/
theorem homEquiv_gradedNatTrans [BraidedCategory V] (X Y : EnrichedCopresheaf V D) :
    Nonempty ((X ⟶ Y) ≃
      GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V)) (X : EnrichedFunctor V D V) Y) :=
  ⟨homEquivGradedNatTrans X Y⟩
end Initial

section EnrichedEnd

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [BraidedCategory V]
  {D : Type w} [EnrichedCategory V D] (X Y : EnrichedCopresheaf V D)
  [HasEnrichedEnd (M := V) (X : EnrichedFunctor V D V) Y]

/-- The bijection `u(∫_d V(Xd, Yd)) ≃ D*(X, Y)`: a point of the earlier enriched end is a
`𝟙_ V`-graded wedge (representability), which is a morphism of `D*` (`homEquivGradedNatTrans`). -/
noncomputable def underlyingSetEnrichedEndEquiv :
    (MonoidalCategory.underlyingSet V).obj (enrichedEnd (M := V) (X : EnrichedFunctor V D V) Y) ≃
      (X ⟶ Y) :=
  ((enrichedNatTransYoneda (X : EnrichedFunctor V D V) Y).reprW.app
      (Opposite.op (𝟙_ V))).toEquiv.trans (homEquivGradedNatTrans X Y).symm

/-- Schwede, Construction C.1: the set `D*(X, Y)` of `V`-natural transformations is the underlying
set `u(D*(X, Y))` of the `V`-object `D*(X, Y) = ∫_d V(Xd, Yd)` (the earlier enriched end). -/
theorem underlyingSet_enrichedEnd_equiv :
    Nonempty ((MonoidalCategory.underlyingSet V).obj
      (enrichedEnd (M := V) (X : EnrichedFunctor V D V) Y) ≃ (X ⟶ Y)) :=
  ⟨underlyingSetEnrichedEndEquiv X Y⟩

/-- The bijection is the expected one: the point of `∫_d V(Xd, Yd)` corresponding to
`f : X ⟶ Y`, composed with the projection `π_d`, is `curry' (f(d)) : 𝟙 → V(Xd, Yd)`. -/
theorem underlyingSetEnrichedEndEquiv_symm_comp_π (f : X ⟶ Y) (d : D) :
    (underlyingSetEnrichedEndEquiv X Y).symm f ≫
        enrichedEnd.π (M := V) (X : EnrichedFunctor V D V) Y d =
      MonoidalClosed.curry' (f.app d) := by
  let F := enrichedNatTransYoneda (X : EnrichedFunctor V D V) Y
  let g := (underlyingSetEnrichedEndEquiv X Y).symm f
  have hg : (F.reprW.app (Opposite.op (𝟙_ V))).hom g = homEquivGradedNatTrans X Y f :=
    (homEquivGradedNatTrans X Y).symm_apply_eq.1
      ((underlyingSetEnrichedEndEquiv X Y).apply_symm_apply f)
  have h := congrArg (fun σ => GradedNatTrans.app σ d) (F.reprW_hom_app (Opposite.op (𝟙_ V)) g)
  change ((F.reprW.app (Opposite.op (𝟙_ V))).hom g).app d = _ at h
  rw [hg] at h
  exact h.symm

end EnrichedEnd

section TypeBase

variable {D : Type u₁} [EnrichedCategory (Type u) D]

/-- For `V = Type`, a family `a(d) : X(d) → Y(d)` is a morphism of `D*` exactly when it is
equivariant: `a(e)(x · φ) = a(d)(x) · φ` for the actions `X(d) × D(d, e) → X(e)`. -/
theorem exists_hom_type_iff (X Y : EnrichedCopresheaf (Type u) D) (a : ∀ d, X.obj d ⟶ Y.obj d) :
    (∃ f : X ⟶ Y, ∀ d, f.app d = a d) ↔
      ∀ (d e : D) (x : X.obj d) (φ : d ⟶[Type u] e),
        a e (MonoidalClosed.uncurry (X.map d e) (x, φ)) =
          MonoidalClosed.uncurry (Y.map d e) (a d x, φ) := by
  constructor
  · rintro ⟨f, hf⟩ d e x φ
    rw [← hf, ← hf]
    exact (types_congr_hom (f.naturality d e) (x, φ)).symm
  · intro h
    exact ⟨Hom.mk a (fun d e => ConcreteCategory.hom_ext _ _ fun p => (h d e p.1 p.2).symm),
      fun _ => rfl⟩

/-- For `V = Type`, a bimorphism is equivariant in both variables:
`b(d', e')(x · φ, y · ψ) = b(d, e)(x, y) · (φ ⊕ ψ)`. -/
theorem bimorphism_type_apply
    {plus : EnrichedFunctor (Type u) (EnrichedTensorProduct (Type u) D D) D}
    {X Y Z : EnrichedCopresheaf (Type u) D} (b : Bimorphism plus X Y Z) (d d' e e' : D)
    (x : X.obj d) (y : Y.obj e) (φ : d ⟶[Type u] d') (ψ : e ⟶[Type u] e') :
    b.app d' e' (MonoidalClosed.uncurry (X.map d d') (x, φ),
        MonoidalClosed.uncurry (Y.map e e') (y, ψ)) =
      MonoidalClosed.uncurry (Z.map _ _) (b.app d e (x, y), plus.map (d, e) (d', e') (φ, ψ)) :=
  types_congr_hom (b.naturality d d' e e') ((x, y), (φ, ψ))
end TypeBase

section DStar

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {D : Type u₁} [EnrichedCategory V D]

/-- A morphism of `D*` with invertible components is invertible: the inverse components are
again `V`-natural. -/
theorem isIso_of_isIso_app {X Y : EnrichedCopresheaf V D} (f : X ⟶ Y) [∀ d, IsIso (f.app d)] :
    IsIso f := by
  refine ⟨⟨EnrichedCopresheaf.Hom.mk (fun d => inv (f.app d)) (fun d e => ?_), ?_, ?_⟩⟩
  · rw [← cancel_mono (f.app e)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← f.naturality, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  · exact EnrichedCopresheaf.Hom.ext (funext fun d => IsIso.hom_inv_id (f.app d))
  · exact EnrichedCopresheaf.Hom.ext (funext fun d => IsIso.inv_hom_id (f.app d))

variable [SymmetricCategory V]

/-- Two tensorings of `Y` by `A` are related by the morphism of `D*` with components
`φ'_d⁻¹ ∘ φ_d`: the comparison of the objectwise identifications is `V`-natural. -/
theorem tensoring_exists_hom {Y : EnrichedCopresheaf V D} {A : V} (T T' : Tensoring Y A) :
    ∃ f : T.obj ⟶ T'.obj, ∀ d, f.app d = (T.iso d).hom ≫ (T'.iso d).inv :=
  ⟨EnrichedCopresheaf.Hom.mk (fun d => (T.iso d).hom ≫ (T'.iso d).inv) (fun d e => by
    rw [← cancel_mono (T'.iso e).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, T.action, T'.action]
    rw [← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]),
    fun _ => rfl⟩

/-- Tensoring by the unit: `Y ⊗ 𝟙 → Y`, with components the right unitors, is a morphism of
`D*` (the unit isomorphism of the action of `V` on `D*`). -/
theorem tensoring_exists_hom_unit {Y : EnrichedCopresheaf V D} (T : Tensoring Y (𝟙_ V)) :
    ∃ f : T.obj ⟶ Y, ∀ d, f.app d = (T.iso d).hom ≫ (ρ_ (Y.obj d)).hom :=
  ⟨EnrichedCopresheaf.Hom.mk (fun d => (T.iso d).hom ≫ (ρ_ (Y.obj d)).hom) (fun d e => by
    rw [reassoc_of% (T.action d e), rightUnitor_naturality, braiding_tensorUnit_left,
      comp_whiskerRight]
    monoidal), fun _ => rfl⟩

variable {plus : EnrichedFunctor V (EnrichedTensorProduct V D D) D}

/-- Postcomposing a bimorphism with an identity does nothing. -/
theorem bimorphism_postcomp_id {X Y Z : EnrichedCopresheaf V D} (b : Bimorphism plus X Y Z) :
    b.postcomp (𝟙 Z) = b :=
  Bimorphism.ext (funext fun d => funext fun e => Category.comp_id (b.app d e))

/-- Postcomposition of bimorphisms is functorial in the target. -/
theorem bimorphism_postcomp_comp {X Y Z Z' Z'' : EnrichedCopresheaf V D}
    (b : Bimorphism plus X Y Z) (f : Z ⟶ Z') (g : Z' ⟶ Z'') :
    b.postcomp (f ≫ g) = (b.postcomp f).postcomp g :=
  Bimorphism.ext (funext fun _ => funext fun _ => (Category.assoc _ _ _).symm)

/-- Pre- and postcomposition of bimorphisms commute. -/
theorem bimorphism_precomp_postcomp {X X' Y Y' Z Z' : EnrichedCopresheaf V D}
    (b : Bimorphism plus X' Y' Z) (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (b.precomp f g).postcomp h = (b.postcomp h).precomp f g :=
  Bimorphism.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- Degenerate case: with `X` objectwise initial there is at most one bimorphism `(X, Y) → Z`. -/
theorem bimorphism_subsingleton_of_isInitial {X Y Z : EnrichedCopresheaf V D}
    (hX : ∀ d, Nonempty (IsInitial (X.obj d))) : Subsingleton (Bimorphism plus X Y Z) :=
  ⟨fun _ _ => Bimorphism.ext (funext fun d => funext fun _ =>
    (isInitial_tensor_left (hX d).some _).some.hom_ext _ _)⟩

/-- Box products are unique up to isomorphism. -/
theorem boxProduct_nonempty_iso {X Y : EnrichedCopresheaf V D} (P Q : BoxProduct plus X Y) :
    Nonempty (P.obj ≅ Q.obj) := by
  obtain ⟨f, hf⟩ := (P.isUniversal Q.obj).2 Q.bimorphism
  obtain ⟨g, hg⟩ := (Q.isUniversal P.obj).2 P.bimorphism
  beta_reduce at hf hg
  refine ⟨⟨f, g, (P.isUniversal P.obj).1 ?_, (Q.isUniversal Q.obj).1 ?_⟩⟩
  · beta_reduce
    rw [bimorphism_postcomp_comp, hf, hg, bimorphism_postcomp_id]
  · beta_reduce
    rw [bimorphism_postcomp_comp, hg, hf, bimorphism_postcomp_id]

/-- Box products are unique up to unique isomorphism: any two box products of `X` and `Y` are
related by a unique isomorphism that carries one universal bimorphism to the other. -/
theorem boxProduct_existsUnique_iso {X Y : EnrichedCopresheaf V D} (P Q : BoxProduct plus X Y) :
    ∃! e : P.obj ≅ Q.obj, P.bimorphism.postcomp e.hom = Q.bimorphism := by
  obtain ⟨f, hf⟩ := (P.isUniversal Q.obj).2 Q.bimorphism
  obtain ⟨g, hg⟩ := (Q.isUniversal P.obj).2 P.bimorphism
  beta_reduce at hf hg
  refine ⟨⟨f, g, (P.isUniversal P.obj).1 ?_, (Q.isUniversal Q.obj).1 ?_⟩, hf, fun e he => ?_⟩
  · beta_reduce
    rw [bimorphism_postcomp_comp, hf, hg, bimorphism_postcomp_id]
  · beta_reduce
    rw [bimorphism_postcomp_comp, hg, hf, bimorphism_postcomp_id]
  · exact Iso.ext ((P.isUniversal Q.obj).1 (he.trans hf.symm))

/-- Degenerate case: if `X` is objectwise initial, so is every box product `X □ Y` (it is
initial in `D*`). -/
theorem boxProduct_isInitial {X Y : EnrichedCopresheaf V D}
    (hX : ∀ d, Nonempty (IsInitial (X.obj d))) (P : BoxProduct plus X Y) :
    Nonempty (IsInitial P.obj) := by
  have hXY : ∀ d e, IsInitial (X.obj d ⊗ Y.obj e) := fun d e =>
    (isInitial_tensor_left (hX d).some _).some
  let b : ∀ Z, Bimorphism plus X Y Z := fun Z =>
    { app := fun d e => (hXY d e).to _
      naturality := fun d _ e _ => (isInitial_tensor_left (hXY d e) _).some.hom_ext _ _ }
  exact ⟨IsInitial.ofUniqueHom (fun Z => ((P.isUniversal Z).2 (b Z)).choose)
    (fun Z _ => (P.isUniversal Z).1 ((bimorphism_subsingleton_of_isInitial (Z := Z) hX).elim _ _))⟩

/-- `f □ g` satisfies its defining equation `(f □ g)(d ⊕ e) ∘ i = i' ∘ (f(d) ⊗ g(e))`. -/
theorem boxProductMap_spec {X X' Y Y' : EnrichedCopresheaf V D} (P : BoxProduct plus X Y)
    (P' : BoxProduct plus X' Y') (f : X ⟶ X') (g : Y ⟶ Y') (d e : D) :
    P.bimorphism.app d e ≫ (P.map P' f g).app (plus.obj (d, e)) =
      (f.app d ⊗ₘ g.app e) ≫ P'.bimorphism.app d e :=
  congrFun (congrFun (congrArg Bimorphism.app
    ((P.isUniversal P'.obj).2 (P'.bimorphism.precomp f g)).choose_spec) d) e

/-- `𝟙 □ 𝟙 = 𝟙`. -/
theorem boxProductMap_id {X Y : EnrichedCopresheaf V D} (P : BoxProduct plus X Y) :
    P.map P (𝟙 X) (𝟙 Y) = 𝟙 P.obj := by
  apply (P.isUniversal P.obj).1
  beta_reduce
  rw [bimorphism_postcomp_id]
  exact ((P.isUniversal P.obj).2 (P.bimorphism.precomp (𝟙 X) (𝟙 Y))).choose_spec.trans
    (Bimorphism.ext (funext fun d => funext fun e => by
      simp only [Bimorphism.precomp, id_app, tensorHom_id, id_whiskerRight, Category.id_comp]))

/-- `(f' ∘ f) □ (g' ∘ g) = (f' □ g') ∘ (f □ g)`: with `boxProductMap_id`, chosen box products
form a bifunctor. -/
theorem boxProductMap_comp {X X' X'' Y Y' Y'' : EnrichedCopresheaf V D} (P : BoxProduct plus X Y)
    (P' : BoxProduct plus X' Y') (P'' : BoxProduct plus X'' Y'') (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    P.map P'' (f ≫ f') (g ≫ g') = P.map P' f g ≫ P'.map P'' f' g' := by
  have hmap : ∀ {X X' Y Y' : EnrichedCopresheaf V D} (P : BoxProduct plus X Y)
      (P' : BoxProduct plus X' Y') (f : X ⟶ X') (g : Y ⟶ Y'),
      P.bimorphism.postcomp (P.map P' f g) = P'.bimorphism.precomp f g := fun P P' f g =>
    ((P.isUniversal P'.obj).2 (P'.bimorphism.precomp f g)).choose_spec
  apply (P.isUniversal P''.obj).1
  beta_reduce
  rw [bimorphism_postcomp_comp, hmap, hmap, bimorphism_precomp_postcomp, hmap]
  exact Bimorphism.ext (funext fun d => funext fun e => by
    simp only [Bimorphism.precomp, comp_app, tensorHom_comp_tensorHom_assoc])

/-- The symmetry isomorphism of coherence data is determined by the symmetry of `D`. -/
theorem braiding_unique {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y}
    (c c' : BoxProduct.Coherence B) (h : c.symm = c'.symm) (X Y : EnrichedCopresheaf V D) :
    c.braiding X Y = c'.braiding X Y := by
  apply Iso.ext
  apply ((B X Y).isUniversal _).1
  beta_reduce
  ext d e
  simp only [Bimorphism.postcomp]
  rw [c.braiding_spec, c'.braiding_spec, h]

/-- The unit is a strict right unit: `X □ 0* ≅ X`. -/
theorem rightUnit_nonempty_iso {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y}
    (c : BoxProduct.Coherence B) (X : EnrichedCopresheaf V D) : Nonempty ((B X c.unit).obj ≅ X) :=
  boxProduct_nonempty_iso (B X c.unit) ⟨X, c.rightUnit X, c.rightUnit_isUniversal X⟩

/-- The two identifications `0* □ 0* ≅ 0*`, through the left and through the right unit
bimorphism, coincide. -/
theorem unit_boxProduct_iso_eq {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y}
    (c : BoxProduct.Coherence B) (e e' : (B c.unit c.unit).obj ≅ c.unit)
    (he : (B c.unit c.unit).bimorphism.postcomp e.hom = c.leftUnit c.unit)
    (he' : (B c.unit c.unit).bimorphism.postcomp e'.hom = c.rightUnit c.unit) : e = e' :=
  Iso.ext (((B c.unit c.unit).isUniversal c.unit).1 (he.trans (c.leftUnit_unit.trans he'.symm)))

/-- Degenerate case: for `D` without objects there are no coherence data (they name a
unit object `0` of `D`). -/
theorem coherence_isEmpty [IsEmpty D]
    (B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y) :
    IsEmpty (BoxProduct.Coherence B) :=
  ⟨fun c => isEmptyElim c.zero⟩

/-- Degenerate case: for objectwise initial `X`, the box product `X □ 0*` with the unit of
coherence data is initial in `D*`. -/
theorem boxProduct_unit_isInitial {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y}
    (c : BoxProduct.Coherence B) {X : EnrichedCopresheaf V D}
    (hX : ∀ d, Nonempty (IsInitial (X.obj d))) : Nonempty (IsInitial (B X c.unit).obj) :=
  boxProduct_isInitial hX (B X c.unit)

/-- Degenerate case: `Y` itself, with the inverse right unitors, is a tensoring of `Y` by `𝟙`. -/
theorem tensoring_unit_nonempty (Y : EnrichedCopresheaf V D) : Nonempty (Tensoring Y (𝟙_ V)) :=
  ⟨{ obj := Y
     iso := fun d => (ρ_ (Y.obj d)).symm
     action := fun d e => by
       simp only [Iso.symm_hom]
       rw [rightUnitor_inv_naturality, braiding_tensorUnit_left]
       monoidal }⟩

/-- The associativity isomorphism of the action of `V` on `D*`: `Y ⊗ (A ⊗ B) ≅ (Y ⊗ A) ⊗ B`, with
components the associators `α⁻¹ : Y(d) ⊗ (A ⊗ B) → (Y(d) ⊗ A) ⊗ B`. -/
theorem tensoring_assoc (Y : EnrichedCopresheaf V D) (A B : V) :
    ∃ f : (tensoring Y (A ⊗ B)).obj ⟶ (tensoring (tensoring Y A).obj B).obj,
      IsIso f ∧ ∀ d, f.app d = (α_ (Y.obj d) A B).inv := by
  let f : (tensoring Y (A ⊗ B)).obj ⟶ (tensoring (tensoring Y A).obj B).obj :=
    EnrichedCopresheaf.Hom.mk (fun d => (α_ (Y.obj d) A B).inv) (fun d e => by
      dsimp only [tensoring]
      erw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry]
      rw [BraidedCategory.braiding_tensor_left_hom]
      monoidal)
  have : ∀ d, IsIso (f.app d) := fun d => inferInstanceAs (IsIso (α_ (Y.obj d) A B).inv)
  exact ⟨f, isIso_of_isIso_app f, fun _ => rfl⟩

open scoped MonoidalRightAction in
/-- The action of `V` on `D*` is the tensoring on objects: `Y ⊙ᵣ A = Y ⊗ A`, with
`(Y ⊙ᵣ A)(d) = Y(d) ⊗ A`. -/
theorem actionObj_obj (Y : EnrichedCopresheaf V D) (A : V) (d : D) :
    (Y ⊙ᵣ A).obj d = Y.obj d ⊗ A :=
  rfl

open scoped MonoidalRightAction in
/-- The action is functorial in both variables, with components `(f ⊙ᵣₘ a)(d) = f(d) ⊗ a`. -/
theorem actionHom_app {Y Y' : EnrichedCopresheaf V D} {A A' : V} (f : Y ⟶ Y') (a : A ⟶ A')
    (d : D) : (f ⊙ᵣₘ a).app d = f.app d ⊗ₘ a :=
  (tensorHom_def _ _).symm

open scoped MonoidalRightAction in
/-- The associativity isomorphism of the action has components `α⁻¹ : Y(d) ⊗ (A ⊗ B) →
(Y(d) ⊗ A) ⊗ B`, and is natural in `(Y, A, B)`. -/
theorem actionAssocIso_hom_app {Y Y' : EnrichedCopresheaf V D} {A A' B B' : V} (f : Y ⟶ Y')
    (a : A ⟶ A') (b : B ⟶ B') (d : D) :
    (αᵣ Y A B).hom.app d = (α_ (Y.obj d) A B).inv ∧
      (f ⊙ᵣₘ (a ⊗ₘ b)) ≫ (αᵣ Y' A' B').hom = (αᵣ Y A B).hom ≫ ((f ⊙ᵣₘ a) ⊙ᵣₘ b) :=
  ⟨rfl, MonoidalRightAction.actionAssocIso_hom_naturality f a b⟩

open scoped MonoidalRightAction in
/-- The unit isomorphism of the action has components `ρ : Y(d) ⊗ 𝟙 → Y(d)`, and is natural in
`Y`. -/
theorem actionUnitIso_hom_app {Y Y' : EnrichedCopresheaf V D} (f : Y ⟶ Y') (d : D) :
    (ρᵣ[V] Y).hom.app d = (ρ_ (Y.obj d)).hom ∧ (ρᵣ[V] Y).hom ≫ f = (f ⊵ᵣ 𝟙_ V) ≫ (ρᵣ[V] Y').hom :=
  ⟨rfl, MonoidalRightAction.actionUnitIso_hom_naturality f⟩

end DStar

section Dimension

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {D : Type u₁} [EnrichedCategory V D] (δ : DimensionFunction V D)

/-- An underlying morphism `d → e` lowering the dimension forces `𝟙_V` to map to every object
(so in `V = Type`, `Top`, `Ab`-like bases such morphisms do not exist). -/
theorem dimension_no_maps_down (d e : D) (h : δ.dim e < δ.dim d)
    (φ : ForgetEnrichment.of V d ⟶ ForgetEnrichment.of V e) (A : V) : Nonempty (𝟙_ V ⟶ A) := by
  obtain ⟨hI⟩ := δ.isInitial_hom d e h
  exact ⟨ForgetEnrichment.homTo (W := V) φ ≫ hI.to A⟩

/-- Every object is isomorphic to the chosen representative of its dimension. -/
theorem iso_rep_dim (d : D) :
    Nonempty (ForgetEnrichment.of V d ≅ ForgetEnrichment.of V (δ.rep (δ.dim d))) :=
  δ.iso_of_dim_eq _ _ (δ.dim_rep _).symm

end Dimension

section Truncation

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {D : Type u₁} [EnrichedCategory V D]

/-- Uncurrying a composite through the internal composition of `V`. -/
theorem uncurry_tensorHom_comp {x y z P Q : V} (a : P ⟶ (ihom x).obj y)
    (b : Q ⟶ (ihom y).obj z) :
    MonoidalClosed.uncurry ((a ⊗ₘ b) ≫ MonoidalClosed.comp x y z) =
      (α_ x P Q).inv ≫ MonoidalClosed.uncurry a ▷ Q ≫ MonoidalClosed.uncurry b := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
    tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc]
  rfl

/-- `A ⊗ B` is initial when `B` is (`A ⊗ -` is a left adjoint). -/
theorem isInitial_tensor_right {B : V} (hB : IsInitial B) (A : V) :
    Nonempty (IsInitial (A ⊗ B)) := by
  have := (ihom.adjunction A).leftAdjoint_preservesColimits.{0, 0}
  exact ⟨IsInitial.isInitialObj (tensorLeft A) B hB⟩

variable [HasInitial V] [BraidedCategory V] (Y : EnrichedCopresheaf V D) (p : D → Prop)
  [DecidablePred p] (hp : ∀ x y, p x → ¬ p y → Nonempty (IsInitial (x ⟶[V] y)))

/-- The values of the truncation of `Y` to `p`: `Y(x)` on `p`, `∅` off `p`. -/
noncomputable def truncationObj (x : D) : V := if p x then Y.obj x else ⊥_ V

/-- On `p` the truncation agrees with `Y`. -/
noncomputable def truncationIso {x : D} (h : p x) : truncationObj Y p x ≅ Y.obj x :=
  eqToIso (if_pos h)

/-- Off `p` the truncation is initial. -/
noncomputable def truncation_isInitial' {x : D} (h : ¬ p x) : IsInitial (truncationObj Y p x) :=
  initialIsInitial.ofIso (eqToIso (if_neg h).symm)

include hp in
/-- Off `p × p`, the source `T(x) ⊗ D(x, y)` of the action of the truncation is initial. -/
theorem truncation_isInitial_src (x y : D) (h : ¬ (p x ∧ p y)) :
    Nonempty (IsInitial (truncationObj Y p x ⊗ (x ⟶[V] y))) := by
  by_cases hx : p x
  · exact isInitial_tensor_right (hp x y hx fun hy => h ⟨hx, hy⟩).some _
  · exact isInitial_tensor_left (truncation_isInitial' Y p hx) _

include hp in
/-- Off `p × p × p`, the source `T(x) ⊗ D(x, y) ⊗ D(y, z)` of the composite action is initial. -/
theorem truncation_isInitial_src₂ (x y z : D) (h : ¬ (p x ∧ p y ∧ p z)) :
    Nonempty (IsInitial (truncationObj Y p x ⊗ ((x ⟶[V] y) ⊗ (y ⟶[V] z)))) := by
  by_cases hx : p x
  · refine isInitial_tensor_right ?_ _
    by_cases hy : p y
    · exact (isInitial_tensor_right (hp y z hy fun hz => h ⟨hx, hy, hz⟩).some _).some
    · exact (isInitial_tensor_left (hp x y hx hy).some _).some
  · exact isInitial_tensor_left (truncation_isInitial' Y p hx) _

/-- The truncation of `Y` to an upward-closed `p` (`D(x, y)` initial for `p x`, `¬ p y`): `Y` on
`p`, `∅` off `p`. -/
noncomputable def truncation : EnrichedCopresheaf V D where
  obj := truncationObj Y p
  map x y := if h : p x ∧ p y then
      MonoidalClosed.curry ((truncationIso Y p h.1).hom ▷ _ ≫ MonoidalClosed.uncurry (Y.map x y) ≫
        (truncationIso Y p h.2).inv)
    else MonoidalClosed.curry ((truncation_isInitial_src Y p hp x y h).some.to _)
  map_id x := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    change _ = MonoidalClosed.uncurry (MonoidalClosed.curry _)
    rw [MonoidalClosed.uncurry_curry]
    by_cases hx : p x
    · rw [dif_pos ⟨hx, hx⟩, MonoidalClosed.uncurry_curry, whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_natural_left_assoc, Y.map_id,
        MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq,
        MonoidalClosed.uncurry_curry, rightUnitor_naturality_assoc, Iso.hom_inv_id,
        Category.comp_id]
    · exact (isInitial_tensor_left (truncation_isInitial' Y p hx) _).some.hom_ext _ _
  map_comp x y z := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    change _ = MonoidalClosed.uncurry ((_ ⊗ₘ _) ≫ MonoidalClosed.comp _ _ _)
    rw [uncurry_tensorHom_comp]
    by_cases h : p x ∧ p y ∧ p z
    · rw [dif_pos ⟨h.1, h.2.2⟩, dif_pos ⟨h.1, h.2.1⟩, dif_pos h.2, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_natural_left_assoc, Y.map_comp,
        MonoidalClosed.enrichedCategorySelf_comp, uncurry_tensorHom_comp]
      simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc,
        associator_inv_naturality_left_assoc]
    · exact (truncation_isInitial_src₂ Y p hp x y z h).some.hom_ext _ _

/-- The components `T(x) → Y(x)` of the map from the truncation. -/
noncomputable def truncationιApp (x : D) : truncationObj Y p x ⟶ Y.obj x :=
  if h : p x then (truncationIso Y p h).hom else (truncation_isInitial' Y p h).to _

theorem truncationιApp_pos {x : D} (h : p x) :
    truncationιApp Y p x = (truncationIso Y p h).hom := dif_pos h

/-- The morphism `T ⟶ Y` from the truncation: the identity on `p`, from `∅` off `p`. -/
noncomputable def truncationι : truncation Y p hp ⟶ Y :=
  EnrichedCopresheaf.Hom.mk (truncationιApp Y p)
    (fun x y => by
      by_cases h : p x ∧ p y
      · change truncationιApp Y p x ▷ _ ≫ _ =
          MonoidalClosed.uncurry (dite (p x ∧ p y) _ _) ≫ truncationιApp Y p y
        rw [truncationιApp_pos Y p h.1, truncationιApp_pos Y p h.2, dif_pos h,
          MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      · exact (truncation_isInitial_src Y p hp x y h).some.hom_ext _ _)

/-- The truncation is initial off `p`. -/
noncomputable def truncation_isInitial {x : D} (h : ¬ p x) :
    IsInitial ((truncation Y p hp).obj x) :=
  truncation_isInitial' Y p h

end Truncation

section Coherence

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {D : Type u₁} [EnrichedCategory V D]

/-- The representable `D(c, -)` acts by the composition of `D`. -/
theorem uncurry_representable_map (c e e' : D) :
    MonoidalClosed.uncurry ((representable (V := V) c).map e e') = eComp V c e e' :=
  MonoidalClosed.uncurry_curry _

/-- Acting on `P` by a point `p ∈ D(a, b)` and then by `q ∈ D(b, c)` is acting by `q ∘ p`. -/
theorem action_point_comp (P : EnrichedCopresheaf V D) {a b c : D} (p : 𝟙_ V ⟶ (a ⟶[V] b))
    (q : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ((ρ_ _).inv ≫ _ ◁ p ≫ MonoidalClosed.uncurry (P.map a b)) ≫
        (ρ_ _).inv ≫ _ ◁ q ≫ MonoidalClosed.uncurry (P.map b c) =
      (ρ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ (p ⊗ₘ q) ≫ eComp V a b c) ≫
        MonoidalClosed.uncurry (P.map a c) := by
  have key : ∀ {Pa Pb Pc E F G : V} (p : 𝟙_ V ⟶ E) (q : 𝟙_ V ⟶ F) (k : E ⊗ F ⟶ G)
      (u : Pa ⊗ E ⟶ Pb) (v : Pb ⊗ F ⟶ Pc) (w : Pa ⊗ G ⟶ Pc),
      Pa ◁ k ≫ w = (α_ _ _ _).inv ≫ u ▷ _ ≫ v →
      ((ρ_ _).inv ≫ _ ◁ p ≫ u) ≫ (ρ_ _).inv ≫ _ ◁ q ≫ v =
        (ρ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ (p ⊗ₘ q) ≫ k) ≫ w := by
    intro Pa Pb Pc E F G p q k u v w h
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, tensorHom_def]
    monoidal
  refine key p q _ _ _ _ ?_
  rw [← MonoidalClosed.uncurry_natural_left, P.map_comp]
  exact uncurry_tensorHom_comp _ _

/-- Acting on `P` by the identity point of `a` is the identity. -/
theorem action_point_id (P : EnrichedCopresheaf V D) (a : D) :
    (ρ_ _).inv ≫ _ ◁ eId V a ≫ MonoidalClosed.uncurry (P.map a a) = 𝟙 (P.obj a) := by
  rw [← MonoidalClosed.uncurry_natural_left, P.map_id, MonoidalClosed.enrichedCategorySelf_id,
    MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry, Iso.inv_hom_id]

variable [SymmetricCategory V] {plus : EnrichedFunctor V (EnrichedTensorProduct V D D) D}

/-- The symmetry isomorphism of `□` is involutive, `τ_{Y,X} ∘ τ_{X,Y} = 1` (from `s` involutive,
`symm_symm`, and the symmetry of `V`). -/
theorem braiding_hom_braiding_hom {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y}
    (c : BoxProduct.Coherence B) (X Y : EnrichedCopresheaf V D) :
    (c.braiding X Y).hom ≫ (c.braiding Y X).hom = 𝟙 _ := by
  have key : ∀ {Xd Ye P P' Q Q' E₁ E₂ : V} (i : Xd ⊗ Ye ⟶ P) (j : Ye ⊗ Xd ⟶ Q) (τ : P ⟶ Q')
      (τ'₁ : Q' ⟶ P) (τ'₂ : Q ⟶ P') (s₁ : 𝟙_ V ⟶ E₁) (s₂ : 𝟙_ V ⟶ E₂) (aQ : Q ⊗ E₁ ⟶ Q')
      (aP : P' ⊗ E₁ ⟶ P) (aP₂ : P ⊗ E₂ ⟶ P'),
      i ≫ τ = (β_ _ _).hom ≫ j ≫ (ρ_ _).inv ≫ Q ◁ s₁ ≫ aQ →
      τ'₂ ▷ E₁ ≫ aP = aQ ≫ τ'₁ →
      j ≫ τ'₂ = (β_ _ _).hom ≫ i ≫ (ρ_ _).inv ≫ P ◁ s₂ ≫ aP₂ →
      ((ρ_ _).inv ≫ P ◁ s₂ ≫ aP₂) ≫ (ρ_ _).inv ≫ P' ◁ s₁ ≫ aP = 𝟙 P →
      i ≫ τ ≫ τ'₁ = i := by
    intro Xd Ye P P' Q Q' E₁ E₂ i j τ τ'₁ τ'₂ s₁ s₂ aQ aP aP₂ h₁ h₂ h₃ h₄
    rw [reassoc_of% h₁, ← h₂, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
      reassoc_of% h₃, SymmetricCategory.symmetry_assoc]
    simp only [Category.assoc] at h₄
    rw [h₄, Category.comp_id]
  apply ((B X Y).isUniversal _).1
  beta_reduce
  rw [bimorphism_postcomp_id]
  ext d e
  refine key _ _ _ _ _ (c.symm e d) (c.symm d e) _ _ _ (c.braiding_spec X Y d e)
    ((c.braiding Y X).hom.naturality _ _) (c.braiding_spec Y X e d) ?_
  rw [action_point_comp, c.symm_symm, action_point_id]

end Coherence

section Skeleton

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {D : Type u₁} [EnrichedCategory V D] (δ : DimensionFunction V D)
  (C : ∀ m : ℕ, HomotopicalAlgebra.ModelCategory
    (EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = δ.rep m))))

/-- Level equivalences are closed under composition (each level separately). -/
theorem levelEquivalences_comp {X Y Z : EnrichedCopresheaf V D} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : δ.levelEquivalences C f) (hg : δ.levelEquivalences C g) :
    δ.levelEquivalences C (f ≫ g) := fun m => by
  let _ := C m
  rw [Functor.map_comp]
  exact MorphismProperty.comp_mem _ _ _ (hf m) (hg m)

variable [∀ P : D → Prop, (EnrichedCopresheaf.restrict (V := V) P).IsRightAdjoint]
  [∀ P : D → Prop,
    IsIso (Adjunction.ofIsRightAdjoint (EnrichedCopresheaf.restrict (V := V) P)).unit]

/-- Level fibrations are stable under base change in `D*` (restriction preserves pullbacks and
fibrations of each `C(m)` are stable under base change). -/
theorem levelFibrations_of_isPullback {X Y Z W : EnrichedCopresheaf V D} {t : X ⟶ Y} {l : X ⟶ Z}
    {r : Y ⟶ W} {b : Z ⟶ W} (h : IsPullback t l r b) (hr : δ.levelFibrations C r) :
    δ.levelFibrations C l := fun m => by
  let _ := C m
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (h.map (EnrichedCopresheaf.restrict _)) (hr m)

/-- `sk_{-1} Y` is an initial object of `D*`. -/
theorem skeleton_neg_one_isInitial (Y : EnrichedCopresheaf V D) :
    Nonempty (IsInitial ((δ.skeleton (-1)).obj Y)) := by
  have hE : ∀ x : EnrichedCategory.FullSubcategory (δ.atMost (-1)), False := fun x => by
    have : (δ.dim x.obj : ℤ) ≤ -1 := x.property
    omega
  have h : IsInitial ((EnrichedCopresheaf.restrict (δ.atMost (-1))).obj Y) :=
    IsInitial.ofUniqueHom
      (fun _ => EnrichedCopresheaf.Hom.mk (fun x => (hE x).elim) (fun x _ => (hE x).elim))
      (fun _ _ => EnrichedCopresheaf.Hom.ext (funext fun x => (hE x).elim))
  exact ⟨IsInitial.isInitialObj (EnrichedCopresheaf.restrict (δ.atMost (-1))).leftAdjoint _ h⟩

/-- `sk_m Y` depends only on `Y_{≤m}`: `Y_{≤m} ≅ Y'_{≤m}` gives `sk_m Y ≅ sk_m Y'`. -/
theorem skeleton_iso_of_restrict_iso (m : ℤ) {Y Y' : EnrichedCopresheaf V D}
    (e : (EnrichedCopresheaf.restrict (δ.atMost m)).obj Y ≅
      (EnrichedCopresheaf.restrict (δ.atMost m)).obj Y') :
    Nonempty ((δ.skeleton m).obj Y ≅ (δ.skeleton m).obj Y') :=
  ⟨(EnrichedCopresheaf.restrict (δ.atMost m)).leftAdjoint.mapIso e⟩

/-- `i_m(d) : (sk_m Y)(d) → Y(d)` is an isomorphism once `dim d ≤ m` (from the triangle
identity, the unit of `(l_m, (-)_{≤m})` being invertible). -/
theorem isIso_skeletonι_app_app (m : ℤ) (Y : EnrichedCopresheaf V D) (d : D)
    (hd : (δ.dim d : ℤ) ≤ m) : IsIso (((δ.skeletonι m).app Y).app d) := by
  let adj := Adjunction.ofIsRightAdjoint (EnrichedCopresheaf.restrict (V := V) (δ.atMost m))
  have : IsIso (adj.unit.app _ ≫
      (EnrichedCopresheaf.restrict (δ.atMost m)).map (adj.counit.app Y)) := by
    rw [adj.right_triangle_components Y]; exact IsIso.id _
  have h : IsIso ((EnrichedCopresheaf.restrict (δ.atMost m)).map (adj.counit.app Y)) :=
    IsIso.of_isIso_comp_left (adj.unit.app _) _
  let g := inv ((EnrichedCopresheaf.restrict (δ.atMost m)).map (adj.counit.app Y))
  refine ⟨⟨g.app ⟨d, hd⟩, ?_, ?_⟩⟩
  · exact congrArg (fun φ => EnrichedCopresheaf.Hom.app φ ⟨d, hd⟩) (IsIso.hom_inv_id
      ((EnrichedCopresheaf.restrict (δ.atMost m)).map (adj.counit.app Y)))
  · exact congrArg (fun φ => EnrichedCopresheaf.Hom.app φ ⟨d, hd⟩) (IsIso.inv_hom_id
      ((EnrichedCopresheaf.restrict (δ.atMost m)).map (adj.counit.app Y)))

/-- `j_m` is the factorisation of `i_{m-1}` through `i_m`: `i_m ∘ j_m = i_{m-1}`. -/
theorem skeletonStep_comp_skeletonι (m : ℤ) (A : EnrichedCopresheaf V D) :
    (δ.skeletonStep m).app A ≫ (δ.skeletonι m).app A = (δ.skeletonι (m - 1)).app A := by
  have h : ∀ d, δ.atMost (m - 1) d → δ.atMost m d := fun _ (h : (_ : ℤ) ≤ _) => by omega
  let adj := fun k =>
    Adjunction.ofIsRightAdjoint (EnrichedCopresheaf.restrict (V := V) (δ.atMost k))
  have e : (EnrichedCopresheaf.restrictOfLE h).map
      ((adj m).unit.app ((EnrichedCopresheaf.restrict (δ.atMost m)).obj A)) ≫
        (EnrichedCopresheaf.restrict (δ.atMost (m - 1))).map ((adj m).counit.app A) = 𝟙 _ := by
    change (EnrichedCopresheaf.restrictOfLE h).map _ ≫ (EnrichedCopresheaf.restrictOfLE h).map
      ((EnrichedCopresheaf.restrict (δ.atMost m)).map _) = _
    rw [← Functor.map_comp, (adj m).right_triangle_components]
    rfl
  change ((EnrichedCopresheaf.restrict (δ.atMost (m - 1))).leftAdjoint.map
    ((EnrichedCopresheaf.restrictOfLE h).map
      ((adj m).unit.app ((EnrichedCopresheaf.restrict (δ.atMost m)).obj A))) ≫
        (adj (m - 1)).counit.app ((δ.skeleton m).obj A)) ≫ (adj m).counit.app A = _
  erw [Category.assoc, ← (adj (m - 1)).counit_naturality ((adj m).counit.app A),
    ← Functor.map_comp_assoc, e, Functor.map_id, Category.id_comp]
  rfl

/-- Test (the `j_m(d)` half): `j_m(d) : (sk_{m-1} Y)(d) → (sk_m Y)(d)` is an isomorphism once
`dim d < m`. -/
theorem isIso_skeletonStep_app_app (m : ℤ) (Y : EnrichedCopresheaf V D) (d : D)
    (hd : (δ.dim d : ℤ) < m) : IsIso (((δ.skeletonStep m).app Y).app d) := by
  have := isIso_skeletonι_app_app δ m Y d hd.le
  have h2 := isIso_skeletonι_app_app δ (m - 1) Y d (by omega)
  have e : ((δ.skeletonStep m).app Y).app d ≫ ((δ.skeletonι m).app Y).app d =
      ((δ.skeletonι (m - 1)).app Y).app d :=
    congrArg (fun φ => EnrichedCopresheaf.Hom.app φ d) (skeletonStep_comp_skeletonι δ m Y)
  have : IsIso (((δ.skeletonStep m).app Y).app d ≫ ((δ.skeletonι m).app Y).app d) := by
    rw [e]; exact h2
  exact IsIso.of_isIso_comp_right _ (((δ.skeletonι m).app Y).app d)

/-- `L_0 Y = ∅` — at an object of dimension `0` the latching object is initial (given an
initial object of `V`; braided `V` as in the source). -/
theorem latchingObject_isInitial [HasInitial V] [BraidedCategory V] (Y : EnrichedCopresheaf V D)
    (d : D) (hd : δ.dim d = 0) : Nonempty (IsInitial ((δ.latchingObject d).obj Y)) := by
  obtain ⟨h⟩ := skeleton_neg_one_isInitial δ Y
  show Nonempty (IsInitial ((EnrichedCopresheaf.restrict (· = d)).obj
    ((δ.skeleton ((δ.dim d : ℤ) - 1)).obj Y)))
  rw [hd, Nat.cast_zero, zero_sub]
  exact isInitial_of_isInitial_obj _ fun x => isInitial_obj_of_isInitial h x.obj

/-- `L_d Y` depends only on `Y_{≤ dim d - 1}`. -/
theorem latchingObject_iso_of_restrict_iso (d : D) {Y Y' : EnrichedCopresheaf V D}
    (e : (EnrichedCopresheaf.restrict (δ.atMost ((δ.dim d : ℤ) - 1))).obj Y ≅
      (EnrichedCopresheaf.restrict (δ.atMost ((δ.dim d : ℤ) - 1))).obj Y') :
    Nonempty ((δ.latchingObject d).obj Y ≅ (δ.latchingObject d).obj Y') :=
  ⟨((EnrichedCopresheaf.restrict (δ.atMost _)).leftAdjoint ⋙
    EnrichedCopresheaf.restrict (· = d)).mapIso e⟩

/-- `ν_d(Y) : L_d Y → Y(d)` is an isomorphism whenever `i_{dim d - 1}(Y)` is one. -/
theorem isIso_latchingMap_app (d : D) (Y : EnrichedCopresheaf V D)
    [IsIso ((δ.skeletonι ((δ.dim d : ℤ) - 1)).app Y)] : IsIso ((δ.latchingMap d).app Y) :=
  inferInstanceAs (IsIso ((EnrichedCopresheaf.restrict (· = d)).map
    ((δ.skeletonι ((δ.dim d : ℤ) - 1)).app Y)))

/-- `G_d` is left adjoint to evaluation at `d`. -/
theorem free_homEquiv (d : D) (A : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d)))
    (Y : EnrichedCopresheaf V D) :
    Nonempty (((EnrichedCopresheaf.free d).obj A ⟶ Y) ≃
      (A ⟶ (EnrichedCopresheaf.restrict (· = d)).obj Y)) :=
  ⟨(Adjunction.ofIsRightAdjoint (EnrichedCopresheaf.restrict (· = d))).homEquiv A Y⟩

/-- `G_d` of an initial `D(d)`-object is initial in `D*`. -/
theorem free_isInitial (d : D) {A : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d))}
    (hA : IsInitial A) : Nonempty (IsInitial ((EnrichedCopresheaf.free d).obj A)) :=
  have : (EnrichedCopresheaf.free (V := V) d).IsLeftAdjoint :=
    inferInstanceAs (EnrichedCopresheaf.restrict (V := V) (· = d)).leftAdjoint.IsLeftAdjoint
  ⟨IsInitial.isInitialObj (EnrichedCopresheaf.free d) A hA⟩

/-- `G_d` sends pushout squares of `D(d)`-objects to pushout squares of `D*` (the form in which
it enters the consistency condition). -/
theorem free_isPushout (d : D)
    {A B A' B' : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d))}
    {t : A ⟶ A'} {i : A ⟶ B} {j : A' ⟶ B'} {b : B ⟶ B'} (h : IsPushout t i j b) :
    IsPushout ((EnrichedCopresheaf.free d).map t) ((EnrichedCopresheaf.free d).map i)
      ((EnrichedCopresheaf.free d).map j) ((EnrichedCopresheaf.free d).map b) :=
  have : (EnrichedCopresheaf.free (V := V) d).IsLeftAdjoint :=
    inferInstanceAs (EnrichedCopresheaf.restrict (V := V) (· = d)).leftAdjoint.IsLeftAdjoint
  h.map (EnrichedCopresheaf.free d)

/-- The unit `A → (G_d A)|_{d}` is invertible, and so is its value `A(d) → (G_d A)(d)` in `V`
(`G_d A` is `A` at `d`). -/
theorem isIso_free_unit_app_app (d : D)
    (A : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d))) :
    IsIso (((Adjunction.ofIsRightAdjoint (EnrichedCopresheaf.restrict (V := V) (· = d))).unit.app
      A).app ⟨d, rfl⟩) := by
  let u := (Adjunction.ofIsRightAdjoint (EnrichedCopresheaf.restrict (V := V) (· = d))).unit.app A
  exact ⟨⟨(inv u).app ⟨d, rfl⟩, by rw [← comp_app, IsIso.hom_inv_id, id_app],
    by rw [← comp_app, IsIso.inv_hom_id, id_app]⟩⟩

/-- `G_d A` is purely `dim d`-dimensional below `d`: `(G_d A)(e)` is initial whenever
`dim e < dim d` (given an initial object of `V`; braided `V`). `G_d A` is a retract of its
truncation below `dim d`. -/
theorem free_obj_isInitial [HasInitial V] [BraidedCategory V] (d e : D) (h : δ.dim e < δ.dim d)
    (A : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d))) :
    Nonempty (IsInitial (((EnrichedCopresheaf.free d).obj A).obj e)) := by
  let Y := (EnrichedCopresheaf.free d).obj A
  let p : D → Prop := fun x => δ.dim d ≤ δ.dim x
  have hp : ∀ x y, p x → ¬ p y → Nonempty (IsInitial (x ⟶[V] y)) := fun x y hx hy =>
    δ.isInitial_hom x y (by simp only [p, not_le] at hx hy; omega)
  let ι := truncationι Y p hp
  let adj := Adjunction.ofIsRightAdjoint (EnrichedCopresheaf.restrict (V := V) (· = d))
  have hι : IsIso ((EnrichedCopresheaf.restrict (V := V) (· = d)).map ι) := by
    have : ∀ x : EnrichedCategory.FullSubcategory (· = d),
        IsIso (((EnrichedCopresheaf.restrict (· = d)).map ι).app x) := fun x => by
      have hx : p x.obj := by simp only [p, x.property, le_refl]
      change IsIso (truncationιApp Y p x.obj)
      rw [truncationιApp_pos Y p hx]
      infer_instance
    exact isIso_of_isIso_app _
  let σ : Y ⟶ truncation Y p hp :=
    (adj.homEquiv A _).symm
      (adj.unit.app A ≫ @inv _ _ _ _ ((EnrichedCopresheaf.restrict (V := V) (· = d)).map ι) hι)
  have hσ : σ ≫ ι = 𝟙 Y := by
    apply (adj.homEquiv A Y).injective
    erw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Adjunction.homEquiv_unit, Functor.map_id,
      Category.comp_id]
  have hZ : IsInitial ((truncation Y p hp).obj e) :=
    truncation_isInitial Y p hp (by simp only [p, not_le]; exact h)
  refine ⟨IsInitial.ofUniqueHom (fun W => σ.app e ≫ hZ.to W) (fun W f => ?_)⟩
  calc f = (σ ≫ ι).app e ≫ f := by rw [hσ, id_app, Category.id_comp]
    _ = σ.app e ≫ (ι.app e ≫ f) := by rw [comp_app, Category.assoc]
    _ = σ.app e ≫ hZ.to W := by rw [hZ.hom_ext (ι.app e ≫ f) (hZ.to W)]

/-- Degenerate case: if every `C(m)` has all morphisms as weak equivalences, the consistency
condition holds. -/
theorem isConsistent_of_weakEquivalences_eq_top
    (h : ∀ m, @HomotopicalAlgebra.weakEquivalences _ _ (C m).categoryWithWeakEquivalences = ⊤) :
    δ.IsConsistent C := by
  intro m n A B i _ P Q t j b _
  rw [h (m + n)]
  exact MorphismProperty.top_apply j

/-- The case `n = 0` of the consistency condition: `(G_m i)(m)` is a weak equivalence of `C(m)`
for every acyclic cofibration `i` of `C(m)` (the cobase change along the identity). -/
theorem isConsistent_zero (hC : δ.IsConsistent C) (m : ℕ)
    {A B : EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = δ.rep m))} (i : A ⟶ B)
    (hi : @HomotopicalAlgebra.trivialCofibrations _ _ (C m).categoryWithCofibrations
      (C m).categoryWithWeakEquivalences _ _ i) :
    @HomotopicalAlgebra.weakEquivalences _ _ (C m).categoryWithWeakEquivalences _ _
      ((EnrichedCopresheaf.restrict _).map ((EnrichedCopresheaf.free (δ.rep m)).map i)) :=
  hC m 0 i hi (𝟙 _) _ (𝟙 _) (IsPushout.id_horiz _)

variable [HasPushouts (EnrichedCopresheaf V D)]

/-- `sk_{-1}[f] = A`: the relative `(-1)`-skeleton receives an isomorphism from `A` through
which `i_{-1}[f]` restricts to `f`. -/
theorem relativeSkeleton_neg_one {A B : EnrichedCopresheaf V D} (f : A ⟶ B) :
    ∃ j : A ⟶ δ.relativeSkeleton (-1) f, IsIso j ∧ j ≫ δ.relativeSkeletonι (-1) f = f := by
  obtain ⟨hA⟩ := skeleton_neg_one_isInitial δ A
  obtain ⟨hB⟩ := skeleton_neg_one_isInitial δ B
  have : IsIso ((δ.skeleton (-1)).map f) := ⟨⟨hB.to _, hA.hom_ext _ _, hB.hom_ext _ _⟩⟩
  exact ⟨pushout.inl ((δ.skeletonι (-1)).app A) ((δ.skeleton (-1)).map f),
    pushout_inl_iso_of_right_iso _ _, pushout.inl_desc _ _ _⟩

/-- The relative skeleton of an identity is trivial: `i_m[𝟙_A] : sk_m[𝟙_A] → A` is an
isomorphism. -/
theorem isIso_relativeSkeletonι_id (m : ℤ) (A : EnrichedCopresheaf V D) :
    IsIso (δ.relativeSkeletonι m (𝟙 A)) := by
  have : IsIso ((δ.skeleton m).map (𝟙 A)) := by rw [Functor.map_id]; infer_instance
  have := pushout_inl_iso_of_right_iso ((δ.skeletonι m).app A) ((δ.skeleton m).map (𝟙 A))
  have h : pushout.inl ((δ.skeletonι m).app A) ((δ.skeleton m).map (𝟙 A)) ≫
      δ.relativeSkeletonι m (𝟙 A) = 𝟙 A := pushout.inl_desc _ _ _
  have : IsIso (pushout.inl _ _ ≫ δ.relativeSkeletonι m (𝟙 A)) := by rw [h]; exact IsIso.id _
  exact IsIso.of_isIso_comp_left (pushout.inl _ _) _

/-- `j_m[f]` is compatible with the maps to `B`: `i_m[f] ∘ j_m[f] = i_{m-1}[f]`. -/
theorem relativeSkeletonStep_comp_relativeSkeletonι (m : ℤ) {A B : EnrichedCopresheaf V D}
    (f : A ⟶ B) :
    δ.relativeSkeletonStep m f ≫ δ.relativeSkeletonι m f = δ.relativeSkeletonι (m - 1) f := by
  apply pushout.hom_ext
  · erw [pushout.inl_desc_assoc, Category.id_comp, pushout.inl_desc, pushout.inl_desc]
  · erw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, pushout.inr_desc]
    exact skeletonStep_comp_skeletonι δ m B

variable [∀ d : D, HasPushouts (EnrichedCopresheaf V (EnrichedCategory.FullSubcategory (· = d)))]

omit [HasPushouts (EnrichedCopresheaf V D)] in
/-- Every isomorphism of `D*` is a cofibration: its relative latching morphisms are invertible
(the pushout leg along the invertible `L_m f` is invertible and restricts to `f(m)`). -/
theorem levelCofibrations_of_isIso {X Y : EnrichedCopresheaf V D} (f : X ⟶ Y) [IsIso f] :
    δ.levelCofibrations C f := fun m => by
  let _ := C m
  have : IsIso ((δ.latchingObject (δ.rep m)).map f) := inferInstance
  have := pushout_inl_iso_of_right_iso ((δ.latchingMap (δ.rep m)).app X)
    ((δ.latchingObject (δ.rep m)).map f)
  have h : pushout.inl ((δ.latchingMap (δ.rep m)).app X) ((δ.latchingObject (δ.rep m)).map f) ≫
      δ.relativeLatchingMap (δ.rep m) f = (EnrichedCopresheaf.restrict _).map f :=
    pushout.inl_desc _ _ _
  have : IsIso (pushout.inl _ _ ≫ δ.relativeLatchingMap (δ.rep m) f) := by
    rw [h]; infer_instance
  have : IsIso (δ.relativeLatchingMap (δ.rep m) f) := IsIso.of_isIso_comp_left (pushout.inl _ _) _
  exact MorphismProperty.of_isIso _ _

omit [HasPushouts (EnrichedCopresheaf V D)] in
/-- For `X` initial, the relative latching morphism `ν_d(X → Y)` is isomorphic, as an arrow, to
the latching morphism `ν_d(Y) : L_d Y → Y(d)`. -/
theorem relativeLatchingMap_arrowIso_of_isInitial [HasInitial V] [BraidedCategory V] (d : D)
    {X Y : EnrichedCopresheaf V D} (hX : IsInitial X) (f : X ⟶ Y) :
    Nonempty (Arrow.mk (δ.relativeLatchingMap d f) ≅ Arrow.mk ((δ.latchingMap d).app Y)) := by
  have hres : ∀ (P : D → Prop) {Z : EnrichedCopresheaf V D}, IsInitial Z →
      Nonempty (IsInitial ((EnrichedCopresheaf.restrict P).obj Z)) := fun P Z hZ =>
    isInitial_of_isInitial_obj _ fun x => isInitial_obj_of_isInitial hZ x.obj
  obtain ⟨h1⟩ := hres (· = d) hX
  obtain ⟨h2⟩ := hres (δ.atMost ((δ.dim d : ℤ) - 1)) hX
  obtain ⟨h3⟩ := hres (· = d) (IsInitial.isInitialObj
    (EnrichedCopresheaf.restrict (δ.atMost ((δ.dim d : ℤ) - 1))).leftAdjoint _ h2)
  have : IsIso ((δ.latchingMap d).app X) := ⟨⟨h1.to _, h3.hom_ext _ _, h1.hom_ext _ _⟩⟩
  have := pushout_inr_iso_of_left_iso ((δ.latchingMap d).app X) ((δ.latchingObject d).map f)
  have h : pushout.inr ((δ.latchingMap d).app X) ((δ.latchingObject d).map f) ≫
      δ.relativeLatchingMap d f = (δ.latchingMap d).app Y := pushout.inr_desc _ _ _
  exact ⟨Arrow.isoMk (asIso (pushout.inr _ _)).symm (Iso.refl _)
    (by
      change inv (pushout.inr _ _) ≫ (δ.latchingMap d).app Y = δ.relativeLatchingMap d f ≫ 𝟙 _
      rw [Category.comp_id, IsIso.inv_comp_eq, h])⟩

omit [HasPushouts (EnrichedCopresheaf V D)] in
/-- For `X` initial, `X → Y` is a cofibration exactly when every latching morphism
`ν_m(Y) : L_m Y → Y(m)` is a cofibration of `C(m)` (cofibrant objects). -/
theorem levelCofibrations_iff_of_isInitial [HasInitial V] [BraidedCategory V]
    {X Y : EnrichedCopresheaf V D} (hX : IsInitial X) (f : X ⟶ Y) :
    δ.levelCofibrations C f ↔ ∀ m, @HomotopicalAlgebra.cofibrations _ _
      (C m).categoryWithCofibrations _ _ ((δ.latchingMap (δ.rep m)).app Y) :=
  forall_congr' fun m => by
    let _ := C m
    exact MorphismProperty.arrow_mk_iso_iff _
      (relativeLatchingMap_arrowIso_of_isInitial δ (δ.rep m) hX f).some

end Skeleton

section EnrichedEndAgreement

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [BraidedCategory V]
  {D : Type w} [EnrichedCategory V D] (X Y : EnrichedCopresheaf V D)
  [HasEnrichedEnd (M := V) (X : EnrichedFunctor V D V) Y]

/-- Agreement, Schwede, Construction C.1: the earlier module's `enrichedEnd` is the `V`-object
`D*(X, Y)` of `V`-natural transformations. Its points `u(D*(X, Y)) = V(𝟙, ∫_d V(Xd, Yd))` are in
bijection with the morphisms `X ⟶ Y` of `D*`, the point of `f` having `d`-th projection the point
`f(d)` of `V(Xd, Yd)`: the defining equalizer property, read through the underlying set.
Catalogue: ht-con-enriched-end-enriched-hom-object-construction. -/
theorem enrichedEnd_agreement :
    ∃ e : (MonoidalCategory.underlyingSet V).obj
        (enrichedEnd (M := V) (X : EnrichedFunctor V D V) Y) ≃ (X ⟶ Y),
      ∀ (f : X ⟶ Y) (d : D),
        e.symm f ≫ enrichedEnd.π (M := V) (X : EnrichedFunctor V D V) Y d =
          MonoidalClosed.curry' (f.app d) :=
  ⟨underlyingSetEnrichedEndEquiv X Y, underlyingSetEnrichedEndEquiv_symm_comp_π X Y⟩

end EnrichedEndAgreement

end CategoryTheory.DayConvolutionSanity

namespace CategoryTheory.DayConvolutionSanity.Prep

/-- The objects of the injection category `I`: natural numbers `n`, standing for `{1, …, n}`. -/
structure Inj where
  /-- The cardinality. -/
  n : ℕ

/-- The injection category `I`: morphisms `m → n` the injections `Fin m ↪ Fin n`. -/
instance : Category Inj where
  Hom a b := Fin a.n ↪ Fin b.n
  id _ := Function.Embedding.refl _
  comp f g := f.trans g

/-- `I` as a `Type`-enriched category. -/
instance : EnrichedCategory (Type) Inj := enrichedCategoryTypeOfCategory Inj

/-- The dimension function `dim n = n` of the injection category `I`: there are no injections
`Fin m ↪ Fin n` for `n < m`, and objects of equal dimension are equal; `rep m = m`.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
def dimInj : DimensionFunction (Type) Inj where
  dim a := a.n
  isInitial_hom d e h := (Types.initial_iff_empty _).2 ⟨fun f => by
    have := Fintype.card_le_of_embedding (f : Fin d.n ↪ Fin e.n)
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact absurd this (not_le.2 h)⟩
  iso_of_dim_eq d e h := by
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := h
    exact ⟨Iso.refl _⟩
  rep m := ⟨m⟩
  dim_rep _ := rfl

/-- The object `2` of the full subcategory `I_{≤ 2}` of the injection category.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
def injLeTwo :
    EnrichedCategory.FullSubcategory (fun d : Inj => dimInj.dim d ≤ 2) :=
  ⟨dimInj.rep 2, le_of_eq (dimInj.dim_rep 2)⟩

/-- The empty injection `0 → 1`. -/
def emb01 : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, fun a => a.elim0⟩

/-- The restriction `I(1, -) ⟶ I(0, -)` along `0 → 1`, a `V`-natural transformation between
distinct representables of the injection category.
Catalogue: ht-def-enriched-functor-category. -/
noncomputable def restrictRep :
    EnrichedCopresheaf.Hom (representable (V := Type) (⟨1⟩ : Inj)) (representable ⟨0⟩) where
  app _ := ↾fun f => emb01.trans f
  naturality d e := by
    ext p
    exact Function.Embedding.ext fun a => a.elim0

/-- The tensoring `I(1, -) ⊗ Bool` of a representable of the injection category by `Bool`.
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable def tensoringRepBool :
    Tensoring (representable (V := Type) (⟨1⟩ : Inj)) Bool :=
  tensoring _ _

/-- `ℕ` as a discrete `Type`-enriched category. -/
scoped instance natEnrichedCategory : EnrichedCategory (Type) (Discrete ℕ) :=
  enrichedCategoryTypeOfCategory _

/-- The hom-objects of discrete `ℕ` have at most one element. -/
scoped instance natHomSubsingleton (d e : Discrete ℕ) : Subsingleton (d ⟶[Type] e) :=
  inferInstanceAs (Subsingleton (d ⟶ e))

/-- Addition, the symmetric monoidal structure of discrete `ℕ`. -/
def addFunctor : EnrichedFunctor (Type)
    (EnrichedTensorProduct (Type) (Discrete ℕ) (Discrete ℕ)) (Discrete ℕ) where
  obj p := ⟨(p : Discrete ℕ × Discrete ℕ).1.as + (p : Discrete ℕ × Discrete ℕ).2.as⟩
  map p q := ↾fun φ => Discrete.eqToHom
    (congrArg₂ (· + ·) (Discrete.eq_of_hom φ.1) (Discrete.eq_of_hom φ.2))
  map_id _ := by ext; exact Subsingleton.elim _ _
  map_comp _ _ _ := by ext; exact Subsingleton.elim _ _

/-- A graded set `F` with transports `tr` along equalities of degrees, as a `Type`-functor on
discrete `ℕ`. -/
def graded (F : ℕ → Type) (tr : ∀ {m n : ℕ}, m = n → F m → F n)
    (tr_rfl : ∀ {m : ℕ} (x : F m), tr rfl x = x)
    (tr_tr : ∀ {m n k : ℕ} (h : m = n) (h' : n = k) (x : F m),
      tr h' (tr h x) = tr (h.trans h') x) :
    EnrichedCopresheaf (Type) (Discrete ℕ) where
  obj d := F d.as
  map d e := ↾fun φ => ↾fun x => tr (Discrete.eq_of_hom φ) x
  map_id d := by
    ext u
    refine TypeCat.Hom.ext (TypeCat.Fun.ext ?_)
    funext x
    exact tr_rfl x
  map_comp d e f := by
    ext ⟨φ, ψ⟩
    refine TypeCat.Hom.ext (TypeCat.Fun.ext ?_)
    funext x
    exact (tr_tr _ _ x).symm

/-- Maps into a subsingleton form a subsingleton. -/
scoped instance typesHomSubsingleton {A B : Type} [Subsingleton B] : Subsingleton (A ⟶ B) :=
  ⟨fun f g => by
    ext a
    exact Subsingleton.elim _ _⟩

/-- The underlying category of discrete `ℕ` is thin. -/
scoped instance natForgetHomSubsingleton (a b : Discrete ℕ) :
    Subsingleton (ForgetEnrichment.of (Type) a ⟶ ForgetEnrichment.of (Type) b) :=
  inferInstanceAs (Subsingleton (𝟙_ (Type) ⟶ (a ⟶[Type] b)))

/-- The action of an endomorphism of discrete `ℕ` is the identity. -/
lemma act_self (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) (d : Discrete ℕ)
    (φ : d ⟶[Type] d) (z : Z.obj d) : MonoidalClosed.uncurry (Z.map d d) (z, φ) = z := by
  have h := congrArg MonoidalClosed.uncurry (Z.map_id d)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_id,
    MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry] at h
  have := types_congr_hom h (z, PUnit.unit)
  simp only [ConcreteCategory.comp_apply] at this
  rw [Subsingleton.elim φ (eId (Type) d PUnit.unit)]
  exact this

/-- The action of a morphism of discrete `ℕ` does not depend on the morphism. -/
lemma act_eq (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) {d e : Discrete ℕ}
    (φ φ' : d ⟶[Type] e) (z : Z.obj d) :
    MonoidalClosed.uncurry (Z.map d e) (z, φ) = MonoidalClosed.uncurry (Z.map d e) (z, φ') := by
  rw [Subsingleton.elim φ φ']

/-- Two successive actions are one action. -/
lemma act_act (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) {d e f : Discrete ℕ}
    (φ : d ⟶[Type] e) (ψ : e ⟶[Type] f) (χ : d ⟶[Type] f) (z : Z.obj d) :
    MonoidalClosed.uncurry (Z.map e f) (MonoidalClosed.uncurry (Z.map d e) (z, φ), ψ) =
      MonoidalClosed.uncurry (Z.map d f) (z, χ) := by
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := f
  obtain rfl : d = e := Discrete.eq_of_hom φ
  obtain rfl : d = f := Discrete.eq_of_hom ψ
  rw [act_self, act_self, act_self]

/-- The action of a morphism of discrete `ℕ` is injective. -/
lemma act_injective (Z : EnrichedCopresheaf (Type) (Discrete ℕ)) {d e : Discrete ℕ}
    (φ : d ⟶[Type] e) {z z' : Z.obj d}
    (h : MonoidalClosed.uncurry (Z.map d e) (z, φ) = MonoidalClosed.uncurry (Z.map d e) (z', φ)) :
    z = z' := by
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  obtain rfl : d = e := Discrete.eq_of_hom φ
  rwa [act_self, act_self] at h

/-- Elementwise naturality of a morphism of `D*`. -/
lemma hom_act {Z Z' : EnrichedCopresheaf (Type) (Discrete ℕ)} (f : Z ⟶ Z') {d e : Discrete ℕ}
    (φ : d ⟶[Type] e) (z : Z.obj d) :
    f.app e (MonoidalClosed.uncurry (Z.map d e) (z, φ)) =
      MonoidalClosed.uncurry (Z'.map d e) (f.app d z, φ) :=
  (types_congr_hom (f.naturality d e) (z, φ)).symm

/-- Binary words, graded by length. -/
def words : EnrichedCopresheaf (Type) (Discrete ℕ) :=
  graded (fun n => Fin n → Bool) (fun h w => w ∘ Fin.cast h.symm) (fun _ => rfl)
    (fun _ _ _ => rfl)

/-- Concatenation of binary words, a bimorphism `(words, words) → words` over `(ℕ, +)`.
Catalogue: ht-def-bimorphism-2. -/
def concat : Bimorphism addFunctor words words words where
  app d e := ↾fun w => Fin.append w.1 w.2
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain ⟨d'⟩ := d'
    obtain ⟨e'⟩ := e'
    obtain rfl : d = d' := Discrete.eq_of_hom φ
    obtain rfl : e = e' := Discrete.eq_of_hom ψ
    rfl

variable (X Y : EnrichedCopresheaf (Type) (Discrete ℕ))

/-- The degree-`n` part `∐_{p + q = n} X(p) × Y(q)` of the graded tensor product. -/
def BoxObj (n : ℕ) : Type :=
  Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, X.obj ⟨pq.1.1⟩ × Y.obj ⟨pq.1.2⟩

/-- The graded tensor product `X □ Y`. -/
def box : EnrichedCopresheaf (Type) (Discrete ℕ) :=
  graded (BoxObj X Y) (fun h t => ⟨⟨t.1.1, t.1.2.trans h⟩, t.2⟩) (fun _ => rfl)
    (fun _ _ _ => rfl)

/-- The bimorphism `X(p) × Y(q) → (X □ Y)(p + q)`. -/
def boxBimorphism : Bimorphism addFunctor X Y (box X Y) where
  app d e := ↾fun xy => (⟨⟨(d.as, e.as), rfl⟩, xy.1, xy.2⟩ : BoxObj X Y (d.as + e.as))
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain ⟨d'⟩ := d'
    obtain ⟨e'⟩ := e'
    obtain rfl : d = d' := Discrete.eq_of_hom φ
    obtain rfl : e = e' := Discrete.eq_of_hom ψ
    show (⟨⟨(d, e), rfl⟩, MonoidalClosed.uncurry (X.map ⟨d⟩ ⟨d⟩) (x, φ),
      MonoidalClosed.uncurry (Y.map ⟨e⟩ ⟨e⟩) (y, ψ)⟩ : BoxObj X Y (d + e)) =
        ⟨⟨(d, e), rfl⟩, x, y⟩
    rw [act_self, act_self]

/-- The morphism `X □ Y → Z` induced by a bimorphism `b : (X, Y) → Z`. -/
noncomputable def boxDesc {Z : EnrichedCopresheaf (Type) (Discrete ℕ)}
    (b : Bimorphism addFunctor X Y Z) : EnrichedCopresheaf.Hom (box X Y) Z :=
  Hom.mk (fun n => ↾fun t => MonoidalClosed.uncurry (Z.map ⟨t.1.1.1 + t.1.1.2⟩ n)
      (b.app ⟨t.1.1.1⟩ ⟨t.1.1.2⟩ (t.2.1, t.2.2), Discrete.eqToHom t.1.2)) (fun d e => by
    ext ⟨t, φ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := Discrete.eq_of_hom φ
    show MonoidalClosed.uncurry (Z.map _ _) (MonoidalClosed.uncurry (Z.map _ _)
      (b.app ⟨t.1.1.1⟩ ⟨t.1.1.2⟩ (t.2.1, t.2.2), _), φ) =
        MonoidalClosed.uncurry (Z.map _ _) (b.app ⟨t.1.1.1⟩ ⟨t.1.1.2⟩ (t.2.1, t.2.2), _)
    exact (act_self Z _ _ _).trans (act_eq Z _ _ _))

/-- The bimorphism `(X, Y) → X □ Y` is universal. -/
theorem boxBimorphism_isUniversal : (boxBimorphism X Y).IsUniversal := by
  intro Z
  refine ⟨fun f g h => ?_, fun b => ⟨boxDesc X Y b, ?_⟩⟩
  · apply Hom.ext
    funext n
    obtain ⟨n⟩ := n
    ext t
    rcases t with ⟨a, x, y⟩
    rcases a with ⟨pq, hpq⟩
    change pq.1 + pq.2 = n at hpq
    subst hpq
    exact types_congr_hom (congrArg (fun c => Bimorphism.app c ⟨pq.1⟩ ⟨pq.2⟩) h) (x, y)
  · ext d e ⟨x, y⟩
    exact act_self Z _ _ _

/-- The graded tensor product `X □ Y` with its universal bimorphism. -/
noncomputable def boxProduct : BoxProduct addFunctor X Y :=
  ⟨box X Y, boxBimorphism X Y, boxBimorphism_isUniversal X Y⟩

/-- The Day convolution square `words □ words` of the graded set of binary words: the graded
tensor product `∐_{p + q = n} Bool^p × Bool^q` with its universal bimorphism.
Catalogue: ht-def-day-convolution-product. -/
noncomputable def wordsBoxProduct : BoxProduct addFunctor words words :=
  boxProduct words words

/-- The point `𝟙 → D(a, b)` of discrete `ℕ` given by an equality `a = b`. -/
def pt {a b : Discrete ℕ} (h : a.as = b.as) : 𝟙_ (Type) ⟶ (a ⟶[Type] b) :=
  ↾fun _ => Discrete.eqToHom h

/-- The unit object `0` of discrete `ℕ`. -/
def zeroD : Discrete ℕ := ⟨0⟩

/-- The right unit bimorphism `X(d) × D(0, e) → X(d + e)`. -/
noncomputable def rightUnitBim : Bimorphism addFunctor X (representable zeroD) X where
  app d e := ↾fun xy => MonoidalClosed.uncurry (X.map d (addFunctor.obj (d, e)))
    (xy.1, Discrete.eqToHom (show d.as = d.as + e.as by
      rw [← Discrete.eq_of_hom xy.2]; rfl))
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    have h1 : d.as = d'.as := Discrete.eq_of_hom φ
    have h2 : e.as = e'.as := Discrete.eq_of_hom ψ
    have h3 : 0 = e.as := Discrete.eq_of_hom y
    have χ : d ⟶[Type] addFunctor.obj (d', e') :=
      Discrete.eqToHom (show d.as = d'.as + e'.as by omega)
    exact (act_act X _ _ χ x).trans (act_act X _ _ χ x).symm

/-- The identity point of `0`, an element of `0*(0) = D(0, 0)`. -/
def pt0 : zeroD ⟶[Type] zeroD := Discrete.eqToHom rfl

/-- The right unit bimorphism `(X, 0*) → X` is universal. -/
theorem rightUnitBim_isUniversal : (rightUnitBim X).IsUniversal := by
  intro Z
  refine ⟨fun f g h => ?_,
    fun b => ⟨Hom.mk (fun d => ↾fun x => b.app d zeroD (x, pt0)) ?_, ?_⟩⟩
  · apply Hom.ext
    funext d
    ext x
    have := types_congr_hom (congrArg (fun c => Bimorphism.app c d zeroD) h) (x, pt0)
    exact act_injective Z
      (Discrete.eqToHom (show d.as = d.as + 0 from rfl) : d ⟶[Type] addFunctor.obj (d, zeroD))
      ((hom_act f _ x).symm.trans (this.trans (hom_act g _ x)))
  · intro d e
    ext ⟨x, φ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := Discrete.eq_of_hom φ
    show MonoidalClosed.uncurry (Z.map _ _) (b.app ⟨d⟩ zeroD (x, pt0), φ) =
      b.app ⟨d⟩ zeroD (MonoidalClosed.uncurry (X.map _ _) (x, φ), pt0)
    rw [act_self]
    exact act_self Z ⟨d⟩ φ _
  · ext d e ⟨x, y⟩
    obtain ⟨e⟩ := e
    obtain rfl : 0 = e := Discrete.eq_of_hom y
    exact congrArg (fun w => b.app d zeroD w)
      (Prod.ext (act_self X d _ x) (Subsingleton.elim (α := zeroD ⟶[Type] zeroD) _ _))

/-- The left unit bimorphism `D(0, d) × Y(e) → Y(d + e)`. -/
noncomputable def leftUnitBim : Bimorphism addFunctor (representable zeroD) Y Y where
  app d e := ↾fun xy => MonoidalClosed.uncurry (Y.map e (addFunctor.obj (d, e)))
    (xy.2, Discrete.eqToHom (show e.as = d.as + e.as by
      have h : 0 = d.as := Discrete.eq_of_hom xy.1
      omega))
  naturality d d' e e' := by
    ext ⟨⟨x, y⟩, φ, ψ⟩
    have h1 : d.as = d'.as := Discrete.eq_of_hom φ
    have h2 : e.as = e'.as := Discrete.eq_of_hom ψ
    have h3 : 0 = d.as := Discrete.eq_of_hom x
    have χ : e ⟶[Type] addFunctor.obj (d', e') :=
      Discrete.eqToHom (show e.as = d'.as + e'.as by omega)
    exact (act_act Y _ _ χ y).trans (act_act Y _ _ χ y).symm

/-- The left unit bimorphism `(0*, Y) → Y` is universal. -/
theorem leftUnitBim_isUniversal : (leftUnitBim Y).IsUniversal := by
  intro Z
  refine ⟨fun f g h => ?_, fun b => ⟨Hom.mk (fun d => ↾fun y =>
    MonoidalClosed.uncurry (Z.map (addFunctor.obj (zeroD, d)) d)
      (b.app zeroD d (pt0, y), Discrete.eqToHom (Nat.zero_add d.as))) ?_, ?_⟩⟩
  · apply Hom.ext
    funext d
    ext y
    have := types_congr_hom (congrArg (fun c => Bimorphism.app c zeroD d) h) (pt0, y)
    exact act_injective Z
      (Discrete.eqToHom (Nat.zero_add d.as).symm : d ⟶[Type] addFunctor.obj (zeroD, d))
      ((hom_act f _ y).symm.trans (this.trans (hom_act g _ y)))
  · intro d e
    ext ⟨y, φ⟩
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain rfl : d = e := Discrete.eq_of_hom φ
    show MonoidalClosed.uncurry (Z.map _ _) (MonoidalClosed.uncurry (Z.map _ _)
        (b.app zeroD ⟨d⟩ (pt0, y), Discrete.eqToHom (Nat.zero_add d)), φ) =
      MonoidalClosed.uncurry (Z.map _ _)
        (b.app zeroD ⟨d⟩ (pt0, MonoidalClosed.uncurry (Y.map _ _) (y, φ)),
          Discrete.eqToHom (Nat.zero_add d))
    rw [act_self, act_self]
  · ext d e ⟨y0, y⟩
    obtain ⟨d⟩ := d
    obtain rfl : 0 = d := Discrete.eq_of_hom y0
    have hp : e.as = 0 + e.as := (Nat.zero_add _).symm
    have key := DayConvolutionSanity.bimorphism_type_apply b zeroD zeroD e
      (addFunctor.obj (zeroD, e)) pt0 y pt0 (Discrete.eqToHom hp)
    have e1 : MonoidalClosed.uncurry ((representable (V := Type) zeroD).map zeroD zeroD)
        (pt0, pt0) = pt0 := Subsingleton.elim (α := zeroD ⟶[Type] zeroD) _ _
    rw [e1] at key
    show MonoidalClosed.uncurry (Z.map _ _)
        (b.app zeroD (addFunctor.obj (zeroD, e))
          (pt0, MonoidalClosed.uncurry (Y.map _ _) (y, Discrete.eqToHom hp)),
          Discrete.eqToHom (Nat.zero_add (0 + e.as))) = b.app zeroD e (y0, y)
    rw [key]
    exact (act_act Z _ _ (Discrete.eqToHom (rfl : 0 + e.as = 0 + e.as) :
        addFunctor.obj (zeroD, e) ⟶[Type] (⟨0 + e.as⟩ : Discrete ℕ)) _).trans
      ((act_self Z (addFunctor.obj (zeroD, e)) _ _).trans (congrArg (fun w => b.app zeroD e w)
        (Prod.ext (Subsingleton.elim (α := zeroD ⟶[Type] zeroD) _ _) rfl)))

/-- The swap `(X □ Y)(n) ≃ (Y □ X)(n)`. -/
def swapEquiv (n : ℕ) : BoxObj X Y n ≃ BoxObj Y X n where
  toFun t := ⟨⟨(t.1.1.2, t.1.1.1), (Nat.add_comm _ _).trans t.1.2⟩, t.2.2, t.2.1⟩
  invFun t := ⟨⟨(t.1.1.2, t.1.1.1), (Nat.add_comm _ _).trans t.1.2⟩, t.2.2, t.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The symmetry isomorphism `X □ Y ≅ Y □ X` of graded sets. -/
noncomputable def braidingIso : box X Y ≅ box Y X :=
  isoMk (fun d => (swapEquiv X Y d.as).toIso) (fun _ _ => by
    ext ⟨t, φ⟩
    rfl)

variable (Z : EnrichedCopresheaf (Type) (Discrete ℕ))

/-- The re-bracketing `(X □ (Y □ Z))(n) ≃ ((X □ Y) □ Z)(n)`. -/
def assocEquiv (n : ℕ) : BoxObj X (box Y Z) n ≃ BoxObj (box X Y) Z n where
  toFun t := ⟨⟨(t.1.1.1 + t.2.2.1.1.1, t.2.2.1.1.2), by
      have h := t.1.2
      have h' := t.2.2.1.2
      simp only at h h' ⊢
      omega⟩, ⟨⟨(t.1.1.1, t.2.2.1.1.1), rfl⟩, t.2.1, t.2.2.2.1⟩, t.2.2.2.2⟩
  invFun s := ⟨⟨(s.2.1.1.1.1, s.2.1.1.1.2 + s.1.1.2), by
      have h := s.1.2
      have h' := s.2.1.1.2
      simp only at h h' ⊢
      omega⟩, s.2.1.2.1, ⟨⟨(s.2.1.1.1.2, s.1.1.2), rfl⟩, s.2.1.2.2, s.2.2⟩⟩
  left_inv t := by
    rcases t with ⟨a, x, w⟩
    rcases a with ⟨⟨p, qr⟩, h⟩
    rcases w with ⟨c, y, z⟩
    rcases c with ⟨⟨q, r⟩, h'⟩
    change q + r = qr at h'
    subst h'
    rfl
  right_inv s := by
    rcases s with ⟨a, w, z⟩
    rcases a with ⟨⟨pq, r⟩, h⟩
    rcases w with ⟨c, x, y⟩
    rcases c with ⟨⟨p, q⟩, h'⟩
    change p + q = pq at h'
    subst h'
    rfl

/-- The associativity isomorphism `X □ (Y □ Z) ≅ (X □ Y) □ Z` of graded sets. -/
noncomputable def associatorIso : box X (box Y Z) ≅ box (box X Y) Z :=
  isoMk (fun d => (assocEquiv X Y Z d.as).toIso) (fun _ _ => by
    ext ⟨t, φ⟩
    rfl)

/-- The coherence data of the Day convolution of graded sets over `(ℕ, +)`: unit `0* = D(0, -)`,
symmetry by swapping the factors, associativity by re-bracketing.
Catalogue: ht-con-coherence-isomorphisms-for-the-box-product-unit-associativit. -/
noncomputable def gradedCoherence : BoxProduct.Coherence boxProduct where
  zero := zeroD
  leftUnitorD d := pt (Nat.zero_add d.as)
  leftUnitorDInv d := pt (Nat.zero_add d.as).symm
  rightUnitorD d := pt (Nat.add_zero d.as)
  rightUnitorDInv d := pt (Nat.add_zero d.as).symm
  leftUnitorD_leftUnitorDInv _ := Subsingleton.elim _ _
  leftUnitorDInv_leftUnitorD _ := Subsingleton.elim _ _
  rightUnitorD_rightUnitorDInv _ := Subsingleton.elim _ _
  rightUnitorDInv_rightUnitorD _ := Subsingleton.elim _ _
  rightUnit := rightUnitBim
  rightUnit_app X d e := by
    ext ⟨x, y⟩
    exact act_eq X _ _ x
  rightUnit_isUniversal := rightUnitBim_isUniversal
  leftUnit := leftUnitBim
  leftUnit_app Y d e := by
    ext ⟨y0, y⟩
    exact act_eq Y _ _ y
  leftUnit_isUniversal := leftUnitBim_isUniversal
  leftUnit_unit := by
    ext d e u
    exact Subsingleton.elim (α := zeroD ⟶[Type] addFunctor.obj (d, e)) _ _
  symm d e := pt (Nat.add_comm d.as e.as)
  symm_symm _ _ := Subsingleton.elim _ _
  assocD d e f := pt (Nat.add_assoc d.as e.as f.as)
  assocDInv d e f := pt (Nat.add_assoc d.as e.as f.as).symm
  assocD_assocDInv _ _ _ := Subsingleton.elim _ _
  assocDInv_assocD _ _ _ := Subsingleton.elim _ _
  symm_naturality _ _ _ _ := Subsingleton.elim _ _
  assocD_naturality _ _ _ _ _ _ := Subsingleton.elim _ _
  hexagon _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  leftUnitorD_naturality _ _ := Subsingleton.elim _ _
  rightUnitorD_naturality _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _
  braiding X Y := braidingIso X Y
  braiding_spec X Y d e := by
    ext ⟨x, y⟩
    rfl
  associator X Y Z := associatorIso X Y Z
  associator_spec X Y Z d e f := by
    ext ⟨x, y, z⟩
    rfl

end CategoryTheory.DayConvolutionSanity.Prep

namespace CategoryTheory.DayConvolutionSanity

open Prep

/-- Witness: the dimension function `dim n = n` of the injection category `I` (objects `Fin n`,
morphisms injections), with `I(m, n)` empty for `n < m` and `rep m = m`.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
def dim_prepWitness : DimensionFunction (Type) Inj := dimInj

/-- Witness: the object `2` of the full subcategory `I_{≤ 2}` of the injection category.
Catalogue: ht-con-skeletal-filtration-skeleton-filtration-of-a-diagram-functor. -/
def leTwo_prepWitness :
    EnrichedCategory.FullSubcategory (fun d : Inj => dimInj.dim d ≤ 2) :=
  injLeTwo

/-- Witness: the restriction `I(1, -) ⟶ I(0, -)` along the injection `0 → 1`, a `V`-natural
transformation between distinct representables of the injection category.
Catalogue: ht-def-enriched-functor-category. -/
noncomputable def restrictRep_prepWitness :
    EnrichedCopresheaf.Hom (representable (V := Type) (⟨1⟩ : Inj)) (representable ⟨0⟩) :=
  restrictRep

/-- Witness: the tensoring `I(1, -) ⊗ Bool` of a representable of the injection category.
Catalogue: ht-con-tensoring-copower-of-an-enriched-category-over-its-base. -/
noncomputable def tensorBool_prepWitness :
    Tensoring (representable (V := Type) (⟨1⟩ : Inj)) Bool :=
  tensoringRepBool

/-- Witness: concatenation of binary words, a bimorphism `(words, words) → words` over `(ℕ, +)`.
Catalogue: ht-def-bimorphism-2. -/
def concat_prepWitness : Bimorphism addFunctor words words words := concat

/-- Witness: the Day convolution `words □ words` of the graded set of binary words, the graded
tensor product `∐_{p + q = n} Bool^p × Bool^q` with its universal bimorphism.
Catalogue: ht-def-day-convolution-product. -/
noncomputable def wordsBox_prepWitness : BoxProduct addFunctor words words := wordsBoxProduct

/-- Witness: the coherence data of the Day convolution of graded sets over `(ℕ, +)`: unit
`0* = D(0, -)`, symmetry by swapping the factors, associativity by re-bracketing.
Catalogue: ht-con-coherence-isomorphisms-for-the-box-product-unit-associativit. -/
noncomputable def coherence_prepWitness : BoxProduct.Coherence boxProduct := gradedCoherence

end CategoryTheory.DayConvolutionSanity

namespace CategoryTheory.DayConvolutionSanity

section UnitIsos

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {D : Type u₁} [EnrichedCategory V D] [SymmetricCategory V]
  {plus : EnrichedFunctor V (EnrichedTensorProduct V D D) D}

/-- The universal bimorphism of the chosen box product `X □ 0*`, followed by the right unit
isomorphism, is the right unit bimorphism `rightUnit X` of the coherence data. -/
theorem rightUnitor_postcomp {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y}
    (c : BoxProduct.Coherence B) (X : EnrichedCopresheaf V D) :
    (B X c.unit).bimorphism.postcomp (c.rightUnitor X).hom = c.rightUnit X :=
  (((B X c.unit).isUniversal X).2 (c.rightUnit X)).choose_spec

/-- The universal bimorphism of the chosen box product `0* □ Y`, followed by the left unit
isomorphism, is the left unit bimorphism `leftUnit Y` of the coherence data. -/
theorem leftUnitor_postcomp {B : ∀ X Y : EnrichedCopresheaf V D, BoxProduct plus X Y}
    (c : BoxProduct.Coherence B) (Y : EnrichedCopresheaf V D) :
    (B c.unit Y).bimorphism.postcomp (c.leftUnitor Y).hom = c.leftUnit Y :=
  (((B c.unit Y).isUniversal Y).2 (c.leftUnit Y)).choose_spec

end UnitIsos

open Prep

/-- Value: for the graded coherence data over `(ℕ, +)`, the right unit isomorphism
`(words □ 0*)(2) → words(2)` sends the summand `(2, 0)` element `(w, id_0)` to the word `w`. -/
theorem gradedCoherence_rightUnitor_hom_app (w : Fin 2 → Bool) :
    (gradedCoherence.rightUnitor words).hom.app ⟨2⟩
      (⟨⟨(2, 0), rfl⟩, w, pt0⟩ : BoxObj words (representable zeroD) 2) = w :=
  (types_congr_hom (congrArg (fun b => Bimorphism.app b ⟨2⟩ zeroD)
    (rightUnitor_postcomp gradedCoherence words)) (w, pt0)).trans (act_self words ⟨2⟩ _ w)

/-- Value: for the graded coherence data over `(ℕ, +)`, the left unit isomorphism
`(0* □ words)(2) → words(2)` sends the summand `(0, 2)` element `(id_0, w)` to the word `w`. -/
theorem gradedCoherence_leftUnitor_hom_app (w : Fin 2 → Bool) :
    (gradedCoherence.leftUnitor words).hom.app ⟨2⟩
      (⟨⟨(0, 2), rfl⟩, pt0, w⟩ : BoxObj (representable zeroD) words 2) = w :=
  (types_congr_hom (congrArg (fun b => Bimorphism.app b zeroD ⟨2⟩)
    (leftUnitor_postcomp gradedCoherence words)) (pt0, w)).trans (act_self words ⟨2⟩ _ w)

end CategoryTheory.DayConvolutionSanity


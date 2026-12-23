import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Model
import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Model.Sanity
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory

universe v u

noncomputable section

attribute [local instance 2000] FunctorToTypes.monoidalClosed

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Enriched.Model

/-- Based simplicial sets `sS`, as simplicial objects in pointed sets. -/
abbrev SPt : Type 1 := SimplicialObject Pointed.{0}

/-- A pointed set as a set under the point. -/
def toUnder : Pointed.{0} ⥤ Under (PUnit.{1} : Type) where
  obj X := Under.mk (TypeCat.ofHom fun _ => X.point)
  map f := Under.homMk (TypeCat.ofHom f.toFun) (by ext; exact f.map_point)

/-- A set under the point as a pointed set. -/
def ofUnder : Under (PUnit.{1} : Type) ⥤ Pointed.{0} where
  obj Y := ⟨Y.right, Y.hom PUnit.unit⟩
  map g := ⟨g.right, ConcreteCategory.congr_hom (Under.w g) PUnit.unit⟩

/-- `Pointed ≌ Under PUnit`. -/
def pointedEquivUnder : Pointed.{0} ≌ Under (PUnit.{1} : Type) where
  functor := toUnder
  inverse := ofUnder
  unitIso := NatIso.ofComponents (fun X => Iso.refl _) fun _ => rfl
  counitIso := NatIso.ofComponents (fun Y => Under.isoMk (Iso.refl _)) fun _ => by
    ext; rfl

instance : toUnder.IsEquivalence := pointedEquivUnder.isEquivalence_functor

instance : HasLimits Pointed.{0} := Adjunction.has_limits_of_equivalence toUnder

instance : HasColimits Pointed.{0} := Adjunction.has_colimits_of_equivalence toUnder

/-- The one-point pointed set. -/
def onePoint : Pointed.{0} := ⟨PUnit, PUnit.unit⟩

/-- The one-point pointed set is a zero object. -/
theorem isZero_onePoint : IsZero onePoint :=
  ⟨fun Y => ⟨⟨⟨⟨fun _ => Y.point, rfl⟩⟩, fun f => Pointed.Hom.ext (funext fun _ => f.map_point)⟩⟩,
    fun _ => ⟨⟨⟨⟨fun _ => PUnit.unit, rfl⟩⟩, fun _ => Pointed.Hom.ext (funext fun _ => rfl)⟩⟩⟩

/-- A class `[x, y]` with a coordinate at the basepoint is the basepoint. -/
theorem smashMk_pt {X Y : Pointed.{0}} {x : X} {y : Y} (h : x = X.point ∨ y = Y.point) :
    Pointed.smashMk x y = (Pointed.smash X Y).point :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

/-- Zero morphisms of pointed sets, the constant maps at the basepoint. -/
instance : HasZeroMorphisms Pointed.{0} where
  zero _ Y := ⟨⟨fun _ => Y.point, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := Pointed.Hom.ext (funext fun _ => f.map_point)

instance : HasZeroMorphisms SPt := inferInstanceAs (HasZeroMorphisms (SimplexCategoryᵒᵖ ⥤ _))

instance : HasZeroObject SPt :=
  ⟨⟨(Functor.const _).obj onePoint, Functor.isZero _ fun _ => isZero_onePoint⟩⟩

instance : HasLimits SPt := inferInstanceAs (HasLimits (SimplexCategoryᵒᵖ ⥤ _))

instance : HasColimits SPt := inferInstanceAs (HasColimits (SimplexCategoryᵒᵖ ⥤ _))

/-- The zero map of `sS` is levelwise constant at the basepoint. -/
theorem zero_app_apply {X Y : SPt} (d : SimplexCategoryᵒᵖ) (x : X.obj d) :
    ((0 : X ⟶ Y).app d).toFun x = (Y.obj d).point :=
  rfl

/-- Restriction in `Map(X, Y)` along `g : d ⟶ e` precomposes the index with `g`. -/
theorem functorHom_map_app {X Y : SPt} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{0}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{0}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

/-- Composition of pointed maps on elements. -/
theorem pcomp_apply {X Y Z : Pointed.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) :=
  rfl

/-- `smashMap` preserves identities. -/
theorem smashMap_id (X Y : Pointed.{0}) : Pointed.smashMap (𝟙 X) (𝟙 Y) = 𝟙 _ :=
  Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun _ => rfl)

/-- `smashMap` preserves composition. -/
theorem smashMap_comp {X X' X'' Y Y' Y'' : Pointed.{0}} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Pointed.smashMap (f ≫ f') (g ≫ g') = Pointed.smashMap f g ≫ Pointed.smashMap f' g' :=
  Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun _ => rfl)

section Tensor

variable (K : SSet.{0}) (X : SPt)

/-- The tensor `K₊ ∧ X`, levelwise `(K_d)₊ ∧ X_d`. -/
def tensorObj : SPt where
  obj d := Pointed.smash (typeToPointed.obj (K.obj d)) (X.obj d)
  map θ := Pointed.smashMap (typeToPointed.map (K.map θ)) (X.map θ)
  map_id d := by
    rw [K.map_id, X.map_id, typeToPointed.map_id]
    exact smashMap_id _ _
  map_comp f g := by
    rw [K.map_comp, X.map_comp, typeToPointed.map_comp]
    exact smashMap_comp _ _ _ _

/-- The class `[a, x]` of `(K_d)₊ ∧ X_d`. -/
abbrev tmk {d : SimplexCategoryᵒᵖ} (a : Option (K.obj d)) (x : X.obj d) :
    (tensorObj K X).obj d :=
  Quotient.mk (Pointed.smashSetoid (typeToPointed.obj (K.obj d)) (X.obj d)) (a, x)

variable {K X} in
/-- Every class of the wedge is the basepoint. -/
theorem tmk_wedge {d : SimplexCategoryᵒᵖ} (a : Option (K.obj d)) (x : X.obj d)
    (h : (a, x) ∈ Pointed.wedge (typeToPointed.obj (K.obj d)) (X.obj d)) :
    tmk K X a x = ((tensorObj K X).obj d).point :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

/-- The unit `K ⟶ Map(X, K₊ ∧ X)`, `a ↦ (x ↦ [a, x])`. -/
def tensorUnit : K ⟶ EnrichedCategory.Hom (V := SSet.{0}) X (tensorObj K X) where
  app k := ↾fun a =>
    { app := fun d f => ⟨fun x => tmk K X (some (K.map f a)) x, tmk_wedge _ _ (Or.inr rfl)⟩
      naturality := by
        intro d e g f
        refine Pointed.Hom.ext (funext fun x => ?_)
        change tmk K X (some (K.map (f ≫ g) a)) (X.map g |>.toFun x) =
          tmk K X (some (K.map g (K.map f a))) ((X.map g).toFun x)
        rw [Functor.map_comp_apply] }
  naturality k l f := by
    ext a
    apply Functor.functorHom_ext
    intro d g
    refine Pointed.Hom.ext (funext fun x => ?_)
    change tmk K X (some (K.map g (K.map f a))) x = tmk K X (some (K.map (f ≫ g) a)) x
    rw [Functor.map_comp_apply]

/-- The tensor comparison `Map(K₊ ∧ X, Y) ⟶ [K, Map(X, Y)]` on elements. -/
theorem tensorComparison_apply (Y : SPt) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((tensorComparison SSet.{0} (tensorUnit K X) Y).app k φ).app d f a).app e g).toFun x =
      (φ.app e (f ≫ g)).toFun (tmk K X (some (K.map g a)) x) :=
  rfl

variable {K X} in
/-- A based map out of `(K_d)₊ ∧ X_d` is determined on the classes `[a, x]`, `a ∈ K_d`. -/
theorem tensor_hom_ext {d : SimplexCategoryᵒᵖ} {Y : Pointed.{0}} (u u' : (tensorObj K X).obj d ⟶ Y)
    (h : ∀ a x, u.toFun (tmk K X (some a) x) = u'.toFun (tmk K X (some a) x)) : u = u' := by
  refine Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun p => ?_)
  rcases p with ⟨_ | a, x⟩
  · change u.toFun (tmk K X none x) = u'.toFun (tmk K X none x)
    rw [tmk_wedge (K := K) (X := X) none x (Or.inl rfl)]
    exact u.map_point.trans u'.map_point.symm
  · exact h a x

/-- The tensor comparison `Map(K₊ ∧ X, Y) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_tensorComparison (Y : SPt) :
    IsIso (tensorComparison SSet.{0} (tensorUnit K X) Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply Functor.functorHom_ext
    intro d f
    refine tensor_hom_ext _ _ fun a x => ?_
    have := congrArg (fun ψ => ((ψ.app d f a).app d (𝟙 d)).toFun x) h
    simpa [tensorComparison_apply] using this
  · intro ψ
    let lift : ∀ d (f : k ⟶ d), (tensorObj K X).obj d ⟶ Y.obj d := fun d f =>
      ⟨Quotient.lift (fun p => p.1.elim (Y.obj d).point
          fun a => ((ψ.app d f a).app d (𝟙 d)).toFun p.2) (by
        have hw : ∀ p ∈ Pointed.wedge (typeToPointed.obj (K.obj d)) (X.obj d),
            p.1.elim (Y.obj d).point (fun a => ((ψ.app d f a).app d (𝟙 d)).toFun p.2) =
              (Y.obj d).point := by
          rintro ⟨_ | a, x⟩ hp
          · rfl
          · rcases hp with hp | hp
            · cases hp
            · change ((ψ.app d f a).app d (𝟙 d)).toFun x = _
              rw [show x = (X.obj d).point from hp]
              exact ((ψ.app d f a).app d (𝟙 d)).map_point
        rintro p q (rfl | ⟨hp, hq⟩)
        · rfl
        · exact (hw p hp).trans (hw q hq).symm), rfl⟩
    have lift_mk : ∀ d f a x, (lift d f).toFun (tmk K X (some a) x) =
        ((ψ.app d f a).app d (𝟙 d)).toFun x := fun _ _ _ _ => rfl
    refine ⟨{ app := lift, naturality := ?_ }, ?_⟩
    · intro d e g f
      refine tensor_hom_ext _ _ fun a x => ?_
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      have h2 := congrArg (fun u => u.toFun x) ((ψ.app d f a).naturality g (𝟙 d))
      dsimp at h1 h2
      change (lift e (f ≫ g)).toFun (tmk K X (some (K.map g a)) ((X.map g).toFun x)) = _
      rw [lift_mk, h1, functorHom_map_app, Category.comp_id]
      rw [Category.id_comp] at h2
      exact h2
    · apply Functor.functorHom_ext
      intro d f
      ext a
      apply Functor.functorHom_ext
      intro e g
      refine Pointed.Hom.ext (funext fun x => ?_)
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (lift e (f ≫ g)).toFun (tmk K X (some (K.map g a)) x) = _
      rw [lift_mk, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The tensor `K₊ ∧ X` in `sS`. -/
def tensor : EnrichedTensor SSet.{0} K X where
  obj := tensorObj K X
  unit := tensorUnit K X
  isIso_comparison := isIso_tensorComparison K X

end Tensor

section Cotensor

/-- The underlying set of a pointed set. -/
def carrier : Pointed.{0} ⥤ Type where
  obj X := X
  map f := TypeCat.ofHom f.toFun

end Cotensor

section Cotensor

variable (K : SSet.{0}) (Y : SPt)

/-- The basepoint of `(Y^K)_d`, the constant map at the basepoints. -/
def cotensorPoint (d : SimplexCategoryᵒᵖ) : (K.functorHom (Y ⋙ carrier)).obj d where
  app e _ := TypeCat.ofHom fun _ => (Y.obj e).point
  naturality f _ := by
    ext
    exact ((Y.map f).map_point).symm

/-- The cotensor `Y^K`, levelwise the maps `K × Δ[d] → Y`, based at the constant map. -/
def cotensorObj : SPt where
  obj d := ⟨(K.functorHom (Y ⋙ carrier)).obj d, cotensorPoint K Y d⟩
  map θ := ⟨(K.functorHom (Y ⋙ carrier)).map θ, by
    apply Functor.functorHom_ext
    intro _ _
    rfl⟩
  map_id d := Pointed.Hom.ext (funext fun χ =>
    Functor.map_id_apply (K.functorHom (Y ⋙ carrier)) d χ)
  map_comp f g := Pointed.Hom.ext (funext fun χ =>
    Functor.map_comp_apply (K.functorHom (Y ⋙ carrier)) f g χ)

/-- The counit `K ⟶ Map(Y^K, Y)`: evaluation at a simplex of `K`. -/
def cotensorCounit : K ⟶ EnrichedCategory.Hom (V := SSet.{0}) (cotensorObj K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ⟨fun χ => χ.app d (𝟙 d) (K.map f a), rfl⟩
      naturality := by
        intro d e g f
        refine Pointed.Hom.ext (funext fun χ => ?_)
        have h : χ.app e (𝟙 d ≫ g) (K.map g (K.map f a)) =
            (Y.map g).toFun (χ.app d (𝟙 d) (K.map f a)) :=
          ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        rw [Category.id_comp] at h
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = (Y.map g).toFun (χ.app d (𝟙 d) (K.map f a))
        rw [Category.comp_id, Functor.map_comp_apply]
        exact h }
  naturality k l f := by
    ext a
    apply Functor.functorHom_ext
    intro d g
    refine Pointed.Hom.ext (funext fun χ => ?_)
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [Functor.map_comp_apply]

/-- The cotensor comparison `Map(X, Y^K) ⟶ [K, Map(X, Y)]` exchanges arguments. -/
theorem cotensorComparison_apply (X : SPt) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((cotensorComparison SSet.{0} (cotensorCounit K Y) X).app k φ).app d f a).app e g).toFun x =
      ((φ.app e (f ≫ g)).toFun x).app e (𝟙 e) (K.map g a) :=
  rfl

variable {K Y} in
/-- An element of `Map(X, Y^K)` is recovered from its image under the cotensor comparison. -/
theorem cotensorComparison_recover (X : SPt) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{0}) X (cotensorObj K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    ((φ.app e h).toFun x).app d' g' b =
      ((((cotensorComparison SSet.{0} (cotensorCounit K Y) X).app k φ).app d' (h ≫ g') b).app d'
        (𝟙 d')).toFun ((X.map g').toFun x) := by
  have h1 : (φ.app d' (h ≫ g')).toFun ((X.map g').toFun x) =
      ((cotensorObj K Y).map g').toFun ((φ.app e h).toFun x) :=
    congrArg (fun u => u.toFun x) (φ.naturality g' h)
  rw [cotensorComparison_apply, Category.comp_id, Functor.map_id_apply, h1]
  change _ = ((φ.app e h).toFun x).app d' (g' ≫ 𝟙 d') b
  rw [Category.comp_id]

/-- The cotensor comparison `Map(X, Y^K) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_cotensorComparison (X : SPt) :
    IsIso (cotensorComparison SSet.{0} (cotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply Functor.functorHom_ext
    intro e h'
    refine Pointed.Hom.ext (funext fun x => ?_)
    apply Functor.functorHom_ext
    intro d' g'
    ext b
    exact (cotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => ((ψ.app d' (h' ≫ g') b).app d' (𝟙 d')).toFun ((X.map g').toFun x))
        h).trans (cotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    let fam : ∀ e (h : k ⟶ e), X.obj e → (cotensorObj K Y).obj e := fun e h x =>
      { app d' g' := ↾fun b => ((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).toFun ((X.map g').toFun x)
        naturality := by
          intro d' d'' g'' g'
          ext b
          have h1 : ψ.app d'' ((h ≫ g') ≫ g'') (K.map g'' b) =
              (EnrichedCategory.Hom (V := SSet.{0}) X Y).map g'' (ψ.app d' (h ≫ g') b) :=
            ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
          have h2 : ((ψ.app d' (h ≫ g') b).app d'' (𝟙 d' ≫ g'')).toFun
              ((X.map g'').toFun ((X.map g').toFun x)) =
              (Y.map g'').toFun (((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).toFun
                ((X.map g').toFun x)) :=
            congrArg (fun u => u.toFun ((X.map g').toFun x))
              ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
          change ((ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'')).toFun
            ((X.map (g' ≫ g'')).toFun x) = _
          rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id]
          rw [Category.id_comp] at h2
          rw [X.map_comp]
          exact h2 }
    have fam_point : ∀ e h, fam e h (X.obj e).point = ((cotensorObj K Y).obj e).point := by
      intro e h
      apply Functor.functorHom_ext
      intro d' g'
      ext b
      change ((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).toFun ((X.map g').toFun (X.obj e).point) =
        (Y.obj d').point
      rw [(X.map g').map_point]
      exact ((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).map_point
    refine ⟨{ app e h := ⟨fam e h, fam_point e h⟩, naturality := ?_ }, ?_⟩
    · intro e e' g h
      refine Pointed.Hom.ext (funext fun x => ?_)
      apply Functor.functorHom_ext
      intro d' g'
      ext b
      change ((ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d')).toFun
          ((X.map g').toFun ((X.map g).toFun x)) =
        ((ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d')).toFun ((X.map (g ≫ g')).toFun x)
      rw [Category.assoc, X.map_comp]
      rfl
    · apply Functor.functorHom_ext
      intro d f
      ext a
      apply Functor.functorHom_ext
      intro e g
      refine Pointed.Hom.ext (funext fun x => ?_)
      have h1 : ψ.app e (f ≫ g) (K.map g a) =
          (EnrichedCategory.Hom (V := SSet.{0}) X Y).map g (ψ.app d f a) :=
        ConcreteCategory.congr_hom (ψ.naturality g f) a
      change ((ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e)).toFun
        ((X.map (𝟙 e)).toFun x) = _
      rw [Category.comp_id, X.map_id, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The cotensor `Y^K` in `sS`. -/
def cotensor : EnrichedCotensor SSet.{0} K Y where
  obj := cotensorObj K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

/-- Based simplicial sets `sS` form a pointed simplicial category: zero object the point,
levelwise limits and colimits, tensors `K₊ ∧ X` and cotensors `Y^K` (Schwede, *Symmetric
spectra*, §1, standing hypothesis before Definition 1.1, where `C = sS` is the named example). -/
theorem pointedSimplicial_sPt : PointedSimplicialCategory SPt where
  nonempty_tensor K X := ⟨tensor K X⟩
  nonempty_cotensor K Y := ⟨cotensor K Y⟩

/-- Based simplicial sets as a pointed simplicial category (`pointedSimplicial_sPt`). -/
instance : PointedSimplicialCategory SPt := pointedSimplicial_sPt

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `θ^*` sends the degenerate `k`-simplex of `g` to its degenerate `j`-simplex. -/
theorem levelMap_toLevel {a b : C} {k j : SimplexCategoryᵒᵖ} (θ : k ⟶ j) (g : a ⟶ b) :
    (levelMap C θ).map ((toLevel C k).map g) = (toLevel C j).map g :=
  (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm

/-- A simplicial set is levelwise subsingleton at `k` once maps `𝟙 ⟶ [Δ[k], S]` are
unique. -/
theorem subsingleton_obj_of_ihom {S : SSet.{v}} {k : SimplexCategoryᵒᵖ}
    (h : Subsingleton (𝟙_ SSet.{v} ⟶ (ihom (SSet.stdSimplex.obj k.unop)).obj S)) :
    Subsingleton (S.obj k) :=
  ((SSet.yonedaEquiv.symm.trans ((ρ_ _).homCongr (Iso.refl S)).symm).trans
    ((ihom.adjunction (SSet.stdSimplex.obj k.unop)).homEquiv _ _)).subsingleton

variable [PointedSimplicialCategory C]

/-- `C(X, Z)_k` is a point when `Z` is a zero object (by the tensor). -/
theorem subsingleton_level_hom_to_zero (X : C) {Z : C} (hZ : IsZero Z)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((X ⟶[SSet.{v}] Z).obj k) := by
  obtain ⟨T⟩ := EnrichedCategory.Tensored.nonempty_tensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) X
  have : Subsingleton (T.obj ⟶ Z) := ⟨fun _ _ => hZ.eq_of_tgt _ _⟩
  exact subsingleton_obj_of_ihom
    ((Iso.refl _).homCongr (T.homIso Z) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton

/-- `C(Z, Y)_k` is a point when `Z` is a zero object (by the cotensor). -/
theorem subsingleton_level_hom_from_zero {Z : C} (hZ : IsZero Z) (Y : C)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((Z ⟶[SSet.{v}] Y).obj k) := by
  obtain ⟨P⟩ := EnrichedCategory.Cotensored.nonempty_cotensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) Y
  have : Subsingleton (Z ⟶ P.obj) := ⟨fun _ _ => hZ.eq_of_src _ _⟩
  exact subsingleton_obj_of_ihom
    ((Iso.refl _).homCongr (P.homIso Z) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton

open ZeroObject

variable [HasZeroMorphisms C]

/-- Composing with the zero map gives the zero map in every `C_k`. -/
theorem comp_toLevel_zero {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) X Y) :
    f ≫ (toLevel C k).map (0 : Y ⟶ W) = (toLevel C k).map (0 : X ⟶ W) := by
  have := subsingleton_level_hom_to_zero (C := C) X (isZero_zero C) k
  rw [← zero_comp (X := Y) (f := (0 : (0 : C) ⟶ W)), ← zero_comp (X := X) (f := (0 : (0 : C) ⟶ W)),
    (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans
    (congrArg (· ≫ (toLevel C k).map (0 : (0 : C) ⟶ W)) (@Subsingleton.elim _ this _ _))

/-- Precomposing with the zero map gives the zero map in every `C_k`. -/
theorem toLevel_zero_comp {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) Y W) :
    (toLevel C k).map (0 : X ⟶ Y) ≫ f = (toLevel C k).map (0 : X ⟶ W) := by
  have := subsingleton_level_hom_from_zero (C := C) (isZero_zero C) W k
  rw [← comp_zero (X := X) (f := (0 : X ⟶ (0 : C))), ← comp_zero (X := X) (Z := W)
    (f := (0 : X ⟶ (0 : C))), (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).trans
    (congrArg ((toLevel C k).map (0 : X ⟶ (0 : C)) ≫ ·) (@Subsingleton.elim _ this _ _))

end General

section PermVal

/-- A permutation of `Fin a` read as a map `ℕ → ℕ`, the identity from `a` on. -/
def permVal {a : ℕ} (g : Equiv.Perm (Fin a)) (i : ℕ) : ℕ :=
  if h : i < a then g ⟨i, h⟩ else i

/-- `permVal g i = g i` below `a`. -/
theorem permVal_mk {a : ℕ} (g : Equiv.Perm (Fin a)) {i : ℕ} (h : i < a) :
    permVal g i = g ⟨i, h⟩ :=
  dif_pos h

/-- `permVal g` is the identity from `a` on. -/
theorem permVal_of_le {a : ℕ} (g : Equiv.Perm (Fin a)) {i : ℕ} (h : a ≤ i) : permVal g i = i :=
  dif_neg (by omega)

/-- `permVal g` maps `[0, a)` into itself. -/
theorem permVal_lt {a : ℕ} (g : Equiv.Perm (Fin a)) {i : ℕ} (h : i < a) : permVal g i < a := by
  rw [permVal_mk g h]; exact (g _).2

/-- `permVal 1` is the identity. -/
theorem permVal_one {a : ℕ} (i : ℕ) : permVal (1 : Equiv.Perm (Fin a)) i = i := by
  unfold permVal; split_ifs <;> rfl

/-- `permVal` turns products into composites. -/
theorem permVal_mul {a : ℕ} (g g' : Equiv.Perm (Fin a)) (i : ℕ) :
    permVal (g * g') i = permVal g (permVal g' i) := by
  by_cases h : i < a
  · rw [permVal_mk _ h, permVal_mk _ h, permVal_mk _ (g' ⟨i, h⟩).2]
    rfl
  · rw [permVal_of_le g' (i := i) (by omega), permVal_of_le g (i := i) (by omega),
      permVal_of_le (g * g') (i := i) (by omega)]

/-- Permutations with the same `permVal` below `a` are equal. -/
theorem perm_eq_of_permVal {a : ℕ} {g g' : Equiv.Perm (Fin a)}
    (h : ∀ i < a, permVal g i = permVal g' i) : g = g' :=
  Equiv.ext fun i => Fin.ext (by
    have := h i i.2
    rwa [permVal_mk _ i.2, permVal_mk _ i.2] at this)

/-- `permVal` of the block sum `g + g'`. -/
theorem permVal_blockSum {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (i : ℕ) :
    permVal (Equiv.Perm.blockSum a b (g, g')) i =
      if i < a then permVal g i else a + permVal g' (i - a) := by
  by_cases h' : i < a + b
  · rw [permVal_mk _ h', SymmetricSpectrum.ModelSanity.blockSum_val]
    split_ifs with h
    · rw [permVal_mk _ h]
    · rw [permVal_mk _ (by omega : i - a < b)]
  · rw [permVal_of_le _ (by omega), if_neg (by omega), permVal_of_le _ (by omega)]
    omega

/-- `permVal` of the shuffle `χ_{a,b}`. -/
theorem permVal_blockShuffle (a b : ℕ) (i : ℕ) :
    permVal (Equiv.Perm.blockShuffle a b) i =
      if i < a then i + b else if i < a + b then i - a else i := by
  by_cases h' : i < a + b
  · rw [permVal_mk _ h']
    split_ifs with h
    · simp [Equiv.Perm.blockShuffle, finAddFlip_apply_mk_left h]; omega
    · simp [Equiv.Perm.blockShuffle, finAddFlip_apply_mk_right (by omega : a ≤ i) h']
  · rw [permVal_of_le _ (by omega), if_neg (by omega), if_neg h']

/-- `permVal` of the transposition `(0 1) ∈ Σ₂`. -/
theorem permVal_swap (i : ℕ) :
    permVal (Equiv.swap (0 : Fin 2) 1) i = if i = 0 then 1 else if i = 1 then 0 else i := by
  by_cases h : i < 2
  · rw [permVal_mk _ h]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · rfl
  · rw [permVal_of_le _ (by omega), if_neg (by omega), if_neg (by omega)]

/-- Transport along `Fin a = Fin b` does not change `permVal`. -/
theorem permVal_permCongr {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)) (i : ℕ) :
    permVal ((finCongr h).permCongr g) i = permVal g i := by
  subst h
  by_cases h : i < a
  · rw [permVal_mk _ h, permVal_mk _ h]
    rfl
  · rw [permVal_of_le _ (by omega), permVal_of_le _ (by omega)]

end PermVal

section Reindex

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

open SymmetricSpectrum

variable (Y : SymmetricSpectrum C)

/-- `Y_a → Y_b` in `C_j`: the action of `g ∈ Σₐ` followed by `Y_a = Y_b`. -/
def reindex (j : SimplexCategoryᵒᵖ) {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)) :
    Quiver.Hom (V := EnrichedLevel C j) (Y.X a) (Y.X b) :=
  (toLevel C j).map ((Y.act a g).hom ≫ eqToHom (congrArg Y.X h))

/-- The structure map `σₐ(t)` of `Y` in `C_j`. -/
abbrev sig (j : SimplexCategoryᵒᵖ) (a : ℕ) (t : (Δ[1] : SSet.{v}).obj j) :
    Quiver.Hom (V := EnrichedLevel C j) (Y.X a) (Y.X (a + 1)) :=
  levelHom (C := C) ((Y.σ a).app j t)

/-- Composites of reindexings are computed by `permVal`. -/
theorem reindex_comp (j : SimplexCategoryᵒᵖ) {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (h₃ : a = c)
    (g₁ : Equiv.Perm (Fin a)) (g₂ : Equiv.Perm (Fin b)) (g₃ : Equiv.Perm (Fin a))
    (hv : ∀ i < a, permVal g₃ i = permVal g₂ (permVal g₁ i)) :
    reindex Y j h₁ g₁ ≫ reindex Y j h₂ g₂ = reindex Y j h₃ g₃ := by
  subst h₁ h₂
  have e : g₂ * g₁ = g₃ := perm_eq_of_permVal fun i hi => by rw [permVal_mul, hv i hi]
  refine ((toLevel C j).map_comp _ _).symm.trans (congrArg (toLevel C j).map ?_)
  simp only [eqToHom_refl, Category.comp_id]
  rw [← e, map_mul]
  rfl

/-- A reindexing by a permutation with trivial `permVal` is the identity. -/
theorem reindex_id (j : SimplexCategoryᵒᵖ) {a : ℕ} (h : a = a) (g : Equiv.Perm (Fin a))
    (hv : ∀ i < a, permVal g i = i) :
    reindex Y j h g = CategoryStruct.id (obj := EnrichedLevel C j) (Y.X a) := by
  have e : g = 1 := perm_eq_of_permVal fun i hi => by rw [hv i hi, permVal_one]
  unfold reindex
  rw [eqToHom_refl, Category.comp_id, e, map_one]
  exact (toLevel C j).map_id _

/-- `σ` is `Σₐ × Σ₁`-equivariant: reindexings move past `σ` as `g + 1`. -/
theorem reindex_sig (j : SimplexCategoryᵒᵖ) {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a))
    (t : (Δ[1] : SSet.{v}).obj j) :
    reindex Y j h g ≫ sig Y j b t =
      sig Y j a t ≫ reindex Y j (congrArg (· + 1) h) (Equiv.Perm.blockSum a 1 (g, 1)) := by
  subst h
  have e := Y.equivariant a 1 g 1 j (fun _ => t)
  unfold reindex
  simp only [eqToHom_refl, Category.comp_id]
  exact ((congrArg (_ ≫ ·) (Category.id_comp (obj := EnrichedLevel C j) _)).symm.trans e).trans
    (congrArg (· ≫ _) (Category.id_comp (obj := EnrichedLevel C j) _))

/-- Two circle coordinates are exchanged by `1 + (0 1)` (equivariance of `σ²`). -/
theorem sig_swap (j : SimplexCategoryᵒᵖ) (a : ℕ) (t t' : (Δ[1] : SSet.{v}).obj j) :
    sig Y j a t ≫ sig Y j (a + 1) t' =
      sig Y j a t' ≫ sig Y j (a + 1) t ≫
        reindex Y j rfl (Equiv.Perm.blockSum a 2 (1, Equiv.swap 0 1)) := by
  have e := Y.equivariant a 2 1 (Equiv.swap 0 1) j ![t', t]
  unfold reindex
  simp only [eqToHom_refl, Category.comp_id]
  rw [map_one] at e
  change (toLevel C j).map (𝟙 _) ≫ _ = _ at e
  rw [(toLevel C j).map_id] at e
  have e' : (CategoryStruct.id (obj := EnrichedLevel C j) (Y.X a) ≫ sig Y j a t) ≫
      sig Y j (a + 1) t' = ((CategoryStruct.id (obj := EnrichedLevel C j) (Y.X a) ≫
        sig Y j a t') ≫ sig Y j (a + 1) t) ≫
        (toLevel C j).map (Y.act (a + 2) (Equiv.Perm.blockSum a 2 (1, Equiv.swap 0 1))).hom :=
    (Category.id_comp (obj := EnrichedLevel C j) _).symm.trans e
  have i₁ := Category.id_comp (obj := EnrichedLevel C j) (sig Y j a t)
  have i₂ := Category.id_comp (obj := EnrichedLevel C j) (sig Y j a t')
  exact ((congrArg (· ≫ sig Y j (a + 1) t') i₁).symm.trans e').trans
    ((congrArg (fun z => (z ≫ sig Y j (a + 1) t) ≫ _) i₂).trans
      (Category.assoc (obj := EnrichedLevel C j) _ _ _))

end Reindex

section FSGeneral

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

open SymmetricSpectrum

variable (X Y : SymmetricSpectrum C)

/-- The component `σ_{n+k}(t) ≫ (1 + χ_{k,1}) : Y_{n+k} → Y_{n+1+k}` of the structure map
of `Hom_C(X, Y)` (Schwede, Example 1.18, with `λ` of Example I.3.38), in `C_j`. -/
def fsσComp (n k : ℕ) (j : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj j) :
    Quiver.Hom (V := EnrichedLevel C j) (Y.X (n + k)) (Y.X (n + 1 + k)) :=
  sig Y j (n + k) t ≫ reindex Y j (by omega : n + (k + 1) = n + 1 + k)
    (Equiv.Perm.blockSum n (k + 1) (1, Equiv.Perm.blockShuffle k 1))

/-- `θ^*σₐ(t) = σₐ(θ^*t)` (naturality of `σₐ`). -/
theorem levelMap_sig {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') (a : ℕ)
    (t : (Δ[1] : SSet.{v}).obj j) :
    (levelMap C θ).map (sig Y j a t) = sig Y j' a ((Δ[1] : SSet.{v}).map θ t) :=
  (NatTrans.naturality_apply (Y.σ a) θ t).symm

/-- `θ^*` commutes with the component `fsσComp`. -/
theorem levelMap_fsσComp {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') (n k : ℕ)
    (t : (Δ[1] : SSet.{v}).obj j) {A : C}
    (f : Quiver.Hom (V := EnrichedLevel C j) A (Y.X (n + k))) :
    (levelMap C θ).map (f ≫ fsσComp Y n k j t) =
      (levelMap C θ).map f ≫ fsσComp Y n k j' ((Δ[1] : SSet.{v}).map θ t) :=
  ((levelMap C θ).map_comp _ _).trans (congrArg _ (((levelMap C θ).map_comp _ _).trans
    (congrArg₂ (· ≫ ·) (levelMap_sig Y θ _ t) (levelMap_toLevel θ _))))

/-- `fsσComp` intertwines `1 + γ` on `shⁿY` and on `shⁿ⁺¹Y`. -/
theorem fsσComp_act (n k : ℕ) (j : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj j)
    (γ : Equiv.Perm (Fin k)) :
    reindex Y j rfl (Equiv.Perm.blockSum n k (1, γ)) ≫ fsσComp Y n k j t =
      fsσComp Y n k j t ≫ reindex Y j rfl (Equiv.Perm.blockSum (n + 1) k (1, γ)) := by
  unfold fsσComp
  refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans ?_
  rw [reindex_sig]
  refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm
  congr 1
  rw [reindex_comp Y j _ _ (by omega) _ _ _ (fun i _ => permVal_mul _ _ i),
    reindex_comp Y j _ _ (by omega) _ _ _ ?_]
  intro i hi
  rcases Nat.lt_or_ge i n with h | h
  · simp only [permVal_mul, permVal_blockSum, permVal_one, permVal_blockShuffle, if_pos h]
    split_ifs <;> omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [permVal_mul, permVal_blockSum, permVal_one, permVal_blockShuffle,
    Nat.add_sub_cancel_left]
  have hγ : r < k → permVal γ r < k := permVal_lt γ
  split_ifs <;> (try simp only [Nat.add_sub_cancel_left, Nat.add_sub_add_left, Nat.add_sub_cancel]
    at *) <;> omega

/-- A reindexing without change of index is the action. -/
theorem reindex_rfl (j : SimplexCategoryᵒᵖ) {a : ℕ} (g : Equiv.Perm (Fin a)) :
    reindex Y j rfl g = (toLevel C j).map (Y.act a g).hom := by
  unfold reindex
  rw [eqToHom_refl, Category.comp_id]

/-- `fsσComp` commutes with the structure maps (through `sig_swap`). -/
theorem fsσComp_sig (n l : ℕ) (j : SimplexCategoryᵒᵖ) (t' u : (Δ[1] : SSet.{v}).obj j) :
    sig Y j (n + l) t' ≫ fsσComp Y n (l + 1) j u = fsσComp Y n l j u ≫ sig Y j (n + 1 + l) t' := by
  unfold fsσComp
  have e1 := reindex_sig Y j (by omega : n + (l + 1) = n + 1 + l)
    (Equiv.Perm.blockSum n (l + 1) (1, Equiv.Perm.blockShuffle l 1)) t'
  have e2 := sig_swap Y j (n + l) u t'
  have hv : ∀ i < n + l + 2,
      permVal (Equiv.Perm.blockSum n (l + 1 + 1) (1, Equiv.Perm.blockShuffle (l + 1) 1)) i =
        permVal (Equiv.Perm.blockSum (n + l + 1) 1
          (Equiv.Perm.blockSum n (l + 1) (1, Equiv.Perm.blockShuffle l 1), 1))
          (permVal (Equiv.Perm.blockSum (n + l) 2 (1, Equiv.swap 0 1)) i) := by
    intro i hi
    rw [permVal_blockSum (a := n + l) (b := 2), permVal_swap, permVal_one,
      permVal_blockSum (a := n + l + 1) (b := 1), permVal_blockSum (a := n) (b := l + 1),
      permVal_blockSum (a := n) (b := l + 1 + 1), permVal_one, permVal_one, permVal_one,
      permVal_blockShuffle, permVal_blockShuffle]
    rcases (show i < n ∨ (n ≤ i ∧ i < n + l) ∨ i = n + l ∨ i = n + l + 1 by omega) with
      h | h | rfl | rfl <;> simp (disch := omega) only [if_pos, if_neg] <;> omega
  have e3 := reindex_comp Y j (a := n + l + 2) (b := n + l + 2) (c := n + 1 + (l + 1)) rfl
    (by omega) (by omega) _ _ _ hv
  refine (congrArg (fun z => sig Y j (n + l) t' ≫ (sig Y j (n + l + 1) u ≫ z)) e3.symm).trans ?_
  refine (congrArg (sig Y j (n + l) t' ≫ ·)
    (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm).trans ?_
  refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) e2.symm).trans ?_
  refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans ?_
  refine (congrArg (sig Y j (n + l) u ≫ ·) e1.symm).trans ?_
  exact (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm

/-- The structure map `Hom_C(X, Y)ₙ ∧ S¹ → Hom_C(X, Y)ₙ₊₁` of Schwede, Example 1.18, on
`map_C(X, shⁿY) ⊗ Δ[1]`: `(f, t) ↦ (fₖ ≫ σ_{n+k}(t) ≫ (1 + χ_{k,1}))ₖ`. -/
def fsσ (n : ℕ) : mappingSpace X (Y.shift n) ⊗ Δ[1] ⟶ mappingSpace X (Y.shift (n + 1)) where
  app j := ↾fun p => ⟨fun k => p.1.1 k ≫ fsσComp Y n k j p.2, fun k γ => by
      refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans ?_
      refine (congrArg (· ≫ fsσComp Y n k j p.2) (p.1.2.1 k γ)).trans ?_
      refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm
      have h := fsσComp_act Y n k j p.2 γ
      rw [reindex_rfl, reindex_rfl] at h
      exact congrArg (p.1.1 k ≫ ·) h,
    fun k j' θ t' => by
      refine (congrArg (levelHom (C := C) ((X.σ k).app j' t') ≫ ·)
        (levelMap_fsσComp Y θ n (k + 1) p.2 (p.1.1 (k + 1)))).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (levelMap_fsσComp Y θ n k p.2 (p.1.1 k))).symm
      refine (Category.assoc (obj := EnrichedLevel C j') _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (p.1.2.2 k j' θ t')).trans ?_
      refine (Category.assoc (obj := EnrichedLevel C j') _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc (obj := EnrichedLevel C j') _ _ _).symm
      exact congrArg (_ ≫ ·) (fsσComp_sig Y n k j' t' _)⟩
  naturality j j' θ := by
    ext p
    exact Subtype.ext (funext fun k => (levelMap_fsσComp Y θ n k p.2 (p.1.1 k)).symm)

/-- `Q ∈ Σ_{n+l+m}`, moving the block `[n, n+l)` past `[n+l, n+l+m)`: `1 + χ_{l,m}`. -/
def qPerm (n l m : ℕ) : Equiv.Perm (Fin (n + l + m)) :=
  (finCongr (by omega : n + (l + m) = n + l + m)).permCongr
    (Equiv.Perm.blockSum n (l + m) (1, Equiv.Perm.blockShuffle l m))

/-- `permVal` of `qPerm`. -/
theorem permVal_qPerm (n l m i : ℕ) :
    permVal (qPerm n l m) i = if i < n then i else
      n + (if i - n < l then i - n + m else if i - n < l + m then i - n - l else i - n) := by
  rw [qPerm, permVal_permCongr, permVal_blockSum, permVal_one, permVal_blockShuffle]

/-- The inductive step of `fsIter`. -/
theorem fsIter_step (n l m : ℕ) (j : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj j) :
    reindex Y j (by omega : n + l + m = n + m + l) (qPerm n l m) ≫ fsσComp Y (n + m) l j t =
      sig Y j (n + l + m) t ≫ reindex Y j (by omega : n + l + (m + 1) = n + (m + 1) + l)
        (qPerm n l (m + 1)) := by
  unfold fsσComp
  refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans ?_
  rw [reindex_sig]
  refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans (congrArg _ ?_)
  refine reindex_comp Y j _ _ _ _ _ _ fun i hi => ?_
  rw [permVal_qPerm, permVal_blockSum (a := n + m) (b := l + 1), permVal_blockSum (a := n + l + m)
    (b := 1), permVal_qPerm, permVal_one, permVal_one, permVal_blockShuffle]
  rcases (show i < n ∨ (n ≤ i ∧ i < n + l) ∨ (n + l ≤ i ∧ i < n + l + m) ∨ i = n + l + m by
    omega) with h | h | h | rfl <;> simp (disch := omega) only [if_pos, if_neg] <;> omega

/-- Closed form of the iterated structure maps of `Hom_C(X, Y)`: on the component `l`,
`σᵐ(f, v)ₗ = fₗ ≫ σᵐ(v) ≫ (1 + χ_{l,m})`. -/
theorem fsIter (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (mappingSpace X (Y.shift n)).obj j) (l m : ℕ)
    (w : Fin m → (Δ[1] : SSet.{v}).obj j) :
    (SSet.SymmetricSpectrum.iterStructureMap (X := fun n => mappingSpace X (Y.shift n))
      (fsσ X Y) n j m x w).1 l =
      x.1 l ≫ SimplicialCategory.iterStructureMap Y.σ (n + l) j m w ≫
        reindex Y j (by omega : n + l + m = n + m + l) (qPerm n l m) := by
  induction m with
  | zero =>
    refine (Category.comp_id (obj := EnrichedLevel C j) (x.1 l)).symm.trans
      (congrArg (x.1 l ≫ ·) ?_)
    refine ((Category.id_comp (obj := EnrichedLevel C j) _).trans
      (reindex_id Y j (a := n + l) _ _ fun i hi => ?_)).symm
    rw [permVal_qPerm]
    split_ifs <;> omega
  | succ m ih =>
    have key := fsIter_step Y n l m j (w (Fin.last m))
    refine (congrArg (· ≫ fsσComp Y (n + m) l j (w (Fin.last m))) (ih (Fin.init w))).trans ?_
    refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans (congrArg (x.1 l ≫ ·) ?_)
    refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) key).trans ?_
    exact (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm

/-- The permutation identity behind the equivariance of `Hom_C(X, Y)`. -/
theorem fs_equivariant_perm (n l m : ℕ) (j : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) :
    reindex Y j rfl (Equiv.Perm.blockSum (n + l) m (Equiv.Perm.blockSum n l (γ, 1), τ)) ≫
        reindex Y j (by omega : n + l + m = n + m + l) (qPerm n l m) =
      reindex Y j (by omega : n + l + m = n + m + l) (qPerm n l m) ≫
        reindex Y j rfl (Equiv.Perm.blockSum (n + m) l (Equiv.Perm.blockSum n m (γ, τ), 1)) := by
  rw [reindex_comp Y j _ _ (by omega) _ _ _ (fun i _ => permVal_mul _ _ i),
    reindex_comp Y j _ _ (by omega) _ _ _ ?_]
  intro i hi
  rw [permVal_mul, permVal_qPerm, permVal_qPerm, permVal_blockSum (a := n + l) (b := m),
    permVal_blockSum (a := n + m) (b := l), permVal_blockSum (a := n) (b := l),
    permVal_blockSum (a := n) (b := m), permVal_one, permVal_one]
  rcases (show i < n ∨ (n ≤ i ∧ i < n + l) ∨ (n + l ≤ i ∧ i < n + l + m) by omega) with
    h | h | h
  · have hγ := permVal_lt γ h
    simp (disch := omega) only [if_pos]
  · simp (disch := omega) only [if_pos, if_neg]
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h.1
    have hτ := permVal_lt τ (by omega : r < m)
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_cancel_left]
    rw [show n + l + r - n - l = r by omega]
    omega

variable [PointedSimplicialCategory C]

/-- The symmetric spectrum of simplicial sets `Hom_C(X, Y)` of Schwede, Example 1.18: levels
`map_C(X, shⁿY)` based at the zero family, `Σₙ` acting through its action on `shⁿY`, structure
maps `(f, t) ↦ (fₖ ≫ σ_{n+k}(t) ≫ (1 + χ_{k,1}))ₖ`. -/
def fsObjGen : SSet.SymmetricSpectrum.{v} where
  X n := mappingSpace X (Y.shift n)
  base n := mappingSpacePoint X (Y.shift n)
  act n := SymmetricSpectrum.ModelSanity.fsAct X Y n
  act_base _ _ := SymmetricSpectrum.ModelSanity.point_postcomp X _
  σ n := fsσ X Y n
  σ_base n := by
    ext j p
    exact Subtype.ext (funext fun l => toLevel_zero_comp _)
  σ_boundary n := by
    ext j ⟨x, b⟩
    refine Subtype.ext (funext fun l => ?_)
    have hb : sig Y j (n + l) b.1 = (toLevel C j).map 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (Y.σ_boundary (n + l)) j) b
    exact (congrArg (fun z => x.1 l ≫ (z ≫ _)) hb).trans
      ((congrArg (x.1 l ≫ ·) (toLevel_zero_comp _)).trans (comp_toLevel_zero _))
  equivariant n m γ τ j x w := Subtype.ext (funext fun l => by
    have e := Y.equivariant (n + l) m (Equiv.Perm.blockSum n l (γ, 1)) τ j w
    have hp := fs_equivariant_perm Y n l m j γ τ
    rw [reindex_rfl, reindex_rfl] at hp
    refine (fsIter X Y n j _ l m _).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (fsIter X Y n j x l m w)).symm
    refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans ?_
    refine (congrArg (x.1 l ≫ ·) (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm).trans ?_
    refine (congrArg (fun z => x.1 l ≫ (z ≫ _)) e).trans ?_
    refine (congrArg (x.1 l ≫ ·) (Category.assoc (obj := EnrichedLevel C j) _ _ _)).trans ?_
    refine (congrArg (fun z => x.1 l ≫ (_ ≫ z)) hp).trans ?_
    refine Eq.trans ?_ (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm
    exact congrArg (x.1 l ≫ ·) (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm)

/-- The function spectrum `Hom_C(X, Y)` of Schwede, Example 1.18, for every `X` and `Y`:
`fsObjGen`, with the identity level isomorphisms `Hom_C(X, Y)ₙ = map_C(X, shⁿY)`. -/
def functionSpectrum : FunctionSpectrum X Y where
  obj := fsObjGen X Y
  levelIso _ := Iso.refl _
  base _ := Category.comp_id _
  act _ _ _ _ _ := rfl
  σ _ _ _ _ _ := rfl

end FSGeneral

section ZeroStructure

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [PointedSimplicialCategory C]
  [HasZeroMorphisms C]

open SymmetricSpectrum

/-- The block sum with the trivial group `Σ₀` on the right is the identity. -/
theorem blockSum_zero_right {n : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 0)) :
    (Equiv.Perm.blockSum n 0 (γ, τ) : Equiv.Perm (Fin n)) = γ :=
  Equiv.ext fun j => by
    show finSumFinEquiv ((Equiv.sumCongr γ τ) (finSumFinEquiv.symm (Fin.castAdd 0 j))) = γ j
    simp only [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
    rfl

omit [SimplicialCategory C] [PointedSimplicialCategory C] [HasZeroMorphisms C] in
/-- Commuting permutations act by commuting automorphisms. -/
theorem act_hom_comm {A : C} {n : ℕ} (ρ : Equiv.Perm (Fin n) →* Aut A) {a b : Equiv.Perm (Fin n)}
    (h : a * b = b * a) : (ρ a).hom ≫ (ρ b).hom = (ρ b).hom ≫ (ρ a).hom := by
  change (ρ b * ρ a).hom = (ρ a * ρ b).hom
  rw [← map_mul, ← map_mul, h]

omit [PointedSimplicialCategory C] in
/-- The `Σₙ`- and `Σₘ`-actions on `(shₙY)ₘ = Y_{n+m}` commute. -/
theorem shiftAct_comm (Y : SymmetricSpectrum C) (n m : ℕ) (γ : Equiv.Perm (Fin n))
    (γ' : Equiv.Perm (Fin m)) :
    ((Y.shift n).act m γ').hom ≫ (Y.shiftAct n γ m).hom =
      (Y.shiftAct n γ m).hom ≫ ((Y.shift n).act m γ').hom :=
  act_hom_comm (Y.act (n + m)) (by
    change Equiv.Perm.blockSum n m (1, γ') * Equiv.Perm.blockSum n m (γ, 1) =
      Equiv.Perm.blockSum n m (γ, 1) * Equiv.Perm.blockSum n m (1, γ')
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one])

/-- `s ≫ F₁ ≫ G = 0` in `C_j` when `s ≫ F₁ = F₀ ≫ 0`. -/
theorem zero_square {A A' B B' B'' : C} {j : SimplexCategoryᵒᵖ}
    (s : Quiver.Hom (V := EnrichedLevel C j) A A') (F₁ : Quiver.Hom (V := EnrichedLevel C j) A' B')
    (G : Quiver.Hom (V := EnrichedLevel C j) B' B'') (F₀ : Quiver.Hom (V := EnrichedLevel C j) A B)
    (h : s ≫ F₁ = F₀ ≫ (toLevel C j).map (0 : B ⟶ B')) :
    s ≫ F₁ ≫ G = (toLevel C j).map (0 : A ⟶ B'') :=
  (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans
    ((congrArg (· ≫ G) (h.trans (comp_toLevel_zero _))).trans (toLevel_zero_comp _))

variable (X Z : SymmetricSpectrum C)
  (hZ : ∀ m j t, levelHom (C := C) ((Z.σ m).app j t) = (toLevel C j).map 0)

/-- Postcomposition `map_C(X, Z) ⟶ map_C(X, Z)` with levelwise `gₘ : Zₘ ⟶ Zₘ` commuting with the
`Σₘ`-actions, when the structure maps of `Z` are zero. -/
def postcomp (g : ∀ m, Z.X m ⟶ Z.X m)
    (hg : ∀ m γ, (Z.act m γ).hom ≫ g m = g m ≫ (Z.act m γ).hom) :
    mappingSpace X Z ⟶ mappingSpace X Z where
  app k := ↾fun f => ⟨fun m => f.1 m ≫ (toLevel C k).map (g m), fun m γ => by
      refine (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans ?_
      rw [f.2.1 m γ]
      refine (Category.assoc (obj := EnrichedLevel C k) _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm
      congr 1
      exact ((toLevel C k).map_comp _ _).symm.trans ((congrArg (toLevel C k).map (hg m γ)).trans
        ((toLevel C k).map_comp _ _)),
    fun m j θ t => by
      refine (congrArg (levelHom (C := C) ((X.σ m).app j t) ≫ ·)
        ((levelMap C θ).map_comp _ _)).trans ?_
      rw [hZ]
      exact (zero_square _ _ _ _ ((f.2.2 m j θ t).trans
        (congrArg ((levelMap C θ).map (f.1 m) ≫ ·) (hZ m j t)))).trans
        (comp_toLevel_zero _).symm⟩
  naturality k k' θ := by
    ext f
    exact Subtype.ext (funext fun m =>
      (((levelMap C θ).map_comp _ _).trans (congrArg _ (levelMap_toLevel θ (g m)))).symm)

/-- Postcomposition with the identity is the identity. -/
theorem postcomp_id (hg) : postcomp X Z hZ (fun m => 𝟙 (Z.X m)) hg = 𝟙 _ := by
  ext k f
  exact Subtype.ext (funext fun m => ((congrArg _ ((toLevel C k).map_id _)).trans
    (Category.comp_id (obj := EnrichedLevel C k) _)))

/-- Postcomposition is functorial. -/
theorem postcomp_comp (g g' : ∀ m, Z.X m ⟶ Z.X m) (hg hg' hgg') :
    postcomp X Z hZ g hg ≫ postcomp X Z hZ g' hg' = postcomp X Z hZ (fun m => g m ≫ g' m) hgg' := by
  ext k f
  exact Subtype.ext (funext fun m => (Category.assoc (obj := EnrichedLevel C k) _ _ _).trans
    (congrArg _ ((toLevel C k).map_comp _ _).symm))

/-- Postcomposition depends only on the family. -/
theorem postcomp_congr {g g' : ∀ m, Z.X m ⟶ Z.X m} (e : g = g') (hg hg') :
    postcomp X Z hZ g hg = postcomp X Z hZ g' hg' := by
  subst e; rfl

/-- The automorphism of `map_C(X, Z)` postcomposing with levelwise automorphisms of `Z`. -/
def postcompAut (e : ∀ m, Aut (Z.X m))
    (he : ∀ m γ, (Z.act m γ).hom ≫ (e m).hom = (e m).hom ≫ (Z.act m γ).hom) :
    Aut (mappingSpace X Z) where
  hom := postcomp X Z hZ (fun m => (e m).hom) he
  inv := postcomp X Z hZ (fun m => (e m).inv) fun m γ => by
    calc (Z.act m γ).hom ≫ (e m).inv
        = ((e m).inv ≫ (e m).hom) ≫ (Z.act m γ).hom ≫ (e m).inv := by
          rw [(e m).inv_hom_id, Category.id_comp]
      _ = (e m).inv ≫ ((e m).hom ≫ (Z.act m γ).hom) ≫ (e m).inv := by
          simp only [Category.assoc]
      _ = (e m).inv ≫ (Z.act m γ).hom := by
          rw [← he m γ, Category.assoc, (e m).hom_inv_id, Category.comp_id]
  hom_inv_id := by
    rw [postcomp_comp X Z hZ _ _ _ _ (fun m γ => by rw [(e m).hom_inv_id,
      Category.comp_id, Category.id_comp]), postcomp_congr X Z hZ (funext fun m =>
      (e m).hom_inv_id) _ (fun m γ => by rw [Category.comp_id, Category.id_comp]),
      postcomp_id]
  inv_hom_id := by
    rw [postcomp_comp X Z hZ _ _ _ _ (fun m γ => by rw [(e m).inv_hom_id,
      Category.comp_id, Category.id_comp]), postcomp_congr X Z hZ (funext fun m =>
      (e m).inv_hom_id) _ (fun m γ => by rw [Category.comp_id, Category.id_comp]),
      postcomp_id]

end ZeroStructure

section FunctionSpectrumZero

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [PointedSimplicialCategory C]
  [HasZeroMorphisms C]

open SymmetricSpectrum

variable (X Y : SymmetricSpectrum C)
  (hY : ∀ m j t, levelHom (C := C) ((Y.σ m).app j t) = (toLevel C j).map 0)

/-- The `Σₙ`-action on `map_C(X, shⁿY)`: postcomposition with the `Σₙ`-action on `shⁿY`
(`Y` with zero structure maps). -/
def fsAct (n : ℕ) : Equiv.Perm (Fin n) →* Aut (mappingSpace X (Y.shift n)) where
  toFun γ := postcompAut X (Y.shift n) (fun m j t => hY (n + m) j t)
    (fun m => Y.shiftAct n γ m) (fun m γ' => shiftAct_comm Y n m γ γ')
  map_one' := by
    apply Iso.ext
    ext k f
    refine Subtype.ext (funext fun m => ?_)
    show f.1 m ≫ (toLevel C k).map (Y.shiftAct n 1 m).hom = f.1 m
    rw [map_one]
    exact (congrArg _ ((toLevel C k).map_id _)).trans
      (Category.comp_id (obj := EnrichedLevel C k) _)
  map_mul' γ δ := by
    apply Iso.ext
    ext k f
    refine Subtype.ext (funext fun m => ?_)
    show f.1 m ≫ (toLevel C k).map (Y.shiftAct n (γ * δ) m).hom =
      (f.1 m ≫ (toLevel C k).map (Y.shiftAct n δ m).hom) ≫ (toLevel C k).map (Y.shiftAct n γ m).hom
    rw [map_mul]
    exact (congrArg _ ((toLevel C k).map_comp (Y.shiftAct n δ m).hom (Y.shiftAct n γ m).hom)).trans
      (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm

/-- The `Σₙ`-action on `map_C(X, shⁿY)` fixes the zero family. -/
theorem fsAct_base (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    mappingSpacePoint X (Y.shift n) ≫ (fsAct X Y hY n γ).hom = mappingSpacePoint X (Y.shift n) := by
  ext k u
  exact Subtype.ext (funext fun m => toLevel_zero_comp _)

/-- The symmetric spectrum of simplicial sets `Hom_C(X, Y)` (`Y` with zero structure maps):
levels `map_C(X, shⁿY)` based at the zero family, `Σₙ` acting by `fsAct`, structure maps the
formula of Example 1.18, which is constant at the basepoint here. -/
def fsObj : SSet.SymmetricSpectrum.{v} where
  X n := mappingSpace X (Y.shift n)
  base n := mappingSpacePoint X (Y.shift n)
  act n := fsAct X Y hY n
  act_base n γ := fsAct_base X Y hY n γ
  σ n := toUnit _ ≫ mappingSpacePoint X (Y.shift (n + 1))
  σ_base n := by
    rw [← Category.assoc]
    congr 1
  σ_boundary n := by
    rw [← Category.assoc]
    congr 1
  equivariant n m γ τ k x v := by
    cases m with
    | zero =>
      show ((fsAct X Y hY n) γ).hom.app k x =
        ((fsAct X Y hY n) (Equiv.Perm.blockSum n 0 (γ, τ))).hom.app k x
      rw [blockSum_zero_right]
    | succ m =>
      show (mappingSpacePoint X (Y.shift (n + m + 1))).app k PUnit.unit =
        ((fsAct X Y hY (n + m + 1)) _).hom.app k
          ((mappingSpacePoint X (Y.shift (n + m + 1))).app k PUnit.unit)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fsAct_base X Y hY _ _) k)
        PUnit.unit).symm

/-- The function spectrum `Hom_C(X, Y)` of Schwede, Example 1.18, for `Y` with zero structure
maps: `fsObj`, with the identity level isomorphisms `Hom_C(X, Y)ₙ = map_C(X, shⁿY)`. -/
def functionSpectrumOfZero : FunctionSpectrum X Y where
  obj := fsObj X Y hY
  levelIso n := Iso.refl _
  base n := Category.comp_id _
  act n γ j x k := rfl
  σ n j x t k := by
    show (toLevel C j).map 0 = _
    rw [hY]
    exact ((congrArg (x.1 k ≫ ·) (toLevel_zero_comp _)).trans (comp_toLevel_zero _)).symm

end FunctionSpectrumZero

section Perm

open SymmetricSpectrum

/-- The pointed set `(Fin n)₊`, based at the added point. -/
def finPlus (n : ℕ) : Pointed.{0} := ⟨Option (Fin n), none⟩

/-- `γ ∈ Σₙ` permuting the non-base points of `(Fin n)₊`. -/
def finPlusIso {n : ℕ} (γ : Equiv.Perm (Fin n)) : finPlus n ≅ finPlus n where
  hom := ⟨Option.map γ, rfl⟩
  inv := ⟨Option.map γ.symm, rfl⟩
  hom_inv_id := Pointed.Hom.ext (funext fun x => by
    cases x
    · rfl
    · exact congrArg some (γ.symm_apply_apply _))
  inv_hom_id := Pointed.Hom.ext (funext fun x => by
    cases x
    · rfl
    · exact congrArg some (γ.apply_symm_apply _))

/-- The constant based simplicial set `(Fin n)₊`. -/
abbrev permSPt (n : ℕ) : SPt := (Functor.const SimplexCategoryᵒᵖ).obj (finPlus n)

/-- `Σₙ` acting on `(Fin n)₊` by permuting the points. -/
def permAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (permSPt n) where
  toFun γ := (Functor.const SimplexCategoryᵒᵖ).mapIso (finPlusIso γ)
  map_one' := Iso.ext (NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => by
    cases x <;> rfl)))
  map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => by
    cases x <;> rfl)))

/-- The zero structure map `(Fin n)₊ ∧ S¹ → (Fin (n + 1))₊`. -/
def permσ (n : ℕ) : (Δ[1] : SSet.{0}) ⟶ (permSPt n ⟶[SSet.{0}] permSPt (n + 1)) :=
  toUnit _ ≫ eHomEquiv SSet.{0} 0

/-- The iterated structure maps `σᵐ`, `m ≥ 1`, of `P` are zero. -/
theorem iter_permσ_succ (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ)
    (w : Fin (m + 1) → (Δ[1] : SSet.{0}).obj k) :
    iterStructureMap permσ n k (m + 1) w = (toLevel SPt k).map 0 :=
  comp_toLevel_zero _

/-- The symmetric spectrum `P` in `sS`: `Pₙ = (Fin n)₊` (discrete), `Σₙ` permuting the points,
zero structure maps. -/
def permSpectrum : SymmetricSpectrum SPt where
  X := permSPt
  act := permAction
  σ := permσ
  σ_boundary n := by
    change _ ≫ toUnit _ ≫ _ = _
    rw [← Category.assoc]
    congr 1
  equivariant n m γ τ k v := by
    cases m with
    | zero =>
      show (toLevel SPt k).map (permAction n γ).hom ≫ 𝟙 _ =
        𝟙 _ ≫ (toLevel SPt k).map (permAction n (Equiv.Perm.blockSum n 0 (γ, τ))).hom
      rw [blockSum_zero_right]
      exact (Category.comp_id (obj := EnrichedLevel SPt k) _).trans
        (Category.id_comp (obj := EnrichedLevel SPt k) _).symm
    | succ m =>
      rw [iter_permσ_succ, iter_permσ_succ]
      exact (comp_toLevel_zero (C := SPt) _).trans (toLevel_zero_comp (C := SPt) _).symm

/-- The endomorphism spectrum `Hom_C(P, P)` of Schwede, Example 1.18, in `C = sS`: levels
`map_C(P, shⁿP)`, `Σₙ` acting through its action on `shⁿP` (`(Fin (n + m))₊` permuted by
`γ + 1`), based at the zero family; structure maps the formula of Example 1.18. -/
def endFunctionSpectrum : FunctionSpectrum permSpectrum permSpectrum :=
  functionSpectrumOfZero permSpectrum permSpectrum fun _ _ _ => rfl

end Perm

section Vertex

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The unique map `[0] ⟶ j` in `Δᵒᵖ`. -/
def toZero (j : SimplexCategoryᵒᵖ) : op (SimplexCategory.mk 0) ⟶ j :=
  (SimplexCategory.isTerminalZero.from j.unop).op

/-- Maps `[0] ⟶ j` in `Δᵒᵖ` are unique. -/
theorem toZero_unique {j : SimplexCategoryᵒᵖ} (θ : op (SimplexCategory.mk 0) ⟶ j) :
    θ = toZero j :=
  Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The constant map `𝟙 ⟶ K` at a vertex `w ∈ K₀`. -/
def vertexMap {K : SSet.{v}} (w : K.obj (op (SimplexCategory.mk 0))) : 𝟙_ SSet.{v} ⟶ K where
  app j := ↾fun _ => K.map (toZero j) w
  naturality j j' θ := by
    ext
    change K.map (toZero j') w = K.map θ (K.map (toZero j) w)
    rw [← Functor.map_comp_apply, toZero_unique (toZero j ≫ θ)]

/-- The morphism of `C` with a given vertex `w ∈ C(x, y)₀`. -/
def ofVertex {x y : C} (w : (x ⟶[SSet.{v}] y).obj (op (SimplexCategory.mk 0))) : x ⟶ y :=
  (eHomEquiv SSet.{v}).symm (vertexMap w)

/-- The degenerate `j`-simplex of `ofVertex w` is the degeneracy of `w`. -/
theorem toLevel_ofVertex {x y : C} (w : (x ⟶[SSet.{v}] y).obj (op (SimplexCategory.mk 0)))
    (j : SimplexCategoryᵒᵖ) :
    (toLevel C j).map (ofVertex w) = (x ⟶[SSet.{v}] y).map (toZero j) w := by
  change (eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm (vertexMap w))).app j PUnit.unit = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The degenerate simplices of `g` are the degeneracies of its vertex. -/
theorem toLevel_map {x y : C} (g : x ⟶ y) {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') :
    (x ⟶[SSet.{v}] y).map θ ((toLevel C j).map g) = (toLevel C j').map g :=
  (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm

/-- A morphism is recovered from its vertex. -/
theorem ofVertex_toLevel {x y : C} (g : x ⟶ y) :
    ofVertex ((toLevel C (op (SimplexCategory.mk 0))).map g) = g := by
  refine ((eHomEquiv SSet.{v}).symm_apply_eq).2 ?_
  ext j u
  exact toLevel_map g (toZero j)

/-- `toLevel C [0]` is faithful. -/
theorem toLevel_zero_injective {x y : C} {f g : x ⟶ y}
    (h : (toLevel C (op (SimplexCategory.mk 0))).map f =
      (toLevel C (op (SimplexCategory.mk 0))).map g) : f = g := by
  rw [← ofVertex_toLevel f, h, ofVertex_toLevel]

end Vertex

section Nontrivial

open SymmetricSpectrum

/-- `(Fin m)₊ → (Fin (1 + m))₊` collapsing every point onto the shifted coordinate `0`. -/
def collapse (m : ℕ) : permSPt m ⟶ permSPt (1 + m) :=
  (Functor.const SimplexCategoryᵒᵖ).map ⟨Option.map fun _ => Fin.castAdd m 0, rfl⟩

/-- `1 + γ` fixes the shifted coordinate `0`. -/
theorem blockSum_one_castAdd {m : ℕ} (γ : Equiv.Perm (Fin m)) :
    Equiv.Perm.blockSum 1 m (1, γ) (Fin.castAdd m 0) = Fin.castAdd m 0 := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.Perm.one_apply]

/-- `collapse` is `Σₘ`-equivariant for the action of `Σₘ` on `(sh¹P)ₘ`. -/
theorem collapse_act (m : ℕ) (γ : Equiv.Perm (Fin m)) :
    (permSpectrum.act m γ).hom ≫ collapse m =
      collapse m ≫ ((permSpectrum.shift 1).act m γ).hom := by
  refine NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun x => ?_))
  cases x
  · rfl
  · exact congrArg some (blockSum_one_castAdd γ).symm

/-- The vertex `(collapseₘ)ₘ` of `map_C(P, sh¹P)`. -/
def collapseVertex : (mappingSpace permSpectrum (permSpectrum.shift 1)).obj
    (op (SimplexCategory.mk 0)) :=
  ⟨fun m => (toLevel SPt _).map (collapse m), fun m γ =>
    ((toLevel SPt _).map_comp _ _).symm.trans ((congrArg (toLevel SPt _).map
      (collapse_act m γ)).trans ((toLevel SPt _).map_comp _ _)),
    fun m j θ _ => (congrArg ((toLevel SPt j).map 0 ≫ ·)
      (levelMap_toLevel θ (collapse (m + 1)))).trans
      ((toLevel_zero_comp (C := SPt) _).trans ((comp_toLevel_zero (C := SPt) _).symm.trans
      (congrArg (· ≫ (toLevel SPt j).map 0) (levelMap_toLevel θ (collapse m)).symm)))⟩

/-- `Hom_C(P, P)₁ = map_C(P, sh¹P)` has a vertex other than its basepoint: the family collapsing
`(Fin m)₊` onto the shifted coordinate of `(Fin (1 + m))₊`. -/
theorem endFunctionSpectrum_exists_vertex_ne_base :
    ∃ x : (endFunctionSpectrum.obj.X 1).obj (op (SimplexCategory.mk 0)),
      x ≠ (endFunctionSpectrum.obj.base 1).app _ PUnit.unit := by
  refine ⟨collapseVertex, fun h => ?_⟩
  have h1 : collapse 1 = 0 := toLevel_zero_injective (congrArg (fun x => x.1 1) h)
  have h2 := congrArg (fun g => (g.app (op (SimplexCategory.mk 0))).toFun (some 0)) h1
  exact Option.some_ne_none _ h2

end Nontrivial

section TruncatedSphere

open SymmetricSpectrum

/-- Simplices of `Δ[1]` are identified when both lie in `∂Δ[1]`. -/
def circleSetoid (d : SimplexCategoryᵒᵖ) : Setoid ((Δ[1] : SSet.{0}).obj d) where
  r a b := a = b ∨ (a ∈ (∂Δ[1] : SSet.Subcomplex Δ[1]).obj d ∧ b ∈ (∂Δ[1]).obj d)
  iseqv :=
    ⟨fun _ => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩,
      fun h h' => by
        rcases h with rfl | h
        · exact h'
        rcases h' with rfl | h'
        · exact Or.inr h
        · exact Or.inr ⟨h.1, h'.2⟩⟩

/-- The constant simplex at the vertex `0` lies in `∂Δ[1]`. -/
theorem const_mem_boundary (d : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.const 1 0 d ∈ (∂Δ[1] : SSet.Subcomplex Δ[1]).obj d := fun h => by
  obtain ⟨_, hx⟩ := h 1
  exact (by decide : (0 : Fin 2) ≠ 1) hx

/-- The simplicial circle `S¹ = Δ[1]/∂Δ[1]` as a based simplicial set. -/
def circle : SPt where
  obj d := ⟨Quotient (circleSetoid d), Quotient.mk _ (SSet.stdSimplex.const 1 0 d)⟩
  map θ := ⟨Quotient.map ((Δ[1] : SSet.{0}).map θ) (fun _ _ h => h.elim
      (fun h => Or.inl (congrArg _ h)) fun h =>
        Or.inr ⟨(∂Δ[1] : SSet.Subcomplex Δ[1]).map θ h.1,
          (∂Δ[1] : SSet.Subcomplex Δ[1]).map θ h.2⟩),
    Quotient.sound (Or.inr ⟨(∂Δ[1] : SSet.Subcomplex Δ[1]).map θ (const_mem_boundary _),
      const_mem_boundary _⟩)⟩
  map_id d := Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun a =>
    congrArg (Quotient.mk _) (Functor.map_id_apply (Δ[1] : SSet.{0}) d a))
  map_comp f g := Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun a =>
    congrArg (Quotient.mk _) (Functor.map_comp_apply (Δ[1] : SSet.{0}) f g a))

/-- The structure map `σ₀ : S⁰ ∧ S¹ → S¹` of the sphere spectrum, as a `Δ[1]`-family of maps
`(Fin 1)₊ → S¹`: `t ↦ (the non-base point ↦ [t])`. -/
def circleσ : (Δ[1] : SSet.{0}) ⟶ EnrichedCategory.Hom (V := SSet.{0}) (permSPt 1) circle where
  app k := ↾fun t =>
    { app := fun d f => ⟨fun y => y.elim (circle.obj d).point
          fun _ => Quotient.mk _ ((Δ[1] : SSet.{0}).map f t), rfl⟩
      naturality := by
        intro d e g f
        refine Pointed.Hom.ext (funext fun y => ?_)
        cases y with
        | none => exact ((circle.map g).map_point).symm
        | some _ =>
          change Quotient.mk _ ((Δ[1] : SSet.{0}).map (f ≫ g) t) =
            Quotient.mk _ ((Δ[1] : SSet.{0}).map g ((Δ[1] : SSet.{0}).map f t))
          rw [Functor.map_comp_apply] }
  naturality k l f := by
    ext t
    apply Functor.functorHom_ext
    intro d g
    refine Pointed.Hom.ext (funext fun y => ?_)
    cases y with
    | none => rfl
    | some _ =>
      change Quotient.mk _ ((Δ[1] : SSet.{0}).map g ((Δ[1] : SSet.{0}).map f t)) =
        Quotient.mk _ ((Δ[1] : SSet.{0}).map (f ≫ g) t)
      rw [Functor.map_comp_apply]

/-- The levels of `T`: `S⁰ = (Fin 1)₊`, `S¹`, then the point. -/
def truncX (n : ℕ) : SPt :=
  Nat.casesOn (motive := fun _ => SPt) n (permSPt 1) fun n =>
    Nat.casesOn (motive := fun _ => SPt) n circle fun _ => permSPt 0

/-- The structure maps of `T`: `σ₀ = circleσ`, the others zero. -/
def truncσ (n : ℕ) : (Δ[1] : SSet.{0}) ⟶ (truncX n ⟶[SSet.{0}] truncX (n + 1)) :=
  Nat.casesOn (motive := fun n => (Δ[1] : SSet.{0}) ⟶ (truncX n ⟶[SSet.{0}] truncX (n + 1))) n
    circleσ fun n => toUnit _ ≫ eHomEquiv SSet.{0} (0 : truncX (n + 1) ⟶ truncX (n + 2))

/-- `(Fin 0)₊` is a zero object of pointed sets. -/
theorem isZero_finPlus_zero : IsZero (finPlus 0) :=
  ⟨fun Y => ⟨⟨⟨⟨fun _ => Y.point, rfl⟩⟩, fun f => Pointed.Hom.ext (funext fun x => by
      cases x with
      | none => exact f.map_point
      | some i => exact i.elim0)⟩⟩,
    fun _ => ⟨⟨⟨⟨fun _ => none, rfl⟩⟩, fun f => Pointed.Hom.ext (funext fun x => by
      cases h : f.toFun x with
      | none => rfl
      | some i => exact i.elim0)⟩⟩⟩

/-- The point `permSPt 0` is a zero object of `sS`. -/
theorem isZero_permSPt_zero : IsZero (permSPt 0) :=
  Functor.isZero _ fun _ => isZero_finPlus_zero

/-- The truncated sphere spectrum `T` in `C = sS`: `T₀ = S⁰`, `T₁ = S¹`, `Tₙ = ∗` for `n ≥ 2`,
trivial `Σₙ`-actions, `σ₀ : S⁰ ∧ S¹ ≅ S¹` the identity and the other structure maps zero (the
quotient of the sphere spectrum by its levels `≥ 2`). -/
def truncSphere : SymmetricSpectrum SPt where
  X := truncX
  act _ := 1
  σ := truncσ
  σ_boundary n := by
    cases n with
    | zero =>
      ext k b
      apply Functor.functorHom_ext
      intro d f
      refine Pointed.Hom.ext (funext fun y => ?_)
      cases y with
      | none => rfl
      | some _ =>
        exact Quotient.sound (Or.inr ⟨(∂Δ[1] : SSet.Subcomplex Δ[1]).map f b.2,
          const_mem_boundary _⟩)
    | succ n =>
      change _ ≫ toUnit _ ≫ _ = _
      rw [← Category.assoc]
      congr 1
  equivariant n m γ τ k w := by
    change (toLevel SPt k).map (𝟙 _) ≫ _ = _ ≫ (toLevel SPt k).map (𝟙 _)
    rw [(toLevel SPt k).map_id, (toLevel SPt k).map_id]
    refine (Category.id_comp (obj := EnrichedLevel SPt k) _).trans
      (Eq.trans ?_ (Category.comp_id (obj := EnrichedLevel SPt k) _).symm)
    cases m with
    | zero => rfl
    | succ m =>
    cases m with
    | zero =>
      obtain rfl : τ = 1 := Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _
      rfl
    | succ m =>
      have := subsingleton_level_hom_to_zero (C := SPt) (truncX n)
        (Z := truncX (n + (m + 2))) isZero_permSPt_zero k
      exact @Subsingleton.elim _ this _ _

/-- The endomorphism function spectrum `Hom_C(T, T)` of Schwede, Example 1.18, in `C = sS`, for
the truncated sphere spectrum `T` (`functionSpectrum`): levels `map_C(T, shⁿT)`, `Σₙ` acting
through `shⁿT`, structure maps `(f, t) ↦ (fₖ ≫ σ_{n+k}(t) ≫ (1 + χ_{k,1}))ₖ`, nonzero in level
`0` (`endTruncFunctionSpectrum_σ_ne_base`). -/
def endTruncFunctionSpectrum : FunctionSpectrum truncSphere truncSphere :=
  functionSpectrum truncSphere truncSphere

/-- The non-degenerate `1`-simplex of `Δ[1]`. -/
abbrev iota : (Δ[1] : SSet.{0}).obj (op (SimplexCategory.mk 1)) :=
  SSet.stdSimplex.objMk (m := op (SimplexCategory.mk 1)) .id

/-- The structure map of `Hom_C(T, T)` is not constant at the basepoint: it sends the identity of
`T` (a vertex of `Hom_C(T, T)₀ = map_C(T, sh⁰T)`, degenerated) smashed with the non-degenerate
`1`-simplex of `S¹` to a `1`-simplex of `Hom_C(T, T)₁` whose level-`0` component is
`σ₀(ι) : S⁰ → S¹`, not the zero map. -/
theorem endTruncFunctionSpectrum_σ_ne_base :
    ∃ (x : (endTruncFunctionSpectrum.obj.X 0).obj (op (SimplexCategory.mk 1)))
      (t : (Δ[1] : SSet.{0}).obj (op (SimplexCategory.mk 1))),
      (endTruncFunctionSpectrum.obj.σ 0).app _ ⟨x, t⟩ ≠
        (endTruncFunctionSpectrum.obj.base 1).app _ PUnit.unit := by
  refine ⟨(mappingSpaceId truncSphere ≫ SymmetricSpectrum.ModelSanity.postcomp truncSphere
    (SymmetricSpectrum.ModelSanity.shiftZeroIso truncSphere).inv).app _ PUnit.unit, iota,
    fun h => ?_⟩
  have h1 := congrArg (fun y => ((y.1 0).app (op (SimplexCategory.mk 1)) (𝟙 _)).toFun
    (show (truncSphere.X 0).obj (op (SimplexCategory.mk 1)) from (some 0 : Option (Fin 1)))) h
  change Quotient.mk _ ((Δ[1] : SSet.{0}).map (𝟙 _) iota) =
    Quotient.mk (circleSetoid _) (SSet.stdSimplex.const 1 0 _) at h1
  rw [Functor.map_id_apply] at h1
  rcases Quotient.exact h1 with h2 | h2
  · exact SSet.stdSimplex.notMem_boundary 1 (show iota ∈ _ from h2 ▸ const_mem_boundary _)
  · exact SSet.stdSimplex.notMem_boundary 1 h2.1

end TruncatedSphere

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Enriched.Model

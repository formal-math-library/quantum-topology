import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory

noncomputable section

attribute [local instance 2000] FunctorToTypes.monoidalClosed

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Enriched.Basic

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

/-- The `k`-simplices of `Δ[1]` off `∂Δ[1]` (the surjections `[k] → [1]`). -/
abbrev Interior (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj k) : Prop :=
  t ∉ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k

/-- The `k`-simplices of the open cube, tuples with every coordinate interior. -/
abbrev OpenCube (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type :=
  {v : Fin n → (Δ[1] : SSet.{0}).obj k // ∀ i, Interior k (v i)}

open Classical in
/-- A tuple as a simplex of `Δ[1]ⁿ/∂`: itself if it is interior, else the basepoint. -/
def normalize {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) : Option (OpenCube n k) :=
  if h : ∀ i, Interior k (v i) then Option.some ⟨v, h⟩ else none

/-- An operation on tuples, applied to `Δ[1]ⁿ/∂`. -/
def cubeLift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (x : Option (OpenCube n k)) : Option (OpenCube n' k') :=
  x.bind fun v => normalize (F v.1)

/-- An interior tuple normalizes to itself. -/
theorem normalize_of {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : OpenCube n k) :
    normalize v.1 = Option.some v := by
  rw [normalize, dif_pos v.2]

/-- Lifting the identity operation is the identity. -/
theorem cubeLift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube n k)) :
    cubeLift id x = x := by
  cases x with
  | none => rfl
  | some v => exact normalize_of v

/-- Lifts compose when the outer operation reflects interiority. -/
theorem cubeLift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{0}).obj k') → Fin n'' → (Δ[1] : SSet.{0}).obj k'')
    (hG : ∀ v, (∀ j, Interior k'' (G v j)) → ∀ i, Interior k' (v i))
    (x : Option (OpenCube n k)) : cubeLift G (cubeLift F x) = cubeLift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    show (normalize (F v.1)).bind _ = normalize (G (F v.1))
    by_cases h : ∀ i, Interior k' (F v.1 i)
    · rw [normalize, dif_pos h]
      rfl
    · rw [normalize, dif_neg h, normalize, dif_neg fun h' => h (hG _ h')]
      rfl

/-- `∂Δ[1]` is a subcomplex, so interiority is reflected by simplicial operators. -/
theorem interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (Δ[1] : SSet.{0}).obj k)
    (h : Interior k' ((Δ[1] : SSet.{0}).map θ t)) : Interior k t :=
  fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map θ ht)

/-- The based simplicial sphere `Sⁿ = Δ[1]ⁿ/∂`: interior tuples and a basepoint. -/
def sphereObj (n : ℕ) : SPt where
  obj k := ⟨Option (OpenCube n k), none⟩
  map θ := ⟨cubeLift fun v i => (Δ[1] : SSet.{0}).map θ (v i), rfl⟩
  map_id k := by
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v i => (Δ[1] : SSet.{0}).map (𝟙 k) (v i)) x = x
    simp only [Functor.map_id_apply]
    exact cubeLift_id x
  map_comp f g := by
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v i => (Δ[1] : SSet.{0}).map (f ≫ g) (v i)) x =
      cubeLift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (cubeLift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) x)
    rw [cubeLift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- The simplicial operators of `Sⁿ` act coordinatewise. -/
theorem sphereObj_map_apply {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (sphereObj n).obj k) :
    ((sphereObj n).map θ).toFun x = cubeLift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x :=
  rfl

/-- Permuting coordinates reflects interiority. -/
theorem interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (v (γ.symm j))) (i : Fin n) :
    Interior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

/-- `γ ∈ Σₙ` acts on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`. -/
def sphereActHom (n : ℕ) (γ : Equiv.Perm (Fin n)) : sphereObj n ⟶ sphereObj n where
  app k := ⟨cubeLift fun v i => v (γ.symm i), rfl⟩
  naturality k k' θ := by
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v i => v (γ.symm i))
        (cubeLift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x) =
      cubeLift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) (cubeLift (fun v i => v (γ.symm i)) x)
    exact (cubeLift_lift _ _ (interior_of_perm γ) x).trans
      (cubeLift_lift _ _ (fun v h i => interior_of_map θ _ (h i)) x).symm

/-- The coordinate action is a left action. -/
theorem sphereActHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    sphereActHom n δ ≫ sphereActHom n γ = sphereActHom n (γ * δ) := by
  refine NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => ?_))
  exact cubeLift_lift (fun v i => v (δ.symm i)) (fun v i => v (γ.symm i)) (interior_of_perm γ) x

/-- The identity permutation acts trivially. -/
theorem sphereActHom_one (n : ℕ) : sphereActHom n 1 = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => ?_))
  exact cubeLift_id x

/-- The `Σₙ`-action on `Sⁿ` by automorphisms. -/
def sphereAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sphereObj n) where
  toFun γ := { hom := sphereActHom n γ, inv := sphereActHom n γ⁻¹
               hom_inv_id := by rw [sphereActHom_comp, inv_mul_cancel, sphereActHom_one]
               inv_hom_id := by rw [sphereActHom_comp, mul_inv_cancel, sphereActHom_one] }
  map_one' := Iso.ext (sphereActHom_one n)
  map_mul' γ δ := Iso.ext (sphereActHom_comp n γ δ).symm

/-- The inverse of a block sum on the first block. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
      Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

/-- The inverse of a block sum on the second block. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
      Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

/-- Appending a coordinate reflects interiority. -/
theorem interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (t : (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (Fin.snoc (α := fun _ => _) v t j))
    (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.snoc_castSucc] using h i.castSucc

/-- Concatenation reflects interiority of the first block. -/
theorem interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (h : ∀ j, Interior k (Fin.append v w j)) (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.append_left] using h (Fin.castAdd m i)

/-- `σₙ(t) : Sⁿ → Sⁿ⁺¹`, concatenation `v ↦ (v₁, …, vₙ, t)`, as a point of
`Map(Sⁿ, Sⁿ⁺¹)` for each simplex `t` of `Δ[1]`. -/
def sphereσ (n : ℕ) :
    (Δ[1] : SSet.{0}) ⟶ EnrichedCategory.Hom (V := SSet.{0}) (sphereObj n) (sphereObj (n + 1))
    where
  app k := ↾fun t =>
    { app := fun d f =>
        ⟨cubeLift fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t), rfl⟩
      naturality := by
        intro d e g f
        refine Pointed.Hom.ext (funext fun x => ?_)
        change cubeLift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map (f ≫ g) t))
            (cubeLift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) =
          cubeLift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
            (cubeLift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t)) x)
        rw [Functor.map_comp_apply]
        have e1 := cubeLift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
          (fun v => Fin.snoc (α := fun _ => _) v
            ((Δ[1] : SSet.{0}).map g ((Δ[1] : SSet.{0}).map f t)))
          (interior_of_snoc (t := (Δ[1] : SSet.{0}).map g ((Δ[1] : SSet.{0}).map f t))) x
        have e2 := cubeLift_lift
          (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
          (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v h i => interior_of_map g _ (h i)) x
        exact e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v =>
          (Fin.comp_snoc _ v _).symm)) e2.symm) }
  naturality k l h := by
    ext t
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v => Fin.snoc (α := fun _ => _) v
        ((Δ[1] : SSet.{0}).map f ((Δ[1] : SSet.{0}).map h t))) x =
      cubeLift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map (h ≫ f) t)) x
    rw [Functor.map_comp_apply]

/-- A morphism of `sS_k` read as a point of `Map(X, Y)_k`. -/
abbrev asHom {X Y : SPt} {k : SimplexCategoryᵒᵖ} (u : Quiver.Hom (V := EnrichedLevel SPt k) X Y) :
    (EnrichedCategory.Hom (V := SSet.{0}) X Y).obj k :=
  u

/-- The iterated structure map of the sphere spectrum is concatenation. -/
theorem iter_sphereσ (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (d : SimplexCategoryᵒᵖ) (f : k ⟶ d) (x : (sphereObj n).obj d),
    (((asHom (iterStructureMap sphereσ n k m w)).app d f).toFun x) =
      cubeLift (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (w i)) x := by
  intro m
  induction m with
  | zero =>
    intro w d f x
    exact ((congrArg (cubeLift · x) (funext fun v => funext fun i => Fin.append_left v _ i)).trans
      (cubeLift_id x)).symm
  | succ m ih =>
    intro w d f x
    change cubeLift (fun v => Fin.snoc (α := fun _ => _) v
      ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
        (((asHom (iterStructureMap sphereσ n k m (Fin.init w))).app d f).toFun x) = _
    rw [ih]
    have e2 := cubeLift_lift (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (Fin.init w i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
      (interior_of_snoc (t := (Δ[1] : SSet.{0}).map f (w (Fin.last m)))) x
    exact e2.trans (congrArg (cubeLift · x) (funext fun v =>
      (Fin.append_snoc v _ _).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self (α := fun _ => _)
          fun i => (Δ[1] : SSet.{0}).map f (w i)))))

/-- The sphere spectrum in `sS`: `Sⁿ = Δ[1]ⁿ/∂ = (S¹)^∧n` with `Σₙ` permuting coordinates and
`σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` the concatenation isomorphism (Schwede, *Symmetric spectra*, Definition 1.1
with `C = sS`; compare §I.1, where the sphere spectrum is Example 1.2). The structure is built
from `sphereObj`, `sphereAction` and `sphereσ`. -/
def sphereSpectrum : SymmetricSpectrum SPt where
  X := sphereObj
  act := sphereAction
  σ := sphereσ
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => ?_)
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    cases x with
    | none => rfl
    | some v =>
      refine dif_neg fun h => ?_
      have h' := h (Fin.last n)
      simp only [Fin.snoc_last] at h'
      exact h' ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map f ht)
  equivariant n m γ τ k w := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    refine (iter_sphereσ n k m (fun i => w (τ.symm i)) d f
      (cubeLift (fun v i => v (γ.symm i)) x)).trans (Eq.trans ?_ (congrArg
        (cubeLift fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
        (iter_sphereσ n k m w d f x)).symm)
    have e1 := cubeLift_lift (fun v i => v (γ.symm i))
      (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))
      (interior_of_append (w := fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))) x
    have e2 := cubeLift_lift (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w j))
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v => funext fun i => ?_))
      e2.symm)
    let w' : Fin m → (Δ[1] : SSet.{0}).obj d := fun j => (Δ[1] : SSet.{0}).map f (w j)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w')
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w' _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w')
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w' _)).symm

/-- The identity morphism `𝕊 ⟶ 𝕊` of the sphere spectrum in `sS` (Schwede, *Symmetric spectra*,
Definition 1.1: levelwise `Σₙ`-equivariant maps commuting with the structure maps). -/
def sphereSpectrumId : SymmetricSpectrum.Hom sphereSpectrum sphereSpectrum :=
  𝟙 sphereSpectrum

section Semifree

variable (L : SPt)

/-- `L ∧ -` on mapping objects, `Map(A, B) ⟶ Map(L ∧ A, L ∧ B)`, `χ ↦ L ◁ χ`. -/
def smashLeft (A B : SPt) : EnrichedCategory.Hom (V := SSet.{0}) A B ⟶
    EnrichedCategory.Hom (V := SSet.{0}) (L ⊗ A) (L ⊗ B) where
  app k := ↾fun χ =>
    { app := fun d f => L.obj d ◁ χ.app d f
      naturality := by
        intro d e g f
        exact Pointed.smash_hom_ext fun l a => congrArg (Pointed.smashMk ((L.map g).toFun l))
          (congrArg (fun u => u.toFun a) (χ.naturality g f)) }
  naturality k l h := by
    ext χ
    apply Functor.functorHom_ext
    intro d f
    rfl

/-- `smashLeft` at level `k`. -/
abbrev smashLevel {A B : SPt} {k : SimplexCategoryᵒᵖ}
    (χ : Quiver.Hom (V := EnrichedLevel SPt k) A B) :
    Quiver.Hom (V := EnrichedLevel SPt k) (L ⊗ A : SPt) (L ⊗ B : SPt) :=
  (smashLeft L A B).app k χ

/-- `smashLevel` preserves composition. -/
theorem smashLevel_comp {A B D : SPt} {k : SimplexCategoryᵒᵖ}
    (χ : Quiver.Hom (V := EnrichedLevel SPt k) A B)
    (χ' : Quiver.Hom (V := EnrichedLevel SPt k) B D) :
    smashLevel L (χ ≫ χ') = smashLevel L χ ≫ smashLevel L χ' :=
  Functor.functorHom_ext fun d f => MonoidalCategory.whiskerLeft_comp (L.obj d) _ _

/-- `smashLevel` preserves identities. -/
theorem smashLevel_id (A : SPt) (k : SimplexCategoryᵒᵖ) :
    smashLevel L (CategoryStruct.id (obj := EnrichedLevel SPt k) A) =
      CategoryStruct.id (obj := EnrichedLevel SPt k) (L ⊗ A : SPt) :=
  Functor.functorHom_ext fun d _ => MonoidalCategory.whiskerLeft_id (L.obj d) (A.obj d)

/-- `smashLevel` of a degenerate simplex `h` is the degenerate simplex `L ◁ h`. -/
theorem smashLevel_toLevel {A B : SPt} (k : SimplexCategoryᵒᵖ) (h : A ⟶ B) :
    smashLevel L ((toLevel SPt k).map h) = (toLevel SPt k).map (L ◁ h) :=
  rfl

/-- The iterated structure maps of `L ∧ X` are `L ∧ σᵐ`. -/
theorem iter_smashLevel {X : ℕ → SPt}
    (σ : ∀ n, (Δ[1] : SSet.{0}) ⟶ EnrichedCategory.Hom (V := SSet.{0}) (X n) (X (n + 1)))
    (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m v,
    iterStructureMap (X := fun n => L ⊗ X n) (fun n => σ n ≫ smashLeft L _ _) n k m v =
      smashLevel L (iterStructureMap σ n k m v)
  | 0, _ => (smashLevel_id L _ k).symm
  | m + 1, v => by
    change iterStructureMap (X := fun n => L ⊗ X n) _ n k m (Fin.init v) ≫ _ =
      smashLevel L (iterStructureMap σ n k m (Fin.init v) ≫ _)
    rw [iter_smashLevel σ n k m, smashLevel_comp]
    rfl

/-- `L ∧ -` sends the zero simplex to the zero simplex. -/
theorem eHomEquiv_zero_smashLeft (A B : SPt) :
    eHomEquiv SSet.{0} (0 : A ⟶ B) ≫ smashLeft L A B = eHomEquiv SSet.{0} (0 : L ⊗ A ⟶ L ⊗ B) := by
  ext k u
  apply Functor.functorHom_ext
  intro d f
  exact Pointed.smash_hom_ext fun _ _ => smashMk_pt (Or.inr rfl)

/-- The smash `L ∧ X` of a based simplicial set and a symmetric spectrum in `sS`, levelwise
`L ∧ Xₙ` with `Σₙ` acting on `Xₙ` and structure maps `L ∧ σₙ`. -/
def smashSpectrum (X : SymmetricSpectrum SPt) : SymmetricSpectrum SPt where
  X n := L ⊗ X.X n
  act n := ((tensorLeft L).mapAut (X.X n)).comp (X.act n)
  σ n := X.σ n ≫ smashLeft L _ _
  σ_boundary n := by
    rw [← Category.assoc, X.σ_boundary n, Category.assoc, eHomEquiv_zero_smashLeft]
  equivariant n m γ τ k v := by
    rw [iter_smashLevel, iter_smashLevel]
    exact (smashLevel_comp L _ _).symm.trans ((congrArg (smashLevel L)
      (X.equivariant n m γ τ k v)).trans (smashLevel_comp L _ _))

/-- The unique `0`-cube. -/
def cube0 (k : SimplexCategoryᵒᵖ) : OpenCube 0 k := ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- Every tuple of length `0` normalizes to the `0`-cube. -/
theorem normalize_zero {k : SimplexCategoryᵒᵖ} (v : Fin 0 → (Δ[1] : SSet.{0}).obj k) :
    normalize v = some (cube0 k) := by
  rw [normalize, dif_pos fun i => i.elim0]
  exact congrArg some (Subtype.ext (funext fun i => i.elim0))

/-- The unit `L ⟶ L ∧ S⁰`, `l ↦ [l, 1]`. -/
def unitHom : L ⟶ L ⊗ sphereObj 0 where
  app d := ⟨fun l => Pointed.smashMk l (some (cube0 d)), smashMk_pt (Or.inl rfl)⟩
  naturality d e θ := Pointed.Hom.ext (funext fun l =>
    congrArg (Pointed.smashMk ((L.map θ).toFun l)) (normalize_zero _).symm)

/-- The inverse `L ∧ S⁰ ⟶ L` of the unit. -/
def unitInv : L ⊗ sphereObj 0 ⟶ L where
  app d := ⟨Pointed.smashLift (fun l v => v.elim (L.obj d).point fun _ => l) (L.obj d).point
    (fun v => by cases v <;> rfl) (fun _ => rfl), rfl⟩
  naturality d e θ := Pointed.smash_hom_ext fun l v => by
    cases v with
    | none => exact (L.map θ).map_point.symm
    | some w =>
      show Option.elim (normalize fun i => (Δ[1] : SSet.{0}).map θ (w.1 i)) (L.obj e).point
        (fun _ => (L.map θ).toFun l) = (L.map θ).toFun l
      rw [normalize_zero]
      rfl

/-- `L ≅ L ∧ S⁰`. -/
def unitIso : L ≅ L ⊗ sphereObj 0 where
  hom := unitHom L
  inv := unitInv L
  hom_inv_id := rfl
  inv_hom_id := by
    refine NatTrans.ext (funext fun d => Pointed.smash_hom_ext fun l v => ?_)
    cases v with
    | none =>
      exact (smashMk_pt (Or.inl rfl)).trans
        (smashMk_pt (Or.inr rfl)).symm
    | some w =>
      obtain rfl : w = cube0 d := Subtype.ext (funext fun i => Fin.elim0 i)
      rfl

/-- `f ∧ X : L ∧ X ⟶ L' ∧ X`, levelwise `f ▷ Xₙ`, for a based map `f : L ⟶ L'`. -/
def smashSpectrumMap {L L' : SPt} (f : L ⟶ L') (X : SymmetricSpectrum SPt) :
    SymmetricSpectrum.Hom (smashSpectrum L X) (smashSpectrum L' X) where
  app n := f ▷ X.X n
  act _ _ := NatTrans.ext (funext fun _ => Pointed.smash_hom_ext fun _ _ => rfl)
  σ _ := by
    ext k t
    apply Functor.functorHom_ext
    intro d g
    exact Pointed.smash_hom_ext fun _ _ => rfl

end Semifree

/-- The constant based simplicial set on a pointed set. -/
abbrev constSPt (P : Pointed.{0}) : SPt := (Functor.const _).obj P

/-- The fold map `𝕊 ∨ 𝕊 → 𝕊` of symmetric spectra in `sS`, written as `∇ ∧ 𝕊 : (S⁰ ∨ S⁰) ∧ 𝕊 ⟶
S⁰ ∧ 𝕊` with `S⁰ ∨ S⁰ = Bool₊` and `∇ : Bool₊ → PUnit₊` collapsing both non-base points: levelwise
`[b, v] ↦ [1, v]`, neither an identity (source and target differ) nor zero (Schwede, *Symmetric
spectra*, Definition 1.1 with `C = sS`: levelwise `Σₙ`-equivariant maps commuting with the
structure maps). -/
def foldSpectrumHom : SymmetricSpectrum.Hom
    (smashSpectrum (constSPt (typeToPointed.obj Bool)) sphereSpectrum)
    (smashSpectrum (constSPt (typeToPointed.obj PUnit)) sphereSpectrum) :=
  smashSpectrumMap ((Functor.const _).map (typeToPointed.map (TypeCat.ofHom fun _ => PUnit.unit)))
    sphereSpectrum

section Extend

variable (X : SymmetricSpectrum SPt)

/-- `σᵐ : X₀ ∧ Sᵐ → Xₘ` on `k`-simplices, from level `0` (no `0 + m`). -/
def iter0 (k : SimplexCategoryᵒᵖ) :
    ∀ m, (Fin m → (Δ[1] : SSet.{0}).obj k) → Quiver.Hom (V := EnrichedLevel SPt k) (X.X 0) (X.X m)
  | 0, _ => 𝟙 _
  | m + 1, v => iter0 k m (Fin.init v) ≫ levelHom ((X.σ m).app k (v (Fin.last m)))

/-- Transport of `σ` along `a = b`. -/
theorem cast_σ {a b : ℕ} (h : a = b) (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj k) :
    eqToHom (C := EnrichedLevel SPt k) (congrArg X.X h) ≫ levelHom ((X.σ b).app k t) =
      levelHom ((X.σ a).app k t) ≫
        eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (congrArg (· + 1) h)) := by
  subst h
  exact (Category.id_comp (obj := EnrichedLevel SPt k) _).trans
    (Category.comp_id (obj := EnrichedLevel SPt k) _).symm

/-- `iterStructureMap` from level `0` is `iter0` up to `0 + m = m`. -/
theorem iter_eq_iter0 (k : SimplexCategoryᵒᵖ) : ∀ m v,
    iterStructureMap X.σ 0 k m v =
      iter0 X k m v ≫ eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm)
  | 0, _ => (Category.comp_id _).symm
  | m + 1, v => by
    change iterStructureMap X.σ 0 k m (Fin.init v) ≫ _ = (iter0 X k m (Fin.init v) ≫ _) ≫ _
    rw [iter_eq_iter0 k m]
    exact (Category.assoc (obj := EnrichedLevel SPt k) _ _ _).trans
      ((congrArg (iter0 X k m (Fin.init v) ≫ ·) (cast_σ X (Nat.zero_add m).symm k _)).trans
        (Category.assoc (obj := EnrichedLevel SPt k) _ _ _).symm)

/-- Transport of the action along `a = b`. -/
theorem cast_act {a b : ℕ} (h : a = b) (γ : Equiv.Perm (Fin a)) :
    (X.act a γ).hom ≫ eqToHom (congrArg X.X h) =
      eqToHom (congrArg X.X h) ≫ (X.act b ((finCongr h).permCongr γ)).hom := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- `1 ⊕ τ ∈ Σ₀₊ₘ` is `τ` transported along `m = 0 + m`. -/
theorem blockSum_zero (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.blockSum 0 m (1, τ) = (finCongr (Nat.zero_add m).symm).permCongr τ := by
  ext i
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd 0 j := ⟨i.cast (Nat.zero_add m), Fin.ext (by simp)⟩
  have hj : (finCongr (Nat.zero_add m).symm).symm (Fin.natAdd 0 j) = j := Fin.ext (by simp)
  rw [Equiv.permCongr_apply, hj]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  exact Nat.zero_add _

/-- `σᵐ` from level `0` is `Σₘ`-equivariant. -/
theorem iter0_perm (k : SimplexCategoryᵒᵖ) (m : ℕ) (τ : Equiv.Perm (Fin m))
    (v : Fin m → (Δ[1] : SSet.{0}).obj k) :
    iter0 X k m (fun i => v (τ.symm i)) = iter0 X k m v ≫ (toLevel SPt k).map (X.act m τ).hom := by
  have key : eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm) ≫
      (toLevel SPt k).map (X.act (0 + m) (Equiv.Perm.blockSum 0 m (1, τ))).hom =
      (toLevel SPt k).map (X.act m τ).hom ≫
        eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm) := by
    have := congrArg (toLevel SPt k).map (cast_act X (Nat.zero_add m).symm τ)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map] at this
    rw [blockSum_zero]
    exact this.symm
  have h := X.equivariant 0 m 1 τ k v
  have h1 : (toLevel SPt k).map (X.act 0 1).hom = 𝟙 _ := by
    rw [map_one]; exact (toLevel SPt k).map_id _
  rw [h1] at h
  refine (Iso.cancel_iso_hom_right _ _
    (eqToIso (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm))).1 ?_
  exact (iter_eq_iter0 X k m _).symm.trans
    ((Category.id_comp (obj := EnrichedLevel SPt k) _).symm.trans
    (h.trans ((congrArg (· ≫ _) (iter_eq_iter0 X k m v)).trans
      ((Category.assoc (obj := EnrichedLevel SPt k) _ _ _).trans
        ((congrArg (iter0 X k m v ≫ ·) key).trans
          (Category.assoc (obj := EnrichedLevel SPt k) _ _ _).symm)))))

end Extend

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Enriched.Basic

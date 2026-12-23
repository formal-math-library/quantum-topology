import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Square
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Limits.MorphismProperty

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

/-!
# The formalism of objects over a base

Let `C` be a category with fibre products and `P` a class of morphisms that contains the
identities and is stable under composition and base change. To an object `X` we attach the
category of objects over `X` whose structure map is in `P`. With base change as inverse image and
the fibre product over `X` as tensor product this is a pullback–tensor formalism. For schemes and
étale morphisms it is the formalism of representable étale sheaves of sets.

## Main results

* `ComplementaryLemmas.SliceFormalism.slices`: the pseudofunctor of base change.
* `ComplementaryLemmas.SliceFormalism.formalism`: the formalism.
* `ComplementaryLemmas.SliceFormalism.mapComp'_hom_proj`: the comparison of base changes along a composite
  is compatible with the projections.
-/

noncomputable section

namespace ComplementaryLemmas.SliceFormalism

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (P : MorphismProperty C)

/-- The objects over `X` whose structure map is in `P`. -/
abbrev Slice (X : C) : Type max u v := (P.overObj (X := X)).FullSubcategory

omit [HasPullbacks C] in
variable {P} in
/-- A morphism of the slice is determined by its underlying morphism. -/
theorem Slice.hom_ext {X : C} {U V : Slice P X} {f g : U ⟶ V} (h : f.hom.left = g.hom.left) :
    f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)

variable [P.IsStableUnderBaseChange]

/-- Base change along `f`. -/
def pull {X Y : C} (f : X ⟶ Y) : Slice P Y ⥤ Slice P X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.pullback f) fun U => P.pullback_snd _ _ U.2

/-- The projection of the base change. -/
def proj {X Y : C} (f : X ⟶ Y) (U : Slice P Y) : ((pull P f).obj U).obj.left ⟶ U.obj.left :=
  pullback.fst U.obj.hom f

variable {P}

theorem isPullback_proj {X Y : C} (f : X ⟶ Y) (U : Slice P Y) :
    IsPullback (proj P f U) ((pull P f).obj U).obj.hom U.obj.hom f :=
  IsPullback.of_hasPullback _ _

theorem pull_map_left_proj {X Y : C} (f : X ⟶ Y) {U V : Slice P Y} (g : U ⟶ V) :
    ((pull P f).map g).hom.left ≫ proj P f V = proj P f U ≫ g.hom.left :=
  pullback.lift_fst _ _ _

theorem hom_ext_proj {X Y : C} {f : X ⟶ Y} {U : Slice P Y} {W : Slice P X}
    {g g' : W ⟶ (pull P f).obj U} (h : g.hom.left ≫ proj P f U = g'.hom.left ≫ proj P f U) :
    g = g' :=
  Slice.hom_ext ((isPullback_proj f U).hom_ext h ((Over.w g.hom).trans (Over.w g'.hom).symm))

/-- Base change along the identity. -/
def pullId (X : C) : pull P (𝟙 X) ≅ 𝟭 (Slice P X) :=
  NatIso.ofComponents (fun U => ObjectProperty.isoMk _ (Over.isoMk
      (have := (isPullback_proj (𝟙 X) U).isIso_fst_of_isIso; asIso (proj P (𝟙 X) U))
      ((isPullback_proj (𝟙 X) U).w.trans (Category.comp_id _))))
    fun g => Slice.hom_ext (pull_map_left_proj _ g)

theorem hom_ext_proj_proj {X Y Z : C} {g : X ⟶ Y} {f : Y ⟶ Z} {U : Slice P Z} {W : Slice P X}
    {a a' : W ⟶ (pull P g).obj ((pull P f).obj U)}
    (h : a.hom.left ≫ proj P g _ ≫ proj P f U = a'.hom.left ≫ proj P g _ ≫ proj P f U) : a = a' :=
  Slice.hom_ext (((isPullback_proj g _).paste_horiz (isPullback_proj f U)).hom_ext h
    ((Over.w a.hom).trans (Over.w a'.hom).symm))

/-- Base change along a composite, for one object. -/
def pullCompApp {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (U : Slice P Z) :
    (pull P (g ≫ f)).obj U ≅ (pull P g).obj ((pull P f).obj U) :=
  ObjectProperty.isoMk _ (Over.isoMk ((isPullback_proj (g ≫ f) U).isoIsPullback _ _
    ((isPullback_proj g ((pull P f).obj U)).paste_horiz (isPullback_proj f U)))
      (IsPullback.isoIsPullback_hom_snd ..))

theorem pullCompApp_hom {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (U : Slice P Z) :
    (pullCompApp g f U).hom.hom.left ≫ proj P g _ ≫ proj P f U = proj P (g ≫ f) U :=
  IsPullback.isoIsPullback_hom_fst ..

theorem pullCompApp_inv {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (U : Slice P Z) :
    (pullCompApp g f U).inv.hom.left ≫ proj P (g ≫ f) U = proj P g _ ≫ proj P f U :=
  IsPullback.isoIsPullback_inv_fst ..

/-- Base change along a composite. -/
def pullComp {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) : pull P (g ≫ f) ≅ pull P f ⋙ pull P g :=
  NatIso.ofComponents (pullCompApp g f) fun {U V} a => hom_ext_proj_proj (by
    change (((pull P (g ≫ f)).map a).hom.left ≫ (pullCompApp g f V).hom.hom.left) ≫ _ =
      ((pullCompApp g f U).hom.hom.left ≫ ((pull P g).map ((pull P f).map a)).hom.left) ≫ _
    simp only [Category.assoc]
    rw [pullCompApp_hom, pull_map_left_proj, reassoc_of% pull_map_left_proj g,
      pull_map_left_proj, reassoc_of% pullCompApp_hom])

theorem eqToHom_left_proj {X Y : C} {f f' : X ⟶ Y} (h : f = f')
    (e : (pull P f).toCatHom = (pull P f').toCatHom) (U : Slice P Y) :
    ((eqToHom e).toNatTrans.app U).hom.left ≫ proj P f' U = proj P f U := by
  subst h
  rw [eqToHom_refl]
  exact Category.id_comp _

variable (P) in
/-- The slices, with base change, as a pseudofunctor. -/
def slices : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat :=
  LocallyDiscrete.mkPseudofunctor (fun X => Cat.of (Slice P X.unop))
    (fun f => (pull P f.unop).toCatHom) (fun X => Cat.Hom.isoMk (pullId X.unop))
    (fun f g => Cat.Hom.isoMk (pullComp g.unop f.unop))
    (fun f g h => by
      apply Cat.Hom₂.ext
      ext1
      ext1 (U : Slice P _)
      refine hom_ext_proj (U := U) (.trans ?_
        (eqToHom_left_proj (Category.assoc h.unop g.unop f.unop).symm _ U).symm)
      change ((pullCompApp h.unop (g.unop ≫ f.unop) U).hom.hom.left ≫
        ((pull P h.unop).map (pullCompApp g.unop f.unop U).hom).hom.left ≫ 𝟙 _ ≫
          (pullCompApp h.unop g.unop ((pull P f.unop).obj U)).inv.hom.left ≫
            (pullCompApp (h.unop ≫ g.unop) f.unop U).inv.hom.left) ≫
              proj P ((h.unop ≫ g.unop) ≫ f.unop) U = _
      simp only [Category.assoc, Category.id_comp]
      rw [pullCompApp_inv, reassoc_of% pullCompApp_inv, reassoc_of% pull_map_left_proj,
        pullCompApp_hom, pullCompApp_hom])
    (fun f => by
      apply Cat.Hom₂.ext
      ext1
      ext1 (U : Slice P _)
      refine hom_ext_proj (U := U) (.trans ?_
        (eqToHom_left_proj (Category.comp_id f.unop) _ U).symm)
      change ((pullCompApp f.unop (𝟙 _) U).hom.hom.left ≫
        ((pull P f.unop).map ((pullId _).hom.app U)).hom.left ≫ 𝟙 _) ≫ proj P f.unop U = _
      rw [Category.assoc, Category.assoc, Category.id_comp]
      exact (congrArg (_ ≫ ·) (pull_map_left_proj f.unop ((pullId _).hom.app U))).trans
        (pullCompApp_hom ..))
    (fun f => by
      apply Cat.Hom₂.ext
      ext1
      ext1 (U : Slice P _)
      refine hom_ext_proj (U := U) (.trans ?_
        (eqToHom_left_proj (Category.id_comp f.unop) _ U).symm)
      change ((pullCompApp (𝟙 _) f.unop U).hom.hom.left ≫ proj P (𝟙 _) _ ≫ 𝟙 _) ≫ _ = _
      rw [Category.assoc, Category.assoc, Category.id_comp (proj P f.unop U)]
      exact pullCompApp_hom ..)

/-- The comparison of base changes along a composite is compatible with the projections. -/
theorem mapComp'_hom_proj {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : f ≫ g = k) (U : Slice P a.as.unop) :
    (((slices P).mapComp' f g k h).hom.toNatTrans.app U).hom.left ≫
      proj P g.as.unop ((pull P f.as.unop).obj U) ≫ proj P f.as.unop U = proj P k.as.unop U := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact pullCompApp_hom ..

theorem mapComp'_inv_proj {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : f ≫ g = k) (U : Slice P a.as.unop) :
    (((slices P).mapComp' f g k h).inv.toNatTrans.app U).hom.left ≫ proj P k.as.unop U =
      proj P g.as.unop ((pull P f.as.unop).obj U) ≫ proj P f.as.unop U := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact pullCompApp_inv ..

/-- The comparison of the base change along the identity is compatible with the projections. -/
theorem mapId'_inv_proj {a : LocallyDiscrete Cᵒᵖ} (f : a ⟶ a) (h : f = 𝟙 a)
    (U : Slice P a.as.unop) :
    (((slices P).mapId' f h).inv.toNatTrans.app U).hom.left ≫ proj P f.as.unop U = 𝟙 _ := by
  subst h
  rw [Pseudofunctor.mapId'_eq_mapId]
  exact congrArg (fun g => g.hom.left) ((pullId a.as.unop).app U).inv_hom_id

/-- The comparison of the two base changes along a commutative square is compatible with the
projections. -/
theorem isoMapOfCommSq_hom_proj {X₁ X₂ Y₁ Y₂ : LocallyDiscrete Cᵒᵖ} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l r b) (U : Slice P X₁.as.unop) :
    (((slices P).isoMapOfCommSq sq).hom.toNatTrans.app U).hom.left ≫
      proj P b.as.unop ((pull P l.as.unop).obj U) ≫ proj P l.as.unop U =
        proj P r.as.unop ((pull P t.as.unop).obj U) ≫ proj P t.as.unop U := by
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ _ rfl]
  refine Eq.trans ?_ (mapComp'_inv_proj t r _ rfl U)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (mapComp'_hom_proj l b _ sq.w.symm U))
  exact Category.assoc _ _ _

variable [P.IsMultiplicative]

section Monoidal

attribute [local instance] Over.cartesianMonoidalCategory

variable (P)

/-- A fibre product of two objects with structure map in `P` has its structure map in `P`. -/
instance isClosedUnderBinaryProducts (X : C) :
    (P.overObj (X := X)).IsClosedUnderLimitsOfShape (Discrete WalkingPair) where
  limitsOfShape_le := by
    rintro U ⟨h⟩
    let c := (Cone.postcompose (diagramIsoPair h.diag).hom).obj (.mk U h.π)
    have hl : IsLimit c := (IsLimit.postcomposeHomEquiv (diagramIsoPair h.diag) _).symm h.isLimit
    have sq := Over.isPullback_of_binaryFan_isLimit _ hl
    have hw := Over.w (BinaryFan.fst c)
    rw [MorphismProperty.overObj_iff, ← show _ = U.hom from hw]
    exact P.comp_mem _ _ (P.of_isPullback sq.flip (h.prop_diag_obj ⟨.right⟩))
      (h.prop_diag_obj ⟨.left⟩)

instance (X : C) : CartesianMonoidalCategory (Slice P X) :=
  CartesianMonoidalCategory.fullSubcategory

omit [P.IsMultiplicative] in
/-- Base change preserves the limits under which the slices are closed. -/
theorem preservesLimitsOfShape_pull {X Y : C} (f : X ⟶ Y) (J : Type) [Category J]
    [HasLimitsOfShape J (Over X)] [HasLimitsOfShape J (Over Y)]
    [(P.overObj (X := X)).IsClosedUnderLimitsOfShape J]
    [(P.overObj (X := Y)).IsClosedUnderLimitsOfShape J] : PreservesLimitsOfShape J (pull P f) := by
  have h : PreservesLimitsOfShape J (pull P f ⋙ P.overObj.ι) :=
    inferInstanceAs (PreservesLimitsOfShape J (P.overObj.ι ⋙ Over.pullback f))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ P.overObj.ι

instance {X Y : C} (f : X ⟶ Y) : PreservesFiniteProducts (pull P f) :=
  have := preservesLimitsOfShape_pull P f (Discrete PEmpty)
  have := preservesLimitsOfShape_pull P f (Discrete WalkingPair)
  .of_preserves_binary_and_terminal _

/-- The objects over `X` in `P`, with base change and fibre products. -/
def formalism : PullbackTensorFormalism C where
  sheaves := slices P
  monoidal a := inferInstanceAs (MonoidalCategory (Slice P a.as.unop))
  inverseImageMonoidal φ :=
    Functor.Monoidal.ofChosenFiniteProducts (pull P φ.as.unop)

end Monoidal

section Endomorphism

/-- An isomorphism `a^* ≅ 𝟭` for one object. -/
def isoApp {X : C} {a : X ⟶ X} (φ : (formalism P).inverseImage a ≅ 𝟭 ((formalism P).Fiber X))
    (U : Slice P X) : (pull P a).obj U ≅ U :=
  φ.app U

/-- An isomorphism `a^* ≅ 𝟭` as a family of endomorphisms `U ⟶ U` over `a`. -/
def endOver {X : C} {a : X ⟶ X} (φ : (formalism P).inverseImage a ≅ 𝟭 ((formalism P).Fiber X))
    (U : Slice P X) : U.obj.left ⟶ U.obj.left :=
  (isoApp φ U).inv.hom.left ≫ proj P a U

/-- A pair of isomorphisms `a^* ≅ 𝟭` and `b^* ≅ 𝟭` is compatible with inverse image along `f` if
and only if the endomorphisms of `U` and of its base change commute with the projection. -/
theorem map_app_eq_iff {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} {f : Y ⟶ X} (h : b ≫ f = f ≫ a)
    (φ : (formalism P).inverseImage a ≅ 𝟭 ((formalism P).Fiber X))
    (ψ : (formalism P).inverseImage b ≅ 𝟭 ((formalism P).Fiber Y)) :
    (∀ K : (formalism P).Fiber X, ((formalism P).inverseImage f).map (φ.hom.app K) =
      (inverseImageSquare (formalism P) h).hom.app K ≫
        ψ.hom.app (((formalism P).inverseImage f).obj K)) ↔
    ∀ U : Slice P X, endOver ψ ((pull P f).obj U) ≫ proj P f U = proj P f U ≫ endOver φ U := by
  let sq' : CommSq a.op.toLoc f.op.toLoc f.op.toLoc b.op.toLoc :=
    ⟨congrArg (fun g => g.op.toLoc) h.symm⟩
  let c (U : Slice P X) : (pull P f).obj ((pull P a).obj U) ⟶ (pull P b).obj ((pull P f).obj U) :=
    ((slices P).isoMapOfCommSq sq').hom.toNatTrans.app U
  have h1 (U : Slice P X) : (c U).hom.left ≫ proj P b _ ≫ proj P f U =
      proj P f _ ≫ proj P a U := isoMapOfCommSq_hom_proj sq' U
  change (∀ U : Slice P X, (pull P f).map (isoApp φ U).hom =
    c U ≫ (isoApp ψ ((pull P f).obj U)).hom) ↔ _
  refine forall_congr' fun U => ?_
  have h3 : (((pull P f).map (isoApp φ U).inv).hom.left ≫ (c U).hom.left) ≫ proj P b _ ≫
      proj P f U = proj P f U ≫ endOver φ U := by
    rw [Category.assoc, h1, reassoc_of% pull_map_left_proj]
    rfl
  rw [← Functor.mapIso_hom, ← Iso.comp_inv_eq, ← Iso.eq_inv_comp, ← h3, endOver, Category.assoc]
  exact ⟨fun h => congrArg (fun a => a.hom.left ≫ proj P b _ ≫ proj P f U) h,
    fun h => hom_ext_proj_proj h⟩

section

variable {X : C} {a : X ⟶ X} (φ : (formalism P).inverseImage a ≅ 𝟭 ((formalism P).Fiber X))

/-- The endomorphism of `U` lies over `a`. -/
theorem endOver_hom (U : Slice P X) : endOver φ U ≫ U.obj.hom = U.obj.hom ≫ a := by
  rw [endOver, Category.assoc, (isPullback_proj a U).w]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) (Over.w (isoApp φ U).inv.hom))

/-- The endomorphisms are natural. -/
theorem endOver_comp {U V : Slice P X} (g : U ⟶ V) :
    endOver φ U ≫ g.hom.left = g.hom.left ≫ endOver φ V := by
  have h : g ≫ (isoApp φ V).inv = (isoApp φ U).inv ≫ (pull P a).map g := φ.inv.naturality g
  have h' := congrArg (fun a => a.hom.left ≫ proj P _ V) h
  change (g.hom.left ≫ (isoApp φ V).inv.hom.left) ≫ _ =
    ((isoApp φ U).inv.hom.left ≫ ((pull P a).map g).hom.left) ≫ _ at h'
  rw [Category.assoc, Category.assoc, pull_map_left_proj] at h'
  rw [endOver, endOver, h', Category.assoc]

variable {φ} in
/-- An isomorphism `a^* ≅ 𝟭` is determined by its family of endomorphisms. -/
theorem ext_endOver {ψ : (formalism P).inverseImage a ≅ 𝟭 ((formalism P).Fiber X)}
    (h : ∀ U : Slice P X, endOver φ U = endOver ψ U) : φ = ψ := by
  have h' (U : Slice P X) : isoApp φ U = isoApp ψ U := Iso.ext_inv (hom_ext_proj (h U))
  exact Iso.ext (NatTrans.ext (funext fun (U : Slice P X) => congrArg Iso.hom (h' U)))

end

/-- The comparison `(𝟙 X)^* ≅ 𝟭` belongs to the identity endomorphisms. -/
theorem endOver_mapId' {X : C} (f : X ⟶ X) (h : f.op.toLoc = 𝟙 _) (U : Slice P X) :
    endOver (Cat.Hom.toNatIso ((formalism P).sheaves.mapId' f.op.toLoc h)) U = 𝟙 _ :=
  mapId'_inv_proj f.op.toLoc h U

/-- The endomorphisms that belong to a composite of two isomorphisms `a^* ≅ 𝟭` and `b^* ≅ 𝟭`. -/
theorem endOver_hcomp {X : C} {a b c : X ⟶ X} (h : a.op.toLoc ≫ b.op.toLoc = c.op.toLoc)
    (φ : (formalism P).inverseImage a ≅ 𝟭 ((formalism P).Fiber X))
    (ψ : (formalism P).inverseImage b ≅ 𝟭 ((formalism P).Fiber X)) (U : Slice P X) :
    endOver (Cat.Hom.toNatIso ((formalism P).sheaves.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc h) ≪≫
      NatIso.hcomp φ ψ) U = endOver ψ U ≫ endOver φ U := by
  let m : (pull P b).obj ((pull P a).obj U) ⟶ (pull P c).obj U :=
    ((slices P).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc h).inv.toNatTrans.app U
  have h1 : m.hom.left ≫ proj P c U = proj P b _ ≫ proj P a U :=
    mapComp'_inv_proj a.op.toLoc b.op.toLoc c.op.toLoc h U
  change (((isoApp ψ U).inv.hom.left ≫ ((pull P b).map (isoApp φ U).inv).hom.left) ≫ m.hom.left) ≫
    proj P c U = _
  rw [Category.assoc, h1, Category.assoc, reassoc_of% pull_map_left_proj b, endOver, Category.assoc]
  rfl

/-- Let `a` be a family of endomorphisms of all objects over `B`. A natural family of isomorphisms
`a^* ≅ 𝟭` that is compatible with inverse images is the one given by `a` itself. -/
theorem endOver_eq {B : C} (a : ∀ {X : C} (_ : X ⟶ B), X ⟶ X)
    (φ : ∀ {X : C} (s : X ⟶ B), (formalism P).inverseImage (a s) ≅ 𝟭 ((formalism P).Fiber X))
    (h : ∀ {X Y : C} (s : X ⟶ B) (f : Y ⟶ X) (U : Slice P X),
      endOver (φ (f ≫ s)) ((pull P f).obj U) ≫ proj P f U = proj P f U ≫ endOver (φ s) U)
    {X : C} (s : X ⟶ B) (U : Slice P X) : endOver (φ s) U = a (U.obj.hom ≫ s) := by
  let f := U.obj.hom
  let I : Slice P U.obj.left := ⟨Over.mk (𝟙 _), P.id_mem _⟩
  let d : I ⟶ (pull P f).obj U := ObjectProperty.homMk
    (Over.homMk ((isPullback_proj f U).lift (𝟙 _) (𝟙 _) rfl) ((isPullback_proj f U).lift_snd ..))
  have hd : d.hom.left ≫ proj P f U = 𝟙 _ := (isPullback_proj f U).lift_fst ..
  have hI : endOver (φ (f ≫ s)) I = a (f ≫ s) :=
    (Category.comp_id _).symm.trans ((endOver_hom _ I).trans (Category.id_comp _))
  have h' := congrArg (· ≫ proj P f U) (endOver_comp (φ (f ≫ s)) d)
  rw [← hI, ← Category.comp_id (endOver _ I), ← hd, ← Category.assoc]
  refine .trans ?_ h'.symm
  rw [Category.assoc, h, reassoc_of% hd]

end Endomorphism

end ComplementaryLemmas.SliceFormalism

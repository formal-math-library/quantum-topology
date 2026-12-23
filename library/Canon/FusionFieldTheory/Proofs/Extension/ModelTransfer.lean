/-
Maps of targets and maps of their models.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetTransfer
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Maps of models

The comparison of a target in two directions with its cobar construction is natural and is an
equivalence on the categories of 1-morphisms between any two objects. So a map of targets that is
fully faithful on these categories gives a map of models that reflects identities.

## Main definitions and results

* `FusionFieldTheory.Extension.toModel`, `modelMap`, with `toModel_modelMap`.
* `FusionFieldTheory.Extension.isEquivalence_mapFunctor_toModel`
* `FusionFieldTheory.Extension.nonempty_modelMap_iso`: images of 1-morphisms in the models.
* `FusionFieldTheory.Extension.nonempty_iso_id_of_modelMap`: identities are reflected.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The comparison of a target with its cobar construction. -/
abbrev toModel (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) : C ⟶ Functor.curry.obj (model C) :=
  Functor.currying.unitIso.hom.app C ≫
    Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))

/-- The comparison is a levelwise weak equivalence. -/
theorem isWeakEquivalence_toModel (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((toModel C).app m).app K) :=
  (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, K)))

/-- The map of models of a map of targets. -/
abbrev modelMap (F : C ⟶ C') : Functor.curry.obj (model C) ⟶ Functor.curry.obj (model C') :=
  Functor.curry.map (Canon.InjectiveReplacement.map (Functor.uncurry.map F))

/-- The comparison is natural. -/
theorem toModel_modelMap (F : C ⟶ C') : toModel C ≫ modelMap F = F ≫ toModel C' := by
  have h : Functor.currying.unitIso.hom.app C ≫ Functor.curry.map (Functor.uncurry.map F) =
      F ≫ Functor.currying.unitIso.hom.app C' := (Functor.currying.unitIso.hom.naturality F).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (· ≫ _) h)
  exact ((congrArg (Functor.currying.unitIso.hom.app C ≫ ·)
    (((Functor.curry.map_comp _ _).symm.trans
      (congrArg Functor.curry.map
        (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map F)))).trans
        (Functor.curry.map_comp _ _)))).trans (Category.assoc _ _ _).symm

variable {hC : IsSymmetricMonoidalComplete C} {hC' : IsSymmetricMonoidalComplete C'}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))} {k : SegalGamma}

/-- The comparison is an equivalence on the categories of 1-morphisms. -/
theorem isEquivalence_mapFunctor_toModel (a b : LabelBicat hC k) :
    ((targetMap hC hM (toModel C) k).mapFunctor a b).IsEquivalence :=
  isEquivalence_homFunctor_of_isWeakEquivalence _ _ _ _
    (fun _ _ => isWeakEquivalence_toModel k _) a b

variable (F : C ⟶ C')

/-- The map of models has the images of the map of targets. -/
theorem targetMap_modelMap_obj (x : LabelBicat hC k) :
    (targetMap hM hM' (modelMap F) k).obj ((targetMap hC hM (toModel C) k).obj x) =
      (targetMap hC' hM' (toModel C') k).obj ((targetMap hC hC' F k).obj x) :=
  (targetMap_obj_trans (hC'' := hM') (toModel C) (toModel_modelMap F) x).trans
    (targetMap_obj_trans F rfl x).symm

/-- The image of a 1-morphism read between named images. -/
theorem nonempty_targetHom_rfl {x y : LabelBicat hC k} {a b : LabelBicat hC' k}
    (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b) (f : x ⟶ y) :
    Nonempty ((targetHom (hC := hC) (hC' := hC') F rfl rfl).obj f ≫ eqToHom hy ≅
      eqToHom hx ≫ (targetHom F hx hy).obj f) := by
  subst hx hy
  exact ⟨ρ_ _ ≪≫ (λ_ _).symm⟩

/-- Images of 1-morphisms in a commuting square of maps of targets. -/
private theorem nonempty_squareMap_iso {E E' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hE : IsSymmetricMonoidalComplete E} {hE' : IsSymmetricMonoidalComplete E'} (T : C ⟶ E)
    {T' : C' ⟶ E'} {M : E ⟶ E'} (e : T ≫ M = F ≫ T') {x y : LabelBicat hC k}
    {a b : LabelBicat hC' k} (hx : (targetMap hC hC' F k).obj x = a)
    (hy : (targetMap hC hC' F k).obj y = b) {f : x ⟶ y} {g : a ⟶ b}
    (i : (targetHom F hx hy).obj f ≅ g)
    (hx' : (targetMap hE hE' M k).obj ((targetMap hC hE T k).obj x) =
      (targetMap hC' hE' T' k).obj a)
    (hy' : (targetMap hE hE' M k).obj ((targetMap hC hE T k).obj y) =
      (targetMap hC' hE' T' k).obj b) :
    Nonempty ((targetHom (hC := hE) (hC' := hE') M rfl rfl).obj ((targetMap hC hE T k).map f) ≫
        eqToHom hy' ≅ eqToHom hx' ≫ (targetMap hC' hE' T' k).map g) := by
  subst hx hy
  let i₁ := (targetHomTrans (hC := hC) (hC' := hE) (hC'' := hE') T e rfl rfl hx' hy'
    (targetMap_obj_trans F rfl x).symm (targetMap_obj_trans F rfl y).symm).app f
  let i₂ := (targetHomTrans (hC := hC) (hC' := hC') (hC'' := hE') (G := T') F rfl rfl rfl rfl rfl
    (targetMap_obj_trans F rfl x).symm (targetMap_obj_trans F rfl y).symm).app f
  let j := i₁ ≪≫ i₂.symm ≪≫ ((targetMap hC' hE' T' k).mapFunctor _ _).mapIso i
  obtain ⟨n⟩ := nonempty_targetHom_rfl M hx' hy' ((targetMap hC hE T k).map f)
  exact ⟨n ≪≫ whiskerLeftIso _ j⟩

/-- The image in the model of a 1-morphism over a given one, read between given objects. -/
theorem nonempty_modelMap_iso {x y : LabelBicat hC k} {a b : LabelBicat hC' k}
    (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b) {f : x ⟶ y}
    {g : a ⟶ b} (i : (targetHom F hx hy).obj f ≅ g) :
    Nonempty ((targetHom (hC := hM) (hC' := hM') (modelMap F) rfl rfl).obj
        ((targetMap hC hM (toModel C) k).map f) ≫
          eqToHom ((targetMap_modelMap_obj F y).trans (congrArg _ hy)) ≅
      eqToHom ((targetMap_modelMap_obj F x).trans (congrArg _ hx)) ≫
        (targetMap hC' hM' (toModel C') k).map g) :=
  nonempty_squareMap_iso F (toModel C) (toModel_modelMap F) hx hy i _ _

/-- **A map of models reflects identities** when the map of targets is fully faithful on the
categories of 1-morphisms. -/
theorem nonempty_iso_id_of_modelMap (hF : ∀ x y : LabelBicat hC k,
      ((targetMap hC hC' F k).mapFunctor x y).Full ∧
        ((targetMap hC hC' F k).mapFunctor x y).Faithful)
    {a : LabelBicat hM k} (S : a ⟶ a)
    (h : Nonempty ((targetHom (hC := hM) (hC' := hM') (modelMap F) rfl rfl).obj S ≅ 𝟙 _)) :
    Nonempty (S ≅ 𝟙 a) := by
  obtain ⟨i⟩ := h
  let Φ := targetMap hM hM' (modelMap F) k
  let T := targetMap hC hM (toModel C) k
  obtain ⟨c, hc⟩ := (isWeakEquivalence_toModel k
    (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))).bijective_mapπ₀.2 (SSet.π₀.mk a.mark)
  obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨f, hf⟩ := exists_invertible_of_π₀_eq (a := T.obj ⟨m⟩) (b := a) hc
  obtain ⟨f', ⟨u⟩, ⟨u'⟩⟩ := hf
  have hTe := isEquivalence_mapFunctor_toModel (hC := hC) (hM := hM) (⟨m⟩ : LabelBicat hC k)
    (⟨m⟩ : LabelBicat hC k)
  let s := (T.mapFunctor ⟨m⟩ ⟨m⟩).objPreimage (f ≫ S ≫ f')
  let e : T.map s ≅ f ≫ S ≫ f' := (T.mapFunctor ⟨m⟩ ⟨m⟩).objObjPreimageIso _
  let p := (targetMap hC hC' F k).obj ⟨m⟩
  let T' := (targetMap hC' hM' (toModel C') k).mapFunctor p p
  -- the image of the preimage is the identity
  let z : Φ.map (T.map s) ≅ 𝟙 _ :=
    (Φ.mapFunctor _ _).mapIso e ≪≫ Φ.mapComp _ _ ≪≫
      whiskerLeftIso _ (Φ.mapComp _ _ ≪≫ whiskerRightIso i _ ≪≫ λ_ _) ≪≫
      (Φ.mapComp _ _).symm ≪≫ (Φ.mapFunctor _ _).mapIso u.symm ≪≫ Φ.mapId _
  obtain ⟨n⟩ := nonempty_modelMap_iso (hC := hC) (hC' := hC') (hM := hM) (hM' := hM') F
    (x := (⟨m⟩ : LabelBicat hC k)) (y := ⟨m⟩) rfl rfl (f := s) (Iso.refl _)
  have cancel : ∀ {p q : LabelBicat hM' k} (hp : p = q) (v : p ⟶ p) (w : q ⟶ q),
      (v ≅ 𝟙 p) → (v ≫ eqToHom hp ≅ eqToHom hp ≫ w) → Nonempty (w ≅ 𝟙 q) := by
    rintro p q rfl v w z n
    exact ⟨(λ_ _).symm ≪≫ n.symm ≪≫ ρ_ _ ≪≫ z⟩
  obtain ⟨w⟩ := cancel _ _ _ z n
  have hT' : T'.IsEquivalence := isEquivalence_mapFunctor_toModel p p
  let w' := T'.preimageIso (w ≪≫ ((targetMap hC' hM' (toModel C') k).mapId p).symm)
  have := (hF (⟨m⟩ : LabelBicat hC k) ⟨m⟩).1
  have := (hF (⟨m⟩ : LabelBicat hC k) ⟨m⟩).2
  let t : s ≅ 𝟙 _ := ((targetMap hC hC' F k).mapFunctor _ _).preimageIso
    (w' ≪≫ ((targetMap hC hC' F k).mapId _).symm)
  exact ⟨(λ_ S).symm ≪≫ whiskerRightIso u'.symm S ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ u'.symm ≪⊗≫
    whiskerLeftIso f' (whiskerRightIso (e.symm ≪≫ (T.mapFunctor _ _).mapIso t ≪≫ T.mapId _) f) ≪≫
    whiskerLeftIso f' (λ_ f) ≪≫ u'⟩

end FusionFieldTheory.Extension

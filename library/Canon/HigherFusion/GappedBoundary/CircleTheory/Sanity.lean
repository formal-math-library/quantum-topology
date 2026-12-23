import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.CatCPresentation.Sanity
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherFusion.GappedBoundary.CircleTheory
import Canon.HigherFusion.GappedBoundary.CircleTheory.Witnesses.TheoryValues
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowConjugate
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleBordism
import Canon.Lemmas.HigherFusion.GappedBoundary.KillLabel
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTheory
import Canon.Lemmas.PrTensor.UnitValue
import Canon.TensorCat.TC.Presentation.Sanity

/-!
# Tests for values at the bounding circle

* The value is read through the labels of categories and functors. Labelled in a 2-category with
  two kinds of 1-morphisms, functors that kill everything and functors that do not, the disc of the
  trivial theory gives vector spaces with the line, and no category with a zero object as point.
* The categories that are values are those that label the object that the theory gives the bounding
  circle. Some theory gives the non-bounding circle an object that is not equivalent to it.
* Every theory has a value, and only one: two values are linearly equivalent categories, by an
  equivalence that keeps the object of the disc. The value passes along such equivalences, and to
  theories in the same component.
* In every presented `Cat_ℂ` the constant theory at the unit has vector spaces with the line as
  value, and not vector spaces with the plane.
* A theory whose disc is labelled by a functor to a category in which parallel morphisms agree has
  no value with a non-zero object.

That every Drinfeld centre of a fusion category is a value, with its unit, and that other
non-degenerate braided fusion categories are values too, is the theorem
`HigherFusion.turaevViro_reshetikhinTuraev_correspondence`.
-/

noncomputable section

namespace HigherFusion.CircleTheorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open TensorCat.TCPresentation (homSpaceArrow)
open CatCPresentationSanity (isEquivalentObj_of_homMk_eq homMk_one_comp homMk_one_id
  exists_equivalence_of_iso)

section OneNat

open KillLabel

/-- The value is read through the labels of categories and functors alone. For some labels and some
theory it is the category of vector spaces with the line, and no category with a zero object: the
trivial theory, with functors labelled by whether they kill everything. -/
theorem isPointedCircleValue_iff_isDiscModel :
    (∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)
      (F : (symmMonoidalFun framedBordLoop.{1} K).Obj) (B : Type 1) [Category.{0} B] [Preadditive B]
      [Linear ℂ B] (b : B),
      P.IsPointedCircleValue F B b ↔ CatCPresentation.IsDiscModel K P.obj P.one F B b) ∧
    ∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (obj : CatCObj → (K.obj (1 : ℕ)).Obj)
      (one : ∀ {A A' : CatCObj}, (A ⟶ A') → ((K.obj (1 : ℕ)).homSpace (obj A) (obj A')).Obj)
      (F : (symmMonoidalFun framedBordLoop.{1} K).Obj),
      CatCPresentation.IsDiscModel K obj one F (FGModuleCat.{0} ℂ) (𝟙_ (FGModuleCat.{0} ℂ)) ∧
        ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] (b : B), IsZero b →
          ¬ CatCPresentation.IsDiscModel K obj one F B b := by
  refine ⟨fun P F B _ _ _ b => Iff.rfl, oneNat, fun _ => point, fun {_ _} f => killOne point f,
    trivialTheory, ⟨catCVect, 𝟙 catCVect, 𝟭 (FGModuleCat.{0} ℂ),
      inferInstanceAs (𝟭 (FGModuleCat.{0} ℂ)).IsEquivalence,
      ⟨inferInstanceAs (𝟭 (FGModuleCat.{0} ℂ)).Additive,
        inferInstanceAs ((𝟭 (FGModuleCat.{0} ℂ)).Linear ℂ)⟩, ⟨Iso.refl _⟩,
      (isEquivalentObj_killOne_iff (𝟙 catCVect)).2 fun h => one_ne_zero (α := ℂ)
        (congrArg (fun f => f.hom.hom (1 : ℂ)) ((show IsZero (FGModuleCat.of ℂ ℂ) from
          h (FGModuleCat.of ℂ ℂ)).eq_of_src (𝟙 (FGModuleCat.of ℂ ℂ)) 0))⟩, ?_⟩
  rintro B _ _ _ b hb ⟨A, pt, e, _, ⟨_, _⟩, ⟨i⟩, hd⟩
  have ha := pt.additive
  have h0 : IsZero (pt.functor.obj (FGModuleCat.of ℂ ℂ)) := (IsZero.iff_id_eq_zero _).2
    (e.map_injective ((hb.of_iso i).eq_of_src _ _))
  exact (isEquivalentObj_killOne_iff pt).1 hd fun X =>
    @isZero_obj_of_isZero_line A _ _ pt.functor ha h0 X

end OneNat


variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)
  {F : (symmMonoidalFun framedBordLoop.{1} K).Obj}

/-- The disc of `F` is labelled by the functor `f` from vector spaces. -/
def DiscLabel (F : (symmMonoidalFun framedBordLoop.{1} K).Obj) {A : CatCObj}
    (f : catCVect ⟶ A) : Prop :=
  IsEquivalentObj ((K.obj (1 : ℕ)).curry _⦋1⦌)
    (objMap (homSpaceArrow _ (P.obj catCVect) (P.obj A)) (P.one f))
    ((symmMonoidalFun.evalAt K (op _) boundingDiscLoop.{1}).app (op ⦋0⦌) F)

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] {b : B}
  {B' : Type 1} [Category.{0} B'] [Preadditive B'] [Linear ℂ B'] {b' : B'}

/-- A linear equivalence that keeps the object carries values to values. -/
theorem isPointedCircleValue_of_equivalence (H : B ⥤ B') [H.IsEquivalence] [H.Additive]
    [H.Linear ℂ] (i : H.obj b ≅ b') (h : P.IsPointedCircleValue F B b) :
    P.IsPointedCircleValue F B' b' := by
  obtain ⟨A, pt, e, he, hl, hj, hd⟩ := h
  obtain ⟨ha, hb⟩ := hl
  obtain ⟨j⟩ := hj
  refine ⟨A, pt, e ⋙ H, Functor.isEquivalence_trans e H, ⟨inferInstanceAs (e ⋙ H).Additive, ?_⟩,
    ⟨H.mapIso j ≪≫ i⟩, hd⟩
  exact @Functor.Linear.mk _ _ _ _ _ _ _ _ _ _ _ fun f r => by
    show H.map (e.map (r • f)) = r • H.map (e.map f)
    rw [e.map_smul, H.map_smul]

/-- A map carries points of one component to points of one component. -/
theorem π₀_mk_app_congr {X Y : SSet.{1}} (f : X ⟶ Y) {a b : X _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (f.app (op ⦋0⦌) a) = SSet.π₀.mk (f.app (op ⦋0⦌) b) :=
  congrArg (SSet.mapπ₀ f) h

/-- Theories in one component have the same values. -/
theorem isPointedCircleValue_of_π₀_mk_eq {F' : (symmMonoidalFun framedBordLoop.{1} K).Obj}
    (e : SSet.π₀.mk (X := (symmMonoidalFun framedBordLoop.{1} K).core) F = SSet.π₀.mk F')
    (h : P.IsPointedCircleValue F B b) : P.IsPointedCircleValue F' B b := by
  obtain ⟨A, pt, q, he, hl, hi, hd⟩ := h
  have hc := isCompleteNFoldSegal_arrows (P.monoidal.2 (1 : ℕ))
  exact ⟨A, pt, q, he, hl, hi, isEquivalentObj_trans_of_isCompleteNFoldSegal hc hd
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2
      (π₀_mk_app_congr (symmMonoidalFun.evalAt (A := framedBordLoop.{1}) K (op loopArrowLevel)
        boundingDiscLoop.{1}) (a := F) (b := F') e))⟩

/-- The underlying isomorphism of functors of an isomorphism in `Cat_ℂ`. -/
def functorIso {A A' : CatCObj} {F G : A ⟶ A'} (i : F ≅ G) : F.functor ≅ G.functor where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

/-- The underlying functor of an equivalence in `Cat_ℂ` is a linear equivalence. -/
theorem exists_linear_equivalence {A A' : CatCObj} (e : Bicategory.Equivalence A A') :
    ∃ (H : A.carrier ⥤ A'.carrier) (_ : H.Additive),
      H.Linear ℂ ∧ H.IsEquivalence ∧ H = e.hom.functor :=
  ⟨e.hom.functor, e.hom.additive, e.hom.linear, (CategoryTheory.Equivalence.mk e.hom.functor
    e.inv.functor (functorIso e.unit) (functorIso e.counit)).isEquivalence_functor, rfl⟩

/-- The morphisms of finite-dimensional vector spaces are their linear maps. -/
def homEquiv (X Y : FGModuleCat.{0} ℂ) : (X ⟶ Y) ≃ₗ[ℂ] (X →ₗ[ℂ] Y) where
  toFun f := f.hom.hom
  invFun f := FGModuleCat.ofHom f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An autoequivalence of vector spaces in `Cat_ℂ` keeps the line. -/
theorem nonempty_iso_line (U : Bicategory.Equivalence catCVect catCVect) :
    Nonempty (U.hom.functor.obj (FGModuleCat.of ℂ ℂ) ≅ FGModuleCat.of ℂ ℂ) := by
  let H : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ := U.hom.functor
  have : H.Additive := U.hom.additive
  have : H.Linear ℂ := U.hom.linear
  have : H.IsEquivalence := (CategoryTheory.Equivalence.mk U.hom.functor U.inv.functor
      (functorIso U.unit) (functorIso U.counit)).isEquivalence_functor
  let W : FGModuleCat.{0} ℂ := H.obj (FGModuleCat.of ℂ ℂ)
  let f : (FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ) ≃ₗ[ℂ] (W ⟶ W) :=
    LinearEquiv.ofBijective (H.mapLinearMap ℂ)
      ⟨H.map_injective, H.map_surjective⟩
  have e₁ : (Module.finrank ℂ (ℂ →ₗ[ℂ] ℂ)) = Module.finrank ℂ (W →ₗ[ℂ] W) :=
    ((homEquiv _ _).symm.trans (f.trans (homEquiv _ _))).finrank_eq
  rw [Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_self, one_mul] at e₁
  have e : Module.finrank ℂ W = Module.finrank ℂ ℂ := by
    rw [Module.finrank_self]
    exact Nat.eq_one_of_mul_eq_one_left e₁.symm
  exact ⟨(LinearEquiv.ofFinrankEq W ℂ e).toFGModuleCatIso⟩

/-- Two values of one theory are linearly equivalent categories, by an equivalence that carries
the one object of the disc to the other. -/
theorem exists_equivalence_of_values (h : P.IsPointedCircleValue F B b)
    (h' : P.IsPointedCircleValue F B' b') :
    ∃ (H : B ⥤ B') (_ : H.Additive),
      H.Linear ℂ ∧ H.IsEquivalence ∧ Nonempty (H.obj b ≅ b') := by
  obtain ⟨A, pt, e, _, ⟨_, _⟩, ⟨i⟩, hd⟩ := h
  obtain ⟨A', pt', e', _, ⟨_, _⟩, ⟨i'⟩, hd'⟩ := h'
  have hK := P.monoidal.2 (1 : ℕ)
  have hc := isCompleteNFoldSegal_arrows hK
  obtain ⟨u, v, huv⟩ := ArrowConjugate.exists_iso_of_π₀_eq hK (P.one pt) (P.one pt')
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hd).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hd').symm)
  obtain ⟨U, hU⟩ := exists_equivalence_of_iso P u
  obtain ⟨V, hV⟩ := exists_equivalence_of_iso P v
  obtain ⟨c⟩ := P.isCatC.one_equiv_iff.1 (isEquivalentObj_of_homMk_eq hK
    (show hoCat.homMk (P.one pt') = hoCat.homMk (P.one (U.hom ≫ pt ≫ V.hom)) by
      rw [homMk_one_comp, homMk_one_comp, hU, hV]; exact huv))
  obtain ⟨l⟩ := nonempty_iso_line U
  obtain ⟨H, _, _, _, hH⟩ := exists_linear_equivalence V
  have : e.asEquivalence.functor.Additive := ‹e.Additive›
  have : e.inv.Additive := inferInstanceAs e.asEquivalence.inverse.Additive
  have : e.inv.Linear ℂ := Functor.Linear.mk fun {X Y} f r => e.map_injective (by
    rw [Functor.fun_inv_map, e.map_smul, Functor.fun_inv_map, Linear.smul_comp,
      Linear.comp_smul]
    rfl)
  subst hH
  exact ⟨e.inv ⋙ V.hom.functor ⋙ e', inferInstance, inferInstance, inferInstance,
    ⟨e'.mapIso (V.hom.functor.mapIso (e.inv.mapIso i.symm ≪≫
      (e.asEquivalence.unitIso.app _).symm) ≪≫
        (V.hom.functor.mapIso (pt.functor.mapIso l)).symm ≪≫
        ((functorIso c).app _).symm) ≪≫ i'⟩⟩

/-- The categories that are values are those that label the object that the theory gives the
bounding circle. -/
theorem exists_isPointedCircleValue_iff (F : (symmMonoidalFun framedBordLoop.{1} K).Obj)
    (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] :
    (∃ b : B, P.IsPointedCircleValue F B b) ↔
      ∃ (A : CatCObj) (e : A ⥤ B), e.IsEquivalence ∧ (∃ _ : e.Additive, e.Linear ℂ) ∧
        IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A)
          ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) boundingCircleLoop.{1}).app (op ⦋0⦌) F) := by
  have hK := P.monoidal.2 (1 : ℕ)
  constructor
  · rintro ⟨b, A, pt, e, he, hl, -, hd⟩
    refine ⟨A, e, he, hl, (isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).2 ?_⟩
    have h := congrArg (SSet.mapπ₀ ((K.obj (1 : ℕ)).map (DiscLoopSanity.endOf 1).op))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hK) _ _).1 hd)
    have h' := TheoryValues.π₀_mk_evalAt_map F (DiscLoopSanity.endOf 1).op boundingDiscLoop
    rw [DiscLoopSanity.target_boundingDiscLoop] at h'
    exact (TheoryValues.π₀_mk_target_homSpaceArrow _ _).symm.trans (h.trans h'.symm)
  · rintro ⟨A, e, he, hl, hA⟩
    rw [← DiscLoopSanity.target_boundingDiscLoop] at hA
    have hV := IsUnitObj.isEquivalentObj ⟨fun m => (P.monoidal.2 m).1, P.monoidal.1.2⟩ hK
      P.isCatC.product.2.1 (TheoryValues.isUnitObj_source_disc F P.monoidal)
    obtain ⟨f, hf⟩ := TheoryValues.exists_functor F P boundingDiscLoop hV hA
    exact ⟨_, A, f, e, he, hl, ⟨Iso.refl _⟩, hf⟩

/-- The value is read at the bounding circle: the categories that are values are those that label
the object that the theory gives this circle, and some theory gives the non-bounding circle an
object that is not equivalent to it. -/
theorem isPointedCircleValue_boundingCircle :
    (∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)
      (F : (symmMonoidalFun framedBordLoop.{1} K).Obj) (B : Type 1) [Category.{0} B] [Preadditive B]
      [Linear ℂ B], (∃ b : B, P.IsPointedCircleValue F B b) ↔
        ∃ (A : CatCObj) (e : A ⥤ B), e.IsEquivalence ∧ (∃ _ : e.Additive, e.Linear ℂ) ∧
          IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A)
            ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) boundingCircleLoop.{1}).app (op ⦋0⦌) F)) ∧
    ∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (F : (symmMonoidalFun framedBordLoop.{1} K).Obj),
      ¬ IsEquivalentObj (K.obj (1 : ℕ))
        ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) boundingCircleLoop.{1}).app (op ⦋0⦌) F)
        ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) nonBoundingCircleLoop.{1}).app (op ⦋0⦌) F) :=
  ⟨fun P F B _ _ _ => exists_isPointedCircleValue_iff P F B, _, symmMonoidalFun.ofNatTrans (𝟙 _),
    fun h => not_isEquivalentObj_boundingCircleLoop (by
      rwa [MonoidalFunSanity.evalAt_ofNatTrans_id, MonoidalFunSanity.evalAt_ofNatTrans_id] at h)⟩

/-- Every theory has a value, and only one up to linear equivalences that keep the object. -/
theorem exists_isPointedCircleValue (F : (symmMonoidalFun framedBordLoop.{1} K).Obj) :
    ∃ (A : CatCObj) (a : A), P.IsPointedCircleValue F A a ∧
      ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] (b : B),
        P.IsPointedCircleValue F B b → ∃ (H : A ⥤ B) (_ : H.Additive),
          H.Linear ℂ ∧ H.IsEquivalence ∧ Nonempty (H.obj a ≅ b) := by
  obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj
    ((symmMonoidalFun.evalAt K (op (zeroIndex 2)) boundingCircleLoop.{1}).app (op ⦋0⦌) F)
  obtain ⟨a, ha⟩ := (exists_isPointedCircleValue_iff P F A).2
    ⟨A, 𝟭 _, inferInstance, ⟨inferInstance, inferInstance⟩, hA⟩
  exact ⟨A, a, ha, fun B _ _ _ b hb => exists_equivalence_of_values P ha hb⟩

/-- When the value has a non-zero object, no category in which parallel morphisms agree is one. -/
theorem not_isPointedCircleValue_of_subsingleton [∀ X Y : B', Subsingleton (X ⟶ Y)]
    (h : P.IsPointedCircleValue F B b) (h0 : ¬ IsZero b) :
    ¬ P.IsPointedCircleValue F B' b' := fun h' => by
  obtain ⟨H, _, -, _, -⟩ := exists_equivalence_of_values P h h'
  exact h0 ((IsZero.iff_id_eq_zero _).2 (H.map_injective (Subsingleton.elim _ _)))

/-- When the identity of vector spaces labels the disc, they are the value at the circle, with
the line as unit. -/
theorem isPointedCircleValue_vect (h : DiscLabel P F (𝟙 catCVect)) :
    P.IsPointedCircleValue F (FGModuleCat.{0} ℂ) (𝟙_ (FGModuleCat.{0} ℂ)) :=
  ⟨catCVect, 𝟙 catCVect, 𝟭 (FGModuleCat.{0} ℂ),
    inferInstanceAs (𝟭 (FGModuleCat.{0} ℂ)).IsEquivalence,
    ⟨inferInstanceAs (𝟭 (FGModuleCat.{0} ℂ)).Additive,
      inferInstanceAs ((𝟭 (FGModuleCat.{0} ℂ)).Linear ℂ)⟩, ⟨Iso.refl _⟩, h⟩

/-- When vector spaces with the line are a value, vector spaces with the plane are none. -/
theorem not_isPointedCircleValue_plane (h : DiscLabel P F (𝟙 catCVect)) :
    ¬ P.IsPointedCircleValue F (FGModuleCat.{0} ℂ) (FGModuleCat.of ℂ (Fin 2 → ℂ)) := fun h' => by
  obtain ⟨H, _, _, _, ⟨i⟩⟩ := exists_equivalence_of_values P (isPointedCircleValue_vect P h) h'
  let W := H.obj (FGModuleCat.of ℂ ℂ)
  let f : (FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ) ≃ₗ[ℂ] (W ⟶ W) :=
    LinearEquiv.ofBijective (H.mapLinearMap ℂ) ⟨H.map_injective, H.map_surjective⟩
  have e₁ : Module.finrank ℂ (ℂ →ₗ[ℂ] ℂ) = Module.finrank ℂ ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :=
    ((homEquiv _ _).symm.trans (f.trans ((Linear.homCongr ℂ i i).trans
      (homEquiv _ _)))).finrank_eq
  simp [Module.finrank_linearMap] at e₁

/-- A theory whose disc goes to a category in which parallel morphisms agree has no value with a
non-zero unit, so none that is a fusion category. -/
theorem not_isPointedCircleValue_of_discLabel {A : CatCObj}
    [∀ X Y : A, Subsingleton (X ⟶ Y)] {f : catCVect ⟶ A} (h : DiscLabel P F f)
    (h0 : ¬ IsZero b) : ¬ P.IsPointedCircleValue F B b := by
  intro hB
  obtain ⟨H, _, -, _, -⟩ := exists_equivalence_of_values P hB
    (show P.IsPointedCircleValue F A (f.functor.obj (FGModuleCat.of ℂ ℂ)) from
      ⟨A, f, 𝟭 _, inferInstance, ⟨inferInstance, inferInstance⟩, ⟨Iso.refl _⟩, h⟩)
  exact h0 ((IsZero.iff_id_eq_zero _).2 (H.map_injective (Subsingleton.elim _ _)))

/-- Some theory in every presented `Cat_ℂ` has its disc labelled by the identity of vector
spaces: the constant theory at the unit. -/
theorem exists_discLabel_id :
    ∃ F : (symmMonoidalFun framedBordLoop.{1} K).Obj, DiscLabel P F (𝟙 catCVect) := by
  obtain ⟨-, e, he⟩ := P.isCatC.product.2.1
  refine ⟨symmMonoidalFun.ofNatTrans (unitTrans _ e), ?_⟩
  have hK := P.monoidal.2 (1 : ℕ)
  have hc := isCompleteNFoldSegal_arrows hK
  let u : (K.obj (1 : ℕ)).Obj := objMap (K.map (SegalGamma.unitHom (1 : ℕ))) e
  have hd : ∀ x, (K.obj (1 : ℕ)).idArrow x = ((K.obj (1 : ℕ)).map
      (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌) x := fun x => by
    unfold idArrow
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg _ (SSet.yonedaEquiv_const _)).trans ?_
    refine (congrArg (fun t : (K.obj (1 : ℕ)).obj _ ⟶ _ => t.app (op ⦋0⦌) x)
      ((K.obj (1 : ℕ)).map_comp _ _).symm).trans ?_
    exact congrArg (fun f => ((K.obj (1 : ℕ)).map f).app (op ⦋0⦌) x)
      (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
  have hv : ((symmMonoidalFun.evalAt (A := framedBordLoop.{1}) K (op loopArrowLevel)
      boundingDiscLoop.{1}).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (unitTrans _ e))) =
        ((K.obj (1 : ℕ)).map (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌)
          u := by
    refine (symmMonoidalFun.evalAt_ofNatTrans _ _ _).trans ?_
    refine (const_app_vertex _ _).trans ?_
    exact congrArg (fun t : (K.obj (0 : ℕ)).obj _ ⟶ _ => t.app (op ⦋0⦌) e)
      ((K.map (SegalGamma.unitHom (1 : ℕ))).naturality
        (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 ?_
  refine Eq.trans ?_ (congrArg SSet.π₀.mk hv).symm
  have h1 := congrArg (SSet.mapπ₀ ((homSpaceArrow _ (P.obj catCVect) (P.obj catCVect)).app
    (op (zeroIndex 1)))) ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hK _ _) _ _).1 (isEquivalentObj_of_homMk_eq hK
        ((P.isCatC.one_id catCVect).trans (hoCat.homMk_idHom _).symm)))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h1
  refine h1.trans ((congrArg SSet.π₀.mk ((objMap_homSpaceArrow_idHom _ _).trans (hd _))).trans ?_)
  have h2 := congrArg (SSet.mapπ₀ ((K.obj (1 : ℕ)).map
    (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hK _ _).1 he)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h2
  exact h2.symm

/-- In every presented `Cat_ℂ` some theory has vector spaces with the line as value, and not
vector spaces with the plane. -/
theorem exists_isPointedCircleValue_vect :
    ∃ F, P.IsPointedCircleValue F (FGModuleCat.{0} ℂ) (𝟙_ (FGModuleCat.{0} ℂ)) ∧
      ¬ P.IsPointedCircleValue F (FGModuleCat.{0} ℂ) (FGModuleCat.of ℂ (Fin 2 → ℂ)) := by
  obtain ⟨F, hF⟩ := exists_discLabel_id P
  exact ⟨F, isPointedCircleValue_vect P hF, not_isPointedCircleValue_plane P hF⟩

end HigherFusion.CircleTheorySanity

end

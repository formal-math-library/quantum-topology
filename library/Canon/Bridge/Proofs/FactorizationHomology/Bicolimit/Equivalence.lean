/-
Bicolimits of equivalent diagrams of presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Bicolimits of equivalent diagrams

A map of diagrams of presentable linear categories whose functors are equivalences identifies
their cocones, so the two diagrams have the same bicolimits.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_precompCocone`: composition with such a map is an
  equivalence of the categories of cocones.
* `FactorizationHomology.Bridge.exists_isBicolimit_of_equivalence`: a bicolimit of the source is
  a bicolimit of the target.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {G F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {E : PresentableLinearCategory.{w, w, w + 1} k} (β : G ⟶ F)

/-- The functor of a map of diagrams at an object. -/
abbrev componentFunctor (i : J) : (G.obj ⟨i⟩).carrier ⥤ (F.obj ⟨i⟩).carrier :=
  (β.app ⟨i⟩).functor

/-- The isomorphism of a map of diagrams at an arrow. -/
abbrev squareIso {i j : J} (f : i ⟶ j) :
    push G f ⋙ componentFunctor β j ≅ componentFunctor β i ⋙ push F f :=
  (β.naturality (a := ⟨i⟩) (b := ⟨j⟩) f.toLoc).hom.iso

theorem squareIso_id (i : J) (x : (G.obj ⟨i⟩).carrier) :
    (squareIso β (𝟙 i)).hom.app x ≫ (pushId F i).hom.app ((componentFunctor β i).obj x) =
      (componentFunctor β i).map ((pushId G i).hom.app x) := by
  have e := congrArg (fun z => z.iso.hom.app x) (β.naturality_id ⟨i⟩)
  refine e.trans ?_
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)

theorem squareIso_comp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : (G.obj ⟨i⟩).carrier) :
    (squareIso β (f ≫ g)).hom.app x ≫ (pushComp F f g).hom.app ((componentFunctor β i).obj x) =
      (componentFunctor β l).map ((pushComp G f g).hom.app x) ≫
        (squareIso β g).hom.app ((push G f).obj x) ≫
          (push F g).map ((squareIso β f).hom.app x) := by
  have e := congrArg (fun z => z.iso.hom.app x)
    (β.naturality_comp (a := ⟨i⟩) (b := ⟨j⟩) (c := ⟨l⟩) f.toLoc g.toLoc)
  refine e.trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The isomorphism of a composite cocone at an arrow. -/
theorem natIso_precomp (τ : F ⟶ constPseudofunctor _ E) {i j : J} (f : i ⟶ j)
    (x : (G.obj ⟨i⟩).carrier) :
    (natIso (β ≫ τ) f).hom.app x = (τ.app ⟨j⟩).functor.map ((squareIso β f).hom.app x) ≫
      (natIso τ f).hom.app ((componentFunctor β i).obj x) := by
  rw [natIso_app, natIso_app]
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Composition of cocones with a map of diagrams. -/
abbrev precompCocone (E : PresentableLinearCategory.{w, w, w + 1} k) : (F ⟶ constPseudofunctor _ E) ⥤ (G ⟶ constPseudofunctor _ E) where
  obj τ := β ≫ τ
  map m := β ◁ m
  map_id _ := whiskerLeft_id _ _
  map_comp _ _ := whiskerLeft_comp _ _ _

/-- Natural maps that agree on the image of an essentially surjective functor are equal. -/
theorem natTrans_ext_of_essSurj {A B C : Type*} [Category A] [Category B] [Category C]
    (K : A ⥤ B) [K.EssSurj] {P Q : B ⥤ C} {a b : P ⟶ Q}
    (h : ∀ x, a.app (K.obj x) = b.app (K.obj x)) : a = b := by
  ext y
  rw [← cancel_epi (P.map (K.objObjPreimageIso y).hom), a.naturality, b.naturality, h]

variable (hβ : ∀ i : J, (componentFunctor β i).IsEquivalence)

include hβ in
/-- Composition with a map of diagrams whose functors are equivalences is an equivalence of the
categories of cocones. -/
theorem isEquivalence_precompCocone (E : PresentableLinearCategory.{w, w, w + 1} k) :
    (precompCocone β E).IsEquivalence := by
  have : (precompCocone β E).Faithful := ⟨fun {τ τ' m m'} h => by
    refine Pseudofunctor.StrongTrans.homCategory.ext fun i => hom₂_ext fun y => ?_
    obtain ⟨i⟩ := i
    refine congrArg (fun t => NatTrans.app t y)
      (natTrans_ext_of_essSurj (componentFunctor β i)
        (a := (m.as.app ⟨i⟩).iso.hom) (b := (m'.as.app ⟨i⟩).iso.hom) fun x => ?_)
    exact congrArg (fun z => z.iso.hom.app x) (congrArg (fun z => z.as.app ⟨i⟩) h)⟩
  have : (precompCocone β E).Full := ⟨fun {τ τ'} n => by
    let e : ∀ i : J, (τ.app ⟨i⟩).functor ≅ (τ'.app ⟨i⟩).functor := fun i =>
      ((Functor.whiskeringLeft _ _ E.carrier).obj (componentFunctor β i)).preimageIso
        (n.as.app ⟨i⟩).iso
    have he : ∀ i x, (e i).hom.app ((componentFunctor β i).obj x) =
        (n.as.app ⟨i⟩).iso.hom.app x := fun i x =>
      NatTrans.congr_app (((Functor.whiskeringLeft _ _ E.carrier).obj
        (componentFunctor β i)).map_preimage (n.as.app ⟨i⟩).iso.hom) x
    refine ⟨(coconeIsoOfComponents (σ := τ) (τ := τ') e fun {i j} f y => ?_).hom,
      Pseudofunctor.StrongTrans.homCategory.ext fun i => hom₂_ext fun x => he i.as x⟩
    refine congrArg (fun t => NatTrans.app t y) (natTrans_ext_of_essSurj (componentFunctor β i)
      (a := Functor.whiskerLeft (push F f) (e j).hom ≫ (natIso τ' f).hom)
      (b := (natIso τ f).hom ≫ (e i).hom) fun x => ?_)
    change (e j).hom.app _ ≫ (natIso τ' f).hom.app _ = (natIso τ f).hom.app _ ≫ (e i).hom.app _
    have hn := modification_natIso n f x
    rw [natIso_precomp, natIso_precomp] at hn
    rw [he, ← cancel_epi ((τ.app ⟨j⟩).functor.map ((squareIso β f).hom.app x))]
    refine ((reassoc_of% ((e j).hom.naturality ((squareIso β f).hom.app x))) _).trans ?_
    rw [he]
    exact hn.trans (Category.assoc _ _ _)⟩
  have : (precompCocone β E).EssSurj := ⟨fun s => by
    let inv : ∀ i : J, (F.obj ⟨i⟩).carrier ⥤ (G.obj ⟨i⟩).carrier := fun i =>
      (componentFunctor β i).asEquivalence.inverse
    have hadd : ∀ i : J, (inv i).Additive := fun i =>
      have : (componentFunctor β i).asEquivalence.functor.Additive := (β.app ⟨i⟩).additive
      inferInstanceAs (componentFunctor β i).asEquivalence.inverse.Additive
    have hlin : ∀ i : J, (inv i).Linear k := fun i =>
      have : (componentFunctor β i).asEquivalence.functor.Additive := (β.app ⟨i⟩).additive
      have : (componentFunctor β i).asEquivalence.functor.Linear k := (β.app ⟨i⟩).linear
      inferInstanceAs ((componentFunctor β i).asEquivalence.inverse.Linear k)
    let app : ∀ i : J, F.obj ⟨i⟩ ⟶ E := fun i =>
      { functor := inv i ⋙ (s.app ⟨i⟩).functor
        additive := by have := hadd i; have := (s.app ⟨i⟩).additive; infer_instance
        linear := by
          have := hadd i; have := hlin i; have := (s.app ⟨i⟩).linear; infer_instance
        preservesColimits := by
          have := (s.app ⟨i⟩).preservesColimits
          have : PreservesColimitsOfSize.{w, w} (inv i) :=
            inferInstanceAs (PreservesColimitsOfSize.{w, w}
              (componentFunctor β i).asEquivalence.inverse)
          infer_instance }
    let q : ∀ i : J, componentFunctor β i ⋙ (app i).functor ≅ (s.app ⟨i⟩).functor := fun i =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (componentFunctor β i).asEquivalence.unitIso.symm _ ≪≫
          Functor.leftUnitor _
    let iso : ∀ {i j : J} (f : i ⟶ j), push F f ⋙ (app j).functor ≅ (app i).functor :=
      fun {i j} f =>
      ((Functor.whiskeringLeft _ _ E.carrier).obj (componentFunctor β i)).preimageIso
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (squareIso β f).symm _ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (q j) ≪≫ natIso s f ≪≫ (q i).symm)
    have hiso : ∀ {i j : J} (f : i ⟶ j) (x : (G.obj ⟨i⟩).carrier),
        (app j).functor.map ((squareIso β f).hom.app x) ≫
            (iso f).hom.app ((componentFunctor β i).obj x) ≫ (q i).hom.app x =
          (q j).hom.app ((push G f).obj x) ≫ (natIso s f).hom.app x := fun {i j} f x => by
      have h := NatTrans.congr_app (((Functor.whiskeringLeft _ _ E.carrier).obj
        (componentFunctor β i)).map_preimage ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (squareIso β f).symm _ ≪≫ Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (q j) ≪≫ natIso s f ≪≫ (q i).symm).hom) x
      change (iso f).hom.app ((componentFunctor β i).obj x) = 𝟙 _ ≫
        (app j).functor.map ((squareIso β f).inv.app x) ≫ 𝟙 _ ≫
          (q j).hom.app ((push G f).obj x) ≫ (natIso s f).hom.app x ≫ (q i).inv.app x at h
      rw [h]
      simp only [Category.id_comp, Category.assoc]
      erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
        Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
    let τ : F ⟶ constPseudofunctor _ E := mkCocone app iso
      (fun i y => by
        refine congrArg (fun t => NatTrans.app t y) (natTrans_ext_of_essSurj (componentFunctor β i)
          (a := (iso (𝟙 i)).hom)
          (b := Functor.whiskerRight (pushId F i).hom (app i).functor ≫
            (Functor.leftUnitor _).hom) fun x => ?_) |>.trans (Category.comp_id _)
        refine Eq.trans ?_ (Category.comp_id _).symm
        rw [Functor.whiskerRight_app, ← cancel_epi ((app i).functor.map
          ((squareIso β (𝟙 i)).hom.app x)), ← cancel_mono ((q i).hom.app x)]
        refine (Category.assoc _ _ _).trans ((hiso (𝟙 i) x).trans ?_)
        erw [← Functor.map_comp, squareIso_id β i x, natIso_id s i x]
        exact ((q i).hom.naturality ((pushId G i).hom.app x)).symm)
      (fun {i j l} f g y => by
        refine congrArg (fun t => NatTrans.app t y) (natTrans_ext_of_essSurj (componentFunctor β i)
          (a := (iso (f ≫ g)).hom)
          (b := Functor.whiskerRight (pushComp F f g).hom (app l).functor ≫
            (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (push F f) (iso g).hom ≫
              (iso f).hom) fun x => ?_) |>.trans (congrArg (_ ≫ ·) (Category.id_comp _))
        change _ = _ ≫ 𝟙 _ ≫ (iso g).hom.app _ ≫ (iso f).hom.app _
        erw [Category.id_comp]
        rw [Functor.whiskerRight_app, ← cancel_epi ((app l).functor.map
          ((squareIso β (f ≫ g)).hom.app x)), ← cancel_mono ((q i).hom.app x)]
        refine (Category.assoc _ _ _).trans ((hiso (f ≫ g) x).trans ?_)
        simp only [Category.assoc]
        erw [← Functor.map_comp_assoc, squareIso_comp β f g x, Functor.map_comp, Functor.map_comp]
        simp only [Category.assoc]
        erw [(iso g).hom.naturality_assoc ((squareIso β f).hom.app x)]
        erw [hiso f x, reassoc_of% (hiso g ((push G f).obj x))]
        rw [natIso_comp s f g x]
        exact ((q l).hom.naturality_assoc ((pushComp G f g).hom.app x) _).symm)
    refine ⟨τ, ⟨coconeIsoOfComponents (σ := β ≫ τ) (τ := s) q fun {i j} f x => ?_⟩⟩
    rw [natIso_precomp]
    erw [natIso_mkCocone]
    exact (hiso f x).symm.trans (Category.assoc _ _ _).symm⟩
  exact Functor.IsEquivalence.mk

include hβ in
/-- A bicolimit of a diagram is one of every diagram to which it maps by equivalences. -/
theorem exists_isBicolimit_of_equivalence {D : PresentableLinearCategory.{w, w, w + 1} k}
    {σ : G ⟶ constPseudofunctor _ D} (hσ : IsBicolimit σ) :
    ∃ τ : F ⟶ constPseudofunctor _ D, IsBicolimit τ ∧ Nonempty (β ≫ τ ≅ σ) := by
  have := fun E => isEquivalence_precompCocone β hβ E
  let τ := (precompCocone β D).objPreimage σ
  let e : β ≫ τ ≅ σ := (precompCocone β D).objObjPreimageIso σ
  refine ⟨τ, fun E => ?_, ⟨e⟩⟩
  have := hσ E
  have i : coconePostcomp τ E ⋙ precompCocone β E ≅ coconePostcomp σ E :=
    NatIso.ofComponents (fun Φ => (α_ β τ (constPseudofunctorMap Φ)).symm ≪≫
      whiskerRightIso e (constPseudofunctorMap Φ)) fun {Φ Ψ} η => by
        change β ◁ (τ ◁ constPseudofunctorMap₂ η) ≫ (α_ _ _ _).inv ≫ _ =
          ((α_ _ _ _).inv ≫ _) ≫ σ ◁ constPseudofunctorMap₂ η
        rw [associator_inv_naturality_right_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (whisker_exchange _ _)
  have : (coconePostcomp τ E ⋙ precompCocone β E).IsEquivalence :=
    Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right _ (precompCocone β E)

end FactorizationHomology.Bridge

end

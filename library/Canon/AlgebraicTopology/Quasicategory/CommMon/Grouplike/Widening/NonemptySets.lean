import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Category.ULift


universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

noncomputable section

namespace GrouplikeWidening


abbrev desc (C : Type u) [SmallCategory C] : hoFunctor.obj (nerve C) ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))

def legOf {C : Type u} [SmallCategory C] (x y : (nerve C) _⦋0⦌) (f : nerveEquiv x ⟶ nerveEquiv y) :
    (Truncated.HomotopyCategory.mk x : hoFunctor.obj (nerve C)) ⟶ Truncated.HomotopyCategory.mk y :=
  Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm f).toTruncated

lemma desc_legOf {C : Type u} [SmallCategory C] (x y : (nerve C) _⦋0⦌)
    (f : nerveEquiv x ⟶ nerveEquiv y) : (desc C).map (legOf x y f) = f :=
  (Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 _)
    (nerve.homEquiv.symm f).toTruncated).trans (nerve.homEquiv.apply_symm_apply f)

lemma desc_map_nerveMap {C J : Type u} [SmallCategory C] [SmallCategory J] (G : J ⥤ C) {a b : J}
    (g : a ⟶ b) : (desc C).map ((hoFunctor.map (nerveMap G)).toFunctor.map
      ((nerveToHomotopyCategory J).map g)) = G.map g :=
  (Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 _)
    ((nerve.edgeMk g).map (nerveMap G)).toTruncated).trans (nerve.homEquiv_edgeMk_map_nerveMap g G)

lemma exists_compStruct {C : Type u} [SmallCategory C] {x y z : (nerve C) _⦋0⦌}
    (e₁ : (nerve C).Edge x y) (e₂ : (nerve C).Edge y z) :
    ∃ e₃ : (nerve C).Edge x z, Nonempty (Edge.CompStruct e₁ e₂ e₃) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f₁, rfl⟩ := nerve.edgeMk_surjective e₁
  obtain ⟨f₂, rfl⟩ := nerve.edgeMk_surjective e₂
  exact ⟨_, (nerve.nonempty_compStruct_iff f₁ f₂ (f₁ ≫ f₂)).2 rfl⟩

section

open Truncated.HomotopyCategory SimplicialObject.Truncated

lemma eq_homMk_desc {C : Type u} [SmallCategory C]
    {a b : ((truncation 2).obj (nerve C)).HomotopyCategory} (f : a ⟶ b) :
    f = homMk (x₀ := a.as.as) (x₁ := b.as.as) (nerve.homEquiv.symm
      ((descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))).map f)).toTruncated := by
  have key {x y : ((truncation 2).obj (nerve C)) _⦋0⦌₂}
      (e : ((truncation 2).obj (nerve C)).Edge x y) :
      homMk e = homMk (x₀ := x) (x₁ := y) (nerve.homEquiv.symm
        ((descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))).map (homMk e))).toTruncated := by
    rw [descOfTruncation_map_homMk]
    exact congrArg homMk (nerve.homEquiv.symm_apply_apply (Edge.ofTruncated (e.map (𝟙 _)))).symm
  have hf : (morphismPropertyHomMk ((truncation 2).obj (nerve C))).multiplicativeClosure f := by
    rw [multiplicativeClosure_morphismPropertyHomMk]
    trivial
  induction hf with
  | of f hf =>
    obtain ⟨⟨x, y, e⟩⟩ := hf
    exact key e
  | id a =>
    obtain ⟨x, rfl⟩ := mk_surjective a
    rw [← homMk_id]
    exact key _
  | comp_of f g hf hg ih =>
    obtain ⟨⟨x, y, e₂⟩⟩ := hg
    obtain ⟨e₃, ⟨h⟩⟩ := exists_compStruct (nerve.homEquiv.symm
      ((descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))).map f)) (Edge.ofTruncated e₂)
    have hc : f ≫ homMk e₂ = homMk e₃.toTruncated :=
      (congrArg (· ≫ homMk e₂) ih).trans (homMk_comp_homMk h.toTruncated)
    rw [hc]
    exact key _

lemma desc_faithful (C : Type u) [SmallCategory C] : (desc C).Faithful where
  map_injective {_ _} {f g} h := (eq_homMk_desc f).trans
    ((congrArg (fun k => homMk (nerve.homEquiv.symm k).toTruncated) h).trans (eq_homMk_desc g).symm)

end

lemma desc_full (C : Type u) [SmallCategory C] : (desc C).Full where
  map_surjective {a b} g := ⟨legOf a.as.as b.as.as g, desc_legOf _ _ g⟩


section ProductCone

variable {C : Type u} [SmallCategory C] (K : SSet.{u})

def adjL : tensorLeft K ⋙ hoFunctor ⊣ nerveFunctor ⋙ ihom K :=
  (ihom.adjunction K).comp nerveAdjunction

def adjR : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K))

def expIso : nerveFunctor ⋙ ihom K ≅ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  conjugateIsoEquiv (adjL K) (adjR K)
    (CartesianMonoidalCategory.prodComparisonNatIso hoFunctor K).symm

lemma homEquiv_symm_conjugate {A B : Type*} [Category A] [Category B] {L₁ L₂ : A ⥤ B}
    {R₁ R₂ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) {a : A} {b : B}
    (f : a ⟶ R₁.obj b) :
    (adj₂.homEquiv _ _).symm (f ≫ (conjugateEquiv adj₁ adj₂ α).app b) =
      α.app a ≫ (adj₁.homEquiv _ _).symm f := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    conjugateEquiv_counit, ← Category.assoc, ← Category.assoc, α.naturality]

lemma key : ((ihom.adjunction (hoFunctor.obj K)).homEquiv _ _).symm
    ((nerveAdjunction.homEquiv _ _).symm
      (curry (snd K (nerve C)) ≫ (expIso K).hom.app (Cat.of C))) =
        snd _ _ ≫ nerveAdjunction.counit.app (Cat.of C) := by
  have h1 := homEquiv_symm_conjugate (adjL K) (adjR K)
    (CartesianMonoidalCategory.prodComparisonNatIso hoFunctor K).inv (a := nerve C)
    (b := Cat.of C) (curry (snd K (nerve C)))
  simp only [adjR, adjL, Adjunction.comp_homEquiv, Equiv.symm_trans_apply] at h1
  refine h1.trans ?_
  erw [curry, Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  rw [CartesianMonoidalCategory.prodComparisonNatIso_inv, NatIso.isIso_inv_app]
  exact inv_prodComparison_map_snd_assoc hoFunctor K (nerve C) _

abbrev psi : hoFunctor.obj ((ihom K).obj (nerve C)) ⥤ (hoFunctor.obj K ⥤ C) :=
  (hoFunctor.map ((expIso K).hom.app (Cat.of C))).toFunctor ⋙
    (nerveAdjunction.counit.app ((ihom (hoFunctor.obj K)).obj (Cat.of C))).toFunctor

abbrev gfun : hoFunctor.obj (nerve C) ⟶ (ihom (hoFunctor.obj K)).obj (Cat.of C) :=
  (ihom.adjunction (hoFunctor.obj K)).homEquiv (hoFunctor.obj (nerve C)) (Cat.of C)
    (snd (hoFunctor.obj K) (hoFunctor.obj (nerve C)) ≫ nerveAdjunction.counit.app (Cat.of C))

lemma comp_psi : (hoFunctor.map (curry (snd K (nerve C)))).toFunctor ⋙ psi K =
    (gfun (C := C) K).toFunctor := by
  have h := congrArg ((ihom.adjunction (hoFunctor.obj K)).homEquiv _ _) (key (C := C) K)
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_counit] at h
  have e : hoFunctor.map (curry (snd K (nerve C)) ≫ (expIso K).hom.app (Cat.of C)) =
      hoFunctor.map (curry (snd K (nerve C))) ≫ hoFunctor.map ((expIso K).hom.app (Cat.of C)) :=
    hoFunctor.map_comp _ _
  rw [e] at h
  exact congrArg Cat.Hom.toFunctor h

def evalIso (k : hoFunctor.obj K) :
    (gfun (C := C) K).toFunctor ⋙ (evaluation _ _).obj k ≅
      (nerveAdjunction.counit.app (Cat.of C)).toFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b f
    erw [Category.comp_id, Category.id_comp]
    rfl)

theorem isProductCone_of_isLimit {ι : Type} {D : Discrete ι ⥤ hoFunctor.obj (nerve C)}
    {c : Cone D} (hc : IsLimit c) : IsProductCone c := fun K => by
  let e : hoFunctor.obj ((ihom K).obj (nerve C)) ≌ (hoFunctor.obj K ⥤ C) :=
    (Cat.equivOfIso (hoFunctor.mapIso ((expIso K).app (Cat.of C)))).trans
      (Cat.equivOfIso (asIso (nerveAdjunction.counit.app ((ihom (hoFunctor.obj K)).obj
        (Cat.of C)))))
  let e' := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of C)))
  refine ⟨isLimitOfReflects e.functor ?_⟩
  have hp : PreservesLimit D e'.functor := by
    have : PreservesLimitsOfSize.{0, 0} e'.functor :=
      e'.symm.toAdjunction.rightAdjoint_preservesLimits
    exact (this.preservesLimitsOfShape (J := Discrete ι)).preservesLimit (K := D)
  have hε : IsLimit (e'.functor.mapCone c) := (hp.preserves hc).some
  refine evaluationJointlyReflectsLimits _ fun k => ?_
  exact IsLimit.mapConeEquiv ((evalIso K k).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (comp_psi K).symm) _) hε

end ProductCone


abbrev Set₁ : Type 1 := ULiftHom.{1} Type

lemma app_eq {X Y : Set₁} {f g : X ⟶ Y} (h : f = g) (x : ULiftHom.objDown X) :
    f.down x = g.down x := by
  rw [h]

def isLimitFan {ι : Type} {P : Set₁} {A : ι → Set₁} (π : ∀ i, P ⟶ A i)
    (h : Function.Bijective fun (x : ULiftHom.objDown P) i => (π i).down x) :
    IsLimit (Fan.mk P π) :=
  Fan.IsLimit.mk _
    (fun s => ULift.up (TypeCat.ofHom fun t => (Equiv.ofBijective _ h).symm
      fun i => (s.proj i).down t))
    (fun s i => by
      apply ULift.ext; apply ConcreteCategory.hom_ext; intro t
      exact congrFun ((Equiv.ofBijective _ h).apply_symm_apply fun i => (s.proj i).down t) i)
    (fun s m hm => by
      apply ULift.ext; apply ConcreteCategory.hom_ext; intro t
      refine (Equiv.ofBijective _ h).injective ?_
      refine funext fun i => ?_
      refine (app_eq (hm i) t).trans ?_
      exact (congrFun ((Equiv.ofBijective _ h).apply_symm_apply fun i => (s.proj i).down t) i).symm)

def isLimitBinaryFan {P A B : Set₁} (f : P ⟶ A) (g : P ⟶ B)
    (h : Function.Bijective fun (x : ULiftHom.objDown P) => (f.down x, g.down x)) :
    IsLimit (BinaryFan.mk f g) :=
  BinaryFan.IsLimit.mk _
    (fun a b => ULift.up (TypeCat.ofHom fun t => (Equiv.ofBijective _ h).symm (a.down t, b.down t)))
    (fun a b => by
      apply ULift.ext; apply ConcreteCategory.hom_ext; intro t
      exact congrArg Prod.fst ((Equiv.ofBijective _ h).apply_symm_apply (a.down t, b.down t)))
    (fun a b => by
      apply ULift.ext; apply ConcreteCategory.hom_ext; intro t
      exact congrArg Prod.snd ((Equiv.ofBijective _ h).apply_symm_apply (a.down t, b.down t)))
    (fun a b m h₁ h₂ => by
      apply ULift.ext; apply ConcreteCategory.hom_ext; intro t
      refine (Equiv.ofBijective _ h).injective ?_
      have e := (Equiv.ofBijective _ h).apply_symm_apply (a.down t, b.down t)
      refine Eq.trans ?_ e.symm
      exact Prod.ext (app_eq h₁ t) (app_eq h₂ t))


def nonemptyType : ObjectProperty Set₁ := fun A => Nonempty (ULiftHom.objDown A)

abbrev NE : Type 1 := nonemptyType.FullSubcategory

abbrev back : hoFunctor.obj (nerve NE) ⥤ Set₁ := desc NE ⋙ nonemptyType.ι

theorem not_exists_isInitial : ¬ ∃ i : hoFunctor.obj (nerve NE), Nonempty (IsInitial i) := by
  rintro ⟨i, ⟨hi⟩⟩
  let b : (nerve NE) _⦋0⦌ :=
    nerveEquiv.symm (⟨ULiftHom.objUp Bool, ⟨true⟩⟩ : NE)
  let f₁ : nerveEquiv i.as.as ⟶ nerveEquiv b :=
    ObjectProperty.homMk (ULift.up (TypeCat.ofHom fun _ => true))
  let f₂ : nerveEquiv i.as.as ⟶ nerveEquiv b :=
    ObjectProperty.homMk (ULift.up (TypeCat.ofHom fun _ => false))
  have h : legOf i.as.as b f₁ = legOf i.as.as b f₂ := hi.hom_ext _ _
  have e : f₁ = f₂ := (desc_legOf i.as.as b f₁).symm.trans
    ((congrArg (desc NE).map h).trans (desc_legOf i.as.as b f₂))
  obtain ⟨x⟩ := (nerveEquiv i.as.as).property
  have t : true = false := app_eq (congrArg (fun k => k.hom) e) x
  exact absurd t (by decide)


variable (G : Type) [Group G]

def nerveBG : AsSmall.{1} SimplexCategoryᵒᵖ ⥤ Set₁ :=
  AsSmall.down ⋙ (show SimplexCategoryᵒᵖ ⥤ Type from nerve (SingleObj G)) ⋙
    (ULiftHom.up : Type ⥤ Set₁)

def nerveBGNE : AsSmall.{1} SimplexCategoryᵒᵖ ⥤ NE :=
  nonemptyType.lift (nerveBG G) fun _ => ⟨(Functor.const _).obj (SingleObj.star G)⟩

lemma back_map_simplicialDiagram {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b) :
    back.map ((simplicialDiagram (nerveMap (nerveBGNE G))).map g) =
      (nerveBG G).map (AsSmall.up.map g) :=
  congrArg (fun k => k.hom) (desc_map_nerveMap (nerveBGNE G) (AsSmall.up.map g))

variable {G}

def arrowAt {n : ℕ} (x : ComposableArrows (SingleObj G) n) (i : Fin n) : G :=
  x.map' i.1 (i.1 + 1) (by omega) (by omega)

lemma face_mkOfSucc {n : ℕ} (x : ComposableArrows (SingleObj G) n) (i : Fin n) :
    ((nerveBG G).map (AsSmall.up.map (SimplexCategory.mkOfSucc i).op)).down x =
      ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (arrowAt x i) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma ca_ext {n : ℕ} {x y : ComposableArrows (SingleObj G) n} (h : ∀ i, arrowAt x i = arrowAt y i) :
    x = y :=
  ComposableArrows.ext (fun _ => rfl) fun i hi => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h ⟨i, hi⟩

lemma segal_bijective (n : ℕ) : Function.Bijective fun
    (x : ULiftHom.objDown ((nerveBG G).obj (AsSmall.up.obj (op ⦋n⦌)))) (i : Fin n) =>
      ((nerveBG G).map (AsSmall.up.map (SimplexCategory.mkOfSucc i).op)).down x := by
  constructor
  · intro x y hxy
    refine ca_ext fun i => ?_
    have := congrArg (fun w : ComposableArrows (SingleObj G) 1 => w.map' 0 1) (congrFun hxy i)
    exact this
  · intro w
    refine ⟨ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star G)
      fun i => (w i).map' 0 1, funext fun i => ?_⟩
    refine (face_mkOfSucc _ i).trans (ComposableArrows.ext₁ rfl rfl ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have key := ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star G)
      (fun i : Fin n => (w i).map' 0 1) i.1 i.2
    simp [arrowAt] at key ⊢
    exact key

def equivOne : ComposableArrows (SingleObj G) 1 ≃ G where
  toFun w := w.map' 0 1
  invFun a := ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) a
  left_inv w := ComposableArrows.ext₁ rfl rfl (by simp)
  right_inv a := by simp

def equivTwo : ComposableArrows (SingleObj G) 2 ≃ G × G where
  toFun z := (z.map' 0 1, z.map' 1 2)
  invFun p := ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star G) ![p.1, p.2]
  left_inv z := ca_ext fun i => by
    have key := ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star G)
      (![z.map' 0 1, z.map' 1 2] : Fin 2 → G) i.1 i.2
    fin_cases i <;> simpa [arrowAt] using key
  right_inv p := by
    have k₀ := ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star G)
      (![p.1, p.2] : Fin 2 → G) 0 (by omega)
    have k₁ := ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star G)
      (![p.1, p.2] : Fin 2 → G) 1 (by omega)
    exact Prod.ext (by simpa using k₀) (by simpa using k₁)

lemma bijective_of_equivTwo {F : ComposableArrows (SingleObj G) 2 →
      ComposableArrows (SingleObj G) 1 × ComposableArrows (SingleObj G) 1}
    (φ : G × G → G × G) (hφ : Function.Bijective φ)
    (hF : ∀ z, (equivOne (F z).1, equivOne (F z).2) = φ (equivTwo z)) : Function.Bijective F := by
  have : F = (equivOne.prodCongr equivOne).symm ∘ φ ∘ equivTwo := by
    funext z
    refine (equivOne.prodCongr equivOne).injective ?_
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    exact hF z
  rw [this]
  exact (Equiv.bijective _).comp (hφ.comp (Equiv.bijective _))

lemma face₂ (z : ComposableArrows (SingleObj G) 2) :
    equivOne (((nerveBG G).map (AsSmall.up.map (SimplexCategory.δ (n := 1) 2).op)).down z) =
      (equivTwo z).1 := rfl

lemma face₀ (z : ComposableArrows (SingleObj G) 2) :
    equivOne (((nerveBG G).map (AsSmall.up.map (SimplexCategory.δ (n := 1) 0).op)).down z) =
      (equivTwo z).2 := rfl

lemma face₁ (z : ComposableArrows (SingleObj G) 2) :
    equivOne (((nerveBG G).map (AsSmall.up.map (SimplexCategory.δ (n := 1) 1).op)).down z) =
      (equivTwo z).2 * (equivTwo z).1 :=
  congrArg (fun f : SingleObj.star G ⟶ SingleObj.star G => f) (z.map'_comp 0 1 2)

lemma segalTwo_bijective : Function.Bijective fun
    (z : ULiftHom.objDown ((nerveBG G).obj (AsSmall.up.obj (op ⦋2⦌)))) =>
      (((nerveBG G).map (AsSmall.up.map (SimplexCategory.δ (n := 1) 2).op)).down z,
        ((nerveBG G).map (AsSmall.up.map (SimplexCategory.δ (n := 1) 0).op)).down z) :=
  bijective_of_equivTwo id Function.bijective_id fun z => Prod.ext (face₂ z) (face₀ z)

lemma shear₁_bijective : Function.Bijective fun
    (z : ULiftHom.objDown ((nerveBG G).obj (AsSmall.up.obj (op ⦋2⦌)))) =>
      (((nerveBG G).map (AsSmall.up.map (SimplexCategory.δ (n := 1) 2).op)).down z,
        ((nerveBG G).map (AsSmall.up.map (SimplexCategory.δ (n := 1) 1).op)).down z) :=
  bijective_of_equivTwo (fun p => (p.1, p.2 * p.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun p => (p.1, p.2 * p.1⁻¹),
      fun p => by simp, fun p => by simp⟩)
    fun z => Prod.ext (face₂ z) (face₁ z)


theorem isGrouplikeAgainst_of_isLimit {X : SSet.{u}} (T : hoFunctor.obj X → Prop)
    (M : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ X)
    (h : IsLimit (BinaryFan.mk ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 2).op)
      ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 0).op)))
    (h' : IsLimit (BinaryFan.mk ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 2).op)
      ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 1).op))) :
    IsGrouplikeAgainst T M := by
  obtain ⟨s, hs₂, hs₀⟩ := BinaryFan.IsLimit.lift' h
    ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 2).op)
    ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 1).op)
  obtain ⟨t, ht₂, ht₁⟩ := BinaryFan.IsLimit.lift' h'
    ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 2).op)
    ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 0).op)
  have hts : t ≫ s = 𝟙 _ := BinaryFan.IsLimit.hom_ext h
    ((Category.assoc t s _).trans
      ((congrArg (t ≫ ·) hs₂).trans (ht₂.trans (Category.id_comp _).symm)))
    ((Category.assoc t s _).trans
      ((congrArg (t ≫ ·) hs₀).trans (ht₁.trans (Category.id_comp _).symm)))
  have hst : s ≫ t = 𝟙 _ := BinaryFan.IsLimit.hom_ext h'
    ((Category.assoc s t _).trans
      ((congrArg (s ≫ ·) ht₂).trans (hs₂.trans (Category.id_comp _).symm)))
    ((Category.assoc s t _).trans
      ((congrArg (s ≫ ·) ht₁).trans (hs₀.trans (Category.id_comp _).symm)))
  refine ⟨s, hs₂, hs₀, fun D _ => ⟨fun f f' hf => ?_, fun g => ⟨t ≫ g, ?_⟩⟩⟩
  · have hf' : s ≫ f = s ≫ f' := hf
    calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
      _ = (t ≫ s) ≫ f := (congrArg (· ≫ f) hts).symm
      _ = t ≫ (s ≫ f) := Category.assoc _ _ _
      _ = t ≫ (s ≫ f') := congrArg (t ≫ ·) hf'
      _ = (t ≫ s) ≫ f' := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ f' := congrArg (· ≫ f') hts
      _ = f' := Category.id_comp f'
  · exact (Category.assoc s t g).symm.trans ((congrArg (· ≫ g) hst).trans (Category.id_comp g))

variable (G)

theorem isSegalMonoid_nerveBGNE : IsSegalMonoid (nerveMap (nerveBGNE G)) := by
  have := desc_full NE
  have := desc_faithful NE
  intro n
  refine isProductCone_of_isLimit (isLimitOfReflects back
    ((isLimitMapConeFanMkEquiv (simplicialDiagram (nerveMap (nerveBGNE G)) ⋙ back) _ _).symm ?_))
  have h : (fun i : Fin n => (simplicialDiagram (nerveMap (nerveBGNE G)) ⋙ back).map
      (SimplexCategory.mkOfSucc i).op) =
        fun i => (nerveBG G).map (AsSmall.up.map (SimplexCategory.mkOfSucc i).op) :=
    funext fun i => back_map_simplicialDiagram G (SimplexCategory.mkOfSucc i).op
  rw [h]
  exact isLimitFan _ (segal_bijective n)

theorem isPiZeroGrouplike_nerveBGNE : IsPiZeroGrouplike (nerveMap (nerveBGNE G)) := by
  have := desc_full NE
  have := desc_faithful NE
  refine ⟨isSegalMonoid_nerveBGNE G, isGrouplikeAgainst_of_isLimit _ _
    (isLimitOfReflects back ((isLimitMapConeBinaryFanEquiv back _ _).symm ?_))
    (isLimitOfReflects back ((isLimitMapConeBinaryFanEquiv back _ _).symm ?_))⟩
  · rw [back_map_simplicialDiagram, back_map_simplicialDiagram]
    exact isLimitBinaryFan _ _ segalTwo_bijective
  · rw [back_map_simplicialDiagram, back_map_simplicialDiagram]
    exact isLimitBinaryFan _ _ shear₁_bijective


def nerveBInt : nerve (AsSmall.{1} SimplexCategoryᵒᵖ) ⟶ nerve NE :=
  nerveMap (nerveBGNE (Multiplicative ℤ))

theorem not_subsingleton_nerveBInt_one :
    ¬ Subsingleton (ULiftHom.objDown ((nerveBG (Multiplicative ℤ)).obj
      (AsSmall.up.obj (op ⦋1⦌)))) := by
  intro h
  have e := congrArg equivOne (h.elim (equivOne.symm (Multiplicative.ofAdd 1)) (equivOne.symm 1))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact absurd e (by decide)

theorem isPiZeroGrouplike_nerveBInt_and_not_exists_isInitial :
    IsPiZeroGrouplike nerveBInt ∧ ¬ ∃ i : hoFunctor.obj (nerve NE), Nonempty (IsInitial i) :=
  ⟨isPiZeroGrouplike_nerveBGNE (Multiplicative ℤ), not_exists_isInitial⟩

theorem isGrouplikeAgainst_nerveBInt_and_not_exists_isInitial :
    IsGrouplikeAgainst (fun D => ∀ d, HigherCat.IsHomotopicallyDiscrete
      (homSpace (nerve NE) d (hoFunctor.obj.equiv (nerve NE) D)))
        nerveBInt ∧
      ¬ ∃ i : hoFunctor.obj (nerve NE), Nonempty (IsInitial i) :=
  ⟨(isPiZeroGrouplike_nerveBGNE (Multiplicative ℤ)).2, not_exists_isInitial⟩

end GrouplikeWidening

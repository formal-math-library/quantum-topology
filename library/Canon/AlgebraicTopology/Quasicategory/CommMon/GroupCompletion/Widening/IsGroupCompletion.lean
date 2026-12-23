import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.WithTerminal.Basic


universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

noncomputable section

namespace IsGroupCompletionWidening


section Exp

variable (K : SSet.{u})

def leftIso : tensorLeft K ⋙ hoFunctor ≅ hoFunctor ⋙ tensorLeft (hoFunctor.obj K) :=
  NatIso.ofComponents (fun A => (Functor.Monoidal.μIso hoFunctor K A).symm) (fun {A B} g => by
    simp only [Functor.comp_map, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Functor.LaxMonoidal.μ_natural_right hoFunctor K g).symm)

def adj1 : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ nerveFunctor ⋙ ihom K :=
  ((ihom.adjunction K).comp nerveAdjunction).ofNatIsoLeft (leftIso K)

def adj2 : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K))

def expIso : nerveFunctor ⋙ ihom K ≅ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  Adjunction.rightAdjointUniq (adj1 K) (adj2 K)

theorem curry_snd_comp_expIso (D : Cat.{u, u}) :
    curry (snd K (nerveFunctor.obj D)) ≫ (expIso K).hom.app D =
      nerveFunctor.map (curry (snd (hoFunctor.obj K) D)) := by
  apply ((adj2 K).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, expIso]
  erw [Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (adj1 K) (adj2 K) D]
  rw [Adjunction.homEquiv_counit]
  simp only [adj1, adj2, leftIso, Adjunction.ofNatIsoLeft_counit, Adjunction.comp_counit_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.ofComponents_inv_app, Iso.symm_inv,
    Functor.comp_obj, Functor.comp_map]
  change hoFunctor.obj K ◁ hoFunctor.map (curry (snd K (nerveFunctor.obj D))) ≫
      Functor.LaxMonoidal.μ hoFunctor K _ ≫ hoFunctor.map ((ihom.ev K).app _) ≫
        nerveAdjunction.counit.app D =
    hoFunctor.obj K ◁ hoFunctor.map (nerveFunctor.map (curry (snd (hoFunctor.obj K) D))) ≫
      hoFunctor.obj K ◁ nerveAdjunction.counit.app _ ≫ (ihom.ev (hoFunctor.obj K)).app D
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc, ← uncurry_eq,
    uncurry_curry, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [nerveAdjunction.counit_naturality (curry (snd (hoFunctor.obj K) D))]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_curry]
  erw [Functor.Monoidal.μ_snd_assoc]
  exact (whiskerLeft_snd _ _).symm

end Exp

theorem isProductCone_nerve (D : Type u) [Category.{u} D] {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj (nerve D)} (c : Cone F) (hc : IsLimit c) :
    IsProductCone c := by
  intro K
  let E := (expIso K).app (Cat.of D)
  let e := hoFunctor.mapIso E ≪≫ asIso (nerveAdjunction.counit.app
    ((ihom (hoFunctor.obj K)).obj (Cat.of D)))
  let Ψ := e.hom.toFunctor
  have : Ψ.IsEquivalence := (Cat.equivOfIso e).isEquivalence_functor
  have h3 : hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D)))) ≫ e.hom =
      nerveAdjunction.counit.app (Cat.of D) ≫ curry (snd (hoFunctor.obj K) (Cat.of D)) := by
    have h := congrArg (fun f => hoFunctor.map f ≫ nerveAdjunction.counit.app
      ((ihom (hoFunctor.obj K)).obj (Cat.of D))) (curry_snd_comp_expIso K (Cat.of D))
    simp only [Functor.map_comp, Category.assoc] at h
    exact h.trans (nerveAdjunction.counit.naturality _)
  have key : (hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor ⋙ Ψ =
      (nerveAdjunction.counit.app (Cat.of D)).toFunctor ⋙
        (curry (snd (hoFunctor.obj K) (Cat.of D))).toFunctor :=
    congrArg Cat.Hom.toFunctor h3
  have pε : PreservesLimitsOfSize.{0, 0}
      (Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of D)))).functor :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} _
  have rΨ' : ReflectsLimitsOfSize.{u, u} Ψ := Functor.reflectsLimits_of_isEquivalence Ψ
  have rΨ : ReflectsLimitsOfSize.{0, 0} Ψ := reflectsLimitsOfSize_shrink.{0, u, 0, u} Ψ
  have hε : IsLimit ((nerveAdjunction.counit.app (Cat.of D)).toFunctor.mapCone c) :=
    ((pε.preservesLimitsOfShape (J := Discrete ι)).preservesLimit (K := F)).preserves hc |>.some
  have hP : IsLimit (((nerveAdjunction.counit.app (Cat.of D)).toFunctor ⋙
      (curry (snd (hoFunctor.obj K) (Cat.of D))).toFunctor).mapCone c) :=
    evaluationJointlyReflectsLimits _ fun k => hε
  rw [← key] at hP
  have hΨ : IsLimit (Ψ.mapCone
      ((hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor.mapCone c)) :=
    hP.ofIsoLimit (Functor.mapConeMapCone c).symm
  exact ((rΨ.reflectsLimitsOfShape (J := Discrete ι)).reflectsLimit
    (K := F ⋙ (hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))).toFunctor)).reflects hΨ


abbrev desc (C : Type u) [SmallCategory C] : hoFunctor.obj (nerve C) ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))

def legOf {C : Type u} [SmallCategory C] (x y : (nerve C) _⦋0⦌) (f : nerveEquiv x ⟶ nerveEquiv y) :
    (Truncated.HomotopyCategory.mk x : hoFunctor.obj (nerve C)) ⟶ Truncated.HomotopyCategory.mk y :=
  Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm f).toTruncated

lemma desc_legOf {C : Type u} [SmallCategory C] (x y : (nerve C) _⦋0⦌)
    (f : nerveEquiv x ⟶ nerveEquiv y) : (desc C).map (legOf x y f) = f :=
  (Truncated.HomotopyCategory.descOfTruncation_map_homMk (𝟙 _)
    (nerve.homEquiv.symm f).toTruncated).trans (nerve.homEquiv.apply_symm_apply f)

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

def isLimitOfIsTerminal {C J : Type*} [Category C] [Category J] {F : J ⥤ C} (c : Cone F)
    (hpt : IsTerminal c.pt) (hF : ∀ j, IsTerminal (F.obj j)) : IsLimit c where
  lift s := hpt.from s.pt
  fac _ j := (hF j).hom_ext _ _
  uniq _ _ _ := hpt.hom_ext _ _


abbrev TwoAndStar : Type := WithTerminal (Discrete Bool)

def constStar : nerve (AsSmall.{0} FinBasedSet.Skel) ⟶ nerve TwoAndStar :=
  nerveMap ((Functor.const (AsSmall.{0} FinBasedSet.Skel)).obj WithTerminal.star)

def isTerminalOfDescStar (o : hoFunctor.obj (nerve TwoAndStar))
    (ho : (desc TwoAndStar).obj o = WithTerminal.star) : IsTerminal o :=
  have := desc_full TwoAndStar
  have := desc_faithful TwoAndStar
  IsTerminal.isTerminalOfObj (desc TwoAndStar) o (ho ▸ WithTerminal.starTerminal)

def isTerminalSegalConstStar (k : FinBasedSet.Skel) : IsTerminal ((segalDiagram constStar).obj k) :=
  isTerminalOfDescStar _ rfl

theorem isSegalCommGroup_constStar : IsSegalCommGroup constStar :=
  ⟨fun n => isProductCone_nerve TwoAndStar _ (isLimitOfIsTerminal _
      (isTerminalSegalConstStar _) fun _ => isTerminalSegalConstStar _),
    ⟨isLimitOfIsTerminal _ (isTerminalSegalConstStar _)
      (by rintro ⟨_ | _⟩ <;> exact isTerminalSegalConstStar _)⟩⟩

def vertexOf {C D : SSet.{0}} (f : C ⟶ D) : ((ihom C).obj D) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst C Δ[0] ≫ f))

lemma homOfVertex_vertexOf {C D : SSet.{0}} (f : C ⟶ D) : homOfVertex (vertexOf f) = f := by
  simp only [homOfVertex, vertexOf, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]


theorem isGroupCompletion_id_constStar :
    IsGroupCompletion (Edge.id (vertexOf constStar)) := by
  have hG : IsSegalCommGroup (homOfVertex (vertexOf constStar)) := by
    rw [homOfVertex_vertexOf]
    exact isSegalCommGroup_constStar
  refine ⟨hG.1, hG, fun K H _ => ?_⟩
  simp only [Edge.map_id, Edge.toTruncated_id]
  convert Function.bijective_id using 1
  funext f
  exact (congrArg (· ≫ f) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp f)


abbrev emptySSet : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})

lemma isEmpty_emptySSet (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.obj n) :=
  ⟨fun x => by simpa using x.2⟩

def isTerminalIhomEmpty (Y : SSet.{0}) : IsTerminal ((ihom emptySSet).obj Y) :=
  IsTerminal.ofUniqueHom (fun _ => curry (fst _ _ ≫ Subcomplex.isInitialBot.to Y))
    fun T _ => uncurry_injective (by
      ext n x
      exact ((isEmpty_emptySSet n).false ((fst emptySSet T).app n x)).elim)

theorem nonempty_of_trivialFibration {H : SSet.{0}} (h : trivialFibrations (toUnit H)) :
    Nonempty (H _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to H)
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := h (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨SSet.yonedaEquiv sq.lift⟩

theorem exists_edge_of_homSpace {X : SSet.{0}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := SSet.yonedaEquiv.symm h
  have hm : const (SSet.yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (SSet.yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (SSet.yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

theorem not_isCocomplete_nerve {D : Type} [SmallCategory D]
    (hD : ∀ a : D, ∃ b : D, IsEmpty (a ⟶ b)) : ¬ IsCocomplete.{w} (nerve D) := fun h => by
  let p : emptySSet ⟶ nerve D := Subcomplex.isInitialBot.to _
  obtain ⟨c, hc⟩ := h emptySSet
    (fun n => ⟨⟨PEmpty, ⟨@Equiv.equivPEmpty _ (isEmpty_emptySSet n)⟩⟩⟩) p
  obtain ⟨b, hb⟩ := hD (nerveEquiv (coconeApex c))
  let w : (coconeSpace p) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift ((isTerminalIhomEmpty _).from Δ[0])
      (SSet.yonedaEquiv.symm (nerveEquiv.symm b))
      (CartesianMonoidalCategory.hom_ext _ _ ((isTerminalIhomEmpty _).hom_ext _ _)
        ((isTerminalIhomEmpty _).hom_ext _ _)))
  have hw : coconeApex w = nerveEquiv.symm b := by
    rw [coconeApex, ← yonedaEquiv_comp, pullback.lift_snd]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨h₀⟩ := nonempty_of_trivialFibration (hc w)
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_homSpace h₀
  let e' : (nerve D) _⦋1⦌ := (pullback.snd _ _ : coconeSpace p ⟶ nerve D).app _ e
  have h₁ : (nerve D).δ 1 e' = coconeApex c := by
    rw [← he₁, coconeApex, δ_naturality_apply]
  have h₂ : (nerve D).δ 0 e' = nerveEquiv.symm b := by
    rw [← hw, ← he₀, coconeApex, δ_naturality_apply]
  have f : nerveEquiv ((nerve D).δ 1 e') ⟶ nerveEquiv ((nerve D).δ 0 e') :=
    e'.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  rw [h₁, h₂, Equiv.apply_symm_apply] at f
  exact hb.false f

theorem twoAndStar_misses (a : TwoAndStar) : ∃ b : TwoAndStar, IsEmpty (a ⟶ b) := by
  cases a with
  | of x =>
    rcases x with ⟨_ | _⟩
    · exact ⟨WithTerminal.of ⟨true⟩, ⟨fun f => Bool.noConfusion
        (Discrete.eq_of_hom (X := (⟨false⟩ : Discrete Bool)) (Y := ⟨true⟩) f)⟩⟩
    · exact ⟨WithTerminal.of ⟨false⟩, ⟨fun f => Bool.noConfusion
        (Discrete.eq_of_hom (X := (⟨true⟩ : Discrete Bool)) (Y := ⟨false⟩) f)⟩⟩
  | star => exact ⟨WithTerminal.of ⟨false⟩, ⟨fun f => by cases f⟩⟩

theorem not_isPresentable_nerve_withTerminal : ¬ SSet.IsPresentable.{w} (nerve TwoAndStar) :=
  fun h => not_isCocomplete_nerve twoAndStar_misses h.2.1

end IsGroupCompletionWidening

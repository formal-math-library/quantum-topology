import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocalAcyclicity
import Canon.AlgebraicGeometry.Perfectoid.Diamond.Solid
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w t t' u v u₁ v₁ u₂ v₂ u₃ v₃

noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory

namespace CategoryTheory.Functor

open Limits.CategoricalPullback

/-- The identity isomorphisms `a ↦ (a, a, 𝟙_a)` of a category `𝒞`, as a functor to its category
of isomorphisms `𝟭 ⊡ 𝟭`: Mathlib's lift into the categorical pullback of the identity square.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def isoCatIdFunctor (𝒞 : Type u₂) [Category.{v₂} 𝒞] : 𝒞 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞) :=
  (CatCommSqOver.toFunctorToCategoricalPullback (𝟭 𝒞) (𝟭 𝒞) 𝒞).obj ⟨𝟭 𝒞, 𝟭 𝒞, Iso.refl _⟩

/-- Composition of isomorphisms: for `F₁, F₂ : 𝒲 ⥤ 𝟭 ⊡ 𝟭` such that the target of `F₁ w` is the
source of `F₂ w`, the functor `w ↦ F₂ w ∘ F₁ w` (source that of `F₁ w`, target that of `F₂ w`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def isoCatTrans {𝒲 : Type u₁} [Category.{v₁} 𝒲] {𝒞 : Type u₂} [Category.{v₂} 𝒞]
    (F₁ F₂ : 𝒲 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞)) (h : F₁ ⋙ π₂ _ _ = F₂ ⋙ π₁ _ _) :
    𝒲 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞) where
  obj w := ⟨(F₁.obj w).fst, (F₂.obj w).snd,
    (F₁.obj w).iso ≪≫ eqToIso (show (F₁.obj w).snd = (F₂.obj w).fst from Functor.congr_obj h w) ≪≫
      (F₂.obj w).iso⟩
  map φ := ⟨(F₁.map φ).fst, (F₂.map φ).snd, by
    have p (w : 𝒲) : (F₁.obj w).snd = (F₂.obj w).fst := Functor.congr_obj h w
    have e : (F₁.map φ).snd ≫ eqToHom (p _) = eqToHom (p _) ≫ (F₂.map φ).fst := by
      have e0 : (F₁.map φ).snd = eqToHom (p _) ≫ (F₂.map φ).fst ≫ eqToHom (p _).symm :=
        Functor.congr_hom h φ
      rw [e0]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have w₁ := (F₁.map φ).w
    have w₂ := (F₂.map φ).w
    simp only [Functor.id_map, Functor.id_obj] at w₁ w₂
    simp only [Functor.id_map, Functor.id_obj, Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [reassoc_of% w₁, reassoc_of% e, w₂]⟩
  map_id _ := by ext <;> simp only [id_obj, map_id, id_fst, id_snd]
  map_comp _ _ := by ext <;> simp only [id_obj, map_comp, comp_fst, comp_snd]

variable {C : Type u} [Category.{v} C]

/-- The identity isomorphisms `S → S.isosCat`, `a ↦ (a, a, 𝟙_a)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def isosCatIdNat (S : Cᵒᵖ ⥤ Cat.{v, v}) : S ⟶ S.isosCat where
  app T := (isoCatIdFunctor (S.obj T)).toCatHom
  naturality _ _ h := by
    have key {𝒞 𝒟 : Type v} [Category.{v} 𝒞] [Category.{v} 𝒟] (F : 𝒞 ⥤ 𝒟) :
        isoCatIdFunctor 𝒞 ⋙ isoCatMap F = F ⋙ isoCatIdFunctor 𝒟 := by
      have hfst {x y : (𝟭 𝒟) ⊡ (𝟭 𝒟)} (p : x = y) :
          (eqToHom p).fst = eqToHom (congrArg CategoricalPullback.fst p) := by
        subst p; rfl
      have hsnd {x y : (𝟭 𝒟) ⊡ (𝟭 𝒟)} (p : x = y) :
          (eqToHom p).snd = eqToHom (congrArg CategoricalPullback.snd p) := by
        subst p; rfl
      fapply Functor.ext
      · intro a
        change (⟨F.obj a, F.obj a, F.mapIso (Iso.refl a)⟩ : (𝟭 𝒟) ⊡ (𝟭 𝒟)) = ⟨_, _, Iso.refl _⟩
        rw [Functor.mapIso_refl]
        rfl
      · intro a b φ
        apply CategoricalPullback.hom_ext <;>
        · simp only [Functor.comp_map, comp_fst, comp_snd, hfst, hsnd]
          exact (by simp only [Category.comp_id, Category.id_comp, implies_true] :
            ∀ {A B : 𝒟} (k : A ⟶ B), k = 𝟙 A ≫ k ≫ 𝟙 B) _
    exact Cat.ext (key (S.map h).toFunctor).symm

/-- A map `g : Y → S` acts on isomorphisms: `Y.isosCat → S.isosCat`, `(a, b, φ) ↦ (g a, g b, g φ)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def isosCatMap {Y S : Cᵒᵖ ⥤ Cat.{v, v}} (g : Y ⟶ S) : Y.isosCat ⟶ S.isosCat where
  app T := (isoCatMap (g.app T).toFunctor).toCatHom
  naturality T T' h :=
    congrArg (fun F : Y.obj T ⟶ S.obj T' => (isoCatMap F.toFunctor).toCatHom) (g.naturality h)

/-- The composite `c₂ ∘ c₁ : W → S.isosCat` of two families of isomorphisms of `S` over `W`, the
target of `c₁` being the source of `c₂`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def isosCatTrans {W S : Cᵒᵖ ⥤ Cat.{v, v}} (c₁ c₂ : W ⟶ S.isosCat)
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) : W ⟶ S.isosCat :=
  have hT (T : Cᵒᵖ) : (c₁.app T).toFunctor ⋙ π₂ _ _ = (c₂.app T).toFunctor ⋙ π₁ _ _ := by
    have h' := congrArg (fun η => (η.app T).toFunctor) h
    simp only [isosCatEnds, prod.lift_snd, prod.lift_fst] at h'
    exact h'
  { app T := (isoCatTrans (c₁.app T).toFunctor (c₂.app T).toFunctor (hT T)).toCatHom
    naturality T T' f := by
      have ext' {𝒲 𝒟 : Type v} [Category.{v} 𝒲] [Category.{v} 𝒟]
          {H K : 𝒲 ⥤ (𝟭 𝒟) ⊡ (𝟭 𝒟)} (hobj : ∀ w, H.obj w = K.obj w)
          (h₁ : ∀ {a b} (φ : a ⟶ b), (H.map φ).fst = eqToHom (congrArg CategoricalPullback.fst
            (hobj a)) ≫ (K.map φ).fst ≫ eqToHom (congrArg CategoricalPullback.fst (hobj b)).symm)
          (h₂ : ∀ {a b} (φ : a ⟶ b), (H.map φ).snd = eqToHom (congrArg CategoricalPullback.snd
            (hobj a)) ≫ (K.map φ).snd ≫ eqToHom (congrArg CategoricalPullback.snd (hobj b)).symm) :
          H = K := by
        have hfst {x y : (𝟭 𝒟) ⊡ (𝟭 𝒟)} (p : x = y) :
            (eqToHom p).fst = eqToHom (congrArg CategoricalPullback.fst p) := by
          subst p; rfl
        have hsnd {x y : (𝟭 𝒟) ⊡ (𝟭 𝒟)} (p : x = y) :
            (eqToHom p).snd = eqToHom (congrArg CategoricalPullback.snd p) := by
          subst p; rfl
        refine Functor.ext hobj (fun a b φ => CategoricalPullback.hom_ext ?_ ?_)
        · rw [comp_fst, comp_fst, hfst, hfst]
          exact h₁ φ
        · rw [comp_snd, comp_snd, hsnd, hsnd]
          exact h₂ φ
      have post {𝒲 𝒞 𝒟 : Type v} [Category.{v} 𝒲] [Category.{v} 𝒞] [Category.{v} 𝒟]
          (F₁ F₂ : 𝒲 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞)) (h₁ : F₁ ⋙ π₂ _ _ = F₂ ⋙ π₁ _ _) (G : 𝒞 ⥤ 𝒟)
          (h₂ : (F₁ ⋙ isoCatMap G) ⋙ π₂ _ _ = (F₂ ⋙ isoCatMap G) ⋙ π₁ _ _) :
          isoCatTrans F₁ F₂ h₁ ⋙ isoCatMap G =
            isoCatTrans (F₁ ⋙ isoCatMap G) (F₂ ⋙ isoCatMap G) h₂ := by
        refine ext' (fun w => ?_) (fun φ => ?_) (fun φ => ?_)
        · refine congrArg (CategoricalPullback.mk _ _) (Iso.ext ?_)
          simp only [isoCatTrans, isoCatMap, Functor.comp_obj, Functor.mapIso_hom,
            Iso.trans_hom, eqToIso.hom, Functor.map_comp, eqToHom_map]
          rfl
        all_goals exact (by simp only [Category.comp_id, Category.id_comp, implies_true] :
          ∀ {A B : 𝒟} (k : A ⟶ B), k = 𝟙 A ≫ k ≫ 𝟙 B) _
      have cong {𝒲 𝒞 : Type v} [Category.{v} 𝒲] [Category.{v} 𝒞]
          {F₁ F₁' F₂ F₂' : 𝒲 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞)} (e₁ : F₁ = F₁') (e₂ : F₂ = F₂')
          (h₁ : F₁ ⋙ π₂ _ _ = F₂ ⋙ π₁ _ _) (h₂ : F₁' ⋙ π₂ _ _ = F₂' ⋙ π₁ _ _) :
          isoCatTrans F₁ F₂ h₁ = isoCatTrans F₁' F₂' h₂ := by
        subst e₁ e₂; rfl
      have h₁ : ((W.map f).toFunctor ⋙ (c₁.app T').toFunctor) ⋙ π₂ _ _ =
          ((W.map f).toFunctor ⋙ (c₂.app T').toFunctor) ⋙ π₁ (𝟭 (S.obj T')) (𝟭 (S.obj T')) :=
        congrArg ((W.map f).toFunctor ⋙ ·) (hT T')
      have h₂ : ((c₁.app T).toFunctor ⋙ isoCatMap (S.map f).toFunctor) ⋙ π₂ _ _ =
          ((c₂.app T).toFunctor ⋙ isoCatMap (S.map f).toFunctor) ⋙
            π₁ (𝟭 (S.obj T')) (𝟭 (S.obj T')) :=
        congrArg (· ⋙ (S.map f).toFunctor) (hT T)
      exact Cat.ext ((cong (congrArg Cat.Hom.toFunctor (c₁.naturality f))
        (congrArg Cat.Hom.toFunctor (c₂.naturality f)) h₁ h₂).trans
          (post _ _ (hT T) _ h₂).symm) }

/-- The map `W → X ×_S Y` given by `a : W → X`, `b : W → Y` and a family `c` of isomorphisms
`f ∘ a ≅ g ∘ b` (the universal property of the 2-fibre product).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def fiberProductLiftOfIso {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (g : Y ⟶ S) (a : W ⟶ X)
    (b : W ⟶ Y) (c : W ⟶ S.isosCat) (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)) :
    W ⟶ fiberProduct f g :=
  pullback.lift c (prod.lift a b) (by rw [hc]; apply prod.hom_ext <;> simp only [prod.lift_map])

/-- The diagonal `Δ : X → X ×_S X` of `f : X → S`, `x ↦ (x, x, 𝟙_{f x})`, for any base `S`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f,
nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
def fiberProductDiag {X S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) : X ⟶ fiberProduct f f :=
  fiberProductLiftOfIso f f (𝟙 X) (𝟙 X) (f ≫ isosCatIdNat S) (by
    have e : isosCatIdNat S ≫ S.isosCatEnds = prod.lift (𝟙 S) (𝟙 S) := by
      apply prod.hom_ext <;>
      · simp only [isosCatEnds, Category.assoc, prod.lift_fst, prod.lift_snd]
        rfl
    rw [Category.assoc, e, prod.comp_lift, Category.comp_id, Category.id_comp])

/-- The projection `π₁₃ : X ×_S Y ×_S Z → X ×_S Z`, the triple product taken as the 2-fibre
product `(X ×_S Y) ×_Y (Y ×_S Z)`: `((x, y, α : f x ≅ g y), (y', z, β : g y' ≅ h z), γ : y ≅ y')`
goes to `(x, z, β ∘ g γ ∘ α)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f,
nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
def fiberProductProj13 {X Y Z S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) :
    fiberProduct (fiberProductSnd f g) (fiberProductFst g h) ⟶ fiberProduct f h :=
  have pb_fst {X' Y' S' : Cᵒᵖ ⥤ Cat.{v, v}} (f' : X' ⟶ S') (g' : Y' ⟶ S') :
      pullback.fst S'.isosCatEnds (prod.map f' g') ≫ S'.isosCatEnds ≫ prod.fst =
        fiberProductFst f' g' ≫ f' := by
    rw [← Category.assoc, pullback.condition, Category.assoc, prod.map_fst, fiberProductFst,
      Category.assoc]
  have pb_snd {X' Y' S' : Cᵒᵖ ⥤ Cat.{v, v}} (f' : X' ⟶ S') (g' : Y' ⟶ S') :
      pullback.fst S'.isosCatEnds (prod.map f' g') ≫ S'.isosCatEnds ≫ prod.snd =
        fiberProductSnd f' g' ≫ g' := by
    rw [← Category.assoc, pullback.condition, Category.assoc, prod.map_snd, fiberProductSnd,
      Category.assoc]
  have tr_fst {W' : Cᵒᵖ ⥤ Cat.{v, v}} (c₁ c₂ : W' ⟶ S.isosCat) (e) :
      isosCatTrans c₁ c₂ e ≫ S.isosCatEnds ≫ prod.fst = c₁ ≫ S.isosCatEnds ≫ prod.fst := by
    simp only [isosCatEnds, prod.lift_fst]
    rfl
  have tr_snd {W' : Cᵒᵖ ⥤ Cat.{v, v}} (c₁ c₂ : W' ⟶ S.isosCat) (e) :
      isosCatTrans c₁ c₂ e ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.snd := by
    simp only [isosCatEnds, prod.lift_snd]
    rfl
  have map_fst : isosCatMap g ≫ S.isosCatEnds ≫ prod.fst = Y.isosCatEnds ≫ prod.fst ≫ g := by
    simp only [isosCatEnds, prod.lift_fst, prod.lift_fst_assoc]
    rfl
  have map_snd : isosCatMap g ≫ S.isosCatEnds ≫ prod.snd = Y.isosCatEnds ≫ prod.snd ≫ g := by
    simp only [isosCatEnds, prod.lift_snd, prod.lift_snd_assoc]
    rfl
  have h₁ : (fiberProductFst (fiberProductSnd f g) (fiberProductFst g h) ≫
      pullback.fst S.isosCatEnds (prod.map f g)) ≫ S.isosCatEnds ≫ prod.snd =
      (pullback.fst Y.isosCatEnds (prod.map (fiberProductSnd f g) (fiberProductFst g h)) ≫
        isosCatMap g) ≫ S.isosCatEnds ≫ prod.fst := by
    rw [Category.assoc, pb_snd, Category.assoc, map_fst, reassoc_of% pb_fst]
  have h₂ : isosCatTrans _ _ h₁ ≫ S.isosCatEnds ≫ prod.snd =
      (fiberProductSnd (fiberProductSnd f g) (fiberProductFst g h) ≫
        pullback.fst S.isosCatEnds (prod.map g h)) ≫
        S.isosCatEnds ≫ prod.fst := by
    rw [tr_snd, Category.assoc, map_snd, reassoc_of% pb_snd]
    exact congrArg (fiberProductSnd (fiberProductSnd f g) (fiberProductFst g h) ≫ ·)
      (pb_fst g h).symm
  fiberProductLiftOfIso f h (fiberProductFst _ _ ≫ fiberProductFst f g)
    (fiberProductSnd _ _ ≫ fiberProductSnd g h) (isosCatTrans _ _ h₂) (by
      apply prod.hom_ext
      · rw [prod.lift_fst, Category.assoc, tr_fst, tr_fst, Category.assoc, pb_fst,
          Category.assoc]
      · rw [prod.lift_snd, Category.assoc, tr_snd, Category.assoc, pb_snd, Category.assoc])

end CategoryTheory.Functor

namespace ComplementaryLemmas

open CategoryTheory.Functor (fiberProductFst fiberProductSnd fiberProductLiftOfIso)

variable {C : Type u} [Category.{v} C] {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- The square of `a : W → X`, `b : W → Y`, `f : X → S` and `g : Y → S` is 2-cartesian: for some
family `c` of isomorphisms `f ∘ a ≅ g ∘ b` the map `W → X ×_S Y` is an equivalence over every `T`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def IsTwoCartesian (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S) : Prop :=
  ∃ (c : W ⟶ S.isosCat) (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g)), ∀ T : Cᵒᵖ,
    ((fiberProductLiftOfIso f g a b c hc).app T).toFunctor.IsEquivalence

/-- The square of the 2-fibre product is 2-cartesian. -/
theorem isTwoCartesian_fiberProduct (f : X ⟶ S) (g : Y ⟶ S) :
    IsTwoCartesian (fiberProductFst f g) (fiberProductSnd f g) f g := by
  have hc : pullback.fst S.isosCatEnds (prod.map f g) ≫ S.isosCatEnds =
      prod.lift (fiberProductFst f g ≫ f) (fiberProductSnd f g ≫ g) := by
    rw [pullback.condition]
    apply prod.hom_ext <;>
      simp only [fiberProductFst, fiberProductSnd, Category.assoc, prod.map_fst, prod.map_snd,
        prod.lift_fst, prod.lift_snd]
  have e : fiberProductLiftOfIso f g _ _ _ hc = 𝟙 _ := by
    refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
      ((pullback.lift_snd _ _ _).trans ?_)
    apply prod.hom_ext <;>
      simp only [fiberProductFst, fiberProductSnd, prod.lift_fst, prod.lift_snd, Category.id_comp]
  refine ⟨_, hc, fun T => ?_⟩
  rw [e]
  exact inferInstanceAs (𝟭 _).IsEquivalence

end ComplementaryLemmas

namespace AlgebraicGeometry.Perfectoid.PerfdData

open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductDiag
  fiberProductProj13 fiberProductLiftOfIso)

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

namespace SheafTheory

variable [∀ X, MonoidalCategory (D X)] (T : P.SheafTheory sm D) {S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- The functor `D(X) → D(Y)`, `B ↦ π₂(A ⊗ π₁^*B)`, with kernel `A ∈ D(X ×_S Y)`, for a
pushforward `push` along `π₂ : X ×_S Y → Y` (`Rπ₂!` in `C_S`, `π₂♮` in `C_{S,■}`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def kernelFunctor {X Y : Over S} (push : D (fiberProduct X.hom Y.hom) ⥤ D Y.left)
    (A : D (fiberProduct X.hom Y.hom)) : D X.left ⥤ D Y.left :=
  T.pullback (fiberProductFst X.hom Y.hom) ⋙ tensorLeft A ⋙ push

/-- Convolution of kernels `(A, B) ↦ A ⋆ B = π₁₃(π₁₂^*A ⊗ π₂₃^*B)`, for a pushforward `push` along
`π₁₃` (`Rπ₁₃!` in `C_S`, `π₁₃♮` in `C_{S,■}`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def convolution {X Y Z : Over S}
    (push : D (fiberProduct (fiberProductSnd X.hom Y.hom) (fiberProductFst Y.hom Z.hom)) ⥤
      D (fiberProduct X.hom Z.hom)) :
    D (fiberProduct X.hom Y.hom) × D (fiberProduct Y.hom Z.hom) ⥤ D (fiberProduct X.hom Z.hom) :=
  (T.pullback (fiberProductFst _ _)).prod (T.pullback (fiberProductSnd _ _)) ⋙ tensor _ ⋙ push

end SheafTheory

variable [∀ X, MonoidalCategory (D X)]

/-- `f : X → S` is relatively `0`-truncated: on every `T`, `X(T) → S(T)` is faithful (its fibres
are discrete).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
def IsRelativelyZeroTruncated {X S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) : Prop :=
  ∀ T : Cᵒᵖ, (f.app T).toFunctor.Faithful

/-- The functors `Rf_!` behind the 2-categories `C_S`, for a class `IsCompactifiable` of maps `f`. In
the source these are the maps that are compactifiable, representable in locally spatial diamonds and
locally of finite `dim.trg`. This cannot be said here: the class is data, closed under what the
source's class is closed under.
`Rf_!` obeys composition, base change and the projection formula. It is the extension by zero for an
open immersion and `Rf_*` for a proper map. The isomorphisms are asked to exist, their coherence is
not recorded. So `C_S` (`comp`, `id`) is a 2-category only up to isomorphism of 1-morphisms.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
structure CompactifiableKernels (T : P.SheafTheory sm D) where
  /-- The maps `f` that have an `Rf_!`. -/
  IsCompactifiable : MorphismProperty (Cᵒᵖ ⥤ Cat.{v, v})
  /-- Compactifiable maps are relatively `0`-truncated. -/
  isRelativelyZeroTruncated {X Y : Cᵒᵖ ⥤ Cat.{v, v}} {f : X ⟶ Y} :
    IsCompactifiable f → IsRelativelyZeroTruncated f
  isCompactifiable_id (X : Cᵒᵖ ⥤ Cat.{v, v}) : IsCompactifiable (𝟙 X)
  isCompactifiable_comp {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} {f : X ⟶ Y} {g : Y ⟶ Z} :
    IsCompactifiable f → IsCompactifiable g → IsCompactifiable (f ≫ g)
  /-- If `g ∘ f` and `g` are compactifiable, so is `f`. -/
  isCompactifiable_of_comp {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} {f : X ⟶ Y} {g : Y ⟶ Z} :
    IsCompactifiable (f ≫ g) → IsCompactifiable g → IsCompactifiable f
  /-- Base changes of compactifiable maps are compactifiable. -/
  isCompactifiable_of_isTwoCartesian {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} : ComplementaryLemmas.IsTwoCartesian a b f g →
      (IsCompactifiable f → IsCompactifiable b) ∧ (IsCompactifiable g → IsCompactifiable a)
  /-- Open immersions are compactifiable. -/
  isCompactifiable_of_isOpen {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) :
    P.IsOpenSubfunctor U → IsCompactifiable (Functor.whiskerRight U.ι typeToCat)
  /-- The compactly supported pushforward `Rf_!`. -/
  lowerShriek {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) : IsCompactifiable f → (D X ⥤ D Y)
  /-- `R(𝟙)_! ≅ id`. -/
  nonempty_lowerShriek_id (X : Cᵒᵖ ⥤ Cat.{v, v}) :
    Nonempty (lowerShriek (𝟙 X) (isCompactifiable_id X) ≅ 𝟭 (D X))
  /-- `R(g ∘ f)_! ≅ Rg_! Rf_!`. -/
  nonempty_lowerShriek_comp {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsCompactifiable f) (hg : IsCompactifiable g) : Nonempty
      (lowerShriek (f ≫ g) (isCompactifiable_comp hf hg) ≅ lowerShriek f hf ⋙ lowerShriek g hg)
  /-- Base change: `g^* Rf_! ≅ Rb_! a^*` for a 2-cartesian square. -/
  nonempty_baseChange {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : ComplementaryLemmas.IsTwoCartesian a b f g) (hf : IsCompactifiable f) : Nonempty
      (lowerShriek f hf ⋙ T.pullback g ≅
        T.pullback a ⋙ lowerShriek b ((isCompactifiable_of_isTwoCartesian h).1 hf))
  /-- Pullbacks are monoidal. -/
  nonempty_pullback_monoidal {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) : Nonempty (T.pullback f).Monoidal
  /-- The projection formula `Rf_!(A ⊗ f^*B) ≅ Rf_!A ⊗ B`. -/
  nonempty_projection {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) (hf : IsCompactifiable f) : Nonempty
    ((𝟭 (D X)).prod (T.pullback f) ⋙ tensor (D X) ⋙ lowerShriek f hf ≅
      (lowerShriek f hf).prod (𝟭 (D Y)) ⋙ tensor (D Y))
  /-- The projection formula `Rf_!(f^*B ⊗ A) ≅ B ⊗ Rf_!A`. -/
  nonempty_projection' {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) (hf : IsCompactifiable f) : Nonempty
    ((T.pullback f).prod (𝟭 (D X)) ⋙ tensor (D X) ⋙ lowerShriek f hf ≅
      (𝟭 (D Y)).prod (lowerShriek f hf) ⋙ tensor (D Y))
  /-- `Rj_! ≅ j_!` for an open immersion `j`. -/
  nonempty_lowerShriek_open {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) (hU : P.IsOpenSubfunctor U) :
    Nonempty (lowerShriek (Functor.whiskerRight U.ι typeToCat) (isCompactifiable_of_isOpen U hU) ≅
      T.extZero U hU)
  /-- `Rp_! ≅ Rp_*` for a proper map `p` from a v-sheaf. -/
  nonempty_lowerShriek_proper {W : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (p : W ⋙ typeToCat ⟶ Y)
    (hp : IsCompactifiable p) : (∀ (T : C) (t : Y.obj (op T)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t)) →
        Nonempty (lowerShriek p hp ≅ T.pushforward p)
  /-- `RΔ_! ≅ RΔ_*` for the diagonal of a compactifiable map, a closed immersion. -/
  nonempty_lowerShriek_diag {X S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) (hf : IsCompactifiable f)
    (h : IsCompactifiable (fiberProductDiag f)) :
      Nonempty (lowerShriek (fiberProductDiag f) h ≅ T.pushforward (fiberProductDiag f))

namespace CompactifiableKernels

variable {T : P.SheafTheory sm D} (K : CompactifiableKernels T) {S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- The objects of `C_S`: the compactifiable maps `X → S`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def IsAdmissible (S : Cᵒᵖ ⥤ Cat.{v, v}) : ObjectProperty (Over S) :=
  fun X => K.IsCompactifiable X.hom

variable {K}

/-- The diagonal of a compactifiable map is compactifiable. -/
theorem isCompactifiable_diag {X : Cᵒᵖ ⥤ Cat.{v, v}} {f : X ⟶ S} (hf : K.IsCompactifiable f) :
    K.IsCompactifiable (fiberProductDiag f) := by
  refine K.isCompactifiable_of_comp (g := fiberProductFst f f) ?_
    ((K.isCompactifiable_of_isTwoCartesian (ComplementaryLemmas.isTwoCartesian_fiberProduct f f)).2 hf)
  rw [fiberProductDiag, fiberProductLiftOfIso, fiberProductFst, pullback.lift_snd_assoc,
    prod.lift_fst]
  exact K.isCompactifiable_id X

/-- The projection `π₁₃` of the triple product of compactifiable maps is compactifiable. -/
theorem isCompactifiable_proj13 {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} {f : X ⟶ S} {g : Y ⟶ S} {h : Z ⟶ S}
    (hg : K.IsCompactifiable g) (hh : K.IsCompactifiable h) :
    K.IsCompactifiable (fiberProductProj13 f g h) := by
  have fst {X' Y' S' : Cᵒᵖ ⥤ Cat.{v, v}} (f' : X' ⟶ S') {g' : Y' ⟶ S'}
      (hg' : K.IsCompactifiable g') : K.IsCompactifiable (fiberProductFst f' g') :=
    (K.isCompactifiable_of_isTwoCartesian (ComplementaryLemmas.isTwoCartesian_fiberProduct f' g')).2 hg'
  refine K.isCompactifiable_of_comp (g := fiberProductFst f h) ?_ (fst f hh)
  have e : fiberProductProj13 f g h ≫ fiberProductFst f h =
      fiberProductFst (fiberProductSnd f g) (fiberProductFst g h) ≫ fiberProductFst f g :=
    (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_fst _ _)
  rw [e]
  exact K.isCompactifiable_comp (fst _ (fst g hh)) (fst f hg)

variable (K)

/-- Composition in `C_S`, for objects `X`, `Y`, `Z` of `C_S`:
`(A, B) ↦ A ⋆ B = Rπ₁₃!(π₁₂^*A ⊗ π₂₃^*B)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def comp (X Y Z : (K.IsAdmissible S).FullSubcategory) :
    D (fiberProduct X.obj.hom Y.obj.hom) × D (fiberProduct Y.obj.hom Z.obj.hom) ⥤
      D (fiberProduct X.obj.hom Z.obj.hom) :=
  T.convolution (K.lowerShriek (fiberProductProj13 X.obj.hom Y.obj.hom Z.obj.hom)
    (isCompactifiable_proj13 Y.property Z.property))

/-- The identity 1-morphism of an object `X` of `C_S`: `RΔ_!Λ ∈ D(X ×_S X)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.2.3.3, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-compactifiable-maps-to-s-with-kernel-f. -/
def id (X : (K.IsAdmissible S).FullSubcategory) : D (fiberProduct X.obj.hom X.obj.hom) :=
  (K.lowerShriek (fiberProductDiag X.obj.hom) (isCompactifiable_diag X.property)).obj (𝟙_ _)

end CompactifiableKernels

/-- The 2-category `C_{S,■}`: objects the relatively `0`-truncated `X → S`,
`Fun(X, Y) = D_■(X ×_S Y, Λ)`, with `f_♮` (the left adjoint of `f^*`) for every map `f`.
Composition and identities (`comp`, `id`) are defined on the relatively `0`-truncated objects
only.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
structure SolidKernels (T : P.SheafTheory sm D) (S : Cᵒᵖ ⥤ Cat.{v, v}) : Type where
  isRightAdjoint {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) : (T.pullback f).IsRightAdjoint

namespace SolidKernels

variable {T : P.SheafTheory sm D} {S : Cᵒᵖ ⥤ Cat.{v, v}} (K : SolidKernels T S)

/-- Relative homology `f_♮ : D_■(X, Λ) → D_■(Y, Λ)`, the left adjoint of `f^*`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
noncomputable def natural {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) : D X ⥤ D Y :=
  haveI := K.isRightAdjoint f
  (T.pullback f).leftAdjoint

/-- Composition in `C_{S,■}`, for relatively `0`-truncated `X`, `Y`, `Z` over `S`:
`(A, B) ↦ A ⋆ B = p₁₃♮(p₁₂^*A ⊗ p₂₃^*B)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
noncomputable def comp
    (X Y Z : ObjectProperty.FullSubcategory fun X : Over S => IsRelativelyZeroTruncated X.hom) :
    D (fiberProduct X.obj.hom Y.obj.hom) × D (fiberProduct Y.obj.hom Z.obj.hom) ⥤
      D (fiberProduct X.obj.hom Z.obj.hom) :=
  T.convolution (K.natural (fiberProductProj13 X.obj.hom Y.obj.hom Z.obj.hom))

/-- The identity 1-morphism of a relatively `0`-truncated `X` in `C_{S,■}`:
`Δ_♮Λ ∈ D_■(X ×_S X, Λ)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.5, prose,
unnumbered.
Catalogue: nt-con-the-2-category-c-s-of-solid-sheaf-kernels. -/
noncomputable def id
    (X : ObjectProperty.FullSubcategory fun X : Over S => IsRelativelyZeroTruncated X.hom) :
    D (fiberProduct X.obj.hom X.obj.hom) :=
  (K.natural (fiberProductDiag X.obj.hom)).obj (𝟙_ _)

end SolidKernels

end AlgebraicGeometry.Perfectoid.PerfdData

namespace CategoryTheory.MonoidalClosed

variable {𝒞 : Type u₃} [Category.{v₃} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  [MonoidalClosed 𝒞]

/-- The lax monoidal structure map `A^∨ ⊗ B^∨ → (A ⊗ B)^∨` of the dual `A^∨ = RHom(A, Λ)`: the
curry of `(A ⊗ B) ⊗ (A^∨ ⊗ B^∨) ≅ (A ⊗ A^∨) ⊗ (B ⊗ B^∨) → Λ ⊗ Λ ≅ Λ` (evaluation twice).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.4.2, prose,
unnumbered (between Proposition VII.4.1 and Proposition VII.4.2).
Catalogue: nt-con-lax-symmetric-monoidal-structure-map-for-the-dual-a-a. -/
def dualDistrib (A B : 𝒞) :
    (ihom A).obj (𝟙_ 𝒞) ⊗ (ihom B).obj (𝟙_ 𝒞) ⟶ (ihom (A ⊗ B)).obj (𝟙_ 𝒞) :=
  MonoidalClosed.curry (tensorμ A B _ _ ≫
    ((ihom.ev A).app (𝟙_ 𝒞) ⊗ₘ (ihom.ev B).app (𝟙_ 𝒞)) ≫ (λ_ (𝟙_ 𝒞)).hom)

end CategoryTheory.MonoidalClosed

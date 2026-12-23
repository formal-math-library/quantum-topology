/-
The maps between products over a stack that make the identity kernels units.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Cartesian

/-!
# Units of the composition of kernels

The maps `X ×_S Z → X ×_S X ×_S Z` and `X ×_S Y → X ×_S Y ×_S Y` that double a coordinate are sections
of the projection `π₁₃` and base changes of the diagonals.
-/

universe v u v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite
open Limits.CategoricalPullback

namespace ComplementaryLemmas.TwoFiberProduct

section Composition

open CategoryTheory.Functor (isoCatTrans isoCatIdFunctor isosCatTrans isosCatIdNat isosCatEnds
  isosCat)

variable {𝒞 𝒲 : Type*} [Category* 𝒞] [Category* 𝒲]

theorem isoCatTrans_id_left (U : 𝒲 ⥤ 𝒞) (K : 𝒲 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞))
    (h : (U ⋙ isoCatIdFunctor 𝒞) ⋙ π₂ _ _ = K ⋙ π₁ _ _) :
    isoCatTrans (U ⋙ isoCatIdFunctor 𝒞) K h = K := by
  have key {x y z : 𝒞} (i : y ≅ z) (e : x = y) : HEq (Iso.refl x ≪≫ eqToIso e ≪≫ i) i := by
    subst e
    simp
  have e (w : 𝒲) : (isoCatTrans (U ⋙ isoCatIdFunctor 𝒞) K h).obj w = K.obj w :=
    eq_of_components (Functor.congr_obj h w) rfl (key _ _)
  exact Functor.hext e fun w w' m => heq_of_components (e w) (e w')
    (Functor.hcongr_hom h m) HEq.rfl

theorem isoCatTrans_id_right (U : 𝒲 ⥤ 𝒞) (K : 𝒲 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞))
    (h : K ⋙ π₂ _ _ = (U ⋙ isoCatIdFunctor 𝒞) ⋙ π₁ _ _) :
    isoCatTrans K (U ⋙ isoCatIdFunctor 𝒞) h = K := by
  have key {x y z : 𝒞} (i : x ≅ y) (e : y = z) : HEq (i ≪≫ eqToIso e ≪≫ Iso.refl z) i := by
    subst e
    simp
  have e (w : 𝒲) : (isoCatTrans K (U ⋙ isoCatIdFunctor 𝒞) h).obj w = K.obj w :=
    eq_of_components rfl (Functor.congr_obj h w).symm (key _ _)
  exact Functor.hext e fun w w' m => heq_of_components (e w) (e w')
    HEq.rfl (Functor.hcongr_hom h m).symm

variable {C : Type u} [Category.{v} C] {V W S : Cᵒᵖ ⥤ Cat.{v, v}}

theorem comp_isosCatTrans (s : V ⟶ W) (c₁ c₂ : W ⟶ S.isosCat)
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) :
    s ≫ isosCatTrans c₁ c₂ h = isosCatTrans (s ≫ c₁) (s ≫ c₂)
      (by rw [Category.assoc, Category.assoc, h]) :=
  rfl

theorem toFunctor_eq_of_ends {c₁ c₂ : W ⟶ S.isosCat}
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) (T : Cᵒᵖ) :
    (c₁.app T).toFunctor ⋙ π₂ _ _ = (c₂.app T).toFunctor ⋙ π₁ _ _ := by
  rw [isosCatEnds_fst, isosCatEnds_snd] at h
  exact congrArg (fun k => (k.app T).toFunctor) h

theorem isosCatTrans_of_eq_id_left {u : W ⟶ S} {c₁ c₂ : W ⟶ S.isosCat} (e : c₁ = u ≫ isosCatIdNat S)
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) :
    isosCatTrans c₁ c₂ h = c₂ := by
  subst e
  exact NatTrans.ext (funext fun T => Cat.Hom.ext (isoCatTrans_id_left _ _ (toFunctor_eq_of_ends h T)))

theorem isosCatTrans_of_eq_id_right {u : W ⟶ S} {c₁ c₂ : W ⟶ S.isosCat}
    (e : c₂ = u ≫ isosCatIdNat S)
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) :
    isosCatTrans c₁ c₂ h = c₁ := by
  subst e
  exact NatTrans.ext (funext fun T => Cat.Hom.ext (isoCatTrans_id_right _ _ (toFunctor_eq_of_ends h T)))

end Composition

section Units

open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductLiftOfIso
  fiberProductDiag fiberProductProj13 isosCatIdNat isosCatMap isosCatTrans)

variable {C : Type u} [Category.{v} C] {W X Y Z S : Cᵒᵖ ⥤ Cat.{v, v}}

theorem isosCatIdNat_ends (S : Cᵒᵖ ⥤ Cat.{v, v}) :
    isosCatIdNat S ≫ S.isosCatEnds = prod.lift (𝟙 S) (𝟙 S) := by
  apply prod.hom_ext
  · rw [Category.assoc, isosCatEnds_fst, prod.lift_fst]
    rfl
  · rw [Category.assoc, isosCatEnds_snd, prod.lift_snd]
    rfl

section Lift

variable (f : X ⟶ S) (g : Y ⟶ S) (a : W ⟶ X) (b : W ⟶ Y) (c : W ⟶ S.isosCat)
  (hc : c ≫ S.isosCatEnds = prod.lift (a ≫ f) (b ≫ g))

@[reassoc (attr := simp)]
theorem liftOfIso_fst : fiberProductLiftOfIso f g a b c hc ≫ fiberProductFst f g = a :=
  (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_fst _ _)

@[reassoc (attr := simp)]
theorem liftOfIso_snd : fiberProductLiftOfIso f g a b c hc ≫ fiberProductSnd f g = b :=
  (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_snd _ _)

@[reassoc (attr := simp)]
theorem liftOfIso_isoPart : fiberProductLiftOfIso f g a b c hc ≫ isoPart f g = c :=
  pullback.lift_fst _ _ _

end Lift

/-- Maps into a 2-fibre product are determined by their components. -/
theorem fiberProduct_hom_ext {f : X ⟶ S} {g : Y ⟶ S} {r r' : W ⟶ fiberProduct f g}
    (h : r ≫ isoPart f g = r' ≫ isoPart f g)
    (h₁ : r ≫ fiberProductFst f g = r' ≫ fiberProductFst f g)
    (h₂ : r ≫ fiberProductSnd f g = r' ≫ fiberProductSnd f g) : r = r' :=
  pullback.hom_ext h (prod.hom_ext
    ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)))

variable (f : X ⟶ S) (h : Z ⟶ S)

/-- The map `(x, z, α) ↦ ((x, x, 𝟙), (x, z, α), 𝟙)`. -/
noncomputable def unitLeft :
    fiberProduct f h ⟶ fiberProduct (fiberProductSnd f f) (fiberProductFst f h) :=
  fiberProductLiftOfIso _ _ (fiberProductFst f h ≫ fiberProductDiag f) (𝟙 _)
    (fiberProductFst f h ≫ isosCatIdNat X) (by
      rw [Category.assoc, isosCatIdNat_ends, prod.comp_lift, Category.comp_id, Category.id_comp,
        Category.assoc, fiberProductDiag, liftOfIso_snd, Category.comp_id])

theorem isosCatIdNat_map {X S : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ S) :
    isosCatIdNat X ≫ isosCatMap f = f ≫ isosCatIdNat S := by
  refine NatTrans.ext (funext fun T => Cat.Hom.ext ?_)
  have e (x : X.obj T) : ((isosCatIdNat X ≫ isosCatMap f).app T).toFunctor.obj x =
      ((f ≫ isosCatIdNat S).app T).toFunctor.obj x :=
    eq_of_components rfl rfl (heq_of_eq ((f.app T).toFunctor.mapIso_refl x))
  exact Functor.hext e fun x y m => heq_of_components (e x) (e y) HEq.rfl HEq.rfl

theorem proj13_fst (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) :
    fiberProductProj13 f g h ≫ fiberProductFst f h =
      fiberProductFst (fiberProductSnd f g) (fiberProductFst g h) ≫ fiberProductFst f g :=
  (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_fst _ _)

theorem proj13_snd (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) :
    fiberProductProj13 f g h ≫ fiberProductSnd f h =
      fiberProductSnd (fiberProductSnd f g) (fiberProductFst g h) ≫ fiberProductSnd g h :=
  (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_snd _ _)

theorem unitLeft_proj13 : unitLeft f h ≫ fiberProductProj13 f f h = 𝟙 _ := by
  refine fiberProduct_hom_ext ?_ ?_ ?_
  · have e₁ : unitLeft f h ≫ fiberProductFst (fiberProductSnd f f) (fiberProductFst f h) ≫
        pullback.fst S.isosCatEnds (prod.map f f) =
          (fiberProductFst f h ≫ f) ≫ isosCatIdNat S := by
      rw [unitLeft, liftOfIso_fst_assoc, Category.assoc, fiberProductDiag, liftOfIso_isoPart,
        Category.assoc]
    have e₂ : unitLeft f h ≫ pullback.fst X.isosCatEnds
        (prod.map (fiberProductSnd f f) (fiberProductFst f h)) ≫ isosCatMap f =
          (fiberProductFst f h ≫ f) ≫ isosCatIdNat S := by
      rw [unitLeft, liftOfIso_isoPart_assoc, Category.assoc, isosCatIdNat_map, Category.assoc]
    have e₃ : unitLeft f h ≫ fiberProductSnd (fiberProductSnd f f) (fiberProductFst f h) ≫
        pullback.fst S.isosCatEnds (prod.map f h) = isoPart f h := by
      rw [unitLeft, liftOfIso_snd_assoc, Category.id_comp]
    rw [Category.id_comp, Category.assoc, fiberProductProj13, liftOfIso_isoPart, comp_isosCatTrans]
    refine (isosCatTrans_of_eq_id_left (u := fiberProductFst f h ≫ f) ?_ _).trans e₃
    rw [comp_isosCatTrans]
    exact (isosCatTrans_of_eq_id_left e₁ _).trans e₂
  · rw [Category.assoc, proj13_fst, unitLeft, liftOfIso_fst_assoc, Category.assoc, fiberProductDiag,
      liftOfIso_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, proj13_snd, unitLeft, liftOfIso_snd_assoc]

theorem isTwoCartesian_unitLeft : IsTwoCartesian (fiberProductFst f h) (unitLeft f h)
    (fiberProductDiag f) (fiberProductFst (fiberProductSnd f f) (fiberProductFst f h)) := by
  refine isTwoCartesian_fst _ _ _ _ _ ?_ (fun T => ?_) fun T => ?_
  · rw [unitLeft, liftOfIso_fst]
  · rw [fiberProductDiag, liftOfIso_snd]
    exact inferInstanceAs (𝟭 _).IsEquivalence
  · rw [unitLeft, liftOfIso_snd]
    exact inferInstanceAs (𝟭 _).IsEquivalence

variable (g : Y ⟶ S)

/-- The map `(x, y, α) ↦ ((x, y, α), (y, y, 𝟙), 𝟙)`. -/
noncomputable def unitRight :
    fiberProduct f g ⟶ fiberProduct (fiberProductSnd f g) (fiberProductFst g g) :=
  fiberProductLiftOfIso _ _ (𝟙 _) (fiberProductSnd f g ≫ fiberProductDiag g)
    (fiberProductSnd f g ≫ isosCatIdNat Y) (by
      rw [Category.assoc, isosCatIdNat_ends, prod.comp_lift, Category.comp_id, Category.id_comp,
        Category.assoc, fiberProductDiag, liftOfIso_fst, Category.comp_id])

theorem unitRight_proj13 : unitRight f g ≫ fiberProductProj13 f g g = 𝟙 _ := by
  refine fiberProduct_hom_ext ?_ ?_ ?_
  · have e₁ : unitRight f g ≫ fiberProductFst (fiberProductSnd f g) (fiberProductFst g g) ≫
        pullback.fst S.isosCatEnds (prod.map f g) = isoPart f g := by
      rw [unitRight, liftOfIso_fst_assoc, Category.id_comp]
    have e₂ : unitRight f g ≫ pullback.fst Y.isosCatEnds
        (prod.map (fiberProductSnd f g) (fiberProductFst g g)) ≫ isosCatMap g =
          (fiberProductSnd f g ≫ g) ≫ isosCatIdNat S := by
      rw [unitRight, liftOfIso_isoPart_assoc, Category.assoc, isosCatIdNat_map, Category.assoc]
    have e₃ : unitRight f g ≫ fiberProductSnd (fiberProductSnd f g) (fiberProductFst g g) ≫
        pullback.fst S.isosCatEnds (prod.map g g) =
          (fiberProductSnd f g ≫ g) ≫ isosCatIdNat S := by
      rw [unitRight, liftOfIso_snd_assoc, Category.assoc, fiberProductDiag, liftOfIso_isoPart,
        Category.assoc]
    rw [Category.id_comp, Category.assoc, fiberProductProj13, liftOfIso_isoPart, comp_isosCatTrans]
    refine (isosCatTrans_of_eq_id_right e₃ _).trans ?_
    rw [comp_isosCatTrans]
    exact (isosCatTrans_of_eq_id_right e₂ _).trans e₁
  · rw [Category.assoc, proj13_fst, unitRight, liftOfIso_fst_assoc]
  · rw [Category.assoc, proj13_snd, unitRight, liftOfIso_snd_assoc, Category.assoc,
      fiberProductDiag, liftOfIso_snd, Category.comp_id, Category.id_comp]

theorem isTwoCartesian_unitRight : IsTwoCartesian (fiberProductSnd f g) (unitRight f g)
    (fiberProductDiag g) (fiberProductSnd (fiberProductSnd f g) (fiberProductFst g g)) := by
  refine isTwoCartesian_snd _ _ _ _ _ ?_ (fun T => ?_) fun T => ?_
  · rw [unitRight, liftOfIso_snd]
  · rw [fiberProductDiag, liftOfIso_fst]
    exact inferInstanceAs (𝟭 _).IsEquivalence
  · rw [unitRight, liftOfIso_fst]
    exact inferInstanceAs (𝟭 _).IsEquivalence

end Units

end ComplementaryLemmas.TwoFiberProduct

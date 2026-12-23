/-
Composing kernels three times: the geometry.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Units

/-!
# Products of four stacks over a stack

The composition of kernels is associative because the two ways to omit the middle coordinates of
`X ×_S Y ×_S Z ×_S W` agree (`omitSecond_proj13`), and each is a base change of a projection of a
triple product.
-/

universe v u v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite
open Limits.CategoricalPullback
open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductLiftOfIso
  fiberProductProj13 isosCatMap isosCatTrans isoCatTrans isosCat isosCatEnds)

namespace ComplementaryLemmas.TwoFiberProduct

/-- A 2-pullback, with its functors replaced by equal ones. -/
theorem IsCatPullback.congr {𝒜 ℬ 𝒞 𝒲 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒲]
    {P P' : 𝒲 ⥤ 𝒜} {R R' : 𝒲 ⥤ 𝒞} {F F' : 𝒜 ⥤ ℬ} {G G' : 𝒞 ⥤ ℬ}
    {i : ∀ w, F.obj (P.obj w) ≅ G.obj (R.obj w)} (h : IsCatPullback P R F G i) (hP : P = P')
    (hR : R = R') (hF : F = F') (hG : G = G') (i' : ∀ w, F'.obj (P'.obj w) ≅ G'.obj (R'.obj w))
    (hi : ∀ w, i' w = eqToIso (by rw [hP, hF]) ≪≫ i w ≪≫ eqToIso (by rw [hR, hG])) :
    IsCatPullback P' R' F' G' i' := by
  subst hP hR hF hG
  have : i' = i := funext fun w => by
    rw [hi w]
    ext
    simp
  rw [this]
  exact h

section Trans

variable {𝒞 𝒲 : Type*} [Category* 𝒞] [Category* 𝒲]

theorem isoCatTrans_assoc (F₁ F₂ F₃ : 𝒲 ⥤ (𝟭 𝒞) ⊡ (𝟭 𝒞)) (h : F₁ ⋙ π₂ _ _ = F₂ ⋙ π₁ _ _)
    (h' : F₂ ⋙ π₂ _ _ = F₃ ⋙ π₁ _ _) :
    isoCatTrans (isoCatTrans F₁ F₂ h) F₃ h' = isoCatTrans F₁ (isoCatTrans F₂ F₃ h') h := by
  have e (w : 𝒲) : (isoCatTrans (isoCatTrans F₁ F₂ h) F₃ h').obj w =
      (isoCatTrans F₁ (isoCatTrans F₂ F₃ h') h).obj w :=
    eq_of_components rfl rfl (heq_of_eq (by
      ext
      simp [isoCatTrans]))
  exact Functor.hext e fun w w' m => heq_of_components (e w) (e w') HEq.rfl HEq.rfl

variable {C : Type u} [Category.{v} C] {W S : Cᵒᵖ ⥤ Cat.{v, v}}

theorem isosCatTrans_src {c₁ c₂ : W ⟶ S.isosCat}
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) :
    isosCatTrans c₁ c₂ h ≫ S.isosCatEnds ≫ prod.fst = c₁ ≫ S.isosCatEnds ≫ prod.fst := by
  rw [isosCatEnds_fst]
  rfl

theorem isosCatTrans_tgt {c₁ c₂ : W ⟶ S.isosCat}
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst) :
    isosCatTrans c₁ c₂ h ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.snd := by
  rw [isosCatEnds_snd]
  rfl

theorem isosCatTrans_assoc {c₁ c₂ c₃ : W ⟶ S.isosCat}
    (h : c₁ ≫ S.isosCatEnds ≫ prod.snd = c₂ ≫ S.isosCatEnds ≫ prod.fst)
    (h' : isosCatTrans c₁ c₂ h ≫ S.isosCatEnds ≫ prod.snd = c₃ ≫ S.isosCatEnds ≫ prod.fst) :
    isosCatTrans (isosCatTrans c₁ c₂ h) c₃ h' =
      isosCatTrans c₁ (isosCatTrans c₂ c₃ ((isosCatTrans_tgt h).symm.trans h'))
        (h.trans (isosCatTrans_src _).symm) :=
  NatTrans.ext (funext fun T => Cat.Hom.ext (isoCatTrans_assoc _ _ _ (toFunctor_eq_of_ends h T)
    (toFunctor_eq_of_ends ((isosCatTrans_tgt h).symm.trans h') T)))

end Trans

section Squares

variable {C : Type u} [Category.{v} C] {X Y S E : Cᵒᵖ ⥤ Cat.{v, v}}

/-- The isomorphism of a triple, by its ends. -/
theorem toTriples_iso (f : X ⟶ S) (g : Y ⟶ S) (T : Cᵒᵖ) (w : (fiberProduct f g).obj T) :
    ((toTriples f g T).obj w).iso =
      eqToIso (congrArg (fun k => (k.app T).toFunctor.obj w) (isoPart_src f g)).symm ≪≫
        (((isoPart f g).app T).toFunctor.obj w).iso ≪≫
          eqToIso (congrArg (fun k => (k.app T).toFunctor.obj w) (isoPart_tgt f g)) :=
  rfl

/-- Two descriptions of the isomorphism of a triple, which differ in the names of the ends. -/
theorem mapIso_eqToIso_trans {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (F : 𝒜 ⥤ ℬ) {a a' : 𝒜}
    {x y : (𝟭 ℬ) ⊡ (𝟭 ℬ)} {b t t' : ℬ} (h : x = y) (p₀ : a = a') (p₁ : F.obj a' = x.fst)
    (p₂ : x.snd = t) (q₀ : F.obj a = b) (q₁ : b = y.fst) (q₂ : y.snd = t') (q₃ : t' = t) :
    F.mapIso (eqToIso p₀) ≪≫ eqToIso p₁ ≪≫ x.iso ≪≫ eqToIso p₂ =
      eqToIso q₀ ≪≫ (eqToIso q₁ ≪≫ y.iso ≪≫ eqToIso q₂) ≪≫ eqToIso q₃ := by
  subst h p₀ p₂ q₀ q₂
  ext
  simp

/-- The 2-fibre product of `f ∘ δ` with `g` is the base change of `δ` along the 2-fibre product of
`f` with `g`, over every `T`. -/
theorem isCatPullback_baseChange (f : X ⟶ S) (g : Y ⟶ S) (δ : E ⟶ X) {m : E ⟶ S}
    (hm : δ ≫ f = m) (s : fiberProduct m g ⟶ fiberProduct f g)
    (h₁ : fiberProductFst m g ≫ δ = s ≫ fiberProductFst f g)
    (h₂ : s ≫ fiberProductSnd f g = fiberProductSnd m g) (h : s ≫ isoPart f g = isoPart m g)
    (T : Cᵒᵖ) : IsCatPullback ((fiberProductFst m g).app T).toFunctor (s.app T).toFunctor
      (δ.app T).toFunctor ((fiberProductFst f g).app T).toFunctor fun w =>
        eqToIso (congrArg (fun k => (k.app T).toFunctor.obj w) h₁) := by
  subst hm
  have nat {v v' : (fiberProduct (δ ≫ f) g).obj T} (m : v ⟶ v') := map_eqToHom
    (congrArg (fun k => (k.app T).toFunctor) h₁) m
    (congrArg (fun k => (k.app T).toFunctor.obj v) h₁)
    (congrArg (fun k => (k.app T).toFunctor.obj v') h₁)
  refine (isCatPullback_fiberProduct f g T).cancel ((isCatPullback_fiberProduct (δ ≫ f) g T).congr
    rfl (congrArg (fun k => (k.app T).toFunctor) h₂.symm) rfl rfl _ fun w => ?_) nat
  exact mapIso_eqToIso_trans (f.app T).toFunctor
    (x := ((isoPart f g).app T).toFunctor.obj ((s.app T).toFunctor.obj w))
    (y := ((isoPart (δ ≫ f) g).app T).toFunctor.obj w)
    (congrArg (fun k => (k.app T).toFunctor.obj w) h) _ _ _ _ _ _ _

/-- Two descriptions of the inverse of the isomorphism of a triple, which differ in the names of the
ends. -/
theorem mapIso_eqToIso_trans_symm {𝒜 𝒜' ℬ : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* ℬ]
    (F : 𝒜 ⥤ ℬ) (F' : 𝒜' ⥤ ℬ) {a a' : 𝒜} {b b' : 𝒜'} {x y : (𝟭 ℬ) ⊡ (𝟭 ℬ)} {t t' : ℬ} (h : x = y)
    (p₀ : a = a') (p₁ : t = x.fst) (p₂ : x.snd = F.obj a') (q₀ : b' = b) (q₁ : t' = y.fst)
    (q₂ : y.snd = F'.obj b') (r₀ : F.obj a = F'.obj b) (r₁ : t' = t) :
    F.mapIso (eqToIso p₀) ≪≫ (eqToIso p₁ ≪≫ x.iso ≪≫ eqToIso p₂).symm =
      eqToIso r₀ ≪≫ (F'.mapIso (eqToIso q₀).symm ≪≫ (eqToIso q₁ ≪≫ y.iso ≪≫ eqToIso q₂).symm) ≪≫
        eqToIso r₁ := by
  subst h p₀ p₁ q₀ r₁
  ext
  simp

variable {A B B' Q V : Cᵒᵖ ⥤ Cat.{v, v}}

/-- Let `V` be the 2-fibre product of `A` and `Q` over `S`, with `Q` over `B` and over `B'`. Then it is
the base change of `Q ⟶ B'` to the 2-fibre product of `A` and `B'`. -/
theorem isTwoCartesian_exchange (a : A ⟶ S) (b : B ⟶ S) (b' : B' ⟶ S) (c : Q ⟶ B) (r : Q ⟶ B')
    (e : r ≫ b' = c ≫ b) (p : V ⟶ fiberProduct a b) (q : V ⟶ Q)
    (hpq : p ≫ fiberProductSnd a b = q ≫ c)
    (H : ∀ T : Cᵒᵖ, IsCatPullback (p.app T).toFunctor (q.app T).toFunctor
      ((fiberProductSnd a b).app T).toFunctor (c.app T).toFunctor fun w =>
        eqToIso (congrArg (fun k => (k.app T).toFunctor.obj w) hpq))
    (s : V ⟶ fiberProduct a b') (h₁ : s ≫ fiberProductFst a b' = p ≫ fiberProductFst a b)
    (h₂ : q ≫ r = s ≫ fiberProductSnd a b') (h : s ≫ isoPart a b' = p ≫ isoPart a b) :
    IsTwoCartesian q s r (fiberProductSnd a b') := by
  refine isTwoCartesian_of_comm h₂ fun T => ?_
  have nat {v v' : V.obj T} (m : v ⟶ v') := map_eqToHom
    (congrArg (fun k => (k.app T).toFunctor) h₂) m
    (congrArg (fun k => (k.app T).toFunctor.obj v) h₂)
    (congrArg (fun k => (k.app T).toFunctor.obj v') h₂)
  refine (isCatPullback_fiberProduct a b' T).flip.cancel
    (((isCatPullback_fiberProduct a b T).flip.paste (H T).flip).congr rfl
      (congrArg (fun k => (k.app T).toFunctor) h₁.symm)
      (congrArg (fun k => (k.app T).toFunctor) e.symm) rfl _ fun w => ?_) nat
  exact mapIso_eqToIso_trans_symm (b'.app T).toFunctor (b.app T).toFunctor
    (x := ((isoPart a b').app T).toFunctor.obj ((s.app T).toFunctor.obj w))
    (y := ((isoPart a b).app T).toFunctor.obj ((p.app T).toFunctor.obj w))
    (congrArg (fun k => (k.app T).toFunctor.obj w) h) _ _ _ _ _ _ _ _

end Squares

section Quadruple

variable {C : Type u} [Category.{v} C] {X Y Z W S : Cᵒᵖ ⥤ Cat.{v, v}}

theorem isoPart_ends (f : X ⟶ S) (g : Y ⟶ S) : isoPart f g ≫ S.isosCatEnds =
    prod.lift (fiberProductFst f g ≫ f) (fiberProductSnd f g ≫ g) :=
  prod.hom_ext (by rw [Category.assoc, isosCatEnds_fst, isoPart_src, prod.lift_fst])
    (by rw [Category.assoc, isosCatEnds_snd, isoPart_tgt, prod.lift_snd])

variable (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) (k : W ⟶ S)

theorem isosCatMap_src : isosCatMap f ≫ isosSrc S = isosSrc X ≫ f := rfl

theorem isosCatMap_tgt : isosCatMap f ≫ isosTgt S = isosTgt X ≫ f := rfl

theorem triple_ends₁ : (fiberProductFst (fiberProductSnd f g) (fiberProductFst g h) ≫ isoPart f g) ≫
    S.isosCatEnds ≫ prod.snd = (isoPart (fiberProductSnd f g) (fiberProductFst g h) ≫ isosCatMap g) ≫
      S.isosCatEnds ≫ prod.fst := by
  rw [isosCatEnds_fst, isosCatEnds_snd, Category.assoc, Category.assoc, isosCatMap_src, isoPart_tgt,
    reassoc_of% isoPart_src]

theorem triple_ends₂ : isosCatTrans _ _ (triple_ends₁ f g h) ≫ S.isosCatEnds ≫ prod.snd =
    (fiberProductSnd (fiberProductSnd f g) (fiberProductFst g h) ≫ isoPart g h) ≫
      S.isosCatEnds ≫ prod.fst := by
  rw [isosCatTrans_tgt, isosCatEnds_fst, isosCatEnds_snd, Category.assoc, Category.assoc,
    isosCatMap_tgt, isoPart_src, reassoc_of% isoPart_tgt]

theorem proj13_isoPart : fiberProductProj13 f g h ≫ isoPart f h =
    isosCatTrans (isosCatTrans _ _ (triple_ends₁ f g h)) _ (triple_ends₂ f g h) :=
  pullback.lift_fst _ _ _

/-- The third coordinate of a triple. -/
noncomputable abbrev third :
    fiberProduct (fiberProductSnd f g) (fiberProductFst g h) ⟶ Z :=
  fiberProductSnd (fiberProductSnd f g) (fiberProductFst g h) ≫ fiberProductSnd g h

/-- The product of four stacks over `S`: the triples `(x, y, z)` and the pairs `(z, w)`. -/
noncomputable abbrev quadruple : Cᵒᵖ ⥤ Cat.{v, v} :=
  fiberProduct (third f g h) (fiberProductFst h k)

/-- `(x, y, z, w) ↦ (x, z, w)`. -/
noncomputable def omitSecond :
    quadruple f g h k ⟶ fiberProduct (fiberProductSnd f h) (fiberProductFst h k) :=
  fiberProductLiftOfIso _ _ (fiberProductFst (third f g h) (fiberProductFst h k) ≫
    fiberProductProj13 f g h) (fiberProductSnd _ _) (isoPart _ _)
      (by rw [isoPart_ends, Category.assoc, proj13_snd])

/-- `(x, y, z, w) ↦ (y, z, w)`. -/
noncomputable def omitFirst :
    quadruple f g h k ⟶ fiberProduct (fiberProductSnd g h) (fiberProductFst h k) :=
  fiberProductLiftOfIso _ _ (fiberProductFst (third f g h) (fiberProductFst h k) ≫
    fiberProductSnd (fiberProductSnd f g) (fiberProductFst g h)) (fiberProductSnd _ _) (isoPart _ _)
      (by rw [isoPart_ends, Category.assoc])

/-- `(x, y, z, w) ↦ (x, y, w)`. -/
noncomputable def omitThird :
    quadruple f g h k ⟶ fiberProduct (fiberProductSnd f g) (fiberProductFst g k) :=
  fiberProductLiftOfIso _ _ (fiberProductFst (third f g h) (fiberProductFst h k) ≫
    fiberProductFst (fiberProductSnd f g) (fiberProductFst g h))
      (omitFirst f g h k ≫ fiberProductProj13 g h k)
      (fiberProductFst (third f g h) (fiberProductFst h k) ≫ isoPart _ _) (by
        rw [Category.assoc, isoPart_ends, prod.comp_lift, Category.assoc, Category.assoc, proj13_fst,
          omitFirst, liftOfIso_fst_assoc, Category.assoc])

/-- Omitting the second coordinate is a base change of omitting the second of three. -/
theorem isTwoCartesian_omitSecond : IsTwoCartesian (fiberProductFst (third f g h) (fiberProductFst h k))
    (omitSecond f g h k) (fiberProductProj13 f g h)
    (fiberProductFst (fiberProductSnd f h) (fiberProductFst h k)) :=
  isTwoCartesian_of_comm (liftOfIso_fst ..).symm fun T => isCatPullback_baseChange _ _ _
    (proj13_snd f g h) _ (liftOfIso_fst ..).symm (liftOfIso_snd ..) (liftOfIso_isoPart ..) T

/-- Omitting the third coordinate is a base change of omitting the second of three. -/
theorem isTwoCartesian_omitThird : IsTwoCartesian (omitFirst f g h k) (omitThird f g h k)
    (fiberProductProj13 g h k) (fiberProductSnd (fiberProductSnd f g) (fiberProductFst g k)) :=
  isTwoCartesian_exchange _ _ _ (fiberProductFst _ _) _ (proj13_fst g h k) _ _
    (liftOfIso_fst ..).symm (fun T => isCatPullback_baseChange _ _ _ rfl _ (liftOfIso_fst ..).symm
      (liftOfIso_snd ..) (liftOfIso_isoPart ..) T) _ (liftOfIso_fst ..) (liftOfIso_snd ..).symm
        (liftOfIso_isoPart ..)

/-- Both ways to omit the second and the third coordinate agree. -/
theorem omitSecond_proj13 : omitSecond f g h k ≫ fiberProductProj13 f h k =
    omitThird f g h k ≫ fiberProductProj13 f g k := by
  refine fiberProduct_hom_ext ?_ ?_ ?_
  · have e₁ : omitSecond f g h k ≫ fiberProductFst (fiberProductSnd f h) (fiberProductFst h k) ≫
        isoPart f h = fiberProductFst (third f g h) (fiberProductFst h k) ≫
          fiberProductProj13 f g h ≫ isoPart f h := by
      rw [omitSecond, liftOfIso_fst_assoc, Category.assoc]
    have e₂ : omitThird f g h k ≫ fiberProductSnd (fiberProductSnd f g) (fiberProductFst g k) ≫
        isoPart g k = omitFirst f g h k ≫ fiberProductProj13 g h k ≫ isoPart g k := by
      rw [omitThird, liftOfIso_snd_assoc, Category.assoc]
    rw [Category.assoc, Category.assoc, proj13_isoPart, proj13_isoPart]
    simp only [comp_isosCatTrans, e₁, e₂, proj13_isoPart, isosCatTrans_assoc]
    simp only [omitFirst, omitSecond, omitThird, liftOfIso_fst_assoc, liftOfIso_snd_assoc,
      liftOfIso_isoPart_assoc, Category.assoc]
  · rw [Category.assoc, proj13_fst, Category.assoc, proj13_fst, omitSecond, liftOfIso_fst_assoc,
      Category.assoc, proj13_fst, omitThird, liftOfIso_fst_assoc, Category.assoc]
  · rw [Category.assoc, proj13_snd, Category.assoc, proj13_snd, omitSecond, liftOfIso_snd_assoc,
      omitThird, liftOfIso_snd_assoc, Category.assoc, proj13_snd, omitFirst, liftOfIso_snd_assoc]

end Quadruple

end ComplementaryLemmas.TwoFiberProduct

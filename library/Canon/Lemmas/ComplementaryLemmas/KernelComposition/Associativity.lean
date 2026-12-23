/-
The composition of kernels is associative.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Quadruples
import Mathlib.CategoryTheory.Products.Associator

/-!
# The composition of kernels is associative

Both ways to compose three kernels are the direct image of a tensor product of three pullbacks from
`X ×_S Y ×_S Z ×_S W`, by base change and the projection formula.
-/

universe w u v u₂ v₂

noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory
open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductProj13)
open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData
open AlgebraicGeometry.Perfectoid.PerfdData.CompactifiableKernels
open ComplementaryLemmas.TwoFiberProduct

namespace ComplementaryLemmas.KernelComposition

/-- The two bracketings of a triple tensor product, as functors of three variables. -/
def tensorAssoc {𝒜 ℬ ℰ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* ℰ] [Category* 𝒞]
    [MonoidalCategory 𝒞] (F : 𝒜 ⥤ 𝒞) (G : ℬ ⥤ 𝒞) (H : ℰ ⥤ 𝒞) :
    (F.prod G ⋙ tensor 𝒞).prod H ⋙ tensor 𝒞 ≅
      prod.associator 𝒜 ℬ ℰ ⋙ F.prod (G.prod H ⋙ tensor 𝒞) ⋙ tensor 𝒞 :=
  NatIso.ofComponents (fun _ => α_ _ _ _) fun _ => associator_naturality _ _ _

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory (D X)]
  {T : P.SheafTheory sm D} (K : CompactifiableKernels T) {S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- `R(v ∘ u)_! ≅ R(v' ∘ u')_!` for two factorisations of a map. -/
def lowerShriekSquare {X Y Y' Z : Cᵒᵖ ⥤ Cat.{v, v}} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'}
    {b' : Y' ⟶ Z} (h : a ≫ b = a' ≫ b') (ha : K.IsCompactifiable a) (hb : K.IsCompactifiable b)
    (ha' : K.IsCompactifiable a') (hb' : K.IsCompactifiable b') :
    K.lowerShriek a ha ⋙ K.lowerShriek b hb ≅ K.lowerShriek a' ha' ⋙ K.lowerShriek b' hb' :=
  have e {f g : X ⟶ Z} (h : f = g) (hf : K.IsCompactifiable f) (hg : K.IsCompactifiable g) :
      K.lowerShriek f hf = K.lowerShriek g hg := by subst h; rfl
  (K.nonempty_lowerShriek_comp a b ha hb).some.symm ≪≫ eqToIso (e h _ _) ≪≫
    (K.nonempty_lowerShriek_comp a' b' ha' hb').some

/-- `a^* b^* ≅ a'^* b'^*` for two factorisations of a map. -/
def pullbackSquare (T : P.SheafTheory sm D) {X Y Y' Z : Cᵒᵖ ⥤ Cat.{v, v}} {a : X ⟶ Y} {b : Y ⟶ Z}
    {a' : X ⟶ Y'} {b' : Y' ⟶ Z} (h : a ≫ b = a' ≫ b') :
    T.pullback b ⋙ T.pullback a ≅ T.pullback b' ⋙ T.pullback a' :=
  (T.pullbackComp a b).symm ≪≫ eqToIso (by rw [h]) ≪≫ T.pullbackComp a' b'

/-- `Rr_!(a^*Rq_!(c^*A ⊗ d^*B) ⊗ b^*C)` is a direct image of a tensor product of pullbacks, for a
2-cartesian square `p, u, q, a`. -/
theorem nonempty_left {X V T₁ T₂ V₁ V₂ V₃ : Cᵒᵖ ⥤ Cat.{v, v}} {p : V ⟶ T₁} {u : V ⟶ T₂}
    {q : T₁ ⟶ X} {a : T₂ ⟶ X} (h : IsTwoCartesian p u q a) (c : T₁ ⟶ V₁) (d : T₁ ⟶ V₂)
    (b : T₂ ⟶ V₃) (hq : K.IsCompactifiable q) (hu : K.IsCompactifiable u) : Nonempty
      (((T.pullback c).prod (T.pullback d) ⋙ tensor _ ⋙ K.lowerShriek q hq ⋙ T.pullback a).prod
        (T.pullback b) ⋙ tensor _ ≅
          ((T.pullback c ⋙ T.pullback p).prod (T.pullback d ⋙ T.pullback p) ⋙ tensor _).prod
            (T.pullback b ⋙ T.pullback u) ⋙ tensor _ ⋙ K.lowerShriek u hu) := by
  obtain ⟨bc⟩ := K.nonempty_baseChange h hq
  obtain ⟨pr⟩ := K.nonempty_projection u hu
  obtain ⟨mon⟩ := K.nonempty_pullback_monoidal p
  exact ⟨Functor.isoWhiskerRight (NatIso.prod (Functor.isoWhiskerLeft ((T.pullback c).prod
    (T.pullback d) ⋙ tensor _) bc) (Iso.refl (T.pullback b))) (tensor _) ≪≫
    Functor.isoWhiskerLeft (((T.pullback c).prod (T.pullback d) ⋙ tensor _ ⋙ T.pullback p).prod
      (T.pullback b)) pr.symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod (Functor.isoWhiskerLeft ((T.pullback c).prod
      (T.pullback d)) (Functor.Monoidal.μNatIso (T.pullback p)).symm)
        (Iso.refl (T.pullback b ⋙ T.pullback u))) (tensor _ ⋙ K.lowerShriek u hu)⟩

/-- `a^*A ⊗ b^*Rq_!(c^*B ⊗ d^*C)` is a direct image of a tensor product of pullbacks, for a
2-cartesian square `p, u, q, b`. -/
theorem nonempty_right {X V T₁ T₂ V₁ V₂ V₃ : Cᵒᵖ ⥤ Cat.{v, v}} {p : V ⟶ T₁} {u : V ⟶ T₂}
    {q : T₁ ⟶ X} {b : T₂ ⟶ X} (h : IsTwoCartesian p u q b) (c : T₁ ⟶ V₂) (d : T₁ ⟶ V₃)
    (a : T₂ ⟶ V₁) (hq : K.IsCompactifiable q) (hu : K.IsCompactifiable u) : Nonempty
      ((T.pullback a).prod ((T.pullback c).prod (T.pullback d) ⋙ tensor _ ⋙ K.lowerShriek q hq ⋙
        T.pullback b) ⋙ tensor _ ≅
          (T.pullback a ⋙ T.pullback u).prod ((T.pullback c ⋙ T.pullback p).prod
            (T.pullback d ⋙ T.pullback p) ⋙ tensor _) ⋙ tensor _ ⋙ K.lowerShriek u hu) := by
  obtain ⟨bc⟩ := K.nonempty_baseChange h hq
  obtain ⟨pr⟩ := K.nonempty_projection' u hu
  obtain ⟨mon⟩ := K.nonempty_pullback_monoidal p
  exact ⟨Functor.isoWhiskerRight (NatIso.prod (Iso.refl (T.pullback a)) (Functor.isoWhiskerLeft
      ((T.pullback c).prod (T.pullback d) ⋙ tensor _) bc)) (tensor _) ≪≫
    Functor.isoWhiskerLeft ((T.pullback a).prod ((T.pullback c).prod (T.pullback d) ⋙ tensor _ ⋙
      T.pullback p)) pr.symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod (Iso.refl (T.pullback a ⋙ T.pullback u))
      (Functor.isoWhiskerLeft ((T.pullback c).prod (T.pullback d))
        (Functor.Monoidal.μNatIso (T.pullback p)).symm)) (tensor _ ⋙ K.lowerShriek u hu)⟩

/-- The composition of kernels is associative. -/
theorem nonempty_comp_assoc (X Y Z W : (K.IsAdmissible S).FullSubcategory) :
    Nonempty ((K.comp X Y Z).prod (𝟭 (D (fiberProduct Z.obj.hom W.obj.hom))) ⋙ K.comp X Z W ≅
      prod.associator _ _ _ ⋙ (𝟭 (D (fiberProduct X.obj.hom Y.obj.hom))).prod (K.comp Y Z W) ⋙
        K.comp X Y W) := by
  have h₁ := isTwoCartesian_omitSecond X.obj.hom Y.obj.hom Z.obj.hom W.obj.hom
  have h₂ := isTwoCartesian_omitThird X.obj.hom Y.obj.hom Z.obj.hom W.obj.hom
  have c₁ : K.IsCompactifiable (fiberProductProj13 X.obj.hom Y.obj.hom Z.obj.hom) :=
    isCompactifiable_proj13 Y.property Z.property
  have c₂ : K.IsCompactifiable (fiberProductProj13 Y.obj.hom Z.obj.hom W.obj.hom) :=
    isCompactifiable_proj13 Z.property W.property
  have c₃ : K.IsCompactifiable (fiberProductProj13 X.obj.hom Z.obj.hom W.obj.hom) :=
    isCompactifiable_proj13 Z.property W.property
  have c₄ : K.IsCompactifiable (fiberProductProj13 X.obj.hom Y.obj.hom W.obj.hom) :=
    isCompactifiable_proj13 Y.property W.property
  have u₁ := (K.isCompactifiable_of_isTwoCartesian h₁).1 c₁
  have u₂ := (K.isCompactifiable_of_isTwoCartesian h₂).1 c₂
  obtain ⟨l⟩ := nonempty_left K h₁ (fiberProductFst _ _) (fiberProductSnd _ _) (fiberProductSnd _ _)
    c₁ u₁
  obtain ⟨r⟩ := nonempty_right K h₂ (fiberProductFst _ _) (fiberProductSnd _ _) (fiberProductFst _ _)
    c₂ u₂
  have e₁ : omitThird X.obj.hom Y.obj.hom Z.obj.hom W.obj.hom ≫ fiberProductFst _ _ = _ :=
    liftOfIso_fst ..
  have e₂ : omitFirst X.obj.hom Y.obj.hom Z.obj.hom W.obj.hom ≫ fiberProductFst _ _ = _ :=
    liftOfIso_fst ..
  have e₃ : omitSecond X.obj.hom Y.obj.hom Z.obj.hom W.obj.hom ≫ fiberProductSnd _ _ =
      omitFirst X.obj.hom Y.obj.hom Z.obj.hom W.obj.hom ≫ fiberProductSnd _ _ :=
    (liftOfIso_snd ..).trans (liftOfIso_snd ..).symm
  exact ⟨Functor.isoWhiskerRight l (K.lowerShriek _ c₃) ≪≫
    Functor.isoWhiskerRight (tensorAssoc _ _ _) (K.lowerShriek _ u₁ ⋙ K.lowerShriek _ c₃) ≪≫
    Functor.isoWhiskerLeft (prod.associator _ _ _)
      (Functor.isoWhiskerRight (NatIso.prod (pullbackSquare T e₁.symm) (Functor.isoWhiskerRight
        (NatIso.prod (pullbackSquare T e₂.symm) (pullbackSquare T e₃)) (tensor _)))
          (tensor _ ⋙ K.lowerShriek _ u₁ ⋙ K.lowerShriek _ c₃) ≪≫
      Functor.isoWhiskerLeft ((T.pullback (fiberProductFst _ _) ⋙ T.pullback (omitThird _ _ _ _)).prod
        ((T.pullback (fiberProductFst _ _) ⋙ T.pullback (omitFirst _ _ _ _)).prod
          (T.pullback (fiberProductSnd _ _) ⋙ T.pullback (omitFirst _ _ _ _)) ⋙ tensor _) ⋙ tensor _)
        (lowerShriekSquare K (omitSecond_proj13 _ _ _ _) u₁ c₃ u₂ c₄) ≪≫
      Functor.isoWhiskerRight r.symm (K.lowerShriek _ c₄))⟩

end ComplementaryLemmas.KernelComposition

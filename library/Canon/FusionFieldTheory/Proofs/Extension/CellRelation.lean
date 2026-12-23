/-
Two different arrows as a relation of parallel cells of a bicategory.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ExchangeTransfer
import Canon.FusionFieldTheory.Proofs.Extension.MatesArrows
import Canon.FusionFieldTheory.Proofs.Extension.MemberPaths

/-!
# Two different arrows as a relation of parallel cells

Having two different arrows from one to the other is a relation on the parallel 2-morphisms of the
homotopy bicategory of a truncated target. It is kept by simultaneous conjugation with invertible
2-morphisms and by transposing along every adjunction, since an adjunction of the truncation maps
to one of identity arrows and both ends of an arrow transpose along it as the arrow does.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_conj_iff`: conjugation.
* `FusionFieldTheory.Extension.hasTwoCells_homEquiv₂_iff`: transposes.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.Extension

universe u

/-- The functor of a map of targets is that of its pseudofunctor. -/
theorem targetHom_eq_homImage {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    {hC : IsSymmetricMonoidalComplete C} {hC' : IsSymmetricMonoidalComplete C'} (F : C ⟶ C')
    {k : SegalGamma} {x y : LabelBicat hC k} {a b : LabelBicat hC' k}
    (hx : (targetMap hC hC' F k).obj x = a) (hy : (targetMap hC hC' F k).obj y = b) :
    targetHom F hx hy = homImage (targetMap hC hC' F k) hx hy := by
  subst hx hy
  rfl

universe w v u' w' v' u''

/-- Transposing along an adjunction and its image keeps and reflects two different arrows over
pseudofunctors back. -/
theorem hasTwoArrowsOver_homEquiv₂_iff {B : Type u'} [Bicategory.{w, v} B] {D : Type u''}
    [Bicategory.{w', v'} D] (F : Pseudofunctor B D) (S T : Pseudofunctor D B) {a b c : B}
    (eSa : S.obj (F.obj a) = a) (eSb : S.obj (F.obj b) = b) (eSc : S.obj (F.obj c) = c)
    (eTa : T.obj (F.obj a) = a) (eTb : T.obj (F.obj b) = b) (eTc : T.obj (F.obj c) = c)
    {Dc : (a ⟶ c) ⥤ (F.obj a ⟶ F.obj c)} (hDc : Dc = homImage F rfl rfl)
    {Db : (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b)} (hDb : Db = homImage F rfl rfl)
    {Sc : (F.obj a ⟶ F.obj c) ⥤ (a ⟶ c)} (hSc : Sc = homImage S eSa eSc)
    {Sb : (F.obj a ⟶ F.obj b) ⥤ (a ⟶ b)} (hSb : Sb = homImage S eSa eSb)
    {Tc : (F.obj a ⟶ F.obj c) ⥤ (a ⟶ c)} (hTc : Tc = homImage T eTa eTc)
    {Tb : (F.obj a ⟶ F.obj b) ⥤ (a ⟶ b)} (hTb : Tb = homImage T eTa eTb)
    (iSc : Dc ⋙ Sc ≅ 𝟭 _) (iTc : Dc ⋙ Tc ≅ 𝟭 _) (iSb : Db ⋙ Sb ≅ 𝟭 _) (iTb : Db ⋙ Tb ≅ 𝟭 _)
    {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : a ⟶ b} {h : a ⟶ c} (p q : g ≫ l ⟶ h) :
    HasTwoArrowsOver iSb iTb (adj.homEquiv₂ p) (adj.homEquiv₂ q) ↔
      HasTwoArrowsOver iSc iTc p q := by
  subst hDc hDb hSc hSb hTc hTb
  have key : ∀ (U : Pseudofunctor D B) (ea : U.obj (F.obj a) = a) (eb : U.obj (F.obj b) = b)
      (ec : U.obj (F.obj c) = c)
      (θ θ' : (homImage F rfl rfl).obj (g ≫ l) ⟶ (homImage F rfl rfl).obj h),
      (homImage U ea ec).map θ = (homImage U ea ec).map θ' →
      (homImage U ea eb).map (transposeImage F rfl rfl rfl adj θ) =
        (homImage U ea eb).map (transposeImage F rfl rfl rfl adj θ') := by
    intro U ea eb ec θ θ' hθ
    rw [transposeImage_apply, transposeImage_apply, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, homImage_map_homEquiv₂ U ea eb ec,
      homImage_map_homEquiv₂ U ea eb ec, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, hθ]
  exact hasTwoArrowsOver_iff_of_map iSc iTc iSb iTb adj.homEquiv₂.injective
    (Φ' := transposeImage F rfl rfl rfl adj) (transposeImage F rfl rfl rfl adj).bijective
    (key S eSa eSb eSc) (key T eTa eTb eTc)
    (fun r ↦ (homImage_map_homEquiv₂ F rfl rfl rfl adj r).symm) p q

/-- Simultaneous conjugation keeps two different arrows over sections. -/
theorem hasTwoArrowsOver_conj_iff {H : Type u'} [Category.{v} H] {H' : Type u''} [Category.{v'} H']
    {S T : H' ⥤ H} {D : H ⥤ H'} (eS : D ⋙ S ≅ 𝟭 H) (eT : D ⋙ T ≅ 𝟭 H) {f g f' g' : H}
    (i : f ≅ f') (j : g ≅ g') (p q : f ⟶ g) :
    HasTwoArrowsOver eS eT (i.inv ≫ p ≫ j.hom) (i.inv ≫ q ≫ j.hom) ↔
      HasTwoArrowsOver eS eT p q :=
  (hasTwoArrows_conj_iff D eS eT i j (by simp) (by simp)).symm

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) {a b c : LabelBicat hC oneLabel}

/-- **Conjugation.** Simultaneous conjugation by invertible 2-morphisms keeps two different
arrows. -/
theorem hasTwoCells_conj_iff {f g f' g' : a ⟶ b} (j : f ≅ f') (k : g ≅ g') (p q : f ⟶ g) :
    HasTwoCells hA hs ht (j.inv ≫ p ≫ k.hom) (j.inv ≫ q ≫ k.hom) ↔ HasTwoCells hA hs ht p q :=
  hasTwoArrowsOver_conj_iff (endIso hA hs a b) (endIso hA ht a b) j k p q

/-- **Transposes.** Transposing along an adjunction keeps two different arrows. -/
theorem hasTwoCells_homEquiv₂_iff {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : a ⟶ b} {h : a ⟶ c}
    (p q : g ≫ l ⟶ h) :
    HasTwoCells hA hs ht (adj.homEquiv₂ p) (adj.homEquiv₂ q) ↔ HasTwoCells hA hs ht p q :=
  hasTwoArrowsOver_homEquiv₂_iff (targetMap hC hA i oneLabel) (targetMap hA hC s oneLabel)
    (targetMap hA hC t oneLabel) (end_obj hs a) (end_obj hs b) (end_obj hs c) (end_obj ht a)
    (end_obj ht b) (end_obj ht c) (targetHom_eq_homImage _ _ _) (targetHom_eq_homImage _ _ _)
    (targetHom_eq_homImage _ _ _) (targetHom_eq_homImage _ _ _) (targetHom_eq_homImage _ _ _)
    (targetHom_eq_homImage _ _ _) (endIso hA hs a c) (endIso hA ht a c) (endIso hA hs a b)
    (endIso hA ht a b) adj p q

end FusionFieldTheory.Extension

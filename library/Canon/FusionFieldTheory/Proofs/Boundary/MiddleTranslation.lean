/-
Invertible cells over two labels at a pair of regular boundaries, folded.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.FoldLoop
import Canon.FusionFieldTheory.Proofs.Boundary.RegularSelection
import Canon.Lemmas.FusionFieldTheory.Boundary.TranslationInverse

/-!
# Folded cells at a pair of regular boundaries

Let a 1-morphism over two labels have the regular boundaries of `Vec_G^ω` and of its monoidal
opposite as components, their tensor product being the regular boundary of the Deligne product
compatibly with the translations of either one. Then along one identification of its fold, an
invertible cell whose first component is the translation by the line at `a` folds to the
translation by the external product of this line with some line, whatever the second component.

## Main results

* `FusionFieldTheory.Boundary.exists_middleTranslation`: the folded cells.
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.VecG
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe u₂

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₂} 2} {hT : IsSymmetricMonoidalComplete T}
  {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {wm : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E)}

/-- **Folded cells at a pair of regular boundaries.** One identification of the fold of `f` with
the regular boundary of the product carries every invertible cell with first component the
translation by the line at `a` to the translation by that line beside some line. -/
theorem exists_middleTranslation (f : ue.pair ⟶ wm.pair)
    (iu : (labelHom hT fstLabel ue.fst_eq wm.fst_eq).obj f ≅
      R.one (vectRegular (VecG.finTensorCat k ω)))
    (iv : (labelHom hT sndLabel ue.snd_eq wm.snd_eq).obj f ≅
      R.one (vectRegular (VecG.finTensorCat k ω).mop))
    (ju : (TensorObj.tensor ue wm).obj ((TensorObj.pairFun ue wm).obj f) ≅ R.one (vectRegular E))
    (hju : ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
      (a : (VecG.finTensorCat k ω).carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).carrier) ≅ a) →
        ∃ F : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (iu.hom ≫ R.two h ≫ iu.inv) (𝟙 _)) ≫ ju.hom =
              ju.hom ≫ R.two F ∧
            Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
    (jv : (TensorObj.tensor ue wm).obj ((TensorObj.pairFun ue wm).obj f) ≅ R.one (vectRegular E))
    (hjv : ∀ (h : vectRegular (VecG.finTensorCat k ω).mop ⟶
        vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
        ∃ F : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 _) (iv.hom ≫ R.two h ≫ iv.inv)) ≫ jv.hom =
              jv.hom ≫ R.two F ∧
            Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b))) :
    ∃ j : (labelHom hT gammaFold ue.fold_eq wm.fold_eq).obj f ≅ R.one (vectRegular E),
      ∀ η : f ⟶ f, IsIso η →
        ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω)) (a : G),
          Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
            (VecG.finTensorCat k ω).carrier) ≅ single k ω a) →
          (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map η = iu.hom ≫ R.two h ≫ iu.inv →
            ∃ (F : vectRegular E ⟶ vectRegular E) (b : G),
              (labelHom hT gammaFold ue.fold_eq wm.fold_eq).map η = j.hom ≫ R.two F ≫ j.inv ∧
                Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
                  P.functor.obj (single k ω a, MonoidalOpposite.mop (single k ω b))) := by
  obtain ⟨Φu, -, -, -, -, hkeyu⟩ :=
    exists_translationClasses_of_iso R (VecG.finTensorCat k ω) iu
  obtain ⟨Φv, hiffv, hsurjv, hv₁, hmulv, hkeyv⟩ :=
    exists_translationClasses_of_iso R (VecG.finTensorCat k ω).mop iv
  have := simple_unit_vecG (k := k) ω
  have : Simple (MonoidalCategoryStruct.tensorUnit (VecG.finTensorCat k ω).mop.carrier) :=
    simple_unit_mop
  obtain ⟨i, hi⟩ := exists_pairLabel R P (TensorObj.tensor ue wm) Φv Φu ju
    (fun a => by
      obtain ⟨h, hh⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω)) a
      rw [hkeyu h a hh]
      exact hju h a hh)
    jv
    (fun b => by
      obtain ⟨h, hh⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω).mop) b
      rw [hkeyv h b hh]
      exact hjv h b hh)
    (exists_invertible_factor P (exists_inverse_of_simple_vecG ω)
      (Dualizable.exists_eq_smul_id_mop (Dualizable.exists_eq_smul_id_vecG ω)))
  refine ⟨((TensorObj.pairIso ue wm).app f).symm ≪≫ i, fun η hη h a ha hfst => ?_⟩
  -- the second component is invertible, so its object is a line
  let B := (labelHom hT sndLabel ue.snd_eq wm.snd_eq).map η
  obtain ⟨x, hx⟩ := hsurjv B
  obtain ⟨x', hx'⟩ := hsurjv (inv B)
  obtain ⟨e⟩ : Nonempty (MonoidalCategoryStruct.tensorObj x' x ≅
      MonoidalCategoryStruct.tensorUnit (VecG.finTensorCat k ω).mop.carrier) :=
    (hiffv _ _).1 (by rw [← hmulv, hv₁, hx, hx', IsIso.hom_inv_id])
  obtain ⟨b, -, ⟨eb⟩, -, -⟩ := exists_iso_single_of_tensor_iso_unit
    (show MonoidalCategoryStruct.tensorObj (MonoidalOpposite.unmop x)
        (MonoidalOpposite.unmop x') ≅ MonoidalCategoryStruct.tensorUnit (VecG k ω) from
      (MonoidalOpposite.unmopEquiv (VecG k ω)).functor.mapIso e)
  have hB : B = Φv (MonoidalOpposite.mop (single k ω b)) :=
    hx.symm.trans ((hiffv _ _).2 ⟨eb.mop⟩)
  have hA : (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map η = Φu (single k ω a) :=
    hfst.trans (hkeyu h _ ha).symm
  obtain ⟨F, hF, hF'⟩ := hi (single k ω a) (MonoidalOpposite.mop (single k ω b))
  refine ⟨F, b, ?_, hF'⟩
  have key : ∀ {X Y Z : R.pt (vect k) ⟶ R.pt E} (p : X ≅ Y) (i : X ≅ Z) {t : X ⟶ X} {H : Y ⟶ Y}
      {K : Z ⟶ Z}, t ≫ p.hom = p.hom ≫ H → t ≫ i.hom = i.hom ≫ K →
        H = (p.symm ≪≫ i).hom ≫ K ≫ (p.symm ≪≫ i).inv := by
    intro X Y Z p i t H K h₁ h₂
    simp [← reassoc_of% h₂, h₁]
  refine key ((TensorObj.pairIso ue wm).app f) i ((TensorObj.pairIso ue wm).hom.naturality η) ?_
  refine Eq.trans (congrArg (fun t => (TensorObj.tensor ue wm).map t ≫ i.hom) ?_) hF
  exact Prod.ext hA hB

end FusionFieldTheory.Boundary

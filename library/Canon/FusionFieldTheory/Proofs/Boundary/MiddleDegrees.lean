/-
Actions on pairs of regular boundaries, folded.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleTranslation
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Degrees of folded cells

An action of `G` by invertible cells on a regular boundary of `Vec_G^ω` which is faithful is the
action by lines, up to an automorphism of `G`. So cells over two labels at a pair of regular
boundaries whose first images form such an action fold to translations of the regular boundary of
the product with these first degrees.

## Main results

* `FusionFieldTheory.Boundary.exists_translationDegrees`: **the lines of an action.**
* `FusionFieldTheory.Boundary.exists_middleDegrees`: **the folded degrees.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.VecG
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ u₂

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

omit [Finite G] in
/-- Isomorphic lines have one degree. -/
theorem eq_of_iso_single {g h : G} (e : single k ω g ≅ single k ω h) : g = h := by
  classical
  by_contra hne
  have := (Linear.homCongr k (Iso.refl (single k ω g)) e).finrank_eq
  rw [finrank_single_hom_single, finrank_single_hom_single, if_pos rfl, if_neg hne] at this
  exact one_ne_zero this

/-- **Faithful actions on the regular boundary are by lines**, up to an automorphism. -/
theorem exists_translationDegrees {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (R : Dualizable.TCReading k B) {u : R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω)}
    (iu : u ≅ R.one (vectRegular (VecG.finTensorCat k ω))) (A : G → (u ⟶ u))
    [∀ g, IsIso (A g)] (hmul : ∀ g h, A g ≫ A h = A (g * h)) (hA : Function.Injective A) :
    ∃ φ : G ≃* G,
      ∀ g (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω)),
        Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
          (VecG.finTensorCat k ω).carrier) ≅ single k ω (φ g)⁻¹) →
          A g = iu.hom ≫ R.two h ≫ iu.inv := by
  obtain ⟨Φ, hiff, hsurj, hone, hΦ, hkey⟩ :=
    exists_translationClasses_of_iso R (VecG.finTensorCat k ω) iu
  have h₁ : A 1 = 𝟙 u := by
    rw [← cancel_epi (A 1), hmul, Category.comp_id, one_mul]
  choose x hx using fun g ↦ hsurj (A g)
  have hline : ∀ g, ∃ a : G, Nonempty (x g ≅ single k ω a) := fun g ↦ by
    obtain ⟨e⟩ : Nonempty (MonoidalCategoryStruct.tensorObj (x g⁻¹) (x g) ≅
        MonoidalCategoryStruct.tensorUnit (VecG.finTensorCat k ω).carrier) :=
      (hiff _ _).1 (by rw [← hΦ, hone, hx, hx, hmul, mul_inv_cancel, h₁])
    obtain ⟨-, b, -, hb, -⟩ := exists_iso_single_of_tensor_iso_unit (k := k) (ω := ω) e
    exact ⟨b, hb⟩
  choose a ha using hline
  have haA : ∀ g, A g = Φ (single k ω (a g)) := fun g ↦
    (hx g).symm.trans ((hiff _ _).2 (ha g))
  have hha : ∀ g h, a (g * h) = a h * a g := fun g h ↦ by
    obtain ⟨e⟩ := (hiff _ _).1
      ((haA (g * h)).symm.trans ((hmul g h).symm.trans
        ((congrArg₂ (· ≫ ·) (haA g) (haA h)).trans (hΦ _ _))))
    obtain ⟨e'⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (a h) (a g)
    exact eq_of_iso_single (e ≪≫ e')
  let f : G →* G := MonoidHom.mk' (fun g ↦ (a g)⁻¹) fun g h ↦ by
    simp only [hha, mul_inv_rev]
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun g h e ↦ hA ?_
    rw [haA g, haA h, inv_injective e]
  refine ⟨MulEquiv.ofBijective f hf, fun g h hh ↦ ?_⟩
  rw [haA g]
  refine hkey h _ ?_
  simpa [f] using hh

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₂} 2} {hT : IsSymmetricMonoidalComplete T}
  (R : Dualizable.TCReading k (LabelBicat hT oneLabel)) {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {wm : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E)}

/-- **Folded degrees.** Invertible cells over two labels at a pair of regular boundaries whose
first images act faithfully fold, along one identification, to translations by external products
whose first factors are the lines of this action. -/
theorem exists_middleDegrees (f : ue.pair ⟶ wm.pair)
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
              P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
    (η : G → (f ⟶ f)) [∀ g, IsIso (η g)]
    (hmul : ∀ g h, (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map (η g) ≫
      (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map (η h) =
        (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map (η (g * h)))
    (hη : Function.Injective fun g ↦ (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map (η g)) :
    ∃ (j : (labelHom hT gammaFold ue.fold_eq wm.fold_eq).obj f ≅ R.one (vectRegular E))
      (φ : G ≃* G), ∀ g, ∃ (F : vectRegular E ⟶ vectRegular E) (y : G),
        (labelHom hT gammaFold ue.fold_eq wm.fold_eq).map (η g) = j.hom ≫ R.two F ≫ j.inv ∧
          Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (single k ω (φ g)⁻¹, MonoidalOpposite.mop (single k ω y))) := by
  obtain ⟨j, hj⟩ := exists_middleTranslation R P f iu iv ju hju jv hjv
  obtain ⟨φ, hφ⟩ := exists_translationDegrees R iu
    (fun g ↦ (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map (η g)) hmul hη
  refine ⟨j, φ, fun g ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω))
    (single k ω (φ g)⁻¹)
  exact hj (η g) inferInstance h (φ g)⁻¹ hh (hφ g h hh)

end FusionFieldTheory.Boundary

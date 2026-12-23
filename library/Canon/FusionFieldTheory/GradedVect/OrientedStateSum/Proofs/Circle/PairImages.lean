/-
Pairs of invertible cells below regular boundaries are determined by their tensor product.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.PairTranslations
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Cap
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Pairs of cells below regular boundaries

A map of targets commutes with tensor products.  So, where it is faithful on the cells of two
boundaries whose images are regular up to invertible 1-morphisms, pairs of invertible cells of the
boundaries are determined by their tensor products, and so are the moves of the fold of the two
boundaries by such pairs.

## Main results

* `FusionFieldTheory.Boundary.eq_of_tensor_map_eq_of_faithful`: **pairs below regular
  boundaries.**
* `FusionFieldTheory.Boundary.RegularCap.eq_of_tensor_map_eq`: the same at a regular cap.
* `FusionFieldTheory.Boundary.injective_pairMove`: moves of the fold by pairs of families.
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat CobordismLow.DimensionTwo.DualPart HigherCat
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

section Moves

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {e₁ e₂ e a₁ a₂ a : LabelBicat hC oneLabel} (t : TensorObj hC e₁ e₂ e)
  (t' : TensorObj hC a₁ a₂ a) {Fm : t.pair ⟶ t'.pair}

/-- **Moves of the fold by pairs of families.**  Where pairs of invertible cells of the components
are determined by their tensor product, families of such cells, the first injective and the second
trivial only where the first is, move the fold injectively and never as a non-trivial cell of the
first component alone does. -/
theorem injective_pairMove
    (hinj : ∀ {a a' : (labelHom hC fstLabel t.fst_eq t'.fst_eq).obj Fm ⟶
        (labelHom hC fstLabel t.fst_eq t'.fst_eq).obj Fm}
      {b b' : (labelHom hC sndLabel t.snd_eq t'.snd_eq).obj Fm ⟶
        (labelHom hC sndLabel t.snd_eq t'.snd_eq).obj Fm} [IsIso a] [IsIso a'] [IsIso b] [IsIso b'],
      (TensorObj.tensor t t').map (Prod.mkHom a b) =
        (TensorObj.tensor t t').map (Prod.mkHom a' b') → a = a' ∧ b = b')
    {Γ : Type*}
    (w₁ : Γ → ((labelHom hC fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
      (labelHom hC fstLabel t.fst_eq t'.fst_eq).obj Fm))
    (w₂ : Γ → ((labelHom hC sndLabel t.snd_eq t'.snd_eq).obj Fm ≅
      (labelHom hC sndLabel t.snd_eq t'.snd_eq).obj Fm))
    (hw₁ : Function.Injective w₁) (hw₂ : ∀ g, w₂ g = Iso.refl _ → w₁ g = Iso.refl _) :
    Function.Injective (fun g ↦ ((TensorObj.pairIso t t').app Fm).inv ≫
        (TensorObj.tensor t t').map (Prod.mkHom (w₁ g).inv (w₂ g).inv) ≫
          ((TensorObj.pairIso t t').app Fm).hom) ∧
      ∀ x : (labelHom hC fstLabel t.fst_eq t'.fst_eq).obj Fm ⟶
          (labelHom hC fstLabel t.fst_eq t'.fst_eq).obj Fm,
        IsIso x → x ≠ 𝟙 _ → ∀ g,
          ((TensorObj.pairIso t t').app Fm).inv ≫
              (TensorObj.tensor t t').map (Prod.mkHom x (𝟙 _)) ≫
                ((TensorObj.pairIso t t').app Fm).hom ≠
            ((TensorObj.pairIso t t').app Fm).inv ≫
              (TensorObj.tensor t t').map (Prod.mkHom (w₁ g).inv (w₂ g).inv) ≫
                ((TensorObj.pairIso t t').app Fm).hom := by
  have hcancel : ∀ {p q : _ ⟶ _}, ((TensorObj.pairIso t t').app Fm).inv ≫ p ≫
      ((TensorObj.pairIso t t').app Fm).hom = ((TensorObj.pairIso t t').app Fm).inv ≫ q ≫
      ((TensorObj.pairIso t t').app Fm).hom → p = q :=
    fun h ↦ (cancel_mono _).1 ((cancel_epi _).1 h)
  refine ⟨fun g g' h ↦ hw₁ (Iso.symm_eq_iff.1 (Iso.ext (hinj (hcancel h)).1)),
    fun x _ hx g h ↦ hx ?_⟩
  obtain ⟨h₁, h₂⟩ := hinj (hcancel h)
  have h₂' : w₂ g = Iso.refl _ := Iso.ext (by simpa using congrArg ((w₂ g).hom ≫ ·) h₂)
  rw [h₁, hw₂ g h₂', Iso.refl_inv]

end Moves

section Targets

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} (F : C ⟶ C')
  {k : Type} [Field k] {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {c₁ c' c₂ d₁ d' d₂ : LabelBicat hC oneLabel}
  (t : TensorObj hC c₁ c' c₂) (t' : TensorObj hC d₁ d' d₂) {y₁ : c₁ ⟶ d₁} {y₂ : c' ⟶ d'}
  [((Extension.targetMap hC hC' F oneLabel).mapFunctor c₁ d₁).Faithful]
  [((Extension.targetMap hC hC' F oneLabel).mapFunctor c' d').Faithful]

/-- **Pairs below regular boundaries.**  Where the images of two boundaries are the regular
boundaries between invertible 1-morphisms and the map of targets is faithful on their cells, two
invertible cells of the boundaries are determined by their tensor product. -/
theorem eq_of_tensor_map_eq_of_faithful (R : Dualizable.TCReading k (LabelBicat hC' oneLabel))
    (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
    (ue : TensorObj hC' (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k)))
    (wm : TensorObj hC' (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop)
      (R.pt E))
    {U₀ : R.pt (vect k) ⟶ (Extension.targetMap hC hC' F oneLabel).obj c₁}
    {U₁ : (Extension.targetMap hC hC' F oneLabel).obj d₁ ⟶ R.pt (VecG.finTensorCat k ω)}
    (hU₀ : IsInvertible U₀) (hU₁ : IsInvertible U₁)
    (iu : U₀ ≫ (Extension.targetMap hC hC' F oneLabel).map y₁ ≫ U₁ ≅
      R.one (vectRegular (VecG.finTensorCat k ω)))
    {V₀ : R.pt (vect k) ⟶ (Extension.targetMap hC hC' F oneLabel).obj c'}
    {V₁ : (Extension.targetMap hC hC' F oneLabel).obj d' ⟶ R.pt (VecG.finTensorCat k ω).mop}
    (hV₀ : IsInvertible V₀) (hV₁ : IsInvertible V₁)
    (iv : V₀ ≫ (Extension.targetMap hC hC' F oneLabel).map y₂ ≫ V₁ ≅
      R.one (vectRegular (VecG.finTensorCat k ω).mop))
    (ju : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
      R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
    (hju : ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
      (a : (VecG.finTensorCat k ω).carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).carrier) ≅ a) →
        ∃ H : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (R.two h) (𝟙 _)) ≫ ju.hom =
              ju.hom ≫ R.two H ∧
            Nonempty (H.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
    (jv : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
      R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
    (hjv : ∀ (h : vectRegular (VecG.finTensorCat k ω).mop ⟶
        vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
        ∃ H : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 _) (R.two h)) ≫ jv.hom =
              jv.hom ≫ R.two H ∧
            Nonempty (H.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
    {a a' : y₁ ⟶ y₁} {b b' : y₂ ⟶ y₂} [IsIso a] [IsIso a'] [IsIso b] [IsIso b']
    (h : (TensorObj.tensor t t').map (Prod.mkHom a b) =
      (TensorObj.tensor t t').map (Prod.mkHom a' b')) :
    a = a' ∧ b = b' := by
  let Φ := Extension.targetMap hC hC' F oneLabel
  let T := Extension.tensorTargetIso (hC' := hC') F t t' (Extension.targetTensor F t)
    (Extension.targetTensor F t') rfl rfl rfl rfl rfl rfl rfl rfl
  have himg : (TensorObj.tensor (Extension.targetTensor F t) (Extension.targetTensor F t')).map
      (Prod.mkHom (Φ.map₂ a) (Φ.map₂ b)) =
      (TensorObj.tensor (Extension.targetTensor F t) (Extension.targetTensor F t')).map
      (Prod.mkHom (Φ.map₂ a') (Φ.map₂ b')) := by
    refine (cancel_epi (T.hom.app (y₁, y₂))).1 ((T.hom.naturality (Prod.mkHom a b)).symm.trans
      (Eq.trans ?_ (T.hom.naturality (Prod.mkHom a' b'))))
    simp only [Functor.comp_map, h]
  have : IsIso (Φ.map₂ a) := (Φ.mapFunctor c₁ d₁).map_isIso a
  have : IsIso (Φ.map₂ a') := (Φ.mapFunctor c₁ d₁).map_isIso a'
  have : IsIso (Φ.map₂ b) := (Φ.mapFunctor c' d').map_isIso b
  have : IsIso (Φ.map₂ b') := (Φ.mapFunctor c' d').map_isIso b'
  obtain ⟨ha, hb⟩ := eq_of_tensor_map_eq R P ue wm (Extension.targetTensor F t)
    (Extension.targetTensor F t') hU₀ hU₁ iu hV₀ hV₁ iv ju hju jv hjv himg
  exact ⟨(Φ.mapFunctor c₁ d₁).map_injective ha, (Φ.mapFunctor c' d').map_injective hb⟩

end Targets

variable {C C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₀))}
  (F : C ⟶ Functor.curry.obj (model C₀))
  {k : Type} [Field k] {R : Dualizable.TCReading k (LabelBicat hN oneLabel)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {c : FinBimodCat k (vect k) E} {o : LabelBicat hN noLabel} (K : RegularCap R P c o)
  {c₁ c' c₂ d₁ d' d₂ : LabelBicat hC oneLabel}
  (t : TensorObj hC c₁ c' c₂) (t' : TensorObj hC d₁ d' d₂) {y₁ : c₁ ⟶ d₁} {y₂ : c' ⟶ d'}
  [((Extension.targetMap hC hN F oneLabel).mapFunctor c₁ d₁).Faithful]
  [((Extension.targetMap hC hN F oneLabel).mapFunctor c' d').Faithful]

/-- **Pairs below a regular cap.**  Where the images of two boundaries are the boundaries of the
cap between invertible 1-morphisms and the map of targets is faithful on their cells, two
invertible cells of the boundaries are determined by their tensor product. -/
theorem RegularCap.eq_of_tensor_map_eq
    {U₀ : K.x (vect k) ⟶ (Extension.targetMap hC hN F oneLabel).obj c₁}
    {U₁ : (Extension.targetMap hC hN F oneLabel).obj d₁ ⟶ K.x (VecG.finTensorCat k ω)}
    (hU₀ : IsInvertible U₀) (hU₁ : IsInvertible U₁)
    (iu : U₀ ≫ (Extension.targetMap hC hN F oneLabel).map y₁ ≫ U₁ ≅ K.u)
    {V₀ : K.x (vect k) ⟶ (Extension.targetMap hC hN F oneLabel).obj c'}
    {V₁ : (Extension.targetMap hC hN F oneLabel).obj d' ⟶ K.x (VecG.finTensorCat k ω).mop}
    (hV₀ : IsInvertible V₀) (hV₁ : IsInvertible V₁)
    (iv : V₀ ≫ (Extension.targetMap hC hN F oneLabel).map y₂ ≫ V₁ ≅ K.v)
    {a a' : y₁ ⟶ y₁} {b b' : y₂ ⟶ y₂} [IsIso a] [IsIso a'] [IsIso b] [IsIso b']
    (h : (TensorObj.tensor t t').map (Prod.mkHom a b) =
      (TensorObj.tensor t t').map (Prod.mkHom a' b')) :
    a = a' ∧ b = b' := by
  have key : ∀ {u : K.x (vect k) ⟶ K.x (VecG.finTensorCat k ω)}
      (hu : u = (R.conj K.e).one (vectRegular (VecG.finTensorCat k ω)))
      {v : K.x (vect k) ⟶ K.x (VecG.finTensorCat k ω).mop}
      (hv : v = (R.conj K.e).one (vectRegular (VecG.finTensorCat k ω).mop))
      (ju : (TensorObj.tensor (K.ux (vect k)) K.wm).obj (u, v) ≅ (R.conj K.e).one (vectRegular E))
      (_ : ∀ (f : vectRegular (VecG.finTensorCat k ω) ⟶
          vectRegular (VecG.finTensorCat k ω)) (a : (VecG.finTensorCat k ω).carrier),
        Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
          (VecG.finTensorCat k ω).carrier) ≅ a) →
          ∃ h : vectRegular E ⟶ vectRegular E,
            (TensorObj.tensor (K.ux (vect k)) K.wm).map (Prod.mkHom (eqToHom hu ≫
                (R.conj K.e).two f ≫ eqToHom hu.symm) (𝟙 v)) ≫ ju.hom =
              ju.hom ≫ (R.conj K.e).two h ∧
            Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
      (jv : (TensorObj.tensor (K.ux (vect k)) K.wm).obj (u, v) ≅ (R.conj K.e).one (vectRegular E))
      (_ : ∀ (f : vectRegular (VecG.finTensorCat k ω).mop ⟶
          vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
        Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
          (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
          ∃ h : vectRegular E ⟶ vectRegular E,
            (TensorObj.tensor (K.ux (vect k)) K.wm).map (Prod.mkHom (𝟙 u) (eqToHom hv ≫
                (R.conj K.e).two f ≫ eqToHom hv.symm)) ≫ jv.hom =
              jv.hom ≫ (R.conj K.e).two h ∧
            Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
      (_ : U₀ ≫ (Extension.targetMap hC hN F oneLabel).map y₁ ≫ U₁ ≅ u)
      (_ : V₀ ≫ (Extension.targetMap hC hN F oneLabel).map y₂ ≫ V₁ ≅ v),
      a = a' ∧ b = b' := by
    intro u hu v hv ju hju jv hjv iu iv
    subst hu hv
    refine eq_of_tensor_map_eq_of_faithful F t t' (R.conj K.e) P (K.ux (vect k)) K.wm hU₀ hU₁ iu
      hV₀ hV₁ iv ju (fun f x hf ↦ ?_) jv (fun f x hf ↦ ?_) h
    · obtain ⟨H, hH, hH'⟩ := hju f x hf
      exact ⟨H, (congrArg (fun z ↦ (TensorObj.tensor (K.ux (vect k)) K.wm).map
        (Prod.mkHom z (𝟙 _)) ≫ ju.hom) ((Category.id_comp _).trans (Category.comp_id _)).symm).trans
          hH, hH'⟩
    · obtain ⟨H, hH, hH'⟩ := hjv f x hf
      exact ⟨H, (congrArg (fun z ↦ (TensorObj.tensor (K.ux (vect k)) K.wm).map
        (Prod.mkHom (𝟙 _) z) ≫ jv.hom) ((Category.id_comp _).trans (Category.comp_id _)).symm).trans
          hH, hH'⟩
  exact key K.u_eq K.v_eq K.ju K.ju_translation K.jv K.jv_translation iu iv

end FusionFieldTheory.Boundary

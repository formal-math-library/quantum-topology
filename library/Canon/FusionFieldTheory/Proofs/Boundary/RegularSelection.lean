/-
The selection of a cap at the regular boundary.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.PairLabel
import Canon.Lemmas.FusionFieldTheory.Boundary.ProductInvertible
import Canon.FusionFieldTheory.Proofs.Boundary.RegularCapTensor
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeTriangle

/-!
# The selection of a cap at the regular boundary

Let `u` and `v` be the regular boundaries of `C = Vec_G^ω` and of `Cᵐᵒᵖ` in a target, their tensor
product the regular boundary of the product compatibly with the translations of either factor,
and let a zigzag of two squares under the unit be the identity. Then every cap with non-zero
composite with the squares has composite the identity.

* `FusionFieldTheory.Boundary.exists_snake_translations`: the frame of a zigzag.
* `FusionFieldTheory.Boundary.unit_comp_eq_id_of_zigzag`: the selection.
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.VecG
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w w₁ v₁ u₁ u₂

/-- The endomorphisms of a boundary isomorphic to the regular boundary are its conjugated
translations. -/
theorem exists_translationClasses_of_iso {k : Type w} [Field k] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B) (C : FinTensorCat.{w, w, w + 1} k)
    {u : R.pt (vect k) ⟶ R.pt C} (iu : u ≅ R.one (vectRegular C)) :
    ∃ Φ : C.carrier → (u ⟶ u),
      (∀ a b, Φ a = Φ b ↔ Nonempty (a ≅ b)) ∧ Function.Surjective Φ ∧
      Φ (MonoidalCategoryStruct.tensorUnit C.carrier) = 𝟙 u ∧
      (∀ a b, Φ a ≫ Φ b = Φ (MonoidalCategoryStruct.tensorObj b a)) ∧
      ∀ (f : vectRegular C ⟶ vectRegular C) (a : C.carrier),
        Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit C.carrier) ≅ a) →
          Φ a = iu.hom ≫ R.two f ≫ iu.inv := by
  obtain ⟨Φ, hiff, hsurj, hone, hmul, hkey⟩ := exists_translationClasses R C
  refine ⟨fun a => iu.hom ≫ Φ a ≫ iu.inv, fun a b => ?_, fun φ => ?_, ?_, fun a b => ?_,
    fun f a ha => by rw [hkey f a ha]⟩
  · simpa only [cancel_epi, cancel_mono] using hiff a b
  · obtain ⟨a, ha⟩ := hsurj (iu.inv ≫ φ ≫ iu.hom)
    exact ⟨a, by simp [ha]⟩
  · simp [hone]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hmul]

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₂} 2} {hT : IsSymmetricMonoidalComplete T}
  {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  {G : Type} [Group G] [Finite G]

section Selection

variable {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {t : LabelBicat hT oneLabel}
  {ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {uz : TensorObj hT (R.pt (vect k)) (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω))}
  {ux : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (vect k)) (R.pt (VecG.finTensorCat k ω))}
  {wq : TensorObj hT (R.pt (VecG.finTensorCat k ω).mop) (R.pt (VecG.finTensorCat k ω)) (R.pt E)}
  {wm : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E)}
  {wt : TensorObj hT (R.pt E) (R.pt (VecG.finTensorCat k ω)) t}
  {wt' : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt E) t}
  {zu : TripleObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {zt : TripleObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop)
    (R.pt (VecG.finTensorCat k ω))}
  {c : FinBimodCat k (vect k) E}
  (hu : TripleObj.Bracketing zu ue ue ue ue) (ht : TripleObj.Bracketing zt wm wt wq wt')
  (hl : TensorObj.tensorAt ue uz
    ((Functor.const (R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω))).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
  (hr : TensorObj.tensorAt ue ux (𝟭 (R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω)))
    ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
  (κ : TensorObj.tensor ue wq ≅
    (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙ TensorObj.tensor ue wm)
  (adj : R.one c ⊣ R.one P.evaluation)
  {u : R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω)}
  {v : R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω).mop}
  (iu : u ≅ R.one (vectRegular (VecG.finTensorCat k ω)))
  (iv : v ≅ R.one (vectRegular (VecG.finTensorCat k ω).mop))
  (ju : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E))
  (hju : ∀ (f : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
    (a : (VecG.finTensorCat k ω).carrier),
    Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).carrier) ≅ a) →
      ∃ h : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (iu.hom ≫ R.two f ≫ iu.inv) (𝟙 v)) ≫ ju.hom =
            ju.hom ≫ R.two h ∧
          Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
  (jv : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E))
  (hjv : ∀ (f : vectRegular (VecG.finTensorCat k ω).mop ⟶
      vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
    Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
      ∃ h : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 u) (iv.hom ≫ R.two f ≫ iv.inv)) ≫ jv.hom =
            jv.hom ≫ R.two h ∧
          Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
  (β : R.one c ⟶ (TensorObj.tensor ue wq).obj (v, u))
  (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k)))
  (h : BicatCoslice.homMk (X := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
        (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 (R.pt (VecG.finTensorCat k ω)), R.one c))
        (bracketedCell hu ht hr β u) ≫
      BicatCoslice.homMk (Y := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
        (evBesideSelf wt uz (R.one P.evaluation)) (closedCell wt hl ε u) =
    𝟙 (⟨R.pt (VecG.finTensorCat k ω), u⟩ : BicatCoslice (R.pt (vect k))))

include iu iv hju hjv h

include κ in
/-- **The frame of a zigzag.** A zigzag of squares at the regular boundary which is the identity
is a snake with a frame in which the translations of the two boundaries are translations of their
pair in either order. -/
theorem exists_snake_translations :
    ∃ (θ : 𝟙 (R.pt (VecG.finTensorCat k ω)) ≅
        snakeArrow ux wt wt' uz (R.one c) (R.one P.evaluation))
      (i : (TensorObj.tensor ue wq).obj (v, u) ≅ R.one (vectRegular E))
      (Φu : VecG k ω → (u ⟶ u)) (Φv : VecG k ω → (v ⟶ v)),
      (∀ A A', Φu A = Φu A' ↔ Nonempty (A ≅ A')) ∧ Function.Surjective Φu ∧
      Φu (MonoidalCategoryStruct.tensorUnit (VecG k ω)) = 𝟙 u ∧
      Φv (MonoidalCategoryStruct.tensorUnit (VecG k ω)) = 𝟙 v ∧
      (∀ A A', Φu A ≫ Φu A' = Φu (MonoidalCategoryStruct.tensorObj A' A)) ∧
      (∀ a b : VecG k ω, ∃ g : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wq).map (Prod.mkHom (Φv b) (Φu a)) ≫ i.hom = i.hom ≫ R.two g ∧
          Nonempty (g.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (a, MonoidalOpposite.mop b))) ∧
      (snakeFrame hu ht (R.one c) (R.one P.evaluation) θ hl hr).snake β ε = 𝟙 u := by
  obtain ⟨θ, hθ⟩ := exists_snake_eq_id hu ht hl hr β ε h
  obtain ⟨Φu, hiff, hsurj, hu₁, hmul, hkeyu⟩ :=
    exists_translationClasses_of_iso R (VecG.finTensorCat k ω) iu
  obtain ⟨Φv, -, -, hv₁, -, hkeyv⟩ :=
    exists_translationClasses_of_iso R (VecG.finTensorCat k ω).mop iv
  have := simple_unit_vecG (k := k) ω
  have : Simple (MonoidalCategoryStruct.tensorUnit (VecG.finTensorCat k ω).mop.carrier) :=
    simple_unit_mop
  obtain ⟨i, hi⟩ := exists_pairLabel R P (TensorObj.tensor ue wm) Φv Φu ju
    (fun a => by
      obtain ⟨f, hf⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω)) a
      rw [hkeyu f a hf]
      exact hju f a hf)
    jv
    (fun b => by
      obtain ⟨f, hf⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω).mop) b
      rw [hkeyv f b hf]
      exact hjv f b hf)
    (exists_invertible_factor P (exists_inverse_of_simple_vecG ω)
      (Dualizable.exists_eq_smul_id_mop (Dualizable.exists_eq_smul_id_vecG ω)))
  refine ⟨θ, κ.app (v, u) ≪≫ i, Φu, fun b => Φv (MonoidalOpposite.mop b), hiff, hsurj, hu₁, hv₁,
    hmul, fun a b => ?_, hθ⟩
  obtain ⟨g, hg, hg'⟩ := hi a (MonoidalOpposite.mop b)
  refine ⟨g, ?_, hg'⟩
  have hn : (TensorObj.tensor ue wq).map (Prod.mkHom (Φv (MonoidalOpposite.mop b)) (Φu a)) ≫
      κ.hom.app (v, u) = κ.hom.app (v, u) ≫
        (TensorObj.tensor ue wm).map (Prod.mkHom (Φu a) (Φv (MonoidalOpposite.mop b))) :=
    κ.hom.naturality (Prod.mkHom (Φv (MonoidalOpposite.mop b)) (Φu a) : (v, u) ⟶ (v, u))
  rw [Iso.trans_hom, Iso.app_hom, reassoc_of% hn]
  exact (congrArg (κ.hom.app (v, u) ≫ ·) hg).trans (Category.assoc _ _ _).symm

include adj in
/-- **The selection.** When a zigzag of squares at the regular boundary is the identity, every cap
with non-zero composite with the squares has composite the identity. -/
theorem unit_comp_eq_id_of_zigzag :
    ∀ adj' : R.one c ⊣ R.one P.evaluation,
      (∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
        adj'.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          Module.finrank k ((show FGModuleCat.{0} k from
            f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
        adj'.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε = 𝟙 _ := by
  obtain ⟨θ, i, Φu, Φv, hiff, hsurj, hu₁, hv₁, hmul, hpair, hθ⟩ :=
    exists_snake_translations R P hu ht hl hr κ iu iv ju hju jv hjv β ε h
  exact unit_comp_eq_id_of_snakeFrame R hu ht hl hr κ P adj θ i Φu Φv hiff hsurj hu₁ hv₁ hmul
    hpair β ε hθ

end Selection

end FusionFieldTheory.Boundary

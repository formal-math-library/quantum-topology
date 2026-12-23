/-
A zigzag at the regular boundary and its squares.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.FinalZigzag
import Canon.FusionFieldTheory.Proofs.Boundary.RegularDual
import Canon.FusionFieldTheory.Proofs.Boundary.RegularSelection
import Canon.FusionFieldTheory.Proofs.Boundary.TensorTranslations
import Canon.FusionFieldTheory.Proofs.LaxCoslice.BendingLift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# A zigzag at the regular boundary

Let `C` be separable and let the tensor products of boundaries of `C` and `Cᵐᵒᵖ` beside identities
be read by external products. If the evaluation bends by equivalences, its bending of the regular
boundary of `Cᵐᵒᵖ` is left adjoint to the regular boundary of `C`. So the two regular boundaries
carry a zigzag of two squares under the unit which is the identity, and for `C = Vec_G` every cap
with non-zero composite with these squares has composite the identity.

## Main results

* `FusionFieldTheory.Boundary.exists_tensor_whiskerRight_eq`: closing with an evaluation is full.
* `FusionFieldTheory.Boundary.exists_regularZigzag`: the zigzag at the regular boundary.
* `FusionFieldTheory.Boundary.exists_regularSquares`: the squares and their good caps.
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe u₁

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₁} 2} {hT : IsSymmetricMonoidalComplete T}

section Full

variable {e x y m q t : LabelBicat hT oneLabel} {uz : TensorObj hT e x x} {ux : TensorObj hT x e x}
  {wq : TensorObj hT y x q} {wm : TensorObj hT x y m} {wt : TensorObj hT m x t}
  {wt' : TensorObj hT x q t} {zt : TripleObj hT x y x} {ev : m ⟶ e}

/-- **Closing with an evaluation is full.** A cell between two coevaluations beside `x`, closed by
an evaluation, comes from a cell between them. -/
theorem exists_tensor_whiskerRight_eq (ht : TripleObj.Bracketing zt wm wt wq wt')
    (hev : IsEvaluation wm.swap ev) {f f' : e ⟶ q}
    (ψ : snakeArrow ux wt wt' uz f ev ⟶ snakeArrow ux wt wt' uz f' ev) :
    ∃ β : f ⟶ f',
      (TensorObj.tensor ux wt').map (Prod.mkHom (𝟙 (𝟙 x)) β) ▷ evBesideSelf wt uz ev = ψ := by
  let i := (TensorObj.pairFun wt uz).asEquivalence.counitIso.app (ev, 𝟙 x)
  have := isEquivalence_bendBefore_evaluation (t' := t) zt.triple wm ht.left.symm wt
    ht.outerLeft.symm wt' ht.outerRight.symm uz ux hev (isInvertible_id x)
    ((CategoryTheory.Prod.fst _ _).mapIso i) ((CategoryTheory.Prod.snd _ _).mapIso i)
  let G := Bicategory.compose (TensorObj.tensorAt ux wt' ((Functor.const (e ⟶ q)).obj (𝟙 x)) (𝟭 _))
    ((Functor.const (e ⟶ q)).obj (evBesideSelf wt uz ev))
  have : G.IsEquivalence := @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Bicategory.composeCongr (TensorObj.tensorSwap ux wt' _ _) (Iso.refl _)).symm this
  obtain ⟨β, hβ⟩ := G.map_surjective ψ
  refine ⟨β, Eq.trans ?_ hβ⟩
  change _ = _ ▷ _ ≫ _ ◁ 𝟙 _
  rw [Bicategory.whiskerLeft_id, Category.comp_id]
  rfl

end Full

variable {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))

section Zigzag

variable [PerfectField k] {C E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C C.mop E)
  {TA : FinTensorCat.Product C (vect k) C} {o : LabelBicat hT noLabel} {t : LabelBicat hT oneLabel}
  {ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {uz : TensorObj hT (R.pt (vect k)) (R.pt C) (R.pt C)}
  {ux : TensorObj hT (R.pt C) (R.pt (vect k)) (R.pt C)}
  {wq : TensorObj hT (R.pt C.mop) (R.pt C) (R.pt E)}
  {wm : TensorObj hT (R.pt C) (R.pt C.mop) (R.pt E)}
  {wt : TensorObj hT (R.pt E) (R.pt C) t} {wt' : TensorObj hT (R.pt C) (R.pt E) t}
  {zu : TripleObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {zt : TripleObj hT (R.pt C) (R.pt C.mop) (R.pt C)}
  (hu : TripleObj.Bracketing zu ue ue ue ue) (ht : TripleObj.Bracketing zt wm wt wq wt')
  (hl : TensorObj.tensorAt ue uz ((Functor.const (R.pt (vect k) ⟶ R.pt C)).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
  (hr : TensorObj.tensorAt ue ux (𝟭 (R.pt (vect k) ⟶ R.pt C)) ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
  (ho : (labelMap hT (SegalGamma.unitHom oneLabel)).obj o = R.pt (vect k))
  (hx₀ : (labelMap hT (gammaToZero 1)).obj (R.pt C) = o)
  (hue : (labelMap hT (SegalGamma.unitHom twoLabel)).obj o = ue.pair)
  (hzu : (labelMap hT (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
  (hux : (labelMap hT inlLabel).obj (R.pt C) = ux.pair)
  (huz : (labelMap hT inrLabel).obj (R.pt C) = uz.pair)
  (jK : ∀ {Q : FinBimodCat k C E}, ExternalProduct (regular C) (vectRegular C.mop) TA P Q →
    Nonempty ((TensorObj.tensor ux wm).obj (R.one (regular C), R.one (vectRegular C.mop)) ≅
      R.one Q))

include ho hx₀ hue hzu hux huz jK

/-- **The zigzag at the regular boundary.** There is a square `ε` of the evaluation at the regular
boundaries of `C` and `Cᵐᵒᵖ` such that for every coevaluation with trivial snake a square of it has
with `ε` a zigzag under the unit which is the identity. -/
theorem exists_regularZigzag (hC : IsSeparable k C.carrier)
    (hs : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hev : IsEvaluation wm.swap (R.one P.evaluation))
    {u : R.pt (vect k) ⟶ R.pt C} (iu : u ≅ R.one (vectRegular C))
    {v : R.pt (vect k) ⟶ R.pt C.mop} (iv : v ≅ R.one (vectRegular C.mop)) :
    ∃ ε : (TensorObj.tensor ue wm).obj (u, v) ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k)),
      ∀ (c : R.pt (vect k) ⟶ R.pt E)
        (_θ : 𝟙 (R.pt C) ≅ snakeArrow ux wt wt' uz c (R.one P.evaluation)),
        ∃ β : c ⟶ (TensorObj.tensor ue wq).obj (v, u),
          BicatCoslice.homMk (X := ⟨R.pt C, u⟩)
              (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
              ((TensorObj.tensor ux wt').obj (𝟙 (R.pt C), c)) (bracketedCell hu ht hr β u) ≫
            BicatCoslice.homMk (Y := ⟨R.pt C, u⟩) (evBesideSelf wt uz (R.one P.evaluation))
              (closedCell wt hl ε u) =
          𝟙 (⟨R.pt C, u⟩ : BicatCoslice (R.pt (vect k))) := by
  obtain ⟨adj⟩ := nonempty_adjunction_regularVect R hC hs
  obtain ⟨i⟩ := nonempty_iso_tensor_vectRegular_evaluation R P jK
  exact exists_zigzag_eq_id hu ht hl hr ho hx₀ hue hzu hux huz
    ((Canon.BicatAdjunction.ofIsoRight adj iu.symm).ofIsoLeft (i.symm ≪≫ Bicategory.whiskerRightIso
      ((TensorObj.tensor ux wm).mapIso (Iso.prod (Iso.refl _) iv.symm)) _))
    fun ψ => exists_tensor_whiskerRight_eq ht hev ψ

end Zigzag

section Cap

variable [PerfectField k] {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {TA : FinTensorCat.Product (VecG.finTensorCat k ω) (vect k) (VecG.finTensorCat k ω)}
  {TB : FinTensorCat.Product (vect k) (VecG.finTensorCat k ω).mop (VecG.finTensorCat k ω).mop}
  {o : LabelBicat hT noLabel} {t : LabelBicat hT oneLabel}
  {ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {uz : TensorObj hT (R.pt (vect k)) (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω))}
  {ux : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (vect k)) (R.pt (VecG.finTensorCat k ω))}
  {uy : TensorObj hT (R.pt (vect k)) (R.pt (VecG.finTensorCat k ω).mop)
    (R.pt (VecG.finTensorCat k ω).mop)}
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
  (hly : TensorObj.tensorAt ue uy
    ((Functor.const (R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω).mop)).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
  (κ : TensorObj.tensor ue wq ≅
    (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙ TensorObj.tensor ue wm)
  (ho : (labelMap hT (SegalGamma.unitHom oneLabel)).obj o = R.pt (vect k))
  (hx₀ : (labelMap hT (gammaToZero 1)).obj (R.pt (VecG.finTensorCat k ω)) = o)
  (hue : (labelMap hT (SegalGamma.unitHom twoLabel)).obj o = ue.pair)
  (hzu : (labelMap hT (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
  (hux : (labelMap hT inlLabel).obj (R.pt (VecG.finTensorCat k ω)) = ux.pair)
  (huz : (labelMap hT inrLabel).obj (R.pt (VecG.finTensorCat k ω)) = uz.pair)
  (hA : ∀ a : (VecG.finTensorCat k ω).carrier,
    Nonempty (TA.functor.obj (a, MonoidalCategoryStruct.tensorUnit _) ≅ a))
  (hB : ∀ b : (VecG.finTensorCat k ω).mop.carrier,
    Nonempty (TB.functor.obj (MonoidalCategoryStruct.tensorUnit _, b) ≅ b))
  (jK : ∀ {Q : FinBimodCat k (VecG.finTensorCat k ω) E},
    ExternalProduct (regular (VecG.finTensorCat k ω))
        (vectRegular (VecG.finTensorCat k ω).mop) TA P Q →
      Nonempty ((TensorObj.tensor ux wm).obj (R.one (regular (VecG.finTensorCat k ω)),
        R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one Q))
  (jL : ∀ {Q : FinBimodCat k (VecG.finTensorCat k ω).mop E},
    ExternalProduct (vectRegular (VecG.finTensorCat k ω))
        (regular (VecG.finTensorCat k ω).mop) TB P Q →
      Nonempty ((TensorObj.tensor uy wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
        R.one (regular (VecG.finTensorCat k ω).mop)) ≅ R.one Q))
  (adj : R.one c ⊣ R.one P.evaluation)
  (hC : IsSeparable k (VecG.finTensorCat k ω).carrier)
  (hev : IsEvaluation wm.swap (R.one P.evaluation))
  (θ : 𝟙 (R.pt (VecG.finTensorCat k ω)) ≅
    snakeArrow ux wt wt' uz (R.one c) (R.one P.evaluation))

include hu ht hl hr hly ho hx₀ hue hzu hux huz hA hB jK jL adj hC hev θ

/-- **Squares at the regular boundary.** For every `ω` squares of the coevaluation and of the
evaluation at the regular boundaries of `Vec_G^ω` have a zigzag which is the identity; every cap
with non-zero composite with them has composite the identity. -/
theorem exists_regularSquares
    {u : R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω)}
    (iu : u ≅ R.one (vectRegular (VecG.finTensorCat k ω)))
    {v : R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω).mop}
    (iv : v ≅ R.one (vectRegular (VecG.finTensorCat k ω).mop)) :
    ∃ (β : R.one c ⟶ (TensorObj.tensor ue wq).obj (v, u))
      (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))),
      BicatCoslice.homMk (X := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
            (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
            ((TensorObj.tensor ux wt').obj (𝟙 (R.pt (VecG.finTensorCat k ω)), R.one c))
            (bracketedCell hu ht hr β u) ≫
          BicatCoslice.homMk (Y := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
            (evBesideSelf wt uz (R.one P.evaluation)) (closedCell wt hl ε u) =
        𝟙 (⟨R.pt (VecG.finTensorCat k ω), u⟩ : BicatCoslice (R.pt (vect k))) ∧
      (∀ adj' : R.one c ⊣ R.one P.evaluation,
        (∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
          adj'.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε =
              (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
            Module.finrank k ((show FGModuleCat.{0} k from
              f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
          adj'.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε = 𝟙 _) := by
  obtain ⟨ε, hε⟩ := exists_regularZigzag R P hu ht hl hr ho hx₀ hue hzu hux huz jK hC
    (Dualizable.exists_eq_smul_id_vecG ω) hev iu iv
  obtain ⟨β, h⟩ := hε (R.one c) θ
  obtain ⟨Q, ⟨X⟩⟩ := exists_externalProduct (regular (VecG.finTensorCat k ω))
    (vectRegular (VecG.finTensorCat k ω).mop) TA P
  obtain ⟨Q', ⟨X'⟩⟩ := exists_externalProduct (vectRegular (VecG.finTensorCat k ω))
    (regular (VecG.finTensorCat k ω).mop) TB P
  obtain ⟨ju, hju⟩ := exists_tensor_translations_fst R P iu iv hr hA X (jK X).some
  obtain ⟨jv, hjv⟩ := exists_tensor_translations_snd R P iu iv hly hB X' (jL X').some
  exact ⟨β, ε, h, unit_comp_eq_id_of_zigzag R P hu ht hl hr κ adj iu iv ju hju jv hjv β ε h⟩

end Cap

end FusionFieldTheory.Boundary

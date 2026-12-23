/-
The cap at the regular boundary, in a reading with labelled pairs of products.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RegularTwist
import Canon.FusionFieldTheory.Proofs.Boundary.RegularStructure
import Canon.FusionFieldTheory.Proofs.Boundary.RegularZigzag
import Canon.FusionFieldTheory.Proofs.Boundary.TensorTranslations

/-!
# The cap at the regular boundary of a reading

In the model of a target let a reading have labelled pairs of products, read every 1-morphism and
read the evaluation of `Vec_G^ω` as a right adjoint, the object of `Vec_G^ω` being the image of
an object with adjoint elbows. Then there are squares at the regular boundaries with identity
zigzag in the conjugated reading with exact ends, whose caps with non-zero composite have
composite the identity.

## Main results

* `FusionFieldTheory.Boundary.exists_regularSelectedCap`: the selected cap.
-/

open CategoryTheory Simplicial HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat TensorCat.FinBimodCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension FusionFieldTheory.Dualizable
open CobordismLow.Local (model)
open CobordismLow.Slices (HasAdjointElbows)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

variable {C₀ D₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₀))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model D₀))}
  {k : Type} [Field k] [PerfectField k] {R : TCReading k (LabelBicat hM oneLabel)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E}

-- The binders of the structure at the regular boundaries are elaborated against the model.
set_option maxHeartbeats 600000 in
/-- **The selected cap at the regular boundary of a reading.** There are squares `β`, `ε` at the
regular boundaries of a conjugated reading with zigzag the identity, taken at the unit laws and
the exchange of the tensor products with the unit, for which every adjunction with non-zero
circle composite has composite the identity; the pair of the boundaries carries the translations
of either factor, and the bending of the second boundary is left adjoint to the first. -/
theorem exists_regularSelectedCap (hC₀ : IsSymmetricMonoidalComplete C₀) (p : ProductPairs R)
    (o : LabelBicat hM noLabel)
    (ho : SSet.π₀.mk ((labelMap hM (SegalGamma.unitHom oneLabel)).obj o).mark =
      SSet.π₀.mk (R.pt (vect k)).mark)
    (hR : ∀ (A B : FinTensorCat.{0, 0, 1} k) (f : R.pt A ⟶ R.pt B),
      ∃ M, Nonempty (R.one M ≅ f))
    (hC : IsSeparable k (VecG.finTensorCat k ω).carrier)
    (adj : R.one c ⊣ R.one P.evaluation) (hD₀ : IsSymmetricMonoidalComplete D₀)
    (hd : HasDuals D₀) {x₀ : levelPoint (labelCells (model D₀) 1) 0}
    (hel : HasAdjointElbows hN x₀)
    (F : Functor.curry.obj (model D₀) ⟶ Functor.curry.obj (model C₀))
    (hx₀ : SSet.π₀.mk ((targetMap hN hM F oneLabel).obj ⟨x₀⟩).mark =
      SSet.π₀.mk (R.pt (VecG.finTensorCat k ω)).mark) :
    ∃ (x : FinTensorCat.{0, 0, 1} k → LabelBicat hM oneLabel)
      (e : ∀ D : FinTensorCat.{0, 0, 1} k, Bicategory.Equivalence (R.pt D) (x D))
      (ux : ∀ D, TensorObj hM (x D) (x (vect k)) (x D))
      (zu : TripleObj hM (x (vect k)) (x (vect k)) (x (vect k)))
      (t : LabelBicat hM oneLabel)
      (wm : TensorObj hM (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop) (x E))
      (wt : TensorObj hM (x E) (x (VecG.finTensorCat k ω)) t)
      (wt' : TensorObj hM (x (VecG.finTensorCat k ω)) (x E) t)
      (zt : TripleObj hM (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop)
        (x (VecG.finTensorCat k ω)))
      (hu : TripleObj.Bracketing zu (ux (vect k)) (ux (vect k)) (ux (vect k)) (ux (vect k)))
      (ht : TripleObj.Bracketing zt wm wt wm.swap wt')
      (hv : (labelMap hM (SegalGamma.unitHom oneLabel)).obj o = x (vect k))
      (hue : (labelMap hM (SegalGamma.unitHom twoLabel)).obj o = (ux (vect k)).pair)
      (_ : (labelMap hM (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
      (hx : ∀ D, (labelMap hM (gammaToZero 1)).obj (x D) = o ∧
        (labelMap hM inlLabel).obj (x D) = (ux D).pair ∧
        (labelMap hM inrLabel).obj (x D) = (ux D).swap.pair)
      (hl : TensorObj.tensorAt (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap
        ((Functor.const (x (vect k) ⟶ x (VecG.finTensorCat k ω))).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
      (_ : hl = TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap
        ((hx _).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o hue)))
        (hx _).2.2 (hx _).1 (hx _).1 hv)
      (hr : TensorObj.tensorAt (ux (vect k)) (ux (VecG.finTensorCat k ω))
        (𝟭 (x (vect k) ⟶ x (VecG.finTensorCat k ω))) ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
      (_ : hr = TensorObj.unitRightIso (ux (vect k)) (ux (VecG.finTensorCat k ω)) (hx _).2.1
        (hx _).2.1 (hx _).1 (hx _).1 hv)
      (κ : TensorObj.tensor (ux (vect k)) wm.swap ≅
        (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
          TensorObj.tensor (ux (vect k)) wm)
      (_ : κ = exchangeIso (swap_eq_self (ux (vect k)) o hue) rfl)
      (u : x (vect k) ⟶ x (VecG.finTensorCat k ω))
      (hu₁ : u = (R.conj e).one (vectRegular (VecG.finTensorCat k ω)))
      (v : x (vect k) ⟶ x (VecG.finTensorCat k ω).mop)
      (hv₁ : v = (R.conj e).one (vectRegular (VecG.finTensorCat k ω).mop))
      (_ : ∃ ju : (TensorObj.tensor (ux (vect k)) wm).obj (u, v) ≅ (R.conj e).one (vectRegular E),
        ∀ (f : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
          (a : (VecG.finTensorCat k ω).carrier),
          Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
            (VecG.finTensorCat k ω).carrier) ≅ a) →
            ∃ h : vectRegular E ⟶ vectRegular E,
              (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom (eqToHom hu₁ ≫
                  (R.conj e).two f ≫ eqToHom hu₁.symm) (𝟙 v)) ≫ ju.hom =
                ju.hom ≫ (R.conj e).two h ∧
              Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
                P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
      (_ : ∃ jv : (TensorObj.tensor (ux (vect k)) wm).obj (u, v) ≅ (R.conj e).one (vectRegular E),
        ∀ (f : vectRegular (VecG.finTensorCat k ω).mop ⟶ vectRegular (VecG.finTensorCat k ω).mop)
          (b : (VecG.finTensorCat k ω).mop.carrier),
          Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
            (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
            ∃ h : vectRegular E ⟶ vectRegular E,
              (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom (𝟙 u) (eqToHom hv₁ ≫
                  (R.conj e).two f ≫ eqToHom hv₁.symm)) ≫ jv.hom =
                jv.hom ≫ (R.conj e).two h ∧
              Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
                P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
      (_ : Nonempty ((TensorObj.bendBefore (ux (VecG.finTensorCat k ω)).swap wm.swap
        ((R.conj e).one P.evaluation)).obj v ⊣ u))
      (β : (R.conj e).one c ⟶ (TensorObj.tensor (ux (vect k)) wm.swap).obj (v, u))
      (ε : (TensorObj.tensor (ux (vect k)) wm).obj (u, v) ≫ (R.conj e).one P.evaluation ⟶
        𝟙 (x (vect k))),
      IsEvaluation wm.swap ((R.conj e).one P.evaluation) ∧
        BicatCoslice.homMk (X := ⟨x (VecG.finTensorCat k ω), u⟩)
              (Y := ⟨t, (TensorObj.tensor (ux (vect k)) wt).obj
                ((TensorObj.tensor (ux (vect k)) wm).obj (u, v), u)⟩)
              ((TensorObj.tensor (ux (VecG.finTensorCat k ω)) wt').obj
                (𝟙 (x (VecG.finTensorCat k ω)), (R.conj e).one c))
              (bracketedCell hu ht hr β u) ≫
            BicatCoslice.homMk (Y := ⟨x (VecG.finTensorCat k ω), u⟩)
              (evBesideSelf wt (ux (VecG.finTensorCat k ω)).swap ((R.conj e).one P.evaluation))
              (closedCell wt hl ε u) =
          𝟙 (⟨x (VecG.finTensorCat k ω), u⟩ : BicatCoslice (x (vect k))) ∧
        (∀ adjc : (R.conj e).one c ⊣ (R.conj e).one P.evaluation,
          (∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
            adjc.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ (R.conj e).one P.evaluation ≫ ε =
                ((R.conj e).unit (vect k)).inv ≫ (R.conj e).two f ≫
                  ((R.conj e).unit (vect k)).hom →
              Module.finrank k ((show FGModuleCat.{0} k from
                f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
            adjc.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ (R.conj e).one P.evaluation ≫ ε = 𝟙 _) := by
  obtain ⟨x, e, ux, zu, hu, ⟨hv, hue, hzu⟩, hx, -, h⟩ := exists_regularStructure hC₀ p o ho
  obtain ⟨t, wm, wt, wt', zt, ht, -, ⟨TA, hTA, jK⟩, ⟨TB, hTB, jL⟩, hevs⟩ := h P
  have : IsSemisimple (VecG.finTensorCat k ω).carrier :=
    (VecG.isFusion (k := k) (ω := ω)).toIsMultifusion.toIsSemisimple
  have hev : IsEvaluation wm.swap ((R.conj e).one P.evaluation) := (hevs (fun f => hR _ _ f)).2
  obtain ⟨adj₀⟩ := R.nonempty_adjunction_conj e adj
  have hs := (hx (vect k)).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o hue))
  let hl := TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap hs
    (hx _).2.2 (hx _).1 (hx _).1 hv
  let hr := TensorObj.unitRightIso (ux (vect k)) (ux (VecG.finTensorCat k ω)) (hx _).2.1
    (hx _).2.1 (hx _).1 (hx _).1 hv
  let hly := TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω).mop).swap hs
    (hx _).2.2 (hx _).1 (hx _).1 hv
  let κ := exchangeIso (wm := wm) (swap_eq_self (ux (vect k)) o hue) rfl
  obtain ⟨θ⟩ := nonempty_iso_snakeArrow_of_hasAdjointElbows (wt' := wt')
    (c := (R.conj e).one c) ht hv (hx _).1 (hx _).2.1 (hx _).2.2 hD₀ hd hel F hx₀ (e _) adj₀ hev
  obtain ⟨β, ε, hzig, hwit⟩ := exists_regularSquares (R.conj e) P hu ht hl hr hly κ hv
    (hx _).1 hue hzu (hx _).2.1 (hx _).2.2 hTA hTB (fun Z => jK Z) (fun Z => jL Z) adj₀ hC hev θ
    (Iso.refl ((R.conj e).one (vectRegular (VecG.finTensorCat k ω))))
    (Iso.refl ((R.conj e).one (vectRegular (VecG.finTensorCat k ω).mop)))
  obtain ⟨X, ⟨hX⟩⟩ := exists_externalProduct (regular (VecG.finTensorCat k ω))
    (vectRegular (VecG.finTensorCat k ω).mop) TA P
  obtain ⟨X', ⟨hX'⟩⟩ := exists_externalProduct (vectRegular (VecG.finTensorCat k ω))
    (regular (VecG.finTensorCat k ω).mop) TB P
  have hju := exists_tensor_translations_fst (R.conj e) P
    (Iso.refl ((R.conj e).one (vectRegular (VecG.finTensorCat k ω))))
    (Iso.refl ((R.conj e).one (vectRegular (VecG.finTensorCat k ω).mop))) hr hTA hX (jK hX).some
  have hjv := exists_tensor_translations_snd (R.conj e) P
    (Iso.refl ((R.conj e).one (vectRegular (VecG.finTensorCat k ω))))
    (Iso.refl ((R.conj e).one (vectRegular (VecG.finTensorCat k ω).mop))) hly hTB hX' (jL hX').some
  obtain ⟨jb⟩ := nonempty_iso_bendBefore_vectRegular (R.conj e) P (fun Z => jK Z)
  obtain ⟨adjb⟩ := nonempty_adjunction_regularVect (R.conj e) hC
    (Dualizable.exists_eq_smul_id_vecG ω)
  refine ⟨x, e, ux, zu, t, wm, wt, wt', zt, hu, ht, hv, hue, hzu, hx, hl, rfl, hr, rfl, κ, rfl, _,
    rfl, _, rfl, hju, hjv, ⟨adjb.ofIsoLeft jb.symm⟩, β, ε, hev, hzig, ?_⟩
  as_aux_lemma => exact hwit

end FusionFieldTheory.Boundary

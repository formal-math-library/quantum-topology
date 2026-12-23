/-
The labelled tensor products at the regular boundaries in the model of a target.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.ModelBracketing
import Canon.FusionFieldTheory.Proofs.Boundary.PairData
import Canon.FusionFieldTheory.Proofs.Boundary.PairLift
import Canon.FusionFieldTheory.Proofs.Boundary.RegularEvaluation
import Canon.FusionFieldTheory.Proofs.Boundary.TensorTranslations
import Canon.FusionFieldTheory.Proofs.Boundary.UnitNormal
import Canon.Lemmas.FusionFieldTheory.Boundary.ProductFlip
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat

/-!
# The labelled tensor products at the regular boundaries

In the model of a target, a reading with labelled pairs of products is conjugate to one whose
objects lie over one object over no labels, the object of vector spaces being its unit. There the
tensor products with the unit are the objects put in one of two places and satisfy the unit laws,
and every product of `C` and `Cᵐᵒᵖ` is a tensor product with bracketings, in which external
products of bimodule categories, with a unit factor on either side, are tensor products of
1-morphisms, and the evaluation bimodule category of a semisimple `C` is an evaluation.

## Main results

* `FusionFieldTheory.Boundary.nonempty_tensor_iso_of_connections`: products along connected pairs.
* `FusionFieldTheory.Boundary.exists_regularStructure`: the tensor products and bracketings.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension FusionFieldTheory.Dualizable
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

section Tensors

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hT : IsSymmetricMonoidalComplete T}
  {k : Type} [Field k] {R : TCReading k (LabelBicat hT oneLabel)}

/-- External products whose factors and product are images along connected pairs are the tensor
products of their factors. -/
theorem nonempty_tensor_iso_of_connections
    {C C' D D' E E' : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C C'} {N : FinBimodCat k D D'}
    {Q : FinBimodCat k E E'} {w : TensorObj hT (R.pt C) (R.pt D) (R.pt E)}
    {w' : TensorObj hT (R.pt C') (R.pt D') (R.pt E')} {q q' : LabelBicat hT twoLabel}
    {a : (labelMap hT fstLabel).obj q ⟶ R.pt C} {b : (labelMap hT sndLabel).obj q ⟶ R.pt D}
    {c : (labelMap hT gammaFold).obj q ⟶ R.pt E} {a' : (labelMap hT fstLabel).obj q' ⟶ R.pt C'}
    {b' : (labelMap hT sndLabel).obj q' ⟶ R.pt D'} {c' : (labelMap hT gammaFold).obj q' ⟶ R.pt E'}
    {Θ : q ⟶ w.pair} (hΘ : IsInvertible Θ) {Θ' : q' ⟶ w'.pair}
    (h : Nonempty ((labelHom hT fstLabel rfl w.fst_eq).obj Θ ≅ a) ∧
      Nonempty ((labelHom hT sndLabel rfl w.snd_eq).obj Θ ≅ b) ∧
      Nonempty ((labelHom hT gammaFold rfl w.fold_eq).obj Θ ≅ c))
    (h' : Nonempty ((labelHom hT fstLabel rfl w'.fst_eq).obj Θ' ≅ a') ∧
      Nonempty ((labelHom hT sndLabel rfl w'.snd_eq).obj Θ' ≅ b') ∧
      Nonempty ((labelHom hT gammaFold rfl w'.fold_eq).obj Θ' ≅ c'))
    (hsq : ∃ u : q ⟶ q', Nonempty ((labelHom hT fstLabel rfl rfl).obj u ≫ a' ≅ a ≫ R.one M) ∧
      Nonempty ((labelHom hT sndLabel rfl rfl).obj u ≫ b' ≅ b ≫ R.one N) ∧
      Nonempty ((labelHom hT gammaFold rfl rfl).obj u ≫ c' ≅ c ≫ R.one Q)) :
    Nonempty ((TensorObj.tensor w w').obj (R.one M, R.one N) ≅ R.one Q) := by
  obtain ⟨u, ⟨s₀⟩, ⟨s₁⟩, ⟨s₂⟩⟩ := hsq
  obtain ⟨⟨i₀⟩, ⟨i₁⟩, ⟨i₂⟩⟩ := h
  obtain ⟨⟨j₀⟩, ⟨j₁⟩, ⟨j₂⟩⟩ := h'
  exact nonempty_tensor_iso_of_squares w w' hΘ Θ' u
    ⟨Bicategory.whiskerLeftIso _ j₀ ≪≫ s₀ ≪≫ Bicategory.whiskerRightIso i₀.symm _⟩
    ⟨Bicategory.whiskerLeftIso _ j₁ ≪≫ s₁ ≪≫ Bicategory.whiskerRightIso i₁.symm _⟩
    ⟨Bicategory.whiskerLeftIso _ j₂ ≪≫ s₂ ≪≫ Bicategory.whiskerRightIso i₂.symm _⟩

end Tensors

variable {C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₀))}
  {k : Type} [Field k] {R : TCReading k (LabelBicat hM oneLabel)}

/-- **The labelled tensor products at the regular boundaries.** In the model, a reading with
labelled pairs of products conjugates to one with exact ends: tensor products with the unit and
their laws, and for every product of `C` and `Cᵐᵒᵖ` the bracketed tensor products, with external
products labelled by tensor products of 1-morphisms on either side; if the reading is surjective on
1-morphisms and `C` is semisimple, the evaluation is an evaluation in both orders. -/
theorem exists_regularStructure (hC₀ : IsSymmetricMonoidalComplete C₀) (p : ProductPairs R)
    (o : LabelBicat hM noLabel)
    (ho : SSet.π₀.mk ((labelMap hM (SegalGamma.unitHom oneLabel)).obj o).mark =
      SSet.π₀.mk (R.pt (vect k)).mark) :
    ∃ (x : FinTensorCat.{0, 0, 1} k → LabelBicat hM oneLabel)
      (e : ∀ D : FinTensorCat.{0, 0, 1} k, Bicategory.Equivalence (R.pt D) (x D))
      (ux : ∀ D, TensorObj hM (x D) (x (vect k)) (x D))
      (zu : TripleObj hM (x (vect k)) (x (vect k)) (x (vect k))),
      TripleObj.Bracketing zu (ux (vect k)) (ux (vect k)) (ux (vect k)) (ux (vect k)) ∧
      ((labelMap hM (SegalGamma.unitHom oneLabel)).obj o = x (vect k) ∧
        (labelMap hM (SegalGamma.unitHom twoLabel)).obj o = (ux (vect k)).pair ∧
        (labelMap hM (SegalGamma.unitHom threeLabel)).obj o = zu.triple) ∧
      (∀ D, (labelMap hM (gammaToZero 1)).obj (x D) = o ∧
        (labelMap hM inlLabel).obj (x D) = (ux D).pair ∧
        (labelMap hM inrLabel).obj (x D) = (ux D).swap.pair) ∧
      (∀ D, Nonempty (TensorObj.tensorAt (ux (vect k)) (ux D).swap
          ((Functor.const (x (vect k) ⟶ x D)).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _) ∧
        Nonempty (TensorObj.tensorAt (ux (vect k)) (ux D) (𝟭 (x (vect k) ⟶ x D))
          ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)) ∧
      ∀ {C E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C C.mop E),
        ∃ (t : LabelBicat hM oneLabel) (wm : TensorObj hM (x C) (x C.mop) (x E))
          (wt : TensorObj hM (x E) (x C) t) (wt' : TensorObj hM (x C) (x E) t)
          (zt : TripleObj hM (x C) (x C.mop) (x C)),
          TripleObj.Bracketing zt wm wt wm.swap wt' ∧
          Nonempty (TensorObj.tensor (ux (vect k)) wm.swap ≅
            (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
              TensorObj.tensor (ux (vect k)) wm) ∧
          (∃ U : FinTensorCat.Product C (vect k) C,
            (∀ a : C.carrier,
              Nonempty (U.functor.obj (a, MonoidalCategoryStruct.tensorUnit _) ≅ a)) ∧
            ∀ {M : FinBimodCat k C C} {N : FinBimodCat k (vect k) C.mop} {Q : FinBimodCat k C E},
              ExternalProduct M N U P Q → Nonempty ((TensorObj.tensor (ux C) wm).obj
                ((R.conj e).one M, (R.conj e).one N) ≅ (R.conj e).one Q)) ∧
          (∃ U : FinTensorCat.Product (vect k) C.mop C.mop,
            (∀ b : C.mop.carrier,
              Nonempty (U.functor.obj (MonoidalCategoryStruct.tensorUnit _, b) ≅ b)) ∧
            ∀ {M : FinBimodCat k (vect k) C} {N : FinBimodCat k C.mop C.mop}
              {Q : FinBimodCat k C.mop E},
              ExternalProduct M N U P Q → Nonempty ((TensorObj.tensor (ux C.mop).swap wm).obj
                ((R.conj e).one M, (R.conj e).one N) ≅ (R.conj e).one Q)) ∧
          ((∀ {D D' : FinTensorCat.{0, 0, 1} k} (f : R.pt D ⟶ R.pt D'),
              ∃ M, Nonempty (R.one M ≅ f)) → ∀ [PerfectField k] [IsSemisimple C.carrier],
            IsEvaluation wm ((R.conj e).one P.evaluation) ∧
              IsEvaluation wm.swap ((R.conj e).one P.evaluation)) := by
  let ι := (labelMap hM (SegalGamma.unitHom oneLabel)).obj o
  have hι : (labelMap hM (gammaToZero 1)).obj ι = o :=
    (labelMap_obj_comp hM (h := 𝟙 noLabel) (SegalGamma.hom_ext (by decide +revert)) o).symm.trans
      (obj_idLabel o)
  -- the ends over `o`
  have hends : ∀ D : FinTensorCat.{0, 0, 1} k, ∃ y : LabelBicat hM oneLabel,
      (labelMap hM (gammaToZero 1)).obj y = o ∧
        SSet.π₀.mk (R.pt D).mark = SSet.π₀.mk y.mark ∧ (D = vect k → y = ι) := fun D => by
    by_cases h : D = vect k
    · subst h
      exact ⟨ι, hι, ho.symm, fun _ => rfl⟩
    · obtain ⟨y, h₁, h₂⟩ := exists_obj_over hC₀ o (R.pt D)
      exact ⟨y, h₁, h₂, fun e => absurd e h⟩
  choose x hx hπ hxv using hends
  choose f hf using fun D => exists_invertible_of_π₀_eq (hπ D)
  choose e he using fun D => isInvertible_iff_exists_equivalence.1 (hf D)
  have hv : (labelMap hM (SegalGamma.unitHom oneLabel)).obj o = x (vect k) :=
    (hxv _ rfl).symm
  have comp : ∀ {m m' m'' : SegalGamma} {g : m ⟶ m'} {g' : m' ⟶ m''} (h : m ⟶ m'')
      (e : g ≫ g' = h) (z : LabelBicat hM m),
      (labelMap hM g').obj ((labelMap hM g).obj z) = (labelMap hM h).obj z :=
    fun _ e z => (labelMap_obj_comp hM e z).symm
  let ux : ∀ D, TensorObj hM (x D) (x (vect k)) (x D) := fun D =>
    ⟨(labelMap hM inlLabel).obj (x D),
      (comp (𝟙 oneLabel) (SegalGamma.hom_ext (by decide +revert)) _).trans (obj_idLabel _),
      (comp unitLabel (SegalGamma.hom_ext (by decide +revert)) _).trans (obj_unitLabel (hx D) hv),
      (comp (𝟙 oneLabel) (SegalGamma.hom_ext (by decide +revert)) _).trans (obj_idLabel _)⟩
  have img : ∀ {l : SegalGamma} (g : oneLabel ⟶ l), (labelMap hM g).obj (x (vect k)) =
      (labelMap hM (SegalGamma.unitHom l)).obj o := fun g =>
    (congrArg _ hv.symm).trans (comp _ (SegalGamma.hom_zero_ext _ _) o)
  have hue : (labelMap hM (SegalGamma.unitHom twoLabel)).obj o = (ux (vect k)).pair :=
    (img inlLabel).symm
  let zu : TripleObj hM (x (vect k)) (x (vect k)) (x (vect k)) :=
    ⟨(labelMap hM (SegalGamma.unitHom threeLabel)).obj o,
      (obj_image_unit _ o).trans hv, (obj_image_unit _ o).trans hv,
      (obj_image_unit _ o).trans hv⟩
  have hbr : ∀ g : threeLabel ⟶ twoLabel,
      (labelMap hM g).obj ((labelMap hM (SegalGamma.unitHom threeLabel)).obj o) =
        (ux (vect k)).pair :=
    fun g => (obj_image_unit g o).trans hue
  let p' := p.conj e
  -- the connections normalised at the units
  obtain ⟨c', hc', hsq, hright, hleft⟩ := exists_normalisedConnections (R.conj e) ux
    (fun {D E} f => ⟨(TensorObj.unitRightIso (ux D) (ux E) rfl rfl (hx D) (hx E) hv).app f⟩)
    p'.invertible p'.squares p'.flips
  have hswap : ∀ D, (labelMap hM inrLabel).obj (x D) = (ux D).swap.pair := fun D =>
    (comp (g := inlLabel) (g' := TensorObj.swapLabel) inrLabel
      (SegalGamma.hom_ext (by decide +revert)) (x D)).symm
  refine ⟨x, e, ux, zu, ⟨hbr _, hbr _, hbr _, hbr _⟩, ⟨hv, hue, rfl⟩,
    fun D => ⟨hx D, rfl, hswap D⟩, fun D => ⟨⟨?_⟩, ⟨?_⟩⟩, fun {C E} P => ?_⟩
  · exact TensorObj.unitLeftIso (ux (vect k)) (ux D).swap ((img inrLabel).trans hue)
      (hswap D) (hx _) (hx D) hv
  · exact TensorObj.unitRightIso (ux (vect k)) (ux D) rfl rfl (hx _) (hx D) hv
  obtain ⟨wm, Θ, -, iΘ⟩ := exists_pairLift hC₀ ((hx C.mop).trans (hx C).symm)
    ((hx E).trans (hx C).symm) (p'.invertible P).1 (p'.invertible P).2.1 (hc' P)
  obtain ⟨t, wt, wt', zt, ht, hκ⟩ :=
    exists_modelBracketing hC₀ (swap_eq_self (ux (vect k)) o hue) wm
  refine ⟨t, wm, wt, wt', zt, ht, hκ, ?_, ?_, fun hsurj => ?_⟩
  · obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
    obtain ⟨Θu, hΘu, iu⟩ := hright hU
    obtain ⟨ψ, -⟩ := hU
    exact ⟨U, fun a => ⟨ψ a⟩, fun Z => nonempty_tensor_iso_of_connections hΘu iu iΘ (hsq Z)⟩
  · obtain ⟨U₀, hU₀⟩ := C.mop.exists_product_isRightUnit
    obtain ⟨U, hflip⟩ := exists_isFlip U₀
    obtain ⟨Θu, hΘu, iu⟩ := hleft hU₀ hflip
    obtain ⟨ψ, -⟩ := hU₀
    obtain ⟨φ, -⟩ := hflip
    exact ⟨U, fun b => ⟨(φ b _).symm ≪≫ ψ b⟩,
      fun Z => nonempty_tensor_iso_of_connections hΘu iu iΘ (hsq Z)⟩
  · intro _ _
    exact isEvaluation_evaluation (R := R.conj e)
      (fun U => ⟨(p'.invertible U).1, (p'.invertible U).2.1, hc' U⟩) hsq o
      (congrArg (fun z => SSet.π₀.mk z.mark) hv)
      (fun f => TCReading.exists_conj_one_iso R e hsurj f) P iΘ

end FusionFieldTheory.Boundary

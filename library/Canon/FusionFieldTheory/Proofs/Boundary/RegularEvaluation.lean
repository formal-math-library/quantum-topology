/-
The evaluation bimodule category is read as an evaluation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorLabels
import Canon.FusionFieldTheory.Proofs.Boundary.PairData
import Canon.FusionFieldTheory.Proofs.Boundary.PairingEvaluation
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingReflect
import Canon.Lemmas.FusionFieldTheory.Dualizable.StandardPairing
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The evaluation at the regular boundary

A reading of bimodule categories in a target with connected pairs for the products of tensor
categories gives a monoidal reading in the homotopy category of the target. The evaluation and
coevaluation bimodule categories are simply transitive in each factor, so for a semisimple `C` the
evaluation is that of an exact pairing up to an automorphism of a factor, and is an evaluation in
both orders on every named pair connected to the product of `C` and `Cᵐᵒᵖ`.

## Main results

* `FusionFieldTheory.Boundary.exists_monoidalReading`: the monoidal reading.
* `FusionFieldTheory.Boundary.isEvaluation_evaluation`: the evaluations.
-/

open CategoryTheory HigherCat MonoidalCategory TensorCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable FusionFieldTheory.LabelClasses
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe u

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hT : IsSymmetricMonoidalComplete T}

section Classes

/-- An invertible 1-morphism has an invertible class. -/
theorem isIso_cls {m : ℕ} {x y : LabelBicat hT (m : SegalGamma)} {f : x ⟶ y}
    (hf : IsInvertible f) : IsIso (cls hT f) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hf
  exact ⟨cls hT g, (cls_comp f g).symm.trans ((cls_congr i.symm).trans (cls_id x)),
    (cls_comp g f).symm.trans ((cls_congr j).trans (cls_id y))⟩

/-- The tensor product of the components of a 1-morphism of named pairs is its fold. -/
theorem map_comp_pairTensorIso (hP : SegalDiagram (LabelClasses.diagram hT))
    {a b c a' b' c' : LabelBicat hT oneLabel} (w : TensorObj hT a b c)
    (w' : TensorObj hT a' b' c') (v : w.pair ⟶ w'.pair) {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (hf : Nonempty ((labelHom hT fstLabel w.fst_eq w'.fst_eq).obj v ≅ f))
    (hg : Nonempty ((labelHom hT sndLabel w.snd_eq w'.snd_eq).obj v ≅ g))
    (hh : Nonempty ((labelHom hT gammaFold w.fold_eq w'.fold_eq).obj v ≅ h)) :
    hP.tensorFunctor.map (CategoryTheory.Prod.mkHom (cls hT f) (cls hT g)) ≫
        (pairTensorIso hP w').hom = (pairTensorIso hP w).hom ≫ cls hT h := by
  obtain ⟨i⟩ := hf
  obtain ⟨j⟩ := hg
  obtain ⟨l⟩ := hh
  rw [← cls_congr ((TensorObj.tensor w w').mapIso (Iso.prod i.symm j.symm) ≪≫
      (TensorObj.pairIso w w').app v ≪≫ l), cls_tensor hP w w' f g, Iso.hom_inv_id_assoc]

end Classes

section Moves

variable {D : Type*} [Category D] [MonoidalCategory D] {a b c a' b' c' x y z x' y' z' : D}

/-- A square of connected products read through the connections. -/
theorem tensorHom_comp_connected (α : a ≅ x) (β : b ≅ y) (γ : c ≅ z) (α' : a' ≅ x')
    (β' : b' ≅ y') (γ' : c' ≅ z') {q₀ : a ⟶ a'} {q₁ : b ⟶ b'} {q₂ : c ⟶ c'} {M : x ⟶ x'}
    {N : y ⟶ y'} {Q : z ⟶ z'} (h₀ : q₀ ≫ α'.hom = α.hom ≫ M) (h₁ : q₁ ≫ β'.hom = β.hom ≫ N)
    (h₂ : q₂ ≫ γ'.hom = γ.hom ≫ Q) {t : a ⊗ b ≅ c} {t' : a' ⊗ b' ≅ c'}
    (h : (q₀ ⊗ₘ q₁) ≫ t'.hom = t.hom ≫ q₂) :
    (M ⊗ₘ N) ≫ ((α'.symm ⊗ᵢ β'.symm) ≪≫ t' ≪≫ γ').hom =
      ((α.symm ⊗ᵢ β.symm) ≪≫ t ≪≫ γ).hom ≫ Q := by
  rw [← Iso.inv_comp_eq] at h₀ h₁
  subst h₀ h₁
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h, h₂]

/-- A pair joined to a connected product by its connections is that product. -/
theorem connected_eq (α : a ≅ x) (β : b ≅ y) (γ : c ≅ z) {t : a ⊗ b ≅ c} {w : x ⊗ y ≅ z}
    (h : (α.hom ⊗ₘ β.hom) ≫ w.hom = t.hom ≫ γ.hom) :
    ((α.symm ⊗ᵢ β.symm) ≪≫ t ≪≫ γ).hom = w.hom := by
  simp [← h]

end Moves

variable {k : Type} [Field k] {R : TCReading k (LabelBicat hT oneLabel)}
  {p : ∀ {D D' E : FinTensorCat.{0, 0, 1} k}, FinTensorCat.Product D D' E →
    LabelBicat hT twoLabel}
  {a : ∀ {D D' E : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' E),
    (labelMap hT fstLabel).obj (p U) ⟶ R.pt D}
  {b : ∀ {D D' E : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' E),
    (labelMap hT sndLabel).obj (p U) ⟶ R.pt D'}
  {c : ∀ {D D' E : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' E),
    (labelMap hT gammaFold).obj (p U) ⟶ R.pt E}

section Reading

variable (hinv : ∀ {D D' E : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' E),
    IsInvertible (a U) ∧ IsInvertible (b U) ∧ IsInvertible (c U))
  (hsq : ∀ {D D₁ D' D₁' E E₁ : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k D D₁}
    {N : FinBimodCat k D' D₁'} {U : FinTensorCat.Product D D' E}
    {U₁ : FinTensorCat.Product D₁ D₁' E₁} {Q : FinBimodCat k E E₁},
    FinBimodCat.ExternalProduct M N U U₁ Q → ∃ u : p U ⟶ p U₁,
      Nonempty ((labelHom hT fstLabel rfl rfl).obj u ≫ a U₁ ≅ a U ≫ R.one M) ∧
      Nonempty ((labelHom hT sndLabel rfl rfl).obj u ≫ b U₁ ≅ b U ≫ R.one N) ∧
      Nonempty ((labelHom hT gammaFold rfl rfl).obj u ≫ c U₁ ≅ c U ≫ R.one Q))
  (o : LabelBicat hT noLabel)
  (ho : SSet.π₀.mk ((labelMap hT (SegalGamma.unitHom oneLabel)).obj o).mark =
    SSet.π₀.mk (R.pt (vect k)).mark)
  (hsurj : ∀ {D E : FinTensorCat.{0, 0, 1} k} (f : R.pt D ⟶ R.pt E),
    ∃ M, Nonempty (R.one M ≅ f))

include hinv hsq o ho hsurj

/-- **The evaluation is an evaluation.** On a named pair connected to the product of a semisimple
`C` and `Cᵐᵒᵖ`, the evaluation bimodule category is read as an evaluation in both orders. -/
theorem isEvaluation_evaluation [PerfectField k] {C E : FinTensorCat.{0, 0, 1} k}
    [IsSemisimple C.carrier] (P : FinTensorCat.Product C C.mop E)
    {w : TensorObj hT (R.pt C) (R.pt C.mop) (R.pt E)} {Θ : p P ⟶ w.pair}
    (iΘ : Nonempty ((labelHom hT fstLabel rfl w.fst_eq).obj Θ ≅ a P) ∧
      Nonempty ((labelHom hT sndLabel rfl w.snd_eq).obj Θ ≅ b P) ∧
      Nonempty ((labelHom hT gammaFold rfl w.fold_eq).obj Θ ≅ c P)) :
    IsEvaluation w (R.one P.evaluation) ∧ IsEvaluation w.swap (R.one P.evaluation) := by
  have hP := LabelClasses.segalDiagram hT o
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  -- the connections as isomorphisms
  let α := fun {D D' X : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' X) =>
    @asIso _ _ _ _ (cls hT (a U)) (isIso_cls (hinv U).1)
  let β := fun {D D' X : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' X) =>
    @asIso _ _ _ _ (cls hT (b U)) (isIso_cls (hinv U).2.1)
  let γ := fun {D D' X : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' X) =>
    @asIso _ _ _ _ (cls hT (c U)) (isIso_cls (hinv U).2.2)
  let χ := fun {D D' X : FinTensorCat.{0, 0, 1} k} (U : FinTensorCat.Product D D' X) =>
    ((α U).symm ⊗ᵢ (β U).symm) ≪≫ (pairTensorIso hP (ownPair (p U))) ≪≫ γ U
  -- the unit
  obtain ⟨f₀, hf₀⟩ := exists_invertible_of_π₀_eq ho
  let ι : 𝟙_ (gammaLevel (LabelClasses.diagram hT) 1) ≅ lbl hT (R.pt (vect k)) :=
    (gammaPr (LabelClasses.diagram hT) gammaFromZero).mapIso (hP.zeroIso _ (lbl hT o)) ≪≫
      eqToIso (pr_lbl gammaFromZero (congrArg (fun g => (labelMap hT g).obj o)
        (SegalGamma.hom_zero_ext gammaFromZero (SegalGamma.unitHom oneLabel)))) ≪≫
      @asIso _ _ _ _ (cls hT f₀) (isIso_cls hf₀)
  obtain ⟨T₀, -⟩ := FinTensorCat.exists_product_isRightUnit (C := vect.{0} k)
  obtain ⟨ι', hι'⟩ := exists_unit_prod ι (χ T₀)
  let W : MonoidalReading k (gammaLevel (LabelClasses.diagram hT) 1) :=
    { pt := fun D => lbl hT (R.pt D)
      one := fun M => cls hT (R.one M)
      one_eq_iff := ⟨fun h => R.nonempty_iso_iff.1 (nonempty_iso_of_cls_eq h),
        fun h => cls_congr (R.nonempty_iso_iff.2 h).some⟩
      exists_one := fun φ => by
        obtain ⟨f, rfl⟩ := exists_cls_eq φ
        obtain ⟨M, ⟨i⟩⟩ := hsurj f
        exact ⟨M, cls_congr i⟩
      one_regular := fun D => (cls_congr (R.unit D)).trans (cls_id _)
      one_comp := fun q => (cls_congr (R.comp q).symm).trans (cls_comp _ _)
      unit := ι'
      prod := χ
      prod_natural := fun {D D' X D₁ D₁' X₁ M N U U₁ Q} e => by
        obtain ⟨u, ⟨s₀⟩, ⟨s₁⟩, ⟨s₂⟩⟩ := hsq e
        have h₀ := (cls_comp _ _).symm.trans ((cls_congr s₀).trans (cls_comp _ _))
        have h₁ := (cls_comp _ _).symm.trans ((cls_congr s₁).trans (cls_comp _ _))
        have h₂ := (cls_comp _ _).symm.trans ((cls_congr s₂).trans (cls_comp _ _))
        exact tensorHom_comp_connected (α U) (β U) (γ U) (α U₁) (β U₁) (γ U₁) h₀ h₁ h₂
          (map_comp_pairTensorIso hP (ownPair (p U)) (ownPair (p U₁)) u
            ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ ⟨Iso.refl _⟩)
      unit_prod := ⟨T₀, hι'⟩ }
  -- the exact pairing
  have := C.isSemisimple_mop
  obtain ⟨E', ⟨T'⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.mop C
  obtain ⟨n, hn₁, hn₂⟩ := exists_evaluation_transitive P
  obtain ⟨m, hm₁, hm₂⟩ := exists_coevaluation_transitive T'
  have hw : (χ P).hom = (pairTensorIso hP w).hom :=
    connected_eq (α P) (β P) (γ P)
      (map_comp_pairTensorIso hP (ownPair (p P)) w Θ iΘ.1 iΘ.2.1 iΘ.2.2)
  obtain ⟨e, z, -, he⟩ := W.exists_exactPairing_correction P T' P.evaluation T'.coevaluation n
    hn₁ hn₂ m hm₁ hm₂
  let e' : ExactPairing (lbl hT (R.pt C.mop)) (lbl hT (R.pt C)) :=
    @exactPairingCongrLeft _ _ _ _ _ _ e z.symm
  have he' : cls hT (R.one P.evaluation) =
      (pairTensorIso hP w).inv ≫ e'.evaluation' ≫ ι'.hom := by
    rw [Iso.eq_inv_comp, ← hw]
    change _ = (lbl hT (R.pt C) ◁ z.inv ≫ e.evaluation') ≫ ι'.hom
    rw [he, whiskerLeft_inv_hom_assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact ((congrArg (_ ≫ ·) W.unit.inv_hom_id).trans (Category.comp_id _)).symm
  refine ⟨isEvaluation_of_exactPairing hP w _ ⟨e', ι', he'⟩,
    isEvaluation_of_exactPairing hP w.swap _ ⟨@BraidedCategory.exactPairing_swap _ _ _ _ _ _ e',
      ι', ?_⟩⟩
  rw [Iso.eq_inv_comp, pairTensorIso_swap hP w, Category.assoc, he', Iso.hom_inv_id_assoc]
  exact (Category.assoc _ _ _).symm

end Reading

end FusionFieldTheory.Boundary

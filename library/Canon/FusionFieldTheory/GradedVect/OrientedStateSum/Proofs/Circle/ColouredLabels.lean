/-
The labels of circles with a loop moved past one of their two middle points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Cap
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleDegrees

/-!
# The labels of coloured circles

A label `x` into the vector spaces is that of a circle whose middle is moved by a cell `M` when the
cap followed by `M` and the cup is `x` composed at the evaluation.  Without a move it is the
transpose of the composite of the halves.  Moved by a translation by `(g, 1)` with `g ≠ 1`, as the
middle is when a member of a faithful action at the first boundary stands beside the identity of
the second, it receives no morphism from the selected label.

## Main results

* `FusionFieldTheory.Boundary.nonempty_iso_of_circle`: **the label of the circle.**
* `FusionFieldTheory.Boundary.eq_zero_of_translated_circle`: **a translated circle.**
* `FusionFieldTheory.Boundary.eq_zero_of_moved_circle`: **a moved circle.**
* `FusionFieldTheory.Boundary.RegularCap.eq_zero_of_coloured_circle`: **a coloured circle.**
-/

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open MonoidalOpposite TensorCat TensorCat.FinBimodCat TensorCat.VecG
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}

section Halves

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {R : Dualizable.TCReading k B} {c : FinBimodCat k (vect k) E}
  {adj : R.one c ⊣ R.one P.evaluation} {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
  {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))} {h : CircleHalves P R adj φ ε}
  {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite c P.evaluation Q)
  (T : (c ⟶ c) ≌ (Q ⟶ regular (vect k)))
  (hTR : ∀ Y, R.two Y ▷ R.one P.evaluation ≫ h.adj'.counit =
    (R.comp cQ).hom ≫ R.two (T.functor.obj Y) ≫ (R.unit (vect k)).hom)

include hTR in
/-- A label closing the circle moved by a translation is the transpose of the moved composite of
the halves. -/
theorem nonempty_iso_of_moved_circle (x : Q ⟶ regular (vect k)) {M : X ⟶ X}
    (F : vectRegular E ⟶ vectRegular E) (hM : M = h.iso.hom ≫ R.two F ≫ h.iso.inv)
    (hx : (φ ≫ M) ▷ R.one P.evaluation ≫ ε =
      (R.comp cQ).hom ≫ R.two x ≫ (R.unit (vect k)).hom) :
    Nonempty (x ≅ T.functor.obj (h.left ≫ F ≫ h.right)) := by
  refine R.two_eq_iff.1 ((cancel_epi (R.comp cQ).hom).1 ?_)
  rw [← cancel_mono (R.unit (vect k)).hom, Category.assoc, Category.assoc, ← hx, ← hTR,
    R.two_comp, R.two_comp, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
    Bicategory.comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc, h.two_right,
    h.two_left, hM]
  simp only [Bicategory.comp_whiskerRight, Category.assoc]

include hTR in
/-- **The label of the circle.** A label closing the cap and the cup is the transpose of the
composite of the halves. -/
theorem nonempty_iso_of_circle (x : Q ⟶ regular (vect k))
    (hx : φ ▷ R.one P.evaluation ≫ ε = (R.comp cQ).hom ≫ R.two x ≫ (R.unit (vect k)).hom) :
    Nonempty (x ≅ T.functor.obj (h.left ≫ h.right)) := by
  obtain ⟨i⟩ := nonempty_iso_of_moved_circle cQ T hTR x (M := 𝟙 X) (𝟙 (vectRegular E))
    (by simp [R.two_id]) (by simpa using hx)
  exact ⟨i ≪≫ T.functor.mapIso (Bicategory.whiskerLeftIso h.left (λ_ h.right))⟩

variable [CharZero k] {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)}

include hTR in
/-- **A translated circle.** No morphism but zero goes from the selected label to the label of the
circle moved, along any identification of its middle, by a translation by `(g, 1)` with
`g ≠ 1`. -/
theorem eq_zero_of_translated_circle (S : LoopSelection h A) [T.functor.Additive]
    (x : Q ⟶ regular (vect k)) (i₀ : X ≅ R.one (vectRegular E)) {M : X ⟶ X}
    (F : vectRegular E ⟶ vectRegular E) (hM : M ≫ i₀.hom = i₀.hom ≫ R.two F) (g : G)
    (hF : Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
      P.functor.obj (single k ω g, mop (single k ω 1)))) (hg : g ≠ 1)
    (hx : (φ ≫ M) ▷ R.one P.evaluation ≫ ε =
      (R.comp cQ).hom ≫ R.two x ≫ (R.unit (vect k)).hom)
    (a : T.functor.obj S.label ⟶ x) : a = 0 := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : Simple (MonoidalCategoryStruct.tensorUnit E.carrier) :=
    simple_unit_product P (Dualizable.exists_eq_smul_id_vecG ω)
  obtain ⟨F', g', hF', hd, hg'⟩ := exists_translation_conj P R i₀ h.iso g hF
  obtain ⟨i⟩ := nonempty_iso_of_moved_circle cQ T hTR x F'
    ((by simp [← reassoc_of% hM] : M = i₀.hom ≫ R.two F ≫ i₀.inv).trans hF') hx
  obtain ⟨T₁, hT₁, -, -, -, hzero⟩ := Handles.exists_regular_selected_label S cQ
  have hv : ∀ v : S.label ⟶ h.left ≫ F' ≫ h.right, v = 0 := fun v =>
    T₁.functor.map_injective ((hzero g' F' hd (mt hg'.1 hg) (Iso.refl _) _).trans
      (T₁.functor.map_zero _ _).symm)
  rw [← cancel_mono i.hom, Limits.zero_comp]
  exact Handles.hom_eq_zero_of_map T.functor (Iso.refl _) hv _

omit [CharZero k] in
/-- A move of the middle which fixes the second half fixes the cup. -/
theorem whiskerRight_comp_eq_of_iso {M : X ⟶ X} (F : vectRegular E ⟶ vectRegular E)
    (hM : M = h.iso.hom ≫ R.two F ≫ h.iso.inv) (i : F ≫ h.right ≅ h.right) :
    M ▷ R.one P.evaluation ≫ ε = ε := by
  have h₁ := congrArg (fun t => h.iso.hom ▷ R.one P.evaluation ≫ t ▷ R.one P.evaluation ≫
    h.adj'.counit) (R.two_eq_iff.2 ⟨i⟩)
  simp only [R.two_comp, Bicategory.comp_whiskerRight, Category.assoc, h.two_right] at h₁
  rw [hM, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, Category.assoc,
    Category.assoc, h₁, ← Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
    Bicategory.id_whiskerRight, Category.id_comp]

/-- Before the second half an invertible move of the middle is a translation by a `(g, 1)`. -/
theorem exists_translation_right (h : CircleHalves P R adj φ ε) (F : vectRegular E ⟶ vectRegular E)
    [IsIso (R.two F)] :
    ∃ (g : G) (F' : vectRegular E ⟶ vectRegular E),
      Nonempty (F'.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
        P.functor.obj (single k ω g, mop (single k ω 1))) ∧
      Nonempty (F ≫ h.right ≅ F' ≫ h.right) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product P hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : Simple (MonoidalCategoryStruct.tensorUnit E.carrier) :=
    simple_unit_product P (Dualizable.exists_eq_smul_id_vecG ω)
  obtain ⟨-, o, hgen, -, -, hc⟩ := exists_generator_of_adjunction P R hE hs hV.scalar adj
  obtain ⟨y, ⟨ey⟩⟩ := exists_obj_unit_iso_of_simple_class P R
    (fun b => (hc b).imp fun _ h => h.1) hgen h.composite h.adj' h.counit_right h.line
    h.finrank_line h.finrank_ne
  obtain ⟨F₁, ⟨i₁⟩, ⟨i₁'⟩⟩ := (R.isIso_two_iff F).1 ‹IsIso (R.two F)›
  obtain ⟨c₁⟩ := nonempty_comp_obj_unit_iso F F₁
  obtain ⟨c₂⟩ := nonempty_comp_obj_unit_iso F₁ F
  obtain ⟨u₁⟩ := nonempty_iso_iff_obj_unit.1 ⟨i₁⟩
  obtain ⟨u₂⟩ := nonempty_iso_iff_obj_unit.1 ⟨i₁'⟩
  obtain ⟨a, b, ⟨eF⟩⟩ := exists_pair_of_tensor_iso_unit P
    (e := F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier))
    (e' := F₁.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier))
    (c₂.symm ≪≫ u₂) (c₁.symm ≪≫ u₁)
  obtain ⟨s, ⟨eo⟩, -⟩ := hc b
  obtain ⟨F', ⟨eF'⟩⟩ := exists_obj_unit (N := vectRegular E)
    (P.functor.obj (single k ω (y⁻¹ * (s⁻¹ * y * a)), mop (single k ω 1)))
  refine ⟨_, F', ⟨eF'⟩, nonempty_iso_iff_obj_unit.2 ⟨?_⟩⟩
  let A := MonoidalCategory.MonoidalRightAction.actionLeft E.carrier o
  let T₀ := MonoidalCategory.MonoidalRightAction.actionLeft E.carrier
    (h.right.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier))
  refine (nonempty_comp_obj_unit_iso F h.right).some ≪≫ T₀.mapIso eF ≪≫
    (MonoidalCategory.MonoidalRightAction.actionRight c.carrier _).mapIso ey ≪≫
    (MonoidalCategory.MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
    A.mapIso ((nonempty_pair_tensor P y 1 a b).some ≪≫
      (eqToIso (by simp [mul_assoc]) : P.functor.obj _ ≅
        P.functor.obj (single k ω (s * (s⁻¹ * y * a)), mop (single k ω (1 * b)))) ≪≫
      (nonempty_pair_tensor P s b (s⁻¹ * y * a) 1).some.symm) ≪≫
    MonoidalCategory.MonoidalRightAction.actionAssocIso o _ _ ≪≫
    (MonoidalCategory.MonoidalRightAction.actionRight c.carrier _).mapIso eo ≪≫
    A.mapIso ((eqToIso (by simp [mul_assoc]) : P.functor.obj _ ≅
        P.functor.obj (single k ω (y * (y⁻¹ * (s⁻¹ * y * a))), mop (single k ω (1 * 1)))) ≪≫
      (nonempty_pair_tensor P y 1 _ 1).some.symm) ≪≫
    MonoidalCategory.MonoidalRightAction.actionAssocIso o _ _ ≪≫
    (MonoidalCategory.MonoidalRightAction.actionRight c.carrier _).mapIso ey.symm ≪≫
    T₀.mapIso eF'.symm ≪≫
    (nonempty_comp_obj_unit_iso F' h.right).some.symm

include hTR in
/-- **A moved circle.** No morphism but zero goes from the selected label to the label of a circle
whose middle is moved by an invertible cell which changes the cup. -/
theorem eq_zero_of_moved_circle (S : LoopSelection h A) [T.functor.Additive]
    (x : Q ⟶ regular (vect k)) (M : X ⟶ X) [IsIso M]
    (hM : M ▷ R.one P.evaluation ≫ ε ≠ ε)
    (hx : (φ ≫ M) ▷ R.one P.evaluation ≫ ε =
      (R.comp cQ).hom ≫ R.two x ≫ (R.unit (vect k)).hom)
    (a : T.functor.obj S.label ⟶ x) : a = 0 := by
  obtain ⟨F, hF⟩ := R.exists_two (h.iso.inv ≫ M ≫ h.iso.hom)
  have : IsIso (R.two F) := hF ▸ inferInstance
  have hMF : M = h.iso.hom ≫ R.two F ≫ h.iso.inv := by simp [hF]
  obtain ⟨g, F', ⟨eF'⟩, ⟨iF⟩⟩ := exists_translation_right h F
  have hg : g ≠ 1 := by
    rintro rfl
    obtain ⟨l⟩ := nonempty_unit_iso_single (k := k) (G := G) (ω := ω)
    obtain ⟨j⟩ := (nonempty_iso_iff_obj_unit (f := F') (g := 𝟙 (vectRegular E))).2
      ⟨eF' ≪≫ (Functor.Monoidal.εIso P.functor ≪≫ P.functor.mapIso (l.prod l.mop)).symm⟩
    exact hM (whiskerRight_comp_eq_of_iso F hMF
      (iF ≪≫ Bicategory.whiskerRightIso j _ ≪≫ λ_ h.right))
  obtain ⟨i⟩ := nonempty_iso_of_moved_circle cQ T hTR x F hMF hx
  obtain ⟨T₁, hT₁, -, -, -, hzero⟩ := Handles.exists_regular_selected_label S cQ
  have hv : ∀ v : S.label ⟶ h.left ≫ F' ≫ h.right, v = 0 := fun v =>
    T₁.functor.map_injective ((hzero g F' ⟨eF'⟩ hg (Iso.refl _) _).trans
      (T₁.functor.map_zero _ _).symm)
  let j := i ≪≫ T.functor.mapIso (Bicategory.whiskerLeftIso h.left iF)
  rw [← cancel_mono j.hom, Limits.zero_comp]
  exact Handles.hom_eq_zero_of_map T.functor (Iso.refl _) hv _

end Halves

section Cap

variable [CharZero k] {C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₀))}
  {R : Dualizable.TCReading k (LabelBicat hM oneLabel)}
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {c : FinBimodCat k (vect k) E} {o : LabelBicat hM noLabel} (K : RegularCap R P c o)
  {adj : K.reading.one c ⊣ K.reading.one P.evaluation}
  {h : CircleHalves P K.reading adj K.circle K.cupCell}
  {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)} (S : LoopSelection h A)
  {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite c P.evaluation Q)
  (T : (c ⟶ c) ≌ (Q ⟶ regular (vect k))) [T.functor.Additive]
  (hTR : ∀ Y, K.reading.two Y ▷ K.reading.one P.evaluation ≫ h.adj'.counit =
    (K.reading.comp cQ).hom ≫ K.reading.two (T.functor.obj Y) ≫
      (K.reading.unit (vect k)).hom)

include hTR in
/-- **A coloured circle.** Let `G` act faithfully by invertible cells at the first boundary of a
cap.  No morphism but zero goes from the selected label to the label of the circle which the
member of some `g ≠ 1`, beside the identity of the second boundary, moves at its middle. -/
theorem RegularCap.eq_zero_of_coloured_circle (α : G → (K.u ⟶ K.u)) [∀ g, IsIso (α g)]
    (hmul : ∀ g g', α g ≫ α g' = α (g * g')) (hα : Function.Injective α) {g : G} (hg : g ≠ 1)
    (x : Q ⟶ regular (vect k))
    (hx : (K.circle ≫ (TensorObj.tensor (K.ux (vect k)) K.wm).map (Prod.mkHom (α g) (𝟙 K.v))) ▷
        K.reading.one P.evaluation ≫ K.cupCell =
      (K.reading.comp cQ).hom ≫ K.reading.two x ≫ (K.reading.unit (vect k)).hom)
    (a : T.functor.obj S.label ⟶ x) : a = 0 := by
  have : ∀ g, IsIso (C := K.reading.pt (vect k) ⟶ K.reading.pt (VecG.finTensorCat k ω))
      (α g) := fun g => ‹∀ g, IsIso (α g)› g
  obtain ⟨ψ, hψ⟩ := exists_translationDegrees K.reading (eqToIso K.u_eq) α hmul hα
  obtain ⟨f, hf⟩ := exists_obj_unit (N := vectRegular (VecG.finTensorCat k ω))
    (single k ω (ψ g)⁻¹)
  obtain ⟨F, hF, ⟨i⟩⟩ := K.ju_translation f _ hf
  obtain ⟨l⟩ := nonempty_unit_iso_single (k := k) (G := G) (ω := ω)
  refine eq_zero_of_translated_circle cQ T hTR S x K.ju F ?_ (ψ g)⁻¹
    ⟨i ≪≫ P.functor.mapIso ((Iso.refl _).prod l.mop)⟩ (by simpa using hg) hx a
  rw [hψ g f hf]
  exact hF

end Cap

end FusionFieldTheory.Boundary

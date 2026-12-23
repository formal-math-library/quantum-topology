/-
The invertible moves of the middle of a circle which fix its cup.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredLabels

/-!
# The moves of the middle of a circle which fix the cup

An invertible move of the middle is the translation by a pair of degrees.  It fixes the cup exactly
when it fixes the second half, and the generator of the boundary is absorbed by only one pair with
a given second degree.  So at most the order of `G` many invertible moves fix the cup.

## Main results

* `FusionFieldTheory.Boundary.exists_injective_cupFixers`: **the fixers of the cup.**
* `FusionFieldTheory.Boundary.eq_one_of_diagonal_mem`: a set with at most as many elements as `G`
  which holds the diagonal of an injective family on `G × G` holds no other `M g 1`.
-/

open CategoryTheory MonoidalOpposite TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

/-- A set with an injection into the finite `G` which holds the diagonal of an injective family on
`G × G` holds `M g 1` only for `g = 1`. -/
theorem eq_one_of_diagonal_mem {G Z : Type*} [Finite G] [One G] (M : G → G → Z)
    (hM : ∀ a b a' b', M a b = M a' b' → a = a' ∧ b = b') (Fix : Set Z)
    (ι : Fix → G) (hι : Function.Injective ι) (hdiag : ∀ d, M d d ∈ Fix) {g : G}
    (hg : M g 1 ∈ Fix) : g = 1 := by
  have hinj : Function.Injective fun d => ι ⟨M d d, hdiag d⟩ := fun d d' e =>
    (hM _ _ _ _ (congrArg Subtype.val (hι e))).1
  obtain ⟨d, hd⟩ := Finite.surjective_of_injective hinj (ι ⟨M g 1, hg⟩)
  obtain ⟨h₁, h₂⟩ := hM _ _ _ _ (congrArg Subtype.val (hι hd))
  exact h₁.symm.trans h₂

universe w₁ v₁ u₁

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {R : Dualizable.TCReading k B}

/-- An invertible move of the regular boundary is the translation by a pair of degrees. -/
theorem exists_pair_of_isIso_two (P : FinTensorCat.Product (VecG.finTensorCat k ω)
    (VecG.finTensorCat k ω).mop E) (R : Dualizable.TCReading k B)
    (F : vectRegular E ⟶ vectRegular E) [IsIso (R.two F)] :
    ∃ a b : G, Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
      P.functor.obj (single k ω a, mop (single k ω b))) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : Simple (MonoidalCategoryStruct.tensorUnit E.carrier) :=
    simple_unit_product P (Dualizable.exists_eq_smul_id_vecG ω)
  obtain ⟨F₁, ⟨i₁⟩, ⟨i₁'⟩⟩ := (R.isIso_two_iff F).1 ‹IsIso (R.two F)›
  obtain ⟨c₁⟩ := nonempty_comp_obj_unit_iso F F₁
  obtain ⟨c₂⟩ := nonempty_comp_obj_unit_iso F₁ F
  obtain ⟨u₁⟩ := nonempty_iso_iff_obj_unit.1 ⟨i₁⟩
  obtain ⟨u₂⟩ := nonempty_iso_iff_obj_unit.1 ⟨i₁'⟩
  exact exists_pair_of_tensor_iso_unit P (c₂.symm ≪≫ u₂) (c₁.symm ≪≫ u₁)

variable {c : FinBimodCat k (vect k) E} {adj : R.one c ⊣ R.one P.evaluation}
  {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
  {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))}

omit [CharZero k] in
/-- A move of the middle which fixes the cup fixes the second half. -/
theorem CircleHalves.nonempty_comp_right_iso (h : CircleHalves P R adj φ ε) {M : X ⟶ X}
    (F : vectRegular E ⟶ vectRegular E) (hM : M = h.iso.hom ≫ R.two F ≫ h.iso.inv)
    (hfix : M ▷ R.one P.evaluation ≫ ε = ε) : Nonempty (F ≫ h.right ≅ h.right) := by
  have hcancel : ∀ t t' : R.one (vectRegular E) ⟶ R.one c,
      t ▷ R.one P.evaluation ≫ h.adj'.counit = t' ▷ R.one P.evaluation ≫ h.adj'.counit → t = t' :=
    fun t t' e => (cancel_mono (λ_ (R.one c)).inv).1 (h.adj'.homEquiv₂.symm.injective (by
      simpa [Bicategory.Adjunction.homEquiv₂_symm_apply] using e))
  refine R.two_eq_iff.1 (hcancel _ _ ?_)
  rw [R.two_comp, Bicategory.comp_whiskerRight, Category.assoc, h.two_right,
    ← cancel_epi (h.iso.hom ▷ R.one P.evaluation)]
  simpa [hM] using hfix

/-- **The fixers of the cup.** The invertible moves of the middle which fix the cup inject into
`G`. -/
theorem exists_injective_cupFixers (h : CircleHalves P R adj φ ε) :
    ∃ ι : {M : X ⟶ X // IsIso M ∧ M ▷ R.one P.evaluation ≫ ε = ε} → G,
      Function.Injective ι := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product P hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : Simple (MonoidalCategoryStruct.tensorUnit E.carrier) :=
    simple_unit_product P (Dualizable.exists_eq_smul_id_vecG ω)
  obtain ⟨-, o, hgen, hne, -, hc⟩ := exists_generator_of_adjunction P R hE hs hV.scalar adj
  obtain ⟨y, ⟨ey⟩⟩ := exists_obj_unit_iso_of_simple_class P R
    (fun b => (hc b).imp fun _ h => h.1) hgen h.composite h.adj' h.counit_right h.line
    h.finrank_line h.finrank_ne
  have key : ∀ M : {M : X ⟶ X // IsIso M ∧ M ▷ R.one P.evaluation ≫ ε = ε},
      ∃ (b a : G) (F : vectRegular E ⟶ vectRegular E), M.1 = h.iso.hom ≫ R.two F ≫ h.iso.inv ∧
        Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
          P.functor.obj (single k ω a, mop (single k ω b))) ∧
        Nonempty (F ≫ h.right ≅ h.right) := by
    rintro ⟨M, hi, hfix⟩
    obtain ⟨F, hF⟩ := R.exists_two (h.iso.inv ≫ M ≫ h.iso.hom)
    have : IsIso (R.two F) := hF ▸ inferInstance
    have hMF : M = h.iso.hom ≫ R.two F ≫ h.iso.inv := by simp [hF]
    obtain ⟨a, b, e⟩ := exists_pair_of_isIso_two P R F
    exact ⟨b, a, F, hMF, e, h.nonempty_comp_right_iso F hMF hfix⟩
  choose b a F hM hF hR using key
  let A := MonoidalCategory.MonoidalRightAction.actionLeft E.carrier o
  let T (p : E.carrier) := MonoidalCategory.MonoidalRightAction.actionRight c.carrier p
  let T₀ := MonoidalCategory.MonoidalRightAction.actionLeft E.carrier
    (h.right.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier))
  have absorb : ∀ M, Nonempty (A.obj (P.functor.obj
      (single k ω (y * a M * y⁻¹), mop (single k ω (b M)))) ≅ o) := fun M => by
    obtain ⟨eF⟩ := hF M
    obtain ⟨u⟩ := nonempty_iso_iff_obj_unit.1 (hR M)
    obtain ⟨cu⟩ := nonempty_comp_obj_unit_iso (F M) h.right
    refine ⟨A.mapIso ((eqToIso (by simp) : P.functor.obj _ ≅
          P.functor.obj (single k ω (y * a M * y⁻¹), mop (single k ω (1 * (b M * 1))))) ≪≫
        (nonempty_pair_tensor P (y * a M) (b M * 1) y⁻¹ 1).some.symm ≪≫
          MonoidalCategory.whiskerRightIso (nonempty_pair_tensor P y 1 (a M) (b M)).some.symm _) ≪≫
      MonoidalCategory.MonoidalRightAction.actionAssocIso o _ _ ≪≫
      (T _).mapIso (MonoidalCategory.MonoidalRightAction.actionAssocIso o _ _ ≪≫
        (T _).mapIso ey.symm ≪≫ T₀.mapIso eF.symm ≪≫ cu.symm ≪≫ u ≪≫ ey) ≪≫
      (MonoidalCategory.MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
      A.mapIso ((nonempty_pair_tensor P y 1 y⁻¹ 1).some ≪≫
        (eqToIso (by simp) : _ ≅ P.functor.obj (single k ω 1, mop (single k ω 1))) ≪≫
          (nonempty_pair_unit_iso P).some) ≪≫
      MonoidalCategory.MonoidalRightAction.actionUnitIso o⟩
  refine ⟨b, fun M N hb => Subtype.ext ?_⟩
  obtain ⟨s, -, hs'⟩ := hc (b M)
  have huniq : ∀ x, Nonempty (A.obj (P.functor.obj (single k ω x, mop (single k ω (b M)))) ≅ o) →
      x = s := fun x ⟨i⟩ => by
    by_contra hx
    exact hne (i.inv_hom_id.symm.trans ((congrArg (i.inv ≫ ·) (hs' x hx i.hom)).trans
      Limits.comp_zero))
  have ha : a M = a N := mul_left_cancel (mul_right_cancel
    ((huniq _ (absorb M)).trans (huniq _ (by rw [hb]; exact absorb N)).symm))
  rw [hM M, hM N, R.two_eq_iff.2 (nonempty_iso_iff_obj_unit.2
    ⟨(hF M).some ≪≫ eqToIso (by rw [ha, hb]) ≪≫ (hF N).some.symm⟩)]

end FusionFieldTheory.Boundary

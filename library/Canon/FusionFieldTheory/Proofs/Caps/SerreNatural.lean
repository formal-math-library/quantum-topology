import Canon.FusionFieldTheory.Proofs.Caps.SerreTwist
import Canon.FusionFieldTheory.Proofs.Caps.TransposeAdjoint
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Serre twists commute with ambidextrous 1-morphisms

When every 1-morphism is adjointable, a 1-morphism `F : a ⟶ b` with a right adjoint which is also
a left adjoint commutes, up to isomorphism, with any Serre twists of `a` and `b`.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_halves`: a point over six labels with given halves.
* `CobordismLow.DimensionTwo.DualPart.IsSerreTwist.natural`,
  `IsSerreTwist.natural_of_isInvertible`: without adjoints for invertible 1-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- The first three of six labels. -/
abbrev headThree : sixLabel ⟶ threeLabel := SegalGamma.ofFun ![1, 2, 3, 0, 0, 0]

/-- The last three of six labels. -/
abbrev tailThree : sixLabel ⟶ threeLabel := SegalGamma.ofFun ![0, 0, 0, 1, 2, 3]

open MonoidalCategory in
/-- **A point over six labels with given halves**, up to invertible 1-morphisms. -/
theorem exists_halves (P Q : LabelBicat hC threeLabel) :
    ∃ (W : LabelBicat hC sixLabel) (E : (labelMap hC headThree).obj W ⟶ P)
      (E' : (labelMap hC tailThree).obj W ⟶ Q), IsInvertible E ∧ IsInvertible E' := by
  have hw : ∀ a b, IsWeakEquivalence (lift (((cellsMap 1 (C.map headThree)).app a).app b)
      (((cellsMap 1 (C.map tailThree)).app a).app b)) := fun a b => by
    let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 2).obj (a.unop, b.unop))
    let φ := fun i : Bool => (match i with
      | false => headThree
      | true => tailThree : @Quiver.Hom SegalGamma _ (6 : ℕ) ((cond i 3 3 : ℕ)))
    have hφ : ∀ i γ, φ i ≫ SegalGamma.segalMorphism (cond i 3 3) γ =
        SegalGamma.segalMorphism (3 + 3) (sigmaBoolFinEquiv 3 3 ⟨i, γ⟩) := by
      rintro (_ | _) γ <;> fin_cases γ <;> exact SegalGamma.hom_ext (by decide +revert)
    let F : Bool → SSet.{u} := fun i => (C.obj ((cond i 3 3 : ℕ))).obj K
    let e : ∏ᶜ F ≅ F false ⊗ F true :=
      { hom := lift (Limits.Pi.π _ false) (Limits.Pi.π _ true)
        inv := Limits.Pi.lift fun i => match i with
          | false => fst (F false) (F true)
          | true => snd (F false) (F true)
        hom_inv_id := Limits.Pi.hom_ext _ _ fun i => by cases i <;> simp
        inv_hom_id := by ext : 1 <;> simp }
    have : IsIso e.hom := Iso.isIso_hom e
    have h := (hC.1.isWeakEquivalence_pi_lift_map_app (fun m K => kanComplex_obj hC m K) _ φ
      (sigmaBoolFinEquiv 3 3) hφ K).comp (isWeakEquivalence_of_isIso e.hom)
    have he : Limits.Pi.lift (fun i => (C.map (φ i)).app K) ≫ e.hom =
        lift ((C.map headThree).app K) ((C.map tailThree).app K) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_fst _ _)).trans
          ((Limits.Pi.lift_π _ _).trans (lift_fst _ _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_snd _ _)).trans
          ((Limits.Pi.lift_π _ _).trans (lift_snd _ _).symm))
    rw [he] at h
    exact h
  obtain ⟨p, hp₁, hp₂⟩ := exists_components (cellsMap 1 (C.map headThree))
    (cellsMap 1 (C.map tailThree)) hw P.mark Q.mark
  obtain ⟨E, hE⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC headThree).obj
    (⟨p⟩ : LabelBicat hC sixLabel)) (b := P) hp₁
  obtain ⟨E', hE'⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC tailThree).obj
    (⟨p⟩ : LabelBicat hC sixLabel)) (b := Q) hp₂
  exact ⟨⟨p⟩, E, E', hE, hE'⟩

variable (W : LabelBicat hC sixLabel)

/-- The frame of the first three components. -/
def headFrame : TwistFrame ((labelMap hC headThree).obj W) (img W ![1, 0, 0, 0, 0, 0])
    (img W ![0, 1, 0, 0, 0, 0]) (img W ![0, 0, 1, 0, 0, 0]) (imgU W) (img W ![1, 1, 0, 0, 0, 0])
    (img W ![0, 1, 1, 0, 0, 0]) (img W ![1, 1, 1, 0, 0, 0]) where
  pairing := pairAt W ![2, 1, 0, 0, 0, 0]
  copyPairing := pairAt W ![0, 1, 2, 0, 0, 0]
  unitLeft := pairAt W ![0, 0, 2, 0, 0, 0]
  left := pairAt W ![1, 1, 2, 0, 0, 0]
  right := pairAt W ![1, 2, 2, 0, 0, 0]
  unitRight := pairAt W ![1, 0, 0, 0, 0, 0]
  obj_eq := img_comp W
  dual_eq := img_comp W
  copy_eq := img_comp W
  unit_eq := img_comp W
  fold_eq := img_comp W
  copyFold_eq := img_comp W
  all_eq := img_comp W
  pairing_eq := img_comp W
  copyPairing_eq := img_comp W
  unitLeft_eq := img_comp W
  left_eq := img_comp W
  right_eq := img_comp W
  unitRight_eq := img_comp W

/-- The frame of the last three components. -/
def tailFrame : TwistFrame ((labelMap hC tailThree).obj W) (img W ![0, 0, 0, 1, 0, 0])
    (img W ![0, 0, 0, 0, 1, 0]) (img W ![0, 0, 0, 0, 0, 1]) (imgU W) (img W ![0, 0, 0, 1, 1, 0])
    (img W ![0, 0, 0, 0, 1, 1]) (img W ![0, 0, 0, 1, 1, 1]) where
  pairing := pairAt W ![0, 0, 0, 2, 1, 0]
  copyPairing := pairAt W ![0, 0, 0, 0, 1, 2]
  unitLeft := pairAt W ![0, 0, 0, 0, 0, 2]
  left := pairAt W ![0, 0, 0, 1, 1, 2]
  right := pairAt W ![0, 0, 0, 1, 2, 2]
  unitRight := pairAt W ![0, 0, 0, 1, 0, 0]
  obj_eq := img_comp W
  dual_eq := img_comp W
  copy_eq := img_comp W
  unit_eq := img_comp W
  fold_eq := img_comp W
  copyFold_eq := img_comp W
  all_eq := img_comp W
  pairing_eq := img_comp W
  copyPairing_eq := img_comp W
  unitLeft_eq := img_comp W
  left_eq := img_comp W
  right_eq := img_comp W
  unitRight_eq := img_comp W

section

variable {P P' : LabelBicat hC threeLabel}
  {x x' x₂ y y' y₂ o m n q r c c' c₁ c₂ c₃ c₄ c₅ a b : LabelBicat hC oneLabel}
  {S : a ⟶ a} {S' : b ⟶ b} {L : o ⟶ m} {k : m ⟶ o} {s : x₂ ⟶ x} {e : x ⟶ a}
  {L' : o ⟶ n} {k' : n ⟶ o} {s' : y₂ ⟶ y} {e' : y ⟶ b} {F : x ⟶ y} {R : y ⟶ x}
  (Fx : TwistFrame P x x' x₂ o m q c) (Fy : TwistFrame P' y y' y₂ o n r c')

/-- **The two snakes correspond under an ambidextrous 1-morphism**, for two frames with the same
unit and the mixed pairs and triples of their components. -/
theorem TwistFrame.nonempty_twist_comp_iso {w₁ : TensorObj hC y' x c₁} {w₂ : TensorObj hC x' y c₂}
    {p : TensorObj hC y' x₂ c₃} {pXX' : TensorObj hC x x' m} {pYX' : TensorObj hC y x' c₂}
    {pYY' : TensorObj hC y y' n} {lYX : TensorObj hC c₂ x₂ c₄} {rYX : TensorObj hC y q c₄}
    {lYY : TensorObj hC n x₂ c₅} {rYY : TensorObj hC y c₃ c₅}
    {zx : TripleObj hC x x' x₂} {zy : TripleObj hC y y' y₂} {zYX : TripleObj hC y x' x₂}
    {zYY : TripleObj hC y y' x₂}
    (hX : (labelMap hC TensorObj.swapLabel).obj pXX'.pair = Fx.pairing.pair)
    (hY : (labelMap hC TensorObj.swapLabel).obj pYY'.pair = Fy.pairing.pair)
    (hw₂ : (labelMap hC TensorObj.swapLabel).obj pYX'.pair = w₂.pair)
    (hzx : TripleObj.Bracketing zx pXX' Fx.left Fx.copyPairing Fx.right)
    (hzy : TripleObj.Bracketing zy pYY' Fy.left Fy.copyPairing Fy.right)
    (hzYX : TripleObj.Bracketing zYX pYX' lYX Fx.copyPairing rYX)
    (hzYY : TripleObj.Bracketing zYY pYY' lYY p rYY)
    (uR : (𝟭 (x ⟶ y)).prod' ((Functor.const _).obj (𝟙 o)) ⋙
      TensorObj.tensor Fx.unitRight Fy.unitRight ≅ 𝟭 (x ⟶ y))
    (uL : ((Functor.const _).obj (𝟙 o)).prod' (𝟭 (x₂ ⟶ y₂)) ⋙
      TensorObj.tensor Fx.unitLeft Fy.unitLeft ≅ 𝟭 (x₂ ⟶ y₂))
    (hleft : ∀ g : x' ⟶ y', ((TensorObj.tensor w₂ Fy.pairing).obj (g, 𝟙 y) ≫ k' ≅
      (TensorObj.tensor w₂ Fx.pairing).obj (𝟙 x', R) ≫ k) → ∃ g₀, Nonempty (g₀ ⊣ g))
    (h : Fx.HasTwist L k s e S) (h' : Fy.HasTwist L' k' s' e' S')
    (adj : F ⊣ R) (adj' : R ⊣ F) {t : y ⟶ y₂} (ht : t ≫ s' ≅ 𝟙 _) :
    Nonempty (Fx.twist L k s ≫ F ≅ (s ≫ F ≫ t) ≫ Fy.twist L' k' s') := by
  obtain ⟨adjL⟩ := h.adjunction
  obtain ⟨adjL'⟩ := h'.adjunction
  let qx := Fx.pairing
  let qy := Fy.pairing
  have := Fx.isEquivalence_bendBefore h.isEvaluation qx
  have := Fx.isEquivalence_bendBefore h.isEvaluation w₁
  have := Fy.isEquivalence_bendBefore h'.isEvaluation qy
  have := Fy.isEquivalence_bendBefore h'.isEvaluation w₂
  -- the two transposes
  let Θ₁ := TensorObj.bendBefore w₁ qx k
  let Θ₂ := TensorObj.bendBefore w₂ qy k'
  let f := Θ₁.objPreimage ((TensorObj.tensor w₁ qy).obj (𝟙 _, F) ≫ k')
  let g := Θ₂.objPreimage ((TensorObj.tensor w₂ qx).obj (𝟙 _, R) ≫ k)
  let hf : (TensorObj.tensor w₁ qx).obj (f, 𝟙 _) ≫ k ≅
      (TensorObj.tensor w₁ qy).obj (𝟙 _, F) ≫ k' := Θ₁.objObjPreimageIso _
  let hg : (TensorObj.tensor w₂ qy).obj (g, 𝟙 _) ≫ k' ≅
      (TensorObj.tensor w₂ qx).obj (𝟙 _, R) ≫ k := Θ₂.objObjPreimageIso _
  obtain ⟨g₀, ⟨adj₀⟩⟩ := hleft g hg
  obtain ⟨adjfg⟩ := TensorObj.nonempty_adjunction_of_transpose (qx := qy) (qy := qx) (w₁ := w₂)
    (w₂ := w₁) adj' hg hf adj₀
  -- the left adjoints of the two sides
  obtain ⟨AF⟩ := TensorObj.nonempty_adjunction_tensor_left qx w₂ adj
  obtain ⟨Af⟩ := TensorObj.nonempty_adjunction_tensor_right qy w₂ adjfg
  let i₀ : L ≫ (TensorObj.tensor qx w₂).obj (𝟙 _, F) ≅
      L' ≫ (TensorObj.tensor qy w₂).obj (f, 𝟙 _) :=
    (Bicategory.conjugateIsoEquiv (adjL'.comp Af) (adjL.comp AF)).symm hg
  let i₁ : L ≫ (TensorObj.tensor pXX' pYX').obj (F, 𝟙 _) ≅
      L' ≫ (TensorObj.tensor pYY' pYX').obj (𝟙 _, f) :=
    Bicategory.whiskerLeftIso L (TensorObj.flipIso pXX' pYX' (v := qx) (v' := w₂)
        hX hw₂ F (𝟙 _)) ≪≫ i₀ ≪≫
      Bicategory.whiskerLeftIso L' (TensorObj.flipIso pYY' pYX' (v := qy) (v' := w₂)
        hY hw₂ (𝟙 _) f).symm
  -- the transpose on the copy
  let qx' := Fx.copyPairing
  let qy' := Fy.copyPairing
  let t₂ : (s ≫ F ≫ t) ≫ s' ≅ s ≫ F :=
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso s (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso F ht ≪≫ Bicategory.rightUnitor F)
  let hk : (TensorObj.tensor p qy').obj (𝟙 _, s ≫ F ≫ t) ≫ Fy.copyEv k' s' ≅
      (TensorObj.tensor p qx').obj (f, 𝟙 _) ≫ Fx.copyEv k s :=
    (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.interchangeApp p qy' qy _ _ _ _ ≪≫
        TensorObj.tensorConstCongr (Iso.refl (𝟙 _ ≫ 𝟙 _)) t₂ ≪≫
        (TensorObj.interchangeApp p w₁ qy (𝟙 _) s (𝟙 _) F).symm) k' ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ hf.symm ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.interchangeApp p w₁ qx _ _ _ _ ≪≫
        TensorObj.tensorConstCongr (Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm)
          (Bicategory.rightUnitor s ≪≫ (Bicategory.leftUnitor s).symm) ≪≫
        (TensorObj.interchangeApp p qx' qx f (𝟙 _) (𝟙 _) s).symm) k ≪≫
      Bicategory.associator _ _ _
  -- pairs and triples of the mixed snake
  let lx := Fx.left
  let rx := Fx.right
  let ly := Fy.left
  let ry := Fy.right
  let ux := Fx.unitLeft
  let uy := Fy.unitLeft
  let vx := Fx.unitRight
  let vy := Fy.unitRight
  let uF : F ≅ (TensorObj.tensor vx vy).obj (F, 𝟙 _) := (uR.app F).symm
  let uG : (s ≫ F ≫ t) ≅ (TensorObj.tensor ux uy).obj (𝟙 _, s ≫ F ≫ t) :=
    (uL.app (s ≫ F ≫ t)).symm
  let T := (TensorObj.tensor rYX vy).obj (𝟙 _, Fx.copyEv k s)
  let A : Fx.twist L k s ≫ F ≅ (TensorObj.tensor ux lYX).obj
      (L ≫ (TensorObj.tensor pXX' pYX').obj (F, 𝟙 _), 𝟙 _) ≫ T :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ uF ≪≫
        TensorObj.interchangeApp rx vx vy _ _ _ _ ≪≫
        TensorObj.tensorConstCongr
          (Bicategory.leftUnitor F ≪≫ (Bicategory.rightUnitor F).symm)
          (Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm) ≪≫
        (TensorObj.interchangeApp rx rYX vy F (𝟙 _) (𝟙 _) (Fx.copyEv k s)).symm ≪≫
        Bicategory.whiskerRightIso
          (TensorObj.tensorConstCongr (Iso.refl F) (TensorObj.idIso qx').symm ≪≫
            ((TripleObj.assocIso hzx hzYX).app (F, (𝟙 _, 𝟙 _))).symm) _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.interchangeApp ux lx lYX _ _ _ _ ≪≫
        TensorObj.tensorConstCongr (Iso.refl _) (Bicategory.leftUnitor _)) _
  let B : (s ≫ F ≫ t) ≫ Fy.twist L' k' s' ≅ (TensorObj.tensor ux lYX).obj
      (L' ≫ (TensorObj.tensor pYY' pYX').obj (𝟙 _, f), 𝟙 _) ≫ T :=
    (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerRightIso uG _ ≪≫
        TensorObj.interchangeApp ux uy ly _ _ _ _ ≪≫
        TensorObj.tensorConstCongr
          (Bicategory.leftUnitor L' ≪≫ (Bicategory.rightUnitor L').symm)
          (Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm) ≪≫
        (TensorObj.interchangeApp ux lYY ly L' (𝟙 _) (𝟙 _) (s ≫ F ≫ t)).symm ≪≫
        Bicategory.whiskerLeftIso _
          (TensorObj.tensorConstCongr (TensorObj.idIso pYY').symm (Iso.refl (s ≫ F ≫ t)) ≪≫
            (TripleObj.assocIso hzYY hzy).app (𝟙 _, (𝟙 _, s ≫ F ≫ t)))) _ ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _
        (TensorObj.interchangeApp rYY ry vy _ _ _ _ ≪≫
          TensorObj.tensorConstCongr (Iso.refl _) hk ≪≫
          (TensorObj.interchangeApp rYY rYX vy (𝟙 _) _ (𝟙 _)
            (Fx.copyEv k s)).symm ≪≫
          Bicategory.whiskerRightIso
            ((TripleObj.assocIso hzYY hzYX).app (𝟙 _, (f, 𝟙 _))).symm _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.interchangeApp ux lYY lYX _ _ _ _ ≪≫
        TensorObj.tensorConstCongr (Iso.refl _) (Bicategory.leftUnitor _)) _
  exact ⟨A ≪≫ Bicategory.whiskerRightIso (TensorObj.tensorConstCongr i₁ (Iso.refl _)) T ≪≫ B.symm⟩

/-- A transpose of an invertible 1-morphism between the two frames has a left adjoint. -/
theorem TwistFrame.exists_leftAdjoint_transpose {w₁ : TensorObj hC y' x c₁}
    {w₂ : TensorObj hC x' y c₂} (h : Fx.HasTwist L k s e S) (h' : Fy.HasTwist L' k' s' e' S')
    (hR : IsInvertible R) (g : x' ⟶ y')
    (hg : (TensorObj.tensor w₂ Fy.pairing).obj (g, 𝟙 _) ≫ k' ≅
      (TensorObj.tensor w₂ Fx.pairing).obj (𝟙 _, R) ≫ k) :
    ∃ g₀, Nonempty (g₀ ⊣ g) := by
  obtain ⟨F, ⟨i⟩, ⟨j⟩⟩ := hR
  let qx := Fx.pairing
  let qy := Fy.pairing
  have := Fx.isEquivalence_bendBefore h.isEvaluation qx
  have := Fx.isEquivalence_bendBefore h.isEvaluation w₁
  have := Fy.isEquivalence_bendBefore h'.isEvaluation qy
  let f := (TensorObj.bendBefore w₁ qx k).objPreimage
    ((TensorObj.tensor w₁ qy).obj (𝟙 _, F) ≫ k')
  let hf : (TensorObj.tensor w₁ qx).obj (f, 𝟙 _) ≫ k ≅
      (TensorObj.tensor w₁ qy).obj (𝟙 _, F) ≫ k' :=
    (TensorObj.bendBefore w₁ qx k).objObjPreimageIso _
  obtain ⟨u⟩ := TensorObj.nonempty_iso_id_of_transpose j hf hg
  obtain ⟨u'⟩ := TensorObj.nonempty_iso_id_of_transpose i.symm hg hf
  obtain ⟨adj₀⟩ := Bicategory.nonempty_adjunction_of_iso_id u'.symm u
  exact ⟨f, ⟨adj₀⟩⟩

end

section

variable {a b : LabelBicat hC oneLabel} {S : a ⟶ a} {S' : b ⟶ b}
  {L : imgU W ⟶ img W ![1, 1, 0, 0, 0, 0]} {k : img W ![1, 1, 0, 0, 0, 0] ⟶ imgU W}
  {s : img W ![0, 0, 1, 0, 0, 0] ⟶ img W ![1, 0, 0, 0, 0, 0]}
  {e : img W ![1, 0, 0, 0, 0, 0] ⟶ a}
  {L' : imgU W ⟶ img W ![0, 0, 0, 1, 1, 0]} {k' : img W ![0, 0, 0, 1, 1, 0] ⟶ imgU W}
  {s' : img W ![0, 0, 0, 0, 0, 1] ⟶ img W ![0, 0, 0, 1, 0, 0]}
  {e' : img W ![0, 0, 0, 1, 0, 0] ⟶ b}
  {F : img W ![1, 0, 0, 0, 0, 0] ⟶ img W ![0, 0, 0, 1, 0, 0]}
  {R : img W ![0, 0, 0, 1, 0, 0] ⟶ img W ![1, 0, 0, 0, 0, 0]}

/-- The two snakes of a point over six labels correspond under an ambidextrous 1-morphism. -/
theorem nonempty_twist_comp_iso
    (hleft : ∀ g : img W ![0, 1, 0, 0, 0, 0] ⟶ img W ![0, 0, 0, 0, 1, 0],
      ((TensorObj.tensor (pairAt W ![0, 1, 0, 2, 0, 0] : TensorObj hC (img W ![0, 1, 0, 0, 0, 0])
          (img W ![0, 0, 0, 1, 0, 0]) (img W ![0, 1, 0, 1, 0, 0])) (tailFrame W).pairing).obj
            (g, 𝟙 _) ≫ k' ≅
        (TensorObj.tensor (pairAt W ![0, 1, 0, 2, 0, 0] : TensorObj hC (img W ![0, 1, 0, 0, 0, 0])
          (img W ![0, 0, 0, 1, 0, 0]) (img W ![0, 1, 0, 1, 0, 0])) (headFrame W).pairing).obj
            (𝟙 _, R) ≫ k) → ∃ g₀, Nonempty (g₀ ⊣ g))
    (h : (headFrame W).HasTwist L k s e S) (h' : (tailFrame W).HasTwist L' k' s' e' S')
    (adj : F ⊣ R) (adj' : R ⊣ F) {t : img W ![0, 0, 0, 1, 0, 0] ⟶ img W ![0, 0, 0, 0, 0, 1]}
    (ht : t ≫ s' ≅ 𝟙 _) :
    Nonempty ((headFrame W).twist L k s ≫ F ≅ (s ≫ F ≫ t) ≫ (tailFrame W).twist L' k' s') :=
  (headFrame W).nonempty_twist_comp_iso (tailFrame W)
    (w₁ := (pairAt W ![2, 0, 0, 0, 1, 0] : TensorObj hC (img W ![0, 0, 0, 0, 1, 0])
      (img W ![1, 0, 0, 0, 0, 0]) (img W ![1, 0, 0, 0, 1, 0])))
    (p := (pairAt W ![0, 0, 2, 0, 1, 0] : TensorObj hC (img W ![0, 0, 0, 0, 1, 0])
      (img W ![0, 0, 1, 0, 0, 0]) (img W ![0, 0, 1, 0, 1, 0])))
    (pXX' := pairAt W ![1, 2, 0, 0, 0, 0]) (pYX' := pairAt W ![0, 2, 0, 1, 0, 0])
    (pYY' := pairAt W ![0, 0, 0, 1, 2, 0])
    (lYX := (pairAt W ![0, 1, 2, 1, 0, 0] : TensorObj hC (img W ![0, 1, 0, 1, 0, 0])
      (img W ![0, 0, 1, 0, 0, 0]) (img W ![0, 1, 1, 1, 0, 0])))
    (rYX := pairAt W ![0, 2, 2, 1, 0, 0])
    (lYY := (pairAt W ![0, 0, 2, 1, 1, 0] : TensorObj hC (img W ![0, 0, 0, 1, 1, 0])
      (img W ![0, 0, 1, 0, 0, 0]) (img W ![0, 0, 1, 1, 1, 0])))
    (rYY := pairAt W ![0, 0, 2, 1, 2, 0])
    (zx := tripleAt W ![1, 2, 3, 0, 0, 0]) (zy := tripleAt W ![0, 0, 0, 1, 2, 3])
    (zYX := tripleAt W ![0, 2, 3, 1, 0, 0]) (zYY := tripleAt W ![0, 0, 3, 1, 2, 0])
    (img_comp W) (img_comp W) (img_comp W)
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
    ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
    (TensorObj.unitRightIso
      (o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0, 0, 0, 0, 0])).obj W) _ _
      (img_comp W) (img_comp W) (img_comp W) (img_comp W) (img_comp W))
    (TensorObj.unitLeftIso
      (o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0, 0, 0, 0, 0])).obj W) _ _
      (img_comp W) (img_comp W) (img_comp W) (img_comp W) (img_comp W))
    hleft h h' adj adj' ht

end

/-- An invertible 1-morphism may be cancelled on the left. -/
theorem IsInvertible.nonempty_iso_cancel_left {B : Type*} [Bicategory B] {x y z : B} {p : x ⟶ y}
    (hp : IsInvertible p) {f g : y ⟶ z} (i : p ≫ f ≅ p ≫ g) : Nonempty (f ≅ g) := by
  obtain ⟨p', -, ⟨j⟩⟩ := hp
  exact ⟨(Bicategory.leftUnitor f).symm ≪≫ Bicategory.whiskerRightIso j.symm f ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso p' i ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso j g ≪≫
    Bicategory.leftUnitor g⟩

/-- An invertible 1-morphism may be cancelled on the right. -/
theorem IsInvertible.nonempty_iso_cancel_right {B : Type*} [Bicategory B] {x y z : B} {p : y ⟶ z}
    (hp : IsInvertible p) {f g : x ⟶ y} (i : f ≫ p ≅ g ≫ p) : Nonempty (f ≅ g) := by
  obtain ⟨p', ⟨j⟩, -⟩ := hp
  exact ⟨(Bicategory.rightUnitor f).symm ≪≫ Bicategory.whiskerLeftIso f j ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso i p' ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso g j.symm ≪≫
    Bicategory.rightUnitor g⟩

/-- Serre twists commute with an ambidextrous 1-morphism when left adjoints of its transposes
exist. -/
private theorem IsSerreTwist.natural_of_or {a b : LabelBicat hC oneLabel} {S : a ⟶ a} {S' : b ⟶ b}
    (hS : IsSerreTwist a S) (hS' : IsSerreTwist b S') {F : a ⟶ b} {R : b ⟶ a}
    (adj : F ⊣ R) (adj' : R ⊣ F)
    (hadj : (∀ f : levelPoint ((C.obj (1 : ℕ)).cells 1) 1,
      IsAdjointable ((C.obj (1 : ℕ)).cells 1) f) ∨ IsInvertible R) :
    Nonempty (S ≫ F ≅ F ≫ S') := by
  obtain ⟨P, _, _, _, _, _, _, _, Fx, _, _, _, _, hx⟩ := hS
  obtain ⟨Q, _, _, _, _, _, _, _, Fy, _, _, _, _, hy⟩ := hS'
  obtain ⟨W, E, E', hE, hE'⟩ := exists_halves P Q
  obtain ⟨L, k, s, e, h⟩ := (headFrame W).exists_moved Fx hx hE
  obtain ⟨L', k', s', e', h'⟩ := (tailFrame W).exists_moved Fy hy hE'
  obtain ⟨t, ⟨i₁⟩, ⟨i₂⟩⟩ := h'.isInvertible_copy
  obtain ⟨ē, ⟨j₁⟩, ⟨j₂⟩⟩ := h'.isInvertible_obj
  obtain ⟨ea, ⟨l₁⟩, ⟨l₂⟩⟩ := h.isInvertible_obj
  obtain ⟨Ae⟩ := Bicategory.nonempty_adjunction_of_iso_id l₁ l₂
  obtain ⟨Ae'⟩ := Bicategory.nonempty_adjunction_of_iso_id j₂.symm j₁.symm
  obtain ⟨Be⟩ := Bicategory.nonempty_adjunction_of_iso_id l₂.symm l₁.symm
  obtain ⟨Be'⟩ := Bicategory.nonempty_adjunction_of_iso_id j₁ j₂
  obtain ⟨i⟩ := nonempty_twist_comp_iso W (k := k) (k' := k') (R := e' ≫ R ≫ ea)
    (fun g hg => hadj.elim
      (fun hd => exists_leftAdjoint (isSegalSpace_cells_row hC (1 : ℕ))
        (isSegalSpace_cells_column hC (1 : ℕ))
        (isCompleteSegalSpace_cells_row hC (1 : ℕ) (op ⦋2⦌)) g (hd _))
      (fun hR => (headFrame W).exists_leftAdjoint_transpose (tailFrame W) (R := e' ≫ R ≫ ea)
        (w₁ := (pairAt W ![2, 0, 0, 0, 1, 0] : TensorObj hC (img W ![0, 0, 0, 0, 1, 0])
          (img W ![1, 0, 0, 0, 0, 0]) (img W ![1, 0, 0, 0, 1, 0]))) h h'
        (IsInvertible.comp ⟨ē, ⟨j₁⟩, ⟨j₂⟩⟩ (hR.comp ⟨e, ⟨l₂.symm⟩, ⟨l₁.symm⟩⟩)) g hg)) h h'
    ((Ae.comp (adj.comp Ae')).ofIsoRight (α_ e' R ea))
    (((Be'.comp adj').comp Be).ofIsoLeft (α_ e' R ea))
    (t := t) i₂
  obtain ⟨τ⟩ := h.twist_iso
  obtain ⟨τ'⟩ := h'.twist_iso
  let τ'' : (tailFrame W).twist L' k' s' ≅ (s' ≫ e' ≫ S') ≫ ē :=
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ j₁ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso τ' ē
  let j : (s ≫ e) ≫ (S ≫ F) ≫ ē ≅ (s ≫ e) ≫ (F ≫ S') ≫ ē :=
    ⊗𝟙 ≪≫ Bicategory.whiskerRightIso τ.symm (F ≫ ē) ≪≫ Bicategory.associator _ _ _ ≪≫ i ≪≫
      Bicategory.whiskerLeftIso _ τ'' ≪⊗≫
      Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso (s ≫ e ≫ F ≫ ē) i₂)
        (e' ≫ S' ≫ ē) ≪⊗≫
      Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso (s ≫ e ≫ F) j₂) (S' ≫ ē) ≪≫ ⊗𝟙
  obtain ⟨j'⟩ := (h.isInvertible_copy.comp h.isInvertible_obj).nonempty_iso_cancel_left j
  exact IsInvertible.nonempty_iso_cancel_right
    ⟨e', ⟨j₂.symm⟩, ⟨j₁.symm⟩⟩ j'

/-- **Serre twists commute with ambidextrous 1-morphisms.** -/
theorem IsSerreTwist.natural
    (hadj : ∀ f : levelPoint ((C.obj (1 : ℕ)).cells 1) 1,
      IsAdjointable ((C.obj (1 : ℕ)).cells 1) f)
    {a b : LabelBicat hC oneLabel} {S : a ⟶ a} {S' : b ⟶ b} (hS : IsSerreTwist a S)
    (hS' : IsSerreTwist b S') {F : a ⟶ b} {R : b ⟶ a} (adj : F ⊣ R) (adj' : R ⊣ F) :
    Nonempty (S ≫ F ≅ F ≫ S') :=
  hS.natural_of_or hS' adj adj' (Or.inl hadj)

/-- **Serre twists commute with invertible 1-morphisms**, in every target. -/
theorem IsSerreTwist.natural_of_isInvertible {a b : LabelBicat hC oneLabel} {S : a ⟶ a}
    {S' : b ⟶ b} (hS : IsSerreTwist a S) (hS' : IsSerreTwist b S') {F : a ⟶ b}
    (hF : IsInvertible F) : Nonempty (S ≫ F ≅ F ≫ S') := by
  obtain ⟨R, ⟨i⟩, ⟨j⟩⟩ := hF
  obtain ⟨adj⟩ := Bicategory.nonempty_adjunction_of_iso_id i j
  obtain ⟨adj'⟩ := Bicategory.nonempty_adjunction_of_iso_id j.symm i.symm
  exact hS.natural_of_or hS' adj adj' (Or.inr ⟨F, ⟨j.symm⟩, ⟨i.symm⟩⟩)

end CobordismLow.DimensionTwo.DualPart

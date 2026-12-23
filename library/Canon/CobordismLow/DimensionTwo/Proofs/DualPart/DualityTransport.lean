import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Bending before an evaluation moved to other objects

A pairing of two objects is an evaluation when it is joined by invertible 1-morphisms to the
evaluation of six components with two invertible zigzags.  The first two components may then be
replaced by any objects: a point over six labels with given first two components and the other
four joined to those of the given point exists, and the duality moves along.  So bending before a
1-morphism beside an evaluation is an equivalence, whatever the objects beside.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.exists_invertible_of_π₀_eq`: objects in one path component
  are joined by an invertible 1-morphism.
* `CobordismLow.DimensionTwo.DualPart.exists_master`: six labels with given first two components.
* `CobordismLow.DimensionTwo.DualPart.IsEvaluation`: pairings joined to an evaluation.
* `CobordismLow.DimensionTwo.DualPart.IsEvaluation.isEquivalence_bendBefore`,
  `isEquivalence_bendBefore_self`: the bendings beside another object, and alone.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- Objects in one path component are joined by an invertible 1-morphism. -/
theorem exists_invertible_of_π₀_eq {k : SegalGamma} {a b : LabelBicat hC k}
    (h : SSet.π₀.mk a.mark = SSet.π₀.mk b.mark) : ∃ f : a ⟶ b, IsInvertible f := by
  let Y := (C.obj k).cells 1
  have hrows := isSegalSpace_cells_row hC k
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have := fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinPoint a.mark)).trans h)
  obtain ⟨γ', hγ'₁, hγ'⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pinPoint a.mark) 1 γ.edge γ.src_eq
  let P : levelPoint (pinned Y) 0 := ((pinned Y _⦋0⦌) _⦋0⦌).δ 0 γ'
  have hP : SSet.π₀.mk P = SSet.π₀.mk (pinPoint a.mark) :=
    (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)).symm
  have hPb : mapPoint (pinnedι Y) P = b.mark :=
    (SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)
  let e := levelMap (SimplexCategory.σ (0 : Fin 1)) b.mark
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋0⦌) (SSet.const e)
    (fun v => (SSet.const (![P, pinPoint b.mark] v) : Δ[0] ⟶ _)) fun v => by
      rw [SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const (Eq.trans ?_
        ((IsPinned.levelMap_levelMap (by decide +revert) b.mark).trans
          (levelMap_const_self b.mark)).symm)
      fin_cases v
      exacts [hPb, mapPoint_pinnedι_pinPoint _]
  obtain ⟨p, rfl⟩ : ∃ p, φ = SSet.const p := ⟨_, eq_const_yonedaEquiv _⟩
  have hp : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) p = ![P, pinPoint b.mark] v :=
    fun v => eq_of_const_eq ((SSet.const_comp _ _).symm.trans (hv v))
  let f : a ⟶ b :=
    ⟨p, (congrArg (markOf _) ((congrArg (fun θ => levelMap θ p) (by decide)).trans (hp 0))).trans
        ((IsMarked.mark_eq_of_π₀_eq _ hP).trans (markOf_pinPoint a.mark)),
      (congrArg (markOf _) ((congrArg (fun θ => levelMap θ p) (by decide)).trans (hp 1))).trans
        (markOf_pinPoint b.mark)⟩
  exact ⟨f, isInvertible_of_π₀_eq_degenerate hrows (isSegalSpace_cells_column hC k) f b.mark
    (congrArg SSet.π₀.mk (eq_of_const_eq ((SSet.const_comp p _).symm.trans hφ)))⟩

/-- The last four of six labels. -/
abbrev dropLabel : sixLabel ⟶ ((4 : ℕ) : SegalGamma) := SegalGamma.ofFun ![0, 0, 1, 2, 3, 4]

/-- The first two of six labels. -/
abbrev headTwo : sixLabel ⟶ twoLabel := SegalGamma.ofFun ![1, 2, 0, 0, 0, 0]

include hC in
/-- Over six labels the cells are levelwise those of the first two beside those of the others. -/
theorem isWeakEquivalence_lift_sixLabel (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (lift (((cellsMap 1 (C.map headTwo)).app a).app b)
      (((cellsMap 1 (C.map dropLabel)).app a).app b)) := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 2).obj (a.unop, b.unop))
  let φ := fun i : Bool => (match i with
    | false => headTwo
    | true => dropLabel : @Quiver.Hom SegalGamma _ (6 : ℕ) ((cond i 4 2 : ℕ)))
  have hφ : ∀ i γ, φ i ≫ SegalGamma.segalMorphism (cond i 4 2) γ =
      SegalGamma.segalMorphism (2 + 4) (sigmaBoolFinEquiv 2 4 ⟨i, γ⟩) := by
    rintro (_ | _) γ <;> fin_cases γ <;> exact SegalGamma.hom_ext (by decide +revert)
  let F : Bool → SSet.{u} := fun i => (C.obj ((cond i 4 2 : ℕ))).obj K
  let e : ∏ᶜ F ≅ F false ⊗ F true :=
    { hom := lift (Limits.Pi.π _ false) (Limits.Pi.π _ true)
      inv := Limits.Pi.lift fun i => match i with
        | false => fst (F false) (F true)
        | true => snd (F false) (F true)
      hom_inv_id := Limits.Pi.hom_ext _ _ fun i => by cases i <;> simp
      inv_hom_id := by ext : 1 <;> simp }
  have : IsIso e.hom := Iso.isIso_hom e
  have h := (hC.1.isWeakEquivalence_pi_lift_map_app (fun m K => kanComplex_obj hC m K) _ φ
    (sigmaBoolFinEquiv 2 4) hφ K).comp (isWeakEquivalence_of_isIso e.hom)
  have he : Limits.Pi.lift (fun i => (C.map (φ i)).app K) ≫ e.hom =
      lift ((C.map headTwo).app K) ((C.map dropLabel).app K) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_fst _ _)).trans
        ((Limits.Pi.lift_π _ _).trans (lift_fst _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_snd _ _)).trans
        ((Limits.Pi.lift_π _ _).trans (lift_snd _ _).symm))
  rw [he] at h
  exact h

/-- **A point over six labels with given first two components**, the other four joined to those
of a given point. -/
theorem exists_master (a b : LabelBicat hC oneLabel) (W₀ : LabelBicat hC sixLabel) :
    ∃ (W : LabelBicat hC sixLabel) (fa : imgA W ⟶ a) (fb : imgB W ⟶ b)
      (E : (labelMap hC dropLabel).obj W ⟶ (labelMap hC dropLabel).obj W₀),
      IsInvertible fa ∧ IsInvertible fb ∧ IsInvertible E := by
  obtain ⟨p, hp₁, hp₂⟩ := exists_components (cellsMap 1 (C.map fstLabel))
    (cellsMap 1 (C.map sndLabel)) (isWeakEquivalence_lift_segalMorphism hC) a.mark b.mark
  obtain ⟨s, hs₁, hs₂⟩ := exists_components (cellsMap 1 (C.map headTwo))
    (cellsMap 1 (C.map dropLabel)) (isWeakEquivalence_lift_sixLabel (hC := hC)) p
    ((labelMap hC dropLabel).obj W₀).mark
  let W : LabelBicat hC sixLabel := ⟨s⟩
  have key : ∀ (g : twoLabel ⟶ oneLabel) (v : Fin 6 → Fin 2),
      headTwo ≫ g = SegalGamma.ofFun v →
      SSet.π₀.mk (img W v).mark = SSet.π₀.mk (mapPoint (cellsMap 1 (C.map g)) p) := by
    intro g v e
    refine (congrArg SSet.π₀.mk (congrArg MarkedBicat.mark (labelMap_obj_comp hC e W))).trans ?_
    exact π₀_mk_app_eq (((cellsMap 1 (C.map g)).app (op ⦋0⦌)).app (op ⦋0⦌)) hs₁
  obtain ⟨fa, hfa⟩ := exists_invertible_of_π₀_eq (a := imgA W) (b := a)
    ((key fstLabel _ (SegalGamma.hom_ext (by decide +revert))).trans hp₁)
  obtain ⟨fb, hfb⟩ := exists_invertible_of_π₀_eq (a := imgB W) (b := b)
    ((key sndLabel _ (SegalGamma.hom_ext (by decide +revert))).trans hp₂)
  obtain ⟨E, hE⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC dropLabel).obj W)
    (b := (labelMap hC dropLabel).obj W₀) hs₂
  exact ⟨W, fa, fb, E, hfa, hfb, hE⟩

section Move

variable {W W₀ : LabelBicat hC sixLabel}
  (E : (labelMap hC dropLabel).obj W ⟶ (labelMap hC dropLabel).obj W₀)
  (E' : (labelMap hC dropLabel).obj W₀ ⟶ (labelMap hC dropLabel).obj W)

/-- The image of a 1-morphism between the last four components. -/
def move {v : Fin 6 → Fin 2} (h : Fin 4 → Fin 2)
    (e : dropLabel ≫ SegalGamma.ofFun h = SegalGamma.ofFun v := by
      exact SegalGamma.hom_ext (by decide +revert)) : img W v ⟶ img W₀ v :=
  (labelHom hC (SegalGamma.ofFun h) (img_comp W e) (img_comp W₀ e)).obj E

/-- The images of inverse 1-morphisms are inverse. -/
def moveComp (i : 𝟙 _ ≅ E ≫ E') {v : Fin 6 → Fin 2} (h : Fin 4 → Fin 2)
    (e : dropLabel ≫ SegalGamma.ofFun h = SegalGamma.ofFun v := by
      exact SegalGamma.hom_ext (by decide +revert)) :
    𝟙 (img W v) ≅ move E h e ≫ move E' h e :=
  (labelHomId hC (SegalGamma.ofFun h) (img_comp W e)).symm ≪≫
    (labelHom hC (SegalGamma.ofFun h) (img_comp W e) (img_comp W e)).mapIso i ≪≫
    (labelHomCompNat hC (SegalGamma.ofFun h) (img_comp W e) (img_comp W₀ e)
      (img_comp W e)).app (E, E')

variable {E E'}

/-- The images of an invertible 1-morphism are invertible. -/
theorem isInvertible_move (i : 𝟙 _ ≅ E ≫ E') (j : E' ≫ E ≅ 𝟙 _) {v : Fin 6 → Fin 2}
    (h : Fin 4 → Fin 2) (e : dropLabel ≫ SegalGamma.ofFun h = SegalGamma.ofFun v := by
      exact SegalGamma.hom_ext (by decide +revert)) : IsInvertible (move E h e) :=
  ⟨move E' h e, ⟨moveComp E E' i h e⟩, ⟨(moveComp E' E j.symm h e).symm⟩⟩

variable (E)

/-- The tensor product of two images is an image. -/
def moveTensor {va vb vc : Fin 6 → Fin 2} {v : Fin 6 → Fin 3} (g : Fin 4 → Fin 3)
    {ha hb hc : Fin 4 → Fin 2}
    (eg : dropLabel ≫ SegalGamma.ofFun g = SegalGamma.ofFun v := by
      exact SegalGamma.hom_ext (by decide +revert))
    (ea : dropLabel ≫ SegalGamma.ofFun ha = SegalGamma.ofFun va := by
      exact SegalGamma.hom_ext (by decide +revert))
    (eb : dropLabel ≫ SegalGamma.ofFun hb = SegalGamma.ofFun vb := by
      exact SegalGamma.hom_ext (by decide +revert))
    (ec : dropLabel ≫ SegalGamma.ofFun hc = SegalGamma.ofFun vc := by
      exact SegalGamma.hom_ext (by decide +revert))
    (e₀ : SegalGamma.ofFun g ≫ fstLabel = SegalGamma.ofFun ha := by
      exact SegalGamma.hom_ext (by decide +revert))
    (e₁ : SegalGamma.ofFun g ≫ sndLabel = SegalGamma.ofFun hb := by
      exact SegalGamma.hom_ext (by decide +revert))
    (e : SegalGamma.ofFun g ≫ gammaFold = SegalGamma.ofFun hc := by
      exact SegalGamma.hom_ext (by decide +revert))
    {wa : SegalGamma.ofFun v ≫ fstLabel = SegalGamma.ofFun va}
    {wb : SegalGamma.ofFun v ≫ sndLabel = SegalGamma.ofFun vb}
    {wc : SegalGamma.ofFun v ≫ gammaFold = SegalGamma.ofFun vc} :
    (TensorObj.tensor (pairAt W v wa wb wc) (pairAt W₀ v wa wb wc)).obj
      (move E ha ea, move E hb eb) ≅ move E hc ec :=
  (TensorObj.labelIso (pairAt W v wa wb wc) (pairAt W₀ v wa wb wc) e₀ e₁ e
    (img_comp W eg) (img_comp W₀ eg) (img_comp W ea) (img_comp W₀ ea) (img_comp W eb)
    (img_comp W₀ eb) (img_comp W ec) (img_comp W₀ ec)).app E

variable (E') {a b c a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : LabelBicat hC oneLabel}

/-- The tensor product of two conjugates is the conjugate of the tensor product. -/
def conjTensor (w : TensorObj hC a b c) (w₁ : TensorObj hC a₁ b₁ c₁) (w₂ : TensorObj hC a₂ b₂ c₂)
    (w₃ : TensorObj hC a₃ b₃ c₃) {f : a ⟶ a₁} {g : b ⟶ b₁} {h : c ⟶ c₁} (f₂ : a₁ ⟶ a₂)
    (g₂ : b₁ ⟶ b₂) {f₃ : a₂ ⟶ a₃} {g₃ : b₂ ⟶ b₃} {h₃ : c₂ ⟶ c₃}
    (i : (TensorObj.tensor w w₁).obj (f, g) ≅ h) (j : (TensorObj.tensor w₂ w₃).obj (f₃, g₃) ≅ h₃) :
    (TensorObj.tensor w w₃).obj (f ≫ f₂ ≫ f₃, g ≫ g₂ ≫ g₃) ≅
      h ≫ (TensorObj.tensor w₁ w₂).obj (f₂, g₂) ≫ h₃ :=
  (TensorObj.interchangeApp w w₁ w₃ f g (f₂ ≫ f₃) (g₂ ≫ g₃)).symm ≪≫
    Bicategory.whiskerRightIso i _ ≪≫
    Bicategory.whiskerLeftIso h ((TensorObj.interchangeApp w₁ w₂ w₃ f₂ g₂ f₃ g₃).symm ≪≫
      Bicategory.whiskerLeftIso _ j)

/-- The duality moved to the other point. -/
def BendData.moved (d : BendData W₀) : BendData W where
  coev := move E ![0, 0, 0, 0] ≫ d.coev ≫ move E' ![1, 1, 0, 0]
  ev := move E ![0, 1, 1, 0] ≫ d.ev ≫ move E' ![0, 0, 0, 0]
  coev' := move E ![0, 0, 0, 0] ≫ d.coev' ≫ move E' ![0, 0, 1, 1]

variable {E E'} (d : BendData W₀)

/-- An identity moved is an identity. -/
def conjId {x y : LabelBicat hC oneLabel} {f : x ⟶ y} {f' : y ⟶ x} (i : 𝟙 x ≅ f ≫ f') :
    𝟙 x ≅ f ≫ 𝟙 y ≫ f' :=
  i ≪≫ Bicategory.whiskerLeftIso f (Bicategory.leftUnitor f').symm

/-- Two conjugates compose to a conjugate. -/
def conjComp {x y z x' y' z' : LabelBicat hC oneLabel} {f : x ⟶ x'} {p : x' ⟶ y'} {g : y' ⟶ y}
    {g' : y ⟶ y'} {q : y' ⟶ z'} {h : z' ⟶ z} (j : g ≫ g' ≅ 𝟙 y') :
    (f ≫ p ≫ g) ≫ g' ≫ q ≫ h ≅ f ≫ (p ≫ q) ≫ h :=
  Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso f
    (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso p
      ((Bicategory.associator g g' _).symm ≪≫ Bicategory.whiskerRightIso j _ ≪≫
        Bicategory.leftUnitor _) ≪≫ (Bicategory.associator _ _ _).symm)

variable (i : 𝟙 _ ≅ E ≫ E') (j : E' ≫ E ≅ 𝟙 _)

/-- The moved left zigzag is the left zigzag moved. -/
def leftZigzagIso : (BendData.moved E E' d).leftZigzag ≅
    move E ![0, 0, 1, 0] ≫ d.leftZigzag ≫ move E' ![1, 0, 0, 0] :=
  Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr (Iso.refl _) (conjId (moveComp E E' i ![0, 0, 1, 0])) ≪≫
        conjTensor (pairUX' W) (pairUX' W₀) (pairXYWithX' W₀) (pairXYWithX' W) d.coev (𝟙 _)
          (moveTensor E ![0, 0, 2, 0] (hc := ![0, 0, 1, 0]))
          (moveTensor E' ![1, 1, 2, 0] (hc := ![1, 1, 1, 0]))) _ ≪≫
    Bicategory.whiskerLeftIso _
      (TensorObj.tensorConstCongr (conjId (moveComp E E' i ![1, 0, 0, 0])) (Iso.refl _) ≪≫
        conjTensor (pairXWithYX' W) (pairXWithYX' W₀) (pairXU W₀) (pairXU W) (𝟙 _) d.ev
          (moveTensor E ![1, 2, 2, 0] (hc := ![1, 1, 1, 0]))
          (moveTensor E' ![1, 0, 0, 0] (hc := ![1, 0, 0, 0]))) ≪≫
    conjComp (moveComp E' E j.symm ![1, 1, 1, 0]).symm

/-- The moved right zigzag is the right zigzag moved. -/
def rightZigzagIso : (BendData.moved E E' d).rightZigzag ≅
    move E ![0, 1, 0, 0] ≫ d.rightZigzag ≫ move E' ![0, 0, 0, 1] :=
  Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr (conjId (moveComp E E' i ![0, 1, 0, 0])) (Iso.refl _) ≪≫
        conjTensor (pairYU W) (pairYU W₀) (pairYWithX'Y' W₀) (pairYWithX'Y' W) (𝟙 _) d.coev'
          (moveTensor E ![0, 1, 0, 0] (hc := ![0, 1, 0, 0]))
          (moveTensor E' ![0, 1, 2, 2] (hc := ![0, 1, 1, 1]))) _ ≪≫
    Bicategory.whiskerLeftIso _
      (TensorObj.tensorConstCongr (Iso.refl _) (conjId (moveComp E E' i ![0, 0, 0, 1])) ≪≫
        conjTensor (pairYX'WithY' W) (pairYX'WithY' W₀) (pairUY' W₀) (pairUY' W) d.ev (𝟙 _)
          (moveTensor E ![0, 1, 1, 2] (hc := ![0, 1, 1, 1]))
          (moveTensor E' ![0, 0, 0, 2] (hc := ![0, 0, 0, 1]))) ≪≫
    conjComp (moveComp E' E j.symm ![0, 1, 1, 1]).symm

include i j in
/-- The moved duality has invertible zigzags. -/
theorem isInvertible_moved (hl : IsInvertible d.leftZigzag) (hr : IsInvertible d.rightZigzag) :
    IsInvertible (BendData.moved E E' d).leftZigzag ∧
      IsInvertible (BendData.moved E E' d).rightZigzag :=
  ⟨((isInvertible_move i j _).comp (hl.comp (isInvertible_move j.symm i.symm _))).of_iso
      (leftZigzagIso d i j).symm,
    ((isInvertible_move i j _).comp (hr.comp (isInvertible_move j.symm i.symm _))).of_iso
      (rightZigzagIso d i j).symm⟩

end Move

/-- An image of an image of a point over two labels. -/
theorem pairImage_comp (p : LabelBicat hC twoLabel) {k l : SegalGamma} {f : twoLabel ⟶ k}
    {g : k ⟶ l} {h : twoLabel ⟶ l}
    (e : f ≫ g = h := by exact SegalGamma.hom_ext (by decide +revert)) :
    (labelMap hC g).obj ((labelMap hC f).obj p) = (labelMap hC h).obj p :=
  (labelMap_obj_comp hC e p).symm

/-- Two images of images of a point over two labels along equal maps are equal. -/
theorem pairImage_eq (p : LabelBicat hC twoLabel) {k k' l : SegalGamma} {f : twoLabel ⟶ k}
    {g : k ⟶ l} {f' : twoLabel ⟶ k'} {g' : k' ⟶ l}
    (e : f ≫ g = f' ≫ g' := by exact SegalGamma.hom_ext (by decide +revert)) :
    (labelMap hC g).obj ((labelMap hC f).obj p) = (labelMap hC g').obj ((labelMap hC f').obj p) :=
  (pairImage_comp p e).trans (labelMap_obj_comp hC rfl p)

section Evaluation

variable {y x m u y₁ x₁ m₁ u₁ : LabelBicat hC oneLabel}

/-- A pairing of two objects is an evaluation when it is joined by invertible 1-morphisms to the
evaluation of six components with two invertible zigzags. -/
def IsEvaluation (w : TensorObj hC y x m) (ev : m ⟶ u) : Prop :=
  ∃ (W : LabelBicat hC sixLabel) (d : BendData W) (fy : imgY W ⟶ y) (fx : imgX' W ⟶ x)
    (ju : u ⟶ imgU W), IsInvertible d.leftZigzag ∧ IsInvertible d.rightZigzag ∧
      IsInvertible fy ∧ IsInvertible fx ∧ IsInvertible ju ∧
      Nonempty (d.ev ≅ (TensorObj.tensor (pairYX' W) w).obj (fy, fx) ≫ ev ≫ ju)

/-- The evaluation of two invertible zigzags is one. -/
theorem BendData.isEvaluation {W : LabelBicat hC sixLabel} (d : BendData W)
    (hl : IsInvertible d.leftZigzag) (hr : IsInvertible d.rightZigzag) :
    IsEvaluation (pairYX' W) d.ev :=
  ⟨W, d, 𝟙 _, 𝟙 _, 𝟙 _, hl, hr, isInvertible_id _, isInvertible_id _, isInvertible_id _,
    ⟨(Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.idIso (pairYX' W)).symm _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor d.ev).symm⟩⟩

/-- A pairing joined to an evaluation by invertible 1-morphisms is one. -/
theorem IsEvaluation.of_iso {w : TensorObj hC y x m} {ev : m ⟶ u} (h : IsEvaluation w ev)
    (w₁ : TensorObj hC y₁ x₁ m₁) {ev₁ : m₁ ⟶ u₁} {fy : y ⟶ y₁} {fx : x ⟶ x₁} {j : u₁ ⟶ u}
    (hy : IsInvertible fy) (hx : IsInvertible fx) (hj : IsInvertible j)
    (i : ev ≅ (TensorObj.tensor w w₁).obj (fy, fx) ≫ ev₁ ≫ j) : IsEvaluation w₁ ev₁ := by
  obtain ⟨W, d, gy, gx, ju, hl, hr, hgy, hgx, hju, ⟨k⟩⟩ := h
  exact ⟨W, d, gy ≫ fy, gx ≫ fx, j ≫ ju, hl, hr, hgy.comp hy, hgx.comp hx, hj.comp hju,
    ⟨k ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso i ju ≪≫
        Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _)) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.interchangeApp _ w w₁ _ _ _ _) _⟩⟩

/-- **Bending before an evaluation beside another object is an equivalence.** -/
theorem IsEvaluation.isEquivalence_bendBefore {p : TensorObj hC y x m} {ev : m ⟶ u}
    (h : IsEvaluation p ev) {s t b q₀ q o : LabelBicat hC oneLabel} (w : TensorObj hC s x t)
    (w' : TensorObj hC q₀ x q) {pB : TensorObj hC b y q₀} {pBm : TensorObj hC b m q}
    {pbo : TensorObj hC o u o} {z : TripleObj hC b y x}
    (hz : TripleObj.Bracketing z pB w' p pBm) {jb : b ⟶ o} (hjb : IsInvertible jb) {k : q ⟶ o}
    (hk : k ≅ (TensorObj.tensor pBm pbo).obj (jb, ev)) :
    (TensorObj.bendBefore w w' k).IsEquivalence := by
  obtain ⟨W₀, d, fy, fx, ju, hl, hr, hy, hx, hju, ⟨k₀⟩⟩ := h
  obtain ⟨W, fa, fb, E, hfa, hfb, hE⟩ := exists_master s b W₀
  obtain ⟨E', ⟨i⟩, ⟨j⟩⟩ := hE
  obtain ⟨hl', hr'⟩ := isInvertible_moved d i j hl hr
  obtain ⟨g, ⟨i₁⟩, ⟨i₂⟩⟩ := hfb.comp hjb
  let fy' : imgY W ⟶ y := move E ![0, 1, 0, 0] ≫ fy
  let fx' : imgX' W ⟶ x := move E ![0, 0, 1, 0] ≫ fx
  let ju' : u ⟶ imgU W := ju ≫ move E' ![0, 0, 0, 0]
  have hev : (BendData.moved E E' d).ev ≅
      (TensorObj.tensor (pairYX' W) p).obj (fy', fx') ≫ ev ≫ ju' :=
    Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso k₀ _ ≪≫
        Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _)) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerRightIso
          (moveTensor E (v := ![0, 0, 0, 1, 2, 0]) ![0, 1, 2, 0] (ha := ![0, 1, 0, 0])
            (hb := ![0, 0, 1, 0]) (hc := ![0, 1, 1, 0])).symm _ ≪≫
        TensorObj.interchangeApp (pairYX' W) (pairYX' W₀) p _ _ _ _) _
  have hB : TripleObj.Bracketing (tripleAt W ![0, 1, 0, 2, 3, 0]) (pairBY W) (pairBYWithX' W)
      (pairYX' W) (pairBWithYX' W) := ⟨img_comp W, img_comp W, img_comp W, img_comp W⟩
  refine BendData.isEquivalence_bendBefore (BendData.moved E E' d) hl' hr' w w'
    (g := (TensorObj.tensor (pairBY W) pB).obj (fb, fy')) (f := fx')
    (j := (TensorObj.tensor pbo (pairBU W)).obj (g, ju')) hfa
    (TensorObj.isInvertible_tensor hfb ((isInvertible_move i j _).comp hy))
    ((isInvertible_move i j _).comp hx)
    (TensorObj.isInvertible_tensor ⟨fb ≫ jb, ⟨i₂.symm⟩, ⟨i₁.symm⟩⟩
      (hju.comp (isInvertible_move j.symm i.symm _))) ?_
  exact TensorObj.tensorConstCongr (i₁ ≪≫ Bicategory.associator _ _ _) hev ≪≫
    (TensorObj.interchangeApp (pairBWithYX' W) pBm (pairBU W) _ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      ((TripleObj.assocIso hB hz).app (fb, (fy', fx'))).symm _ ≪≫
    Bicategory.whiskerLeftIso _ ((TensorObj.interchangeApp pBm pbo (pairBU W) _ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso hk.symm _)

/-- Over no labels all objects are in one path component. -/
theorem π₀_eq_of_noLabel (x y : LabelBicat hC noLabel) :
    SSet.π₀.mk x.mark = SSet.π₀.mk y.mark := by
  obtain ⟨s, hx, hy⟩ := exists_components (cellsMap 1 (C.map (𝟙 noLabel)))
    (cellsMap 1 (C.map (𝟙 noLabel))) (isWeakEquivalence_lift_gammaZero hC) x.mark y.mark
  exact hx.symm.trans hy

/-- Bending before an evaluation into the unit of its pair is an equivalence. -/
theorem IsEvaluation.isEquivalence_bendBefore_unit {p : LabelBicat hC twoLabel}
    {ev : (labelMap hC gammaFold).obj p ⟶ (labelMap hC (SegalGamma.unitHom oneLabel)).obj
      ((labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0] : twoLabel ⟶ noLabel)).obj p)}
    (h' : IsEvaluation (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _) ev) :
    (TensorObj.bendBefore (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _)
      (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _) ev).IsEquivalence := by
  let o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0] : twoLabel ⟶ noLabel)).obj p
  let e := (labelMap hC (SegalGamma.unitHom oneLabel)).obj o
  have he : e = (labelMap hC (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ oneLabel)).obj p :=
    pairImage_comp p
  let pB : TensorObj hC e ((labelMap hC fstLabel).obj p) ((labelMap hC fstLabel).obj p) :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 0] : twoLabel ⟶ twoLabel)).obj p, pairImage_eq p,
      pairImage_comp p, pairImage_comp p⟩
  let pBm : TensorObj hC e ((labelMap hC gammaFold).obj p) ((labelMap hC gammaFold).obj p) :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 2] : twoLabel ⟶ twoLabel)).obj p, pairImage_eq p,
      pairImage_comp p, pairImage_comp p⟩
  let pbo : TensorObj hC e e e :=
    ⟨(labelMap hC (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ twoLabel)).obj p, pairImage_eq p,
      pairImage_eq p, pairImage_eq p⟩
  let z : TripleObj hC e ((labelMap hC fstLabel).obj p) ((labelMap hC sndLabel).obj p) :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 3] : twoLabel ⟶ threeLabel)).obj p, pairImage_eq p,
      pairImage_comp p, pairImage_comp p⟩
  have hz : TripleObj.Bracketing z pB (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _)
      ⟨p, rfl, rfl, rfl⟩ pBm :=
    ⟨pairImage_comp p, (pairImage_comp p (h := 𝟙 twoLabel)).trans (obj_idLabel p),
      (pairImage_comp p (h := 𝟙 twoLabel)).trans (obj_idLabel p), pairImage_comp p⟩
  exact h'.isEquivalence_bendBefore (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _)
    (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _) hz (pbo := pbo) (isInvertible_id e)
    ((TensorObj.unitLeftIso (o := o) pBm pbo (pairImage_comp p)
      ((congrArg (labelMap hC inrLabel).obj he).trans (pairImage_comp p)) (pairImage_comp p)
      ((congrArg (labelMap hC (gammaToZero 1)).obj he).trans (pairImage_comp p)) rfl).app ev).symm

/-- **Bending before an evaluation is an equivalence.** -/
theorem IsEvaluation.isEquivalence_bendBefore_self {w : TensorObj hC y x m} {ev : m ⟶ u}
    (h : IsEvaluation w ev) : (TensorObj.bendBefore w w ev).IsEquivalence := by
  obtain ⟨p, rfl, rfl, rfl⟩ := w
  obtain ⟨W, d, fy, fx, ju, hl, hr, hy, hx, hju, hi⟩ := h
  let o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0] : twoLabel ⟶ noLabel)).obj p
  let e := (labelMap hC (SegalGamma.unitHom oneLabel)).obj o
  obtain ⟨θ, hθ⟩ := exists_invertible_of_π₀_eq (a := e) (b := imgU W) <| by
    rw [show imgU W = (labelMap hC (SegalGamma.unitHom oneLabel)).obj ((labelMap hC
      (SegalGamma.ofFun (m' := 0) ![0, 0, 0, 0, 0, 0])).obj W) from
        labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) W]
    exact π₀_mk_app_eq _ (π₀_eq_of_noLabel _ _)
  obtain ⟨θ', ⟨i₁⟩, ⟨i₂⟩⟩ := hθ
  obtain ⟨ju', ⟨i₃⟩, ⟨i₄⟩⟩ := hju
  let ev' : _ ⟶ e := ev ≫ ju ≫ θ'
  let back : e ⟶ u := θ ≫ ju'
  have hback : IsInvertible back :=
    IsInvertible.comp ⟨θ', ⟨i₁⟩, ⟨i₂⟩⟩ ⟨ju, ⟨i₄.symm⟩, ⟨i₃.symm⟩⟩
  have i₀ : ev' ≫ back ≅ ev :=
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso ev
      (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso ju
        ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso i₂ ju' ≪≫
          Bicategory.leftUnitor ju') ≪≫ i₃.symm) ≪≫ Bicategory.rightUnitor ev
  have h' : IsEvaluation ⟨p, rfl, rfl, rfl⟩ ev' :=
    IsEvaluation.of_iso ⟨W, d, fy, fx, ju, hl, hr, hy, hx, ⟨ju', ⟨i₃⟩, ⟨i₄⟩⟩, hi⟩ _
      (isInvertible_id _) (isInvertible_id _) hback
      (i₀.symm ≪≫ (Bicategory.leftUnitor _).symm ≪≫
        Bicategory.whiskerRightIso (TensorObj.idIso _).symm _)
  have := h'.isEquivalence_bendBefore_unit
  exact TensorObj.isEquivalence_bendBefore_of_iso (w := (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _))
    (w' := (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _)) (k := ev') (j := ju ≫ θ') (isInvertible_id _)
    (isInvertible_id _) (isInvertible_id _)
    (IsInvertible.comp ⟨ju', ⟨i₃⟩, ⟨i₄⟩⟩ ⟨θ, ⟨i₂.symm⟩, ⟨i₁.symm⟩⟩)
    ((Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.idIso _).symm _)

end Evaluation

end CobordismLow.DimensionTwo.DualPart

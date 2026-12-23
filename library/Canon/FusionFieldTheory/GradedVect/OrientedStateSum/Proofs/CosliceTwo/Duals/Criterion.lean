import Canon.FusionFieldTheory.Proofs.Caps.SerreNatural
import Canon.FusionFieldTheory.Proofs.Caps.TransposeAdjoint
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ObjectEvaluation

/-!
# Left adjoints and duals of objects give duals

In a symmetric monoidal complete 2-fold Segal space with duals for objects, a 1-morphism is, up to
invertible 1-morphisms, the transpose along two evaluations of its transpose.  So when every
1-morphism has a left adjoint, the left adjoint of a transpose transposes to a right adjoint, and
the space has duals.

## Main results

* `FusionFieldTheory.exists_rightAdjoint_of_leftAdjoints`: left adjoints give right adjoints.
* `FusionFieldTheory.hasDuals_of_leftAdjoints`: the criterion.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}

/-- Bending before an evaluation into the unit of its pair, beside any object, is an
equivalence. -/
theorem isEquivalence_bendBefore_beside {y x m o s t : LabelBicat hC oneLabel}
    (w₀ : TensorObj hC y x m)
    (ho : (labelMap hC (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ oneLabel)).obj w₀.pair = o)
    {ev : m ⟶ o} (h : IsEvaluation w₀ ev) (w : TensorObj hC s x t) :
    (TensorObj.bendBefore w w₀ ev).IsEquivalence := by
  obtain ⟨p, rfl, rfl, rfl⟩ := w₀
  subst ho
  let u := (labelMap hC (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ oneLabel)).obj p
  let o₀ := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0] : twoLabel ⟶ noLabel)).obj p
  let pB : TensorObj hC u ((labelMap hC fstLabel).obj p) ((labelMap hC fstLabel).obj p) :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 0] : twoLabel ⟶ twoLabel)).obj p, pairImage_comp p,
      pairImage_comp p, pairImage_comp p⟩
  let pBm : TensorObj hC u ((labelMap hC gammaFold).obj p) ((labelMap hC gammaFold).obj p) :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 2] : twoLabel ⟶ twoLabel)).obj p, pairImage_comp p,
      pairImage_comp p, pairImage_comp p⟩
  let pbo : TensorObj hC u u u :=
    ⟨(labelMap hC (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ twoLabel)).obj p, pairImage_comp p,
      pairImage_comp p, pairImage_comp p⟩
  let z : TripleObj hC u ((labelMap hC fstLabel).obj p) ((labelMap hC sndLabel).obj p) :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 3] : twoLabel ⟶ threeLabel)).obj p, pairImage_comp p,
      pairImage_comp p, pairImage_comp p⟩
  have hz : TripleObj.Bracketing z pB (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _)
      ⟨p, rfl, rfl, rfl⟩ pBm :=
    ⟨pairImage_comp p, (pairImage_comp p (h := 𝟙 twoLabel)).trans (obj_idLabel p),
      (pairImage_comp p (h := 𝟙 twoLabel)).trans (obj_idLabel p), pairImage_comp p⟩
  exact h.isEquivalence_bendBefore w (⟨p, rfl, rfl, rfl⟩ : TensorObj hC _ _ _) hz (pbo := pbo)
    (isInvertible_id u) ((TensorObj.unitLeftIso (o := o₀) pBm pbo (pairImage_comp p)
      (pairImage_comp p) (pairImage_comp p) (pairImage_comp p) (pairImage_comp p)).app ev).symm

variable (hl : ∀ {a b : LabelBicat hC oneLabel} (g : a ⟶ b),
  ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l g))

include hl in
/-- Between the first objects of two evaluations over six labels, left adjoints give right
adjoints. -/
theorem exists_rightAdjoint_of_evaluations (W : LabelBicat hC sixLabel)
    {ev : img W ![1, 1, 0, 0, 0, 0] ⟶ imgU W} {ev' : img W ![0, 0, 0, 1, 1, 0] ⟶ imgU W}
    (h : IsEvaluation
      (pairAt W ![1, 2, 0, 0, 0, 0] (a := ![1, 0, 0, 0, 0, 0]) (b := ![0, 1, 0, 0, 0, 0])) ev)
    (h' : IsEvaluation
      (pairAt W ![2, 1, 0, 0, 0, 0] (a := ![0, 1, 0, 0, 0, 0]) (b := ![1, 0, 0, 0, 0, 0])) ev)
    (k : IsEvaluation
      (pairAt W ![0, 0, 0, 1, 2, 0] (a := ![0, 0, 0, 1, 0, 0]) (b := ![0, 0, 0, 0, 1, 0])) ev')
    (f : img W ![1, 0, 0, 0, 0, 0] ⟶ img W ![0, 0, 0, 1, 0, 0]) :
    ∃ r, Nonempty (Bicategory.Adjunction f r) := by
  let qx : TensorObj hC (img W ![1, 0, 0, 0, 0, 0]) (img W ![0, 1, 0, 0, 0, 0])
      (img W ![1, 1, 0, 0, 0, 0]) := pairAt W ![1, 2, 0, 0, 0, 0]
  let qx' : TensorObj hC (img W ![0, 1, 0, 0, 0, 0]) (img W ![1, 0, 0, 0, 0, 0])
      (img W ![1, 1, 0, 0, 0, 0]) := pairAt W ![2, 1, 0, 0, 0, 0]
  let qy : TensorObj hC (img W ![0, 0, 0, 1, 0, 0]) (img W ![0, 0, 0, 0, 1, 0])
      (img W ![0, 0, 0, 1, 1, 0]) := pairAt W ![0, 0, 0, 1, 2, 0]
  let w₁ : TensorObj hC (img W ![0, 0, 0, 1, 0, 0]) (img W ![0, 1, 0, 0, 0, 0])
      (img W ![0, 1, 0, 1, 0, 0]) := pairAt W ![0, 2, 0, 1, 0, 0]
  let w₂ : TensorObj hC (img W ![1, 0, 0, 0, 0, 0]) (img W ![0, 0, 0, 0, 1, 0])
      (img W ![1, 0, 0, 0, 1, 0]) := pairAt W ![1, 0, 0, 0, 2, 0]
  let w₂' : TensorObj hC (img W ![0, 0, 0, 0, 1, 0]) (img W ![1, 0, 0, 0, 0, 0])
      (img W ![1, 0, 0, 0, 1, 0]) := pairAt W ![2, 0, 0, 0, 1, 0]
  have : (TensorObj.bendBefore qx qx ev).IsEquivalence := h.isEquivalence_bendBefore_self
  have : (TensorObj.bendBefore w₁ qx ev).IsEquivalence :=
    isEquivalence_bendBefore_beside qx (img_comp W) h w₁
  have : (TensorObj.bendBefore w₂ qy ev').IsEquivalence :=
    isEquivalence_bendBefore_beside qy (img_comp W) k w₂
  have : (TensorObj.bendBefore w₂' qx' ev).IsEquivalence :=
    isEquivalence_bendBefore_beside qx' (img_comp W) h' w₂'
  let Θ := TensorObj.bendBefore w₂' qx' ev
  let R := Θ.objPreimage ((TensorObj.tensor w₂ qy).obj (f, 𝟙 _) ≫ ev')
  let i : (TensorObj.tensor w₂ qy).obj (f, 𝟙 _) ≫ ev' ≅
      (TensorObj.tensor w₂ qx).obj (𝟙 _, R) ≫ ev :=
    (Θ.objObjPreimageIso _).symm ≪≫ Bicategory.whiskerRightIso
      (TensorObj.flipIso w₂ qx (v := w₂') (v' := qx') (img_comp W) (img_comp W) (𝟙 _) R).symm ev
  obtain ⟨F, ⟨adj⟩⟩ := hl R
  let Ω := TensorObj.bendBefore w₁ qx ev
  let r := Ω.objPreimage ((TensorObj.tensor w₁ qy).obj (𝟙 _, F) ≫ ev')
  obtain ⟨g₀, ⟨adj₀⟩⟩ := hl r
  exact ⟨r, TensorObj.nonempty_adjunction_of_transpose (qx := qx) (qy := qy) (w₁ := w₁) (w₂ := w₂)
    (kx := ev) (ky := ev') adj (Ω.objObjPreimageIso _) i adj₀⟩

/-- An evaluation moves along an invertible 1-morphism of pairs to any unit as target. -/
theorem exists_isEvaluation_moved {p : LabelBicat hC twoLabel}
    {y x m u u' : LabelBicat hC oneLabel} (v : TensorObj hC y x m) {k : v.pair ⟶ p}
    (hk : IsInvertible k) {θ : u ⟶ u'} (hθ : IsInvertible θ)
    {ev : (labelMap hC gammaFold).obj p ⟶ u} (h : IsEvaluation (ownPair p) ev)
    (h' : IsEvaluation (ownPair p).swap ev) :
    ∃ ev' : m ⟶ u', IsEvaluation v ev' ∧ IsEvaluation v.swap ev' := by
  obtain ⟨w, rfl, rfl, rfl⟩ := v
  obtain ⟨k', ⟨i⟩, ⟨j⟩⟩ := hk
  obtain ⟨θ', ⟨i'⟩, ⟨j'⟩⟩ := hθ
  let T := labelHom hC gammaFold (rfl : _ = (labelMap hC gammaFold).obj p)
    (rfl : _ = (labelMap hC gammaFold).obj w)
  let T' := labelHom hC gammaFold (rfl : _ = (labelMap hC gammaFold).obj w)
    (rfl : _ = (labelMap hC gammaFold).obj p)
  obtain ⟨h₁, h₂⟩ := IsEvaluation.of_foldIso (w := w) (w' := p) (k := k') (l := θ')
    (f := T'.obj k ≫ ev ≫ θ) ⟨k, ⟨j.symm⟩, ⟨i.symm⟩⟩ ⟨θ, ⟨j'.symm⟩, ⟨i'.symm⟩⟩
    ((Bicategory.leftUnitor ev).symm ≪≫ Bicategory.whiskerRightIso
        ((labelHomId hC gammaFold rfl).symm ≪≫
          (labelHom hC gammaFold rfl rfl).mapIso j.symm ≪≫
          (labelHomCompNat hC gammaFold rfl rfl rfl).app (k', k)) ev ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ ((Bicategory.rightUnitor ev).symm ≪≫
          Bicategory.whiskerLeftIso ev i' ≪≫ (Bicategory.associator _ _ _).symm) ≪≫
        (Bicategory.associator _ _ _).symm))
  exact ⟨_, h₁ h, h₂ h'⟩

include hl in
/-- **With duals for objects and left adjoints every 1-morphism has a right adjoint.** -/
theorem exists_rightAdjoint_of_leftAdjoints (hd : AdmitsAdjoints 1 (deloopingSpace C))
    {a b : LabelBicat hC oneLabel} (f : a ⟶ b) :
    ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r) := by
  let o := (labelMap hC (gammaToZero 1)).obj a
  obtain ⟨p, ja, ev, hja, hev, hev'⟩ := exists_isEvaluation_both hC hd a o
  obtain ⟨q, jb, ev₂, hjb, hev₂, hev₂'⟩ := exists_isEvaluation_both hC hd b o
  obtain ⟨W, E, E', hE, hE'⟩ :=
    exists_halves ((labelMap hC (SegalGamma.ofFun ![1, 2] : twoLabel ⟶ threeLabel)).obj p)
      ((labelMap hC (SegalGamma.ofFun ![1, 2] : twoLabel ⟶ threeLabel)).obj q)
  have hpad : ∀ x : LabelBicat hC twoLabel, (labelMap hC headPair).obj
      ((labelMap hC (SegalGamma.ofFun ![1, 2] : twoLabel ⟶ threeLabel)).obj x) = x := fun x =>
    (pairImage_comp x (h := 𝟙 twoLabel)).trans (obj_idLabel x)
  let wp : TensorObj hC (img W ![1, 0, 0, 0, 0, 0]) (img W ![0, 1, 0, 0, 0, 0])
      (img W ![1, 1, 0, 0, 0, 0]) := pairAt W ![1, 2, 0, 0, 0, 0]
  let wq : TensorObj hC (img W ![0, 0, 0, 1, 0, 0]) (img W ![0, 0, 0, 0, 1, 0])
      (img W ![0, 0, 0, 1, 1, 0]) := pairAt W ![0, 0, 0, 1, 2, 0]
  let kp : wp.pair ⟶ p := (labelHom hC headPair (img_comp W) (hpad p)).obj E
  let kq : wq.pair ⟶ q := (labelHom hC headPair (img_comp W) (hpad q)).obj E'
  have hkp : IsInvertible kp := isInvertible_labelHom _ _ _ hE
  have hkq : IsInvertible kq := isInvertible_labelHom _ _ _ hE'
  let oW := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0, 0, 0, 0, 0])).obj W
  obtain ⟨θ, hθ⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC
      (SegalGamma.unitHom oneLabel)).obj o) (b := imgU W) <| by
    rw [show imgU W = (labelMap hC (SegalGamma.unitHom oneLabel)).obj oW from
      labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) W]
    exact π₀_mk_app_eq _ (π₀_eq_of_noLabel _ _)
  obtain ⟨ev', h, h'⟩ :=
    exists_isEvaluation_moved wp hkp hθ hev hev'
  obtain ⟨ev₂', k, -⟩ :=
    exists_isEvaluation_moved wq hkq hθ hev₂ hev₂'
  let ea : img W ![1, 0, 0, 0, 0, 0] ⟶ a :=
    (labelHom hC fstLabel (img_comp W) rfl).obj kp ≫ ja
  let eb : img W ![0, 0, 0, 1, 0, 0] ⟶ b :=
    (labelHom hC fstLabel (img_comp W) rfl).obj kq ≫ jb
  obtain ⟨ea', ⟨i⟩, ⟨i'⟩⟩ : IsInvertible ea := (isInvertible_labelHom _ _ _ hkp).comp hja
  obtain ⟨eb', ⟨j⟩, ⟨j'⟩⟩ : IsInvertible eb := (isInvertible_labelHom _ _ _ hkq).comp hjb
  obtain ⟨r, ⟨adj⟩⟩ := exists_rightAdjoint_of_evaluations hl W
    h (h'.congr (img_comp W) rfl rfl) k
    (ea ≫ f ≫ eb')
  obtain ⟨A⟩ := Bicategory.nonempty_adjunction_of_iso_id i'.symm i.symm
  obtain ⟨B⟩ := Bicategory.nonempty_adjunction_of_iso_id j j'
  exact ⟨eb' ≫ r ≫ ea, ⟨(((A.comp adj).comp B).ofIsoLeft
    (Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso ea' (Bicategory.associator _ _ _).symm)
        eb ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso ea' (Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ j' ≪≫ Bicategory.rightUnitor _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso i' f ≪≫
      Bicategory.leftUnitor f))⟩⟩

/-- **Duals for objects and left adjoints for 1-morphisms give duals.** -/
theorem hasDuals_of_leftAdjoints (hC : IsSymmetricMonoidalComplete C)
    (hobj : ∀ x, CobordismLow.IsDualizable (isSymmetricMonoidal_truncation hC.1) x)
    (hl : ∀ {a b : LabelBicat hC oneLabel} (g : a ⟶ b),
      ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l g)) : HasDuals C := by
  have hd : AdmitsAdjoints 1 (deloopingSpace C) := by
    have h := ((CobordismLow.DualLink.hasDuals_iff_forall_isDualizable _).2 hobj).1
    unfold AdmitsAdjoints at h ⊢
    rwa [CobordismLow.Slices.cells_one_truncation] at h
  refine ⟨hd, fun j hj hj' => ?_⟩
  obtain rfl : j = 1 := by omega
  refine AdmitsAdjointCells.admitsAdjoints (fun K => (hC.2 (1 : ℕ)).2.1 K.unop) fun e => ?_
  let g : (⟨startOf e⟩ : LabelBicat hC oneLabel) ⟶ ⟨endOf e⟩ := edgeArr (hC := hC) e rfl rfl
  have hg : mapPoint (pinnedι _) g.edge = e := mapPoint_pinnedι_pinAt e
  have key : ∀ {i i' : Fin 5} {ω : levelPoint (pinned ((C.obj oneLabel).cells 1)) 4},
      SSet.π₀.mk (edgeOf _ ω i i') = SSet.π₀.mk g.edge →
      SSet.π₀.mk (edgeOf _ (mapPoint (pinnedι _) ω) i i') = SSet.π₀.mk e := fun hi => by
    rw [π₀_mk_edgeOf_map, hi, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk hg
  obtain ⟨r, ⟨adjr⟩⟩ := exists_rightAdjoint_of_leftAdjoints hl hd g
  obtain ⟨l, ⟨adjl⟩⟩ := hl g
  obtain ⟨ω, hω, hω₁, -⟩ := exists_isAdjunctionCell adjr
  obtain ⟨ω', hω', -, hω'₂⟩ := exists_isAdjunctionCell adjl
  exact ⟨⟨_, UnitCounitCell.map (pinnedι _) hω, key hω₁⟩,
    ⟨_, UnitCounitCell.map (pinnedι _) hω', key hω'₂⟩⟩

end FusionFieldTheory

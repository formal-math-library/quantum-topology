import Canon.FusionFieldTheory.Proofs.LaxCoslice.BendingLift
import Canon.FusionFieldTheory.Proofs.LaxCoslice.Inclusions

/-!
# A left counit pairing has a cup with invertible zigzag

Over three labels whose last object is joined to the first, a pairing of the first two which is
an evaluation of objects and a left counit has a partner: an arrow from the first object beside
the unit to the first beside the fold of the last two, the identity on the first, whose fold
followed by the fold of the pairing beside the last object is an isomorphism.

## Main results

* `FusionFieldTheory.UnderUnits.exists_snake_arrows`
-/

universe u

open CategoryTheory HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- One label put first of three. -/
abbrev inlThree : oneLabel ⟶ threeLabel := SegalGamma.ofFun ![1]

/-- Two composites of maps of labels which agree give the same image objects. -/
theorem push_push_eq {m a b c : SegalGamma} {g : m ⟶ a} {g' : a ⟶ c} {h : m ⟶ b} {h' : b ⟶ c}
    (e : g ≫ g' = h ≫ h') (X : BicatCoslice (U m)) :
    (push hU g').obj ((push hU g).obj X) = (push hU h').obj ((push hU h).obj X) :=
  (push_obj_push hU e X).trans (push_obj_push hU rfl X).symm

/-- Two composites of maps of labels which agree give conjugate image arrows. -/
theorem push_map_eq {m a b c : SegalGamma} {g : m ⟶ a} {g' : a ⟶ c} {h : m ⟶ b} {h' : b ⟶ c}
    (e : g ≫ g' = h ≫ h') {X Y : BicatCoslice (U m)} (f : X ⟶ Y) :
    (push hU g').map ((push hU g).map f) = eqToHom (push_push_eq hU e X) ≫
      (push hU h').map ((push hU h).map f) ≫ eqToHom (push_push_eq hU e Y).symm := by
  rw [push_map_push hU e f, push_map_push hU rfl f]
  simp

/-- The first of three labels put there is that label. -/
theorem inlThree_head : inlThree ≫ headPair = inlLabel := SegalGamma.hom_ext (by decide)

/-- The fold of the first two of three labels is the first component of their bracketing. -/
theorem headPair_fold : headPair ≫ gammaFold = foldHead ≫ fstLabel :=
  SegalGamma.hom_ext (by decide)

/-- The first of three labels is the first component of the last bracketing. -/
theorem foldLast_fst : foldLast ≫ fstLabel = headPair ≫ fstLabel :=
  SegalGamma.hom_ext (by decide)

/-- The last of three labels is the second component of the first bracketing. -/
theorem foldHead_snd : foldHead ≫ sndLabel = lastLabel :=
  SegalGamma.hom_ext (by decide)

/-- The two bracketings fold alike. -/
theorem foldLast_fold : foldLast ≫ gammaFold = foldHead ≫ gammaFold :=
  SegalGamma.hom_ext (by decide)

section Zigzag

variable (T : BicatCoslice (U threeLabel))

/-- The first of three objects. -/
abbrev firstObj : BicatCoslice (U oneLabel) :=
  (push hU fstLabel).obj ((push hU headPair).obj T)

/-- The last of three objects, beside the unit. -/
abbrev lastBeside : BicatCoslice (U twoLabel) :=
  (push hU inrLabel).obj ((push hU lastLabel).obj T)

/-- The first components of the first object beside the unit and of the last bracketing. -/
theorem firstObj_eq : (push hU fstLabel).obj ((push hU inlLabel).obj (firstObj hU T)) =
    (push hU fstLabel).obj ((push hU foldLast).obj T) :=
  (push_fst_inl hU _).trans (push_push_eq hU foldLast_fst T).symm

/-- The second components of the first bracketing and of the last object beside the unit. -/
theorem lastObj_eq : (push hU sndLabel).obj ((push hU foldHead).obj T) =
    (push hU sndLabel).obj (lastBeside hU T) :=
  (push_obj_push hU foldHead_snd T).trans
    ((push_obj_id hU _).symm.trans (push_obj_push hU (h := 𝟙 oneLabel)
      (SegalGamma.hom_ext (by decide)) _).symm)

/-- The first of three objects, put first of three, is that object. -/
theorem inlThree_headLabel :
    (push hU headLabel).obj ((push hU inlThree).obj (firstObj hU T)) =
      (push hU headLabel).obj T :=
  ((push_obj_push hU (h := 𝟙 oneLabel) (SegalGamma.hom_ext (by decide)) _).trans
    (push_obj_id hU _)).trans (push_obj_push hU (SegalGamma.hom_ext (by decide)) T)

/-- The first object beside the units maps to three objects by an arrow which is tight and the
identity on the first. -/
theorem exists_inclusion_three :
    ∃ D : (push hU inlThree).obj (firstObj hU T) ⟶ T, BicatCoslice.IsTight D ∧
      (push hU headLabel).map D = eqToHom (inlThree_headLabel hU T) := by
  have hX₃ : IsInvertible
      ((push hU lastPair).obj ((push hU inlThree).obj (firstObj hU T))).hom := by
    rw [push_obj_push hU (h := gammaToZero 1 ≫ SegalGamma.unitHom twoLabel)
      (SegalGamma.hom_ext (by decide))]
    exact isInvertible_hom_push hU rfl _
  obtain ⟨tD, htD⟩ := BicatCoslice.exists_tight_of_isInvertible hX₃ ((push hU lastPair).obj T)
  obtain ⟨D, hD⟩ := (bijective_pushPair hU (isWeakEquivalence_lift_threeLabel hC) _ T).2
    (eqToHom (inlThree_headLabel hU T), tD)
  have hD₁ : (push hU headLabel).map D = eqToHom (inlThree_headLabel hU T) :=
    congrArg Prod.fst hD
  have hD₂ : (push hU lastPair).map D = tD := congrArg Prod.snd hD
  exact ⟨D, isTight_of_components hU (isWeakEquivalence_lift_threeLabel hC)
    (hD₁ ▸ BicatCoslice.isTight_eqToHom _) (hD₂ ▸ htD), hD₁⟩

/-- The first object beside the unit is the first bracketing of its inclusion among three. -/
theorem inl_eq_inlThree {g : threeLabel ⟶ twoLabel} (e : inlThree ≫ g = inlLabel)
    (X : BicatCoslice (U oneLabel)) :
    (push hU inlLabel).obj X = (push hU g).obj ((push hU inlThree).obj X) :=
  (push_obj_push hU e X).symm

variable {T}

/-- The first two of the inclusion among three are the inclusion. -/
theorem isInclusion_headPair {D : (push hU inlThree).obj (firstObj hU T) ⟶ T}
    (hD : BicatCoslice.IsTight D)
    (hD₁ : (push hU headLabel).map D = eqToHom (inlThree_headLabel hU T)) :
    IsInclusion hU (eqToHom (inl_eq_inlThree hU inlThree_head _) ≫
      (push hU headPair).map D) := by
  refine ⟨?_, ((BicatCoslice.isTight_eqToHom _).comp (hD.map _ _)).map _ _⟩
  rw [Functor.map_comp, eqToHom_map,
    push_map_push hU (h := headLabel) (SegalGamma.hom_ext (by decide)) D, hD₁]
  simp

/-- The cup with the identity on the first object, before restricting it. -/
theorem push_fst_foldLast {D : (push hU inlThree).obj (firstObj hU T) ⟶ T}
    (hD₁ : (push hU headLabel).map D = eqToHom (inlThree_headLabel hU T)) :
    (push hU fstLabel).map
      (eqToHom (inl_eq_inlThree hU (SegalGamma.hom_ext (by decide)) _) ≫
        (push hU foldLast).map D) = eqToHom (firstObj_eq hU T) := by
  rw [Functor.map_comp, eqToHom_map,
    push_map_push hU (h := headLabel) (SegalGamma.hom_ext (by decide)) D, hD₁]
  simp

variable (T) in
/-- The last object's first component beside the unit is a strong arrow away from the unit. -/
theorem exists_strong_lastBeside :
    ∃ t : base oneLabel ⟶ (push hU fstLabel).obj (lastBeside hU T), BicatCoslice.IsStrong t := by
  have hi : IsInvertible ((push hU fstLabel).obj (lastBeside hU T)).hom := by
    rw [push_obj_push hU (h := unitLabel) (SegalGamma.hom_ext (by decide)) _]
    exact isInvertible_hom_push hU (g₁ := gammaToZero 1)
      (g₂ := SegalGamma.unitHom oneLabel) rfl _
  exact ⟨_, _, _, rfl, hi, (Bicategory.leftUnitor _).isIso_hom⟩

/-- The pairing beside the last object, after the inclusion of the first, is the pairing beside
the unit followed by a tight arrow. -/
theorem exists_foldHead_eq {D : (push hU inlThree).obj (firstObj hU T) ⟶ T}
    (hD : BicatCoslice.IsTight D)
    {r : firstObj hU T ⟶ base oneLabel}
    {e : (push hU gammaFold).obj ((push hU headPair).obj T) ⟶ base oneLabel}
    (hr : r = eqToHom (push_fold_inl hU _).symm ≫ (push hU gammaFold).map
      (eqToHom (inl_eq_inlThree hU inlThree_head _) ≫ (push hU headPair).map D) ≫ e)
    {B : (push hU foldHead).obj T ⟶ lastBeside hU T}
    {t : base oneLabel ⟶ (push hU fstLabel).obj (lastBeside hU T)} (ht : BicatCoslice.IsTight t)
    (hB₁ : (push hU fstLabel).map B =
      eqToHom (push_push_eq hU headPair_fold T).symm ≫ e ≫ t)
    (hB₂ : BicatCoslice.IsTight ((push hU sndLabel).map B)) :
    ∃ M : (push hU inlLabel).obj (base oneLabel) ⟶ lastBeside hU T, BicatCoslice.IsTight M ∧
      eqToHom (inl_eq_inlThree hU (SegalGamma.hom_ext (by decide)) _) ≫
          (push hU foldHead).map D ≫ B = (push hU inlLabel).map r ≫ M := by
  have hM₂ := isInvertible_hom_snd_inl hU (base (U := U) oneLabel)
  obtain ⟨M₂, hM₂t⟩ := BicatCoslice.exists_tight_of_isInvertible hM₂
    ((push hU sndLabel).obj (lastBeside hU T))
  have hM₁t : BicatCoslice.IsTight (eqToHom (push_fst_inl hU (base oneLabel)) ≫ t) :=
    (BicatCoslice.isTight_eqToHom _).comp ht
  obtain ⟨M, hM⟩ := (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC)
    ((push hU inlLabel).obj (base oneLabel)) (lastBeside hU T)).2
    (eqToHom (push_fst_inl hU (base oneLabel)) ≫ t, M₂)
  have hMf : (push hU fstLabel).map M = _ := congrArg Prod.fst hM
  have hMs : (push hU sndLabel).map M = M₂ := congrArg Prod.snd hM
  refine ⟨M, isTight_of_components hU (isWeakEquivalence_lift_segalMorphism hC)
    (hMf ▸ hM₁t) (hMs ▸ hM₂t),
    (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC) _ _).1 (Prod.ext ?_ ?_)⟩
  · simp only [Functor.map_comp]
    rw [hB₁, hMf, push_map_push hU inlLabel_fst r, push_map_id, hr]
    simp [eqToHom_map, push_map_eq hU headPair_fold.symm D]
  · have hs : IsInvertible ((push hU sndLabel).obj
        ((push hU inlLabel).obj (firstObj hU T))).hom := isInvertible_hom_snd_inl hU _
    refine BicatCoslice.tight_eq_of_isInvertible hs ?_ ?_
    · simp only [Functor.map_comp]
      exact (((BicatCoslice.isTight_eqToHom _).map _ _).comp (((hD.map _ _).map _ _).comp hB₂))
    · simp only [Functor.map_comp]
      rw [hMs, push_map_push hU inlLabel_snd r]
      exact ((BicatCoslice.isTight_eqToHom _).comp ((isTight_push hU (g₁ := gammaToZero 1)
        (g₂ := SegalGamma.unitHom oneLabel) rfl _).comp (BicatCoslice.isTight_eqToHom _))).comp
          hM₂t

/-- Every arrow restricts the unrestricted zigzag of a left counit pairing. -/
theorem restricts_zigzag {D : (push hU inlThree).obj (firstObj hU T) ⟶ T}
    {r : firstObj hU T ⟶ base oneLabel} (hr : BicatCoslice.IsFinal r)
    {B : (push hU foldHead).obj T ⟶ lastBeside hU T}
    {M : (push hU inlLabel).obj (base oneLabel) ⟶ lastBeside hU T} (hM : BicatCoslice.IsTight M)
    (h : eqToHom (inl_eq_inlThree hU (SegalGamma.hom_ext (by decide)) _) ≫
      (push hU foldHead).map D ≫ B = (push hU inlLabel).map r ≫ M)
    (x : (push hU gammaFold).obj ((push hU inlLabel).obj (firstObj hU T)) ⟶
      (push hU gammaFold).obj (lastBeside hU T)) :
    BicatCoslice.IsRestriction x ((push hU gammaFold).map
        (eqToHom (inl_eq_inlThree hU (SegalGamma.hom_ext (by decide)) _) ≫
          (push hU foldLast).map D) ≫
      eqToHom (push_push_eq hU foldLast_fold T) ≫ (push hU gammaFold).map B) := by
  have h₁ := BicatCoslice.IsFinal.iso_comp hr (eqToHom (push_fold_inl hU (firstObj hU T))) _
    ((BicatCoslice.isTight_eqToHom (push_fold_inl hU (base oneLabel)).symm).comp
      (hM.map (labelMap hC gammaFold) (hU gammaFold))) x
  have h₂ := congrArg (push hU gammaFold).map h
  simp only [Functor.map_comp, push_map_push hU inlLabel_fold, push_map_id] at h₂
  rw [push_map_eq hU foldLast_fold.symm D] at h₂
  convert h₁ using 1
  simpa [eqToHom_map] using h₂

end Zigzag

section Bracketings

variable {S L F R P : BicatCoslice (U twoLabel)} {X Z Q : BicatCoslice (U oneLabel)}
  (eS : (push hU fstLabel).obj S = X) (eL : (push hU fstLabel).obj L = X)

/-- An object over two labels with given first component, as a pair. -/
abbrev pairOver : TensorObj hC X.obj ((push hU sndLabel).obj S).obj
    ((push hU gammaFold).obj S).obj :=
  ⟨S.obj, (labelMap_obj_push hU _ _).trans (congrArg BicatCoslice.obj eS),
    labelMap_obj_push hU _ _, labelMap_obj_push hU _ _⟩

/-- The fold of the pairing beside the last object bends by an equivalence. -/
theorem isEquivalence_bendBefore_pairing (p : LabelBicat hC threeLabel)
    (hP : P.obj = (labelMap hC headPair).obj p) (hF : F.obj = (labelMap hC foldHead).obj p)
    (hL : L.obj = (labelMap hC foldLast).obj p) (ePX : (push hU fstLabel).obj P = X)
    (eF₀ : (push hU fstLabel).obj F = (push hU gammaFold).obj P)
    (eF₁ : (push hU sndLabel).obj F = Z) (eR₁ : (push hU sndLabel).obj R = Q)
    (eR : (push hU gammaFold).obj R = Q) (eZ : Z = Q)
    (eE : (push hU gammaFold).obj L = (push hU gammaFold).obj F)
    {t : base oneLabel ⟶ (push hU fstLabel).obj R} (ht : BicatCoslice.IsStrong t)
    {e : (push hU gammaFold).obj P ⟶ base oneLabel}
    (hev : ∀ (ev : ((push hU gammaFold).obj P).obj ⟶ U oneLabel)
      (a), e = BicatCoslice.homMk (Y := base oneLabel) ev a →
      IsEvaluation (pairObj hU P).swap ev)
    {B : F ⟶ R} (hB₁ : (push hU fstLabel).map B = eqToHom eF₀ ≫ e ≫ t)
    (hB₂ : (push hU sndLabel).map B = eqToHom (eF₁.trans (eZ.trans eR₁.symm)))
    {h : ((push hU gammaFold).obj L).obj ⟶ ((push hU gammaFold).obj R).obj}
    {b : ((push hU gammaFold).obj L).hom ≫ h ⟶ ((push hU gammaFold).obj R).hom}
    (hh : eqToHom eE ≫ (push hU gammaFold).map B = BicatCoslice.homMk h b) :
    (TensorObj.bendBefore (pairOver hU eS).swap (pairOver hU eL).swap h).IsEquivalence := by
  subst eR ePX eF₁
  obtain ⟨tm, ta, rfl, htm, hta⟩ := ht
  obtain ⟨ev, ea, rfl⟩ := BicatCoslice.exists_homMk e
  obtain ⟨bm, bb, rfl⟩ := BicatCoslice.exists_homMk B
  obtain ⟨jm, ja, hj, hjm, -⟩ := BicatCoslice.isStrong_eqToHom eZ
  have hF₀ := (labelMap_obj_push hU fstLabel F).trans (congrArg BicatCoslice.obj eF₀)
  have hF₁ := labelMap_obj_push hU sndLabel F
  have hF₂ := (labelMap_obj_push hU gammaFold F).trans (congrArg BicatCoslice.obj eE.symm)
  have hR₀ := labelMap_obj_push hU fstLabel R
  have hR₁ := (labelMap_obj_push hU sndLabel R).trans (congrArg BicatCoslice.obj eR₁)
  have hR₂ := labelMap_obj_push hU gammaFold R
  obtain ⟨i₀⟩ := nonempty_iso_of_push_eq hU fstLabel (Q := R) eF₀ rfl hF₀ hR₀
    (m := bm) (a := bb) (m' := ev ≫ tm) (b := (Bicategory.associator _ _ _).inv ≫ ea ▷ tm ≫ ta)
    (by rw [hB₁, eqToHom_refl, Category.comp_id, BicatCoslice.homMk_comp])
  obtain ⟨i₁⟩ := nonempty_iso_of_push_eq hU sndLabel (P := F) rfl eR₁ hF₁ hR₁
    (m := bm) (a := bb) (m' := jm) (b := ja) (by rw [hB₂, ← hj]; simp)
  obtain ⟨b', hb'⟩ := exists_eqToHom_push hU gammaFold eE hF₂ hR₂ bm bb
  obtain ⟨i, -⟩ := BicatCoslice.homMk_eq_iff.1 (hb'.symm.trans hh)
  refine @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Bicategory.composeCongr (Iso.refl _) ((Functor.const _).mapIso i)) ?_
  exact isEquivalence_bendBefore_evaluation_images (hC := hC) (F := F.obj) (R := R.obj) p
    (pairObj hU P) hP hF hF₀ hF₁ hF₂ hR₀ hR₁ hR₂ (pairOver hU eL) hL
    (pairOver hU eS) (isEvaluation_comp (hev ev ea rfl) htm) hjm i₀ i₁

/-- Restricting a cup gives an invertible zigzag. -/
theorem exists_restriction_isIso {A₀ : S ⟶ L}
    (hA₀ : (push hU fstLabel).map A₀ = eqToHom (eS.trans eL.symm))
    {h : ((push hU gammaFold).obj L).obj ⟶ Q.obj}
    {b : ((push hU gammaFold).obj L).hom ≫ h ⟶ Q.hom}
    [(TensorObj.bendBefore (pairOver hU eS).swap (pairOver hU eL).swap h).IsEquivalence]
    {σ : (push hU gammaFold).obj S ⟶ Q} (hσ : BicatCoslice.IsStrong σ)
    (hu : ∀ x, BicatCoslice.IsRestriction x ((push hU gammaFold).map A₀ ≫ BicatCoslice.homMk h b)) :
    ∃ A : S ⟶ L, (push hU fstLabel).map A = eqToHom (eS.trans eL.symm) ∧
      IsIso ((push hU gammaFold).map A ≫ BicatCoslice.homMk h b) := by
  obtain ⟨g₀, a₀, rfl⟩ := BicatCoslice.exists_homMk A₀
  obtain ⟨a', ha', hres⟩ := exists_push_restrict hU gammaFold g₀ a₀
  obtain ⟨a₁, ha₁, hres₁⟩ := BicatCoslice.exists_map_restrict (labelMap hC fstLabel)
    (hU fstLabel) g₀ a₀
  obtain ⟨i₀⟩ := nonempty_iso_of_push_eq hU fstLabel eS eL (pairOver hU eS).fst_eq
    (pairOver hU eL).fst_eq (m := g₀) (a := a₀) (m' := 𝟙 X.obj)
    (b := (Bicategory.rightUnitor X.hom).hom)
    (by rw [hA₀, ← BicatCoslice.id_eq_homMk]; simp)
  rw [ha', BicatCoslice.homMk_comp] at hu
  obtain ⟨sm, sa, -, hsm, hsa⟩ := hσ
  obtain ⟨h', δ', e⟩ := (hu (BicatCoslice.homMk sm sa)).exists_eq
  obtain ⟨κ, hκ⟩ := BicatCoslice.homMk_eq_iff.1 e
  obtain ⟨δ, hδ⟩ : ∃ δ : sm ⟶ (labelHom hC gammaFold (pairOver hU eS).fold_eq
      (pairOver hU eL).fold_eq).obj g₀ ≫ h, ((push hU gammaFold).obj S).hom ◁ δ ≫
      (Bicategory.associator _ _ _).inv ≫ a' ▷ h ≫ b = sa := ⟨κ.hom ≫ δ', by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, hκ]⟩
  obtain ⟨g, θ, i, hθ, hδ'⟩ :=
    exists_bend_lift (pairOver hU eS) (pairOver hU eL) h i₀ (s := sm) δ
  refine ⟨BicatCoslice.homMk g (S.hom ◁ θ ≫ a₀), ?_, ?_⟩
  · rw [hres₁ g θ, ← hA₀, ha₁]
    exact BicatCoslice.homMk_eq (@asIso _ _ _ _ ((labelMap hC fstLabel).map₂ θ)
      (isIso_map₂_of_labelHom fstLabel _ _ θ hθ)) rfl
  · rw [hres g θ, BicatCoslice.homMk_restrict_comp]
    refine (show BicatCoslice.IsStrong _ from ⟨_, _, rfl, hsm.of_iso i, ?_⟩).isIso_arrow
    have hc : ((push hU gammaFold).obj S).hom ◁
          ((labelHom hC gammaFold (pairOver hU eS).fold_eq (pairOver hU eL).fold_eq).map θ ▷ h) ≫
        (Bicategory.associator _ _ _).inv ≫ a' ▷ h ≫ b =
          ((push hU gammaFold).obj S).hom ◁ i.inv ≫ sa := by
      rw [← hδ, hδ']
      simp
    exact hc.symm ▸ inferInstance

end Bracketings

section Zigzag

variable {T : BicatCoslice (U threeLabel)}

variable (T) in
/-- **A left counit pairing which is an evaluation has a partner with invertible zigzag.** -/
theorem exists_snake_arrows (σ : firstObj hU T ⟶ (push hU lastLabel).obj T)
    (hσ : BicatCoslice.IsStrong σ)
    (e : (push hU gammaFold).obj ((push hU headPair).obj T) ⟶ base oneLabel)
    (he : IsLeftCounit hU ((push hU headPair).obj T) e)
    (hev : ∀ (ev : ((push hU gammaFold).obj ((push hU headPair).obj T)).obj ⟶ U oneLabel)
      (a), e = BicatCoslice.homMk (Y := base oneLabel) ev a →
      IsEvaluation (pairObj hU ((push hU headPair).obj T)).swap ev) :
    ∃ (A : (push hU inlLabel).obj (firstObj hU T) ⟶ (push hU foldLast).obj T)
      (B : (push hU foldHead).obj T ⟶ lastBeside hU T)
      (t : base oneLabel ⟶ (push hU fstLabel).obj (lastBeside hU T)),
      BicatCoslice.IsStrong t ∧ (push hU fstLabel).map A = eqToHom (firstObj_eq hU T) ∧
        (push hU sndLabel).map B = eqToHom (lastObj_eq hU T) ∧
        (push hU fstLabel).map B =
          eqToHom (push_push_eq hU headPair_fold T).symm ≫ e ≫ t ∧
        IsIso ((push hU gammaFold).map A ≫ eqToHom (push_push_eq hU foldLast_fold T) ≫
          (push hU gammaFold).map B) := by
  obtain ⟨D, hD, hD₁⟩ := exists_inclusion_three hU T
  obtain ⟨t, ht⟩ := exists_strong_lastBeside hU T
  obtain ⟨B, hB⟩ := (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC)
    ((push hU foldHead).obj T) (lastBeside hU T)).2
    (eqToHom (push_push_eq hU headPair_fold T).symm ≫ e ≫ t, eqToHom (lastObj_eq hU T))
  have hB₁ : (push hU fstLabel).map B =
      eqToHom (push_push_eq hU headPair_fold T).symm ≫ e ≫ t := congrArg Prod.fst hB
  have hB₂ : (push hU sndLabel).map B = eqToHom (lastObj_eq hU T) := congrArg Prod.snd hB
  obtain ⟨M, hM, hC₂⟩ := exists_foldHead_eq hU hD rfl ht.isTight hB₁
    (hB₂ ▸ BicatCoslice.isTight_eqToHom _)
  have hu := restricts_zigzag hU (he _ (isInclusion_headPair hU hD hD₁)) hM hC₂
  have eZ : (push hU lastLabel).obj T = (push hU gammaFold).obj (lastBeside hU T) :=
    ((push_obj_push hU (h := 𝟙 oneLabel) (SegalGamma.hom_ext (by decide)) _).trans
      (push_obj_id hU _)).symm
  have eR₁ : (push hU sndLabel).obj (lastBeside hU T) =
      (push hU gammaFold).obj (lastBeside hU T) :=
    push_push_eq hU (SegalGamma.hom_ext (by decide)) ((push hU lastLabel).obj T)
  obtain ⟨h, b, hh⟩ := BicatCoslice.exists_homMk
    (eqToHom (push_push_eq hU foldLast_fold T) ≫ (push hU gammaFold).map B)
  have := isEquivalence_bendBefore_pairing hU (push_fst_inl hU (firstObj hU T))
    (push_push_eq hU foldLast_fst T) T.obj (labelMap_obj_push hU headPair T).symm
    (labelMap_obj_push hU foldHead T).symm (labelMap_obj_push hU foldLast T).symm rfl
    (push_push_eq hU headPair_fold T).symm (push_obj_push hU foldHead_snd T) eR₁ rfl eZ
    (push_push_eq hU foldLast_fold T) ht hev hB₁ hB₂ hh
  rw [hh] at hu
  obtain ⟨A, hA, hiso⟩ := exists_restriction_isIso hU (push_fst_inl hU (firstObj hU T))
    (push_push_eq hU foldLast_fst T) (push_fst_foldLast hU hD₁)
    (BicatCoslice.isStrong_eqToHom_comp (push_fold_inl hU (firstObj hU T)) eZ hσ) hu
  exact ⟨A, B, t, ht, hA, hB₂, hB₁, by rw [hh]; exact hiso⟩

end Zigzag

end FusionFieldTheory.UnderUnits

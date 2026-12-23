/-
Oriented bordisms without critical points over one level of the last time are curves.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.RegularRows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClassesTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedFrame

/-!
# Oriented surfaces over one level

Over one level of the last time an oriented bordism without critical points is cut in a framed
curve, naturally in the index, and the products of framed curves with the interval, oriented by the
positive sign, are a weak equivalence onto these bordisms with the cut as inverse.

## Main definitions

* `FusionFieldTheory.Extension.orientedSlice`: the cuts.
* `FusionFieldTheory.Extension.orientedLevel`: the products.

## Main results

* `FusionFieldTheory.Extension.orientedLevel_orientedSlice`: cutting undoes the products.
* `FusionFieldTheory.Extension.isWeakEquivalence_orientedLevel_app`: the weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix HigherCat Canon Canon.Bordism
open CobordismLow.Opens (fieldBord fieldBordMap value atTime)
open CobordismLow.Slices (IsRegular regularSub forgetLast appendLast forgetAppendIso Directions
  colouredFrameType baseDirection toRegular ofRegular sliceVector)
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.Extension

/-- The oriented bordisms without critical points of the last time. -/
abbrev orientedRegular : CobordismLow.Local.Sub (fieldBord (structureClassType 2 (Signs 2))) :=
  regularSub (fieldStructure (structureClassType 2 (Signs 2)))

/-- Framed bordisms without critical points, oriented by the positive sign. -/
def positiveFrames : (regularSub (framingStructure 2)).toDiagram ⟶ orientedRegular.toDiagram :=
  CobordismLow.Local.Sub.lift
    ((regularSub (framingStructure 2)).ι ≫ pairingAt (QuotientGroup.mk 1 : Signs 2)) _
    fun z ↦ z.2

/-- The frame singled out by the orientation gives the orientation back. -/
theorem regularFrame_positiveFrames : regularFrame ≫ positiveFrames = 𝟙 _ := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext ?_)
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_
  · rfl
  exact (mk_orientedFrame _ (levelVectors_last_ne_zero (k := fun i ↦ (d.2.unop i).len)
    (a := L.unop) z.1 z.2 ⟨p, hp⟩)).symm

/-- The scaled vectors of a positive pair which already has their last times. -/
theorem orientedFrame_mk_one (w : Fin 2 → Ambient 2) (h₀ : (w 0).2 1 = 0) (h₁ : 0 < (w 1).2 1) :
    orientedFrame (Quotient.mk _ ((QuotientGroup.mk 1 : Signs 2), w)) = w := by
  have hr : √((pairVectors (QuotientGroup.mk 1, w) 1).2 1) = (w 1).2 1 := by
    rw [pairVectors_one_last, h₀]
    simp [Real.sqrt_sq h₁.le]
  change (√((pairVectors (QuotientGroup.mk 1, w) 1).2 1))⁻¹ • pairVectors (QuotientGroup.mk 1, w)
    = w
  rw [hr]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp [pairVectors, h₀, smul_smul, h₁.ne']

/-- The direction of the last time in coordinates. -/
theorem baseDirection_apply : baseDirection.1 0 = 0 ∧ baseDirection.1 1 = 1 :=
  ⟨Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ ℝ) zero_ne_one 1,
    Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℝ) 1 1⟩

/-- Forgetting the colours of framed curves. -/
def forgetColour (X : Type) [TopologicalSpace X] :
    fieldBord (colouredFrameType X) ⟶ fieldBord (frameType 1 1) :=
  fieldBordMap ⟨Prod.fst, continuous_fst⟩ fun _ _ h ↦ h.1

/-- Framed curves coloured by the direction of the last time. -/
def baseColour : fieldBord (frameType 1 1) ⟶ fieldBord (colouredFrameType Directions) :=
  fieldBordMap ⟨fun v ↦ (v, baseDirection), continuous_id.prodMk continuous_const⟩
    fun _ _ h ↦ ⟨h, trivial⟩

/-- The cuts of framed bordisms without critical points over one level. -/
def levelSlice : appendLast ⋙ (regularSub (framingStructure 2)).toDiagram ⟶
    fieldBord (colouredFrameType Directions) where
  app x := ofRegular (appendLast.obj x) ≫
    (fieldBord (colouredFrameType Directions)).map (forgetAppendIso.hom.app x)
  naturality x y v := by
    rw [Functor.comp_map, ← Category.assoc,
      CobordismLow.Slices.map_ofRegular (appendLast.map v) rfl, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f ↦ ofRegular _ ≫ (fieldBord (colouredFrameType Directions)).map f)
      (forgetAppendIso.hom.naturality v)

/-- **The framed curve at the level** of an oriented bordism without critical points. -/
def orientedSlice : appendLast ⋙ orientedRegular.toDiagram ⟶ fieldBord (frameType 1 1) :=
  Functor.whiskerLeft appendLast regularFrame ≫ levelSlice ≫ forgetColour Directions

/-- Coloured curves as framed bordisms without critical points over one level. -/
def levelProduct : fieldBord (colouredFrameType Directions) ⟶
    appendLast ⋙ (regularSub (framingStructure 2)).toDiagram :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight forgetAppendIso.inv (fieldBord (colouredFrameType Directions)) ≫
      Functor.whiskerLeft appendLast toRegular

/-- Cutting undoes the products of coloured curves. -/
theorem levelProduct_levelSlice : levelProduct ≫ levelSlice = 𝟙 _ := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  let F := fieldBord (colouredFrameType Directions)
  change (𝟙 _ ≫ F.map (forgetAppendIso.inv.app x) ≫ toRegular.app (appendLast.obj x)) ≫
    ofRegular (appendLast.obj x) ≫ F.map (forgetAppendIso.hom.app x) = 𝟙 _
  rw [Category.id_comp, Category.assoc, ← Category.assoc (toRegular.app _),
    CobordismLow.Slices.toRegular_app_comp_ofRegular]
  exact (congrArg (F.map (forgetAppendIso.inv.app x) ≫ ·) (Category.id_comp _)).trans
    ((F.map_comp _ _).symm.trans ((congrArg F.map (forgetAppendIso.inv_hom_id_app x)).trans
      (F.map_id x)))

/-- **Framed curves times the interval, oriented by the positive sign.** -/
def orientedLevel : fieldBord (frameType 1 1) ⟶ appendLast ⋙ orientedRegular.toDiagram :=
  baseColour ≫ levelProduct ≫ Functor.whiskerLeft appendLast positiveFrames

/-- The frame singled out on a product with the standard direction is its own. -/
theorem regularFrame_baseProduct (d : CobordismLow.Local.Index 2) {L : SimplexCategoryᵒᵖ}
    (τ : ((forgetLast ⋙ fieldBord (frameType 1 1)).obj d).obj L) :
    (regularFrame.app d).app L ((positiveFrames.app d).app L ((toRegular.app d).app L
        ((baseColour.app (forgetLast.obj d)).app L τ))) =
      (toRegular.app d).app L ((baseColour.app (forgetLast.obj d)).app L τ) := by
  refine Subtype.ext (StructuredFamily.eq_of_vec_eq rfl fun p _ _ ↦ ?_)
  refine orientedFrame_mk_one _ ?_ ?_
  · exact (CobordismLow.Slices.suspFrame_last _ 0).trans baseDirection_apply.1
  · exact lt_of_lt_of_eq one_pos
      ((CobordismLow.Slices.suspFrame_last _ 1).trans baseDirection_apply.2).symm

/-- **Cutting undoes the oriented products.** -/
theorem orientedLevel_orientedSlice : orientedLevel ≫ orientedSlice = 𝟙 _ := by
  refine NatTrans.ext (funext fun x ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun τ ↦ ?_)
  let F := fieldBord (colouredFrameType Directions)
  let s := (baseColour.app x).app L τ
  have hs : (F.map (forgetAppendIso.inv.app x)).app L s =
      (baseColour.app (forgetLast.obj (appendLast.obj x))).app L
        (((fieldBord (frameType 1 1)).map (forgetAppendIso.inv.app x)).app L τ) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (baseColour.naturality (forgetAppendIso.inv.app x)) L) τ).symm
  change ((forgetColour Directions).app x).app L ((levelSlice.app x).app L
    ((regularFrame.app (appendLast.obj x)).app L ((positiveFrames.app (appendLast.obj x)).app L
      ((toRegular.app (appendLast.obj x)).app L
        ((F.map (forgetAppendIso.inv.app x)).app L s))))) = τ
  rw [hs, regularFrame_baseProduct, ← hs]
  change ((forgetColour Directions).app x).app L
    (((levelProduct ≫ levelSlice).app x).app L s) = τ
  rw [levelProduct_levelSlice]
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

section Deform

/-- Positive numbers, as colours. -/
abbrev Heights : Type := {r : ℝ // 0 < r}

/-- A height moved to one, as a direction of the last time. -/
def heightPath :
    C(I × (colouredFrameType Heights).Value, (colouredFrameType Directions).Value) where
  toFun z := (z.2.1, ⟨![0, (1 - (z.1 : ℝ)) * z.2.2.1 + z.1], fun h ↦ by
    have h₁ : (1 - (z.1 : ℝ)) * z.2.2.1 + z.1 = 0 := congrFun h 1
    rcases z.1.2.2.lt_or_eq with ht | ht
    · nlinarith [z.1.2.1, mul_pos (sub_pos.2 ht) z.2.2.2]
    · rw [ht] at h₁
      simp at h₁⟩)
  continuous_toFun := by
    refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk (continuous_pi
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) _)
    · simp only [Matrix.cons_val_zero]
      exact continuous_const
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).add
          (continuous_subtype_val.comp continuous_fst)

/-- The moved heights keep the fields admissible. -/
theorem isAdmissible_heightPath (t : I) (W : Submodule ℝ (Ambient 1))
    (x : (colouredFrameType Heights).Value) (hx : (colouredFrameType Heights).IsAdmissible W x) :
    (colouredFrameType Directions).IsAdmissible W (atTime heightPath t x) :=
  ⟨hx.1, trivial⟩

/-- The height as colour. -/
def heightColour : fieldBord (colouredFrameType Heights) ⟶
    fieldBord (colouredFrameType Directions) :=
  fieldBordMap (atTime heightPath 0) (isAdmissible_heightPath 0)

/-- The heights are told by their colours. -/
theorem atTime_heightPath_injective : Function.Injective (atTime heightPath 0) := by
  intro x y h
  refine Prod.ext (congrArg Prod.fst h :) (Subtype.ext ?_)
  have e : (1 - ((0 : I) : ℝ)) * x.2.1 + (0 : I) = (1 - ((0 : I) : ℝ)) * y.2.1 + (0 : I) :=
    congrFun (congrArg (fun z : (colouredFrameType Directions).Value ↦ z.2.1) h) 1
  simpa using e

/-- Moving the height to one gives the standard direction. -/
theorem fieldBordMap_heightPath_one :
    fieldBordMap (atTime heightPath 1) (isAdmissible_heightPath 1) =
      forgetColour Heights ≫ baseColour :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
    refine StructuredFamily.eq_of_value_eq ?_ fun _ _ _ ↦ Prod.ext ?_ (Subtype.ext (funext
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    · rfl
    · rfl
    · exact baseDirection_apply.1.symm
    · exact ((by simp : ∀ r : ℝ, (1 - (1 : ℝ)) * r + 1 = 1) _).trans baseDirection_apply.2.symm)

variable (d : CobordismLow.Local.Index 2)

/-- The cut of an oriented bordism without critical points, coloured by the height of the frame
singled out. -/
def heightCut (L : SimplexCategoryᵒᵖ) (z : (orientedRegular.toDiagram.obj d).obj L) :
    ((fieldBord (colouredFrameType Heights)).obj (forgetLast.obj d)).obj L :=
  let τ : StructuredFamily (fieldStructure (colouredFrameType Directions))
      (Bridge.toCanonGamma.obj d.1).card (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len) L.unop :=
    (ofRegular d).app L ((regularFrame.app d).app L z)
  ⟨τ.family, ({
    value := fun p ↦ ((value τ p).1, ⟨(value τ p).2.1 1, by
      refine lt_of_lt_of_eq ?_ (orientedFrame_one_last _).symm
      refine Real.sqrt_pos.2 (lt_of_le_of_ne ?_
        (levelVectors_last_ne_zero (k := fun i ↦ (d.2.unop i).len) (a := L.unop) z.1 z.2 _).symm)
      obtain ⟨⟨s, w⟩, hsw⟩ := Quotient.exists_rep
        (value (D := structureClassType 2 (Signs 2))
          (k := fun i ↦ (d.2.unop i).len) (a := L.unop) z.1
          (CobordismLow.Slices.levelBase z.2 p))
      refine le_of_le_of_eq ?_ (congrArg (fun c ↦ (levelVectors c 1).2 1) hsw)
      change 0 ≤ (pairVectors (s, w) 1).2 1
      rw [pairVectors_one_last]
      positivity⟩)
    continuous_value := by
      have h := (τ.str : TangentField _ τ.family.total).continuous_value
      exact h.fst.prodMk (((continuous_apply 1).comp
        (continuous_subtype_val.comp h.snd)).subtype_mk _)
    isAdmissible := fun p ↦
      ⟨((τ.str : TangentField _ τ.family.total).isAdmissible p).1, trivial⟩ } :
    TangentField (colouredFrameType Heights) τ.family.total)⟩

/-- With the height as colour this is the cut. -/
theorem heightColour_heightCut (L : SimplexCategoryᵒᵖ)
    (z : (orientedRegular.toDiagram.obj d).obj L) :
    (heightColour.app (forgetLast.obj d)).app L (heightCut d L z) =
      (ofRegular d).app L ((regularFrame.app d).app L z) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl (Subtype.ext (funext
    (Fin.forall_fin_two.2 ⟨(orientedFrame_zero_last _).symm,
      (by simp : ∀ r : ℝ, (1 - (0 : ℝ)) * r + 0 = r) _⟩)))

/-- The cuts coloured by heights, as a map. -/
def heightCutMap :
    orientedRegular.toDiagram.obj d ⟶
      (fieldBord (colouredFrameType Heights)).obj (forgetLast.obj d) where
  app L := ↾fun z ↦ heightCut d L z
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine CobordismLow.Opens.fieldBordMap_injective (atTime heightPath 0)
      (isAdmissible_heightPath 0) atTime_heightPath_injective ?_
    refine (heightColour_heightCut d L'
      ((orientedRegular.toDiagram.obj d).map f z)).trans (Eq.trans ?_
      (NatTrans.naturality_apply (heightColour.app (forgetLast.obj d)) f (heightCut d L z)).symm)
    rw [heightColour_heightCut]
    exact NatTrans.naturality_apply (regularFrame.app d ≫ ofRegular d) f z

/-- **Up to homotopy the colour of the cut is the standard direction.** -/
theorem mk_regularFrame_ofRegular :
    HomotopyClass.mk (regularFrame.app d ≫ ofRegular d) =
      HomotopyClass.mk (regularFrame.app d ≫ ofRegular d ≫
        (forgetColour Directions).app (forgetLast.obj d) ≫ baseColour.app (forgetLast.obj d)) := by
  have h₀ : heightCutMap d ≫ heightColour.app (forgetLast.obj d) =
      regularFrame.app d ≫ ofRegular d :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ (heightColour_heightCut d L)
  have h₁ : heightCutMap d ≫ (forgetColour Heights).app (forgetLast.obj d) =
      regularFrame.app d ≫ ofRegular d ≫ (forgetColour Directions).app (forgetLast.obj d) :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      let k : Fin 1 → ℕ := fun i ↦ (d.2.unop i.castSucc).len
      have := StructuredFamily.eq_of_value_eq (D := frameType 1 1) (k := k)
        (x := (((forgetColour Heights).app (forgetLast.obj d)).app L (heightCut d L z)))
        (y := ((forgetColour Directions).app (forgetLast.obj d)).app L
          ((ofRegular d).app L ((regularFrame.app d).app L z))) rfl fun _ _ _ ↦ rfl
      exact this
  rw [← h₀]
  refine (HomotopyClass.mk_comp_congr_right (heightCutMap d)
    (CobordismLow.Opens.homotopyClass_fieldBordMap_eq heightPath isAdmissible_heightPath
      (forgetLast.obj d))).trans ?_
  rw [fieldBordMap_heightPath_one, NatTrans.comp_app, ← Category.assoc, h₁, Category.assoc,
    Category.assoc]

end Deform

/-- Maps out of the oriented bordisms without critical points which agree on the products of
framed curves with the standard direction are homotopic. -/
theorem mk_eq_of_baseProduct (d : CobordismLow.Local.Index 2) {W : SSet.{0}} [SSet.KanComplex W]
    (a b : orientedRegular.toDiagram.obj d ⟶ W)
    (h : HomotopyClass.mk (baseColour.app (forgetLast.obj d) ≫ toRegular.app d ≫
        positiveFrames.app d ≫ a) =
      HomotopyClass.mk (baseColour.app (forgetLast.obj d) ≫ toRegular.app d ≫
        positiveFrames.app d ≫ b)) :
    HomotopyClass.mk a = HomotopyClass.mk b := by
  have key : ∀ c : orientedRegular.toDiagram.obj d ⟶ W, HomotopyClass.mk c =
      HomotopyClass.mk ((regularFrame.app d ≫ ofRegular d ≫
        (forgetColour Directions).app (forgetLast.obj d)) ≫ baseColour.app (forgetLast.obj d) ≫
          toRegular.app d ≫ positiveFrames.app d ≫ c) := fun c ↦ by
    have hc : HomotopyClass.mk (positiveFrames.app d ≫ c) =
        HomotopyClass.mk (ofRegular d ≫ toRegular.app d ≫ positiveFrames.app d ≫ c) := by
      refine (CobordismLow.Slices.isWeakEquivalence_toRegular_app d W).1 ?_
      rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, ← Category.assoc (toRegular.app d)
        (ofRegular d), CobordismLow.Slices.toRegular_app_comp_ofRegular]
      exact congrArg HomotopyClass.mk (Category.id_comp _).symm
    have e : regularFrame.app d ≫ positiveFrames.app d ≫ c = c := by
      rw [← Category.assoc, ← NatTrans.comp_app, regularFrame_positiveFrames]
      exact Category.id_comp c
    refine (congrArg HomotopyClass.mk e.symm).trans
      ((HomotopyClass.mk_comp_congr_right (regularFrame.app d) hc).trans ?_)
    have := HomotopyClass.mk_comp_congr_left (mk_regularFrame_ofRegular d)
      (toRegular.app d ≫ positiveFrames.app d ≫ c)
    simpa only [Category.assoc] using this
  exact (key a).trans ((HomotopyClass.mk_comp_congr_right _ h).trans (key b).symm)

/-- **The oriented products are weak equivalences** onto the oriented bordisms without critical
points over one level. -/
theorem isWeakEquivalence_orientedLevel_app (x : CobordismLow.Local.Index 1) :
    HigherCat.IsWeakEquivalence (orientedLevel.app x) := by
  intro W _
  have hl : orientedLevel.app x ≫ orientedSlice.app x = 𝟙 _ :=
    (NatTrans.comp_app _ _ x).symm.trans (congrArg (fun t ↦ t.app x) orientedLevel_orientedSlice)
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective b
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk] at hab
    let F := fieldBord (frameType 1 1)
    have e : ∀ c : orientedRegular.toDiagram.obj (appendLast.obj x) ⟶ W,
        baseColour.app (forgetLast.obj (appendLast.obj x)) ≫ toRegular.app (appendLast.obj x) ≫
          positiveFrames.app (appendLast.obj x) ≫ c =
          F.map (forgetAppendIso.hom.app x) ≫ orientedLevel.app x ≫ c := fun c ↦ by
      simp only [orientedLevel, levelProduct, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Category.assoc]
      erw [Category.id_comp, baseColour.naturality_assoc]
      rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    refine mk_eq_of_baseProduct (appendLast.obj x) a b ?_
    rw [e, e]
    exact HomotopyClass.mk_comp_congr_right _ hab
  · obtain ⟨c, rfl⟩ := HomotopyClass.mk_surjective c
    refine ⟨HomotopyClass.mk (orientedSlice.app x ≫ c), ?_⟩
    rw [HomotopyClass.precomp_mk, ← Category.assoc, hl]
    exact congrArg HomotopyClass.mk (Category.id_comp c)

end FusionFieldTheory.Extension

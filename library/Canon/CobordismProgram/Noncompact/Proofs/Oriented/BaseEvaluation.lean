import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CellPairs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.LabelFreeFaces
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Evaluation on a diagram with one attached family of cells

Let the theories on a diagram be the pairs of a theory on a subdiagram and a family of values on
the maps out of a 2-cell with parameters, compatible on the proper faces.  If the theories on the
subdiagram are those on its objects and 1-morphisms, then the theories on the diagram are the
pairs of a theory on objects and 1-morphisms and a family of 2-morphisms with unital sides with
the same faces, for targets with contractible levels over no labels.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_evalFamily_of_attached`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Index)
open CartesianMonoidalCategory (lift)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

/-- The maps through the proper faces, among the maps out of a 2-cell. -/
abbrev properMaps : Subfunctor cellMaps := sideMaps ⊔ emptyMaps

variable {K : SSet.{0}} {G : Index 2 ⥤ SSet.{0}} {F B : Index 2 ⥤ SSet.{0}}

/-- The face at a height of a family on the boundary. -/
def boundaryFamilyFace (dB : paramSets K boundaryPlaces ⟶ unitalCellIndex ⋙ B) (j : Fin 2)
    (h : rowPlaces j ≤ boundaryPlaces) :
    (Functor.const UnitalArrowShape).obj K ⟶ unitalArrowIndex ⋙ lowIndex ⋙ B :=
  rowPoint K j h ≫
    Functor.whiskerLeft (Prod.sectR (C := Ends) (some j) UnitalArrowShape) dB ≫
      Functor.whiskerRight (heightFace j) B

variable (G) in
/-- The values on a face of a theory on objects and 1-morphisms of the subdiagram. -/
def boundaryLowValues (dB : paramSets K boundaryPlaces ⟶ unitalCellIndex ⋙ B) (j : Fin 2)
    (h : rowPlaces j ≤ boundaryPlaces) :
    coherentNat (lowIndex ⋙ B) (lowIndex ⋙ G) ⟶ arrowsOn K G :=
  coherentNat.reindex unitalArrowIndex _ _ ≫
    coherentNat.precomp (boundaryFamilyFace dB j h) _

/-- The values on a face of a family on the boundary are those of the restriction. -/
theorem boundary_rowFace (dB : paramSets K boundaryPlaces ⟶ unitalCellIndex ⋙ B) (j : Fin 2)
    (h : rowPlaces j ≤ boundaryPlaces) :
    (coherentNat.reindex unitalCellIndex B G ≫ coherentNat.precomp dB _) ≫ rowFace K G j h =
      coherentNat.reindex lowIndex B G ≫ boundaryLowValues G dB j h := by
  obtain ⟨e, he⟩ := exists_heightFace_eq j
  let S := Prod.sectR (C := Ends) (some j) UnitalArrowShape
  calc _ = (coherentNat.reindex (S ⋙ unitalCellIndex) B G ≫
          coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) G)) ≫
            coherentNat.precomp (rowPoint K j h ≫ Functor.whiskerLeft S dB) _ := rfl
    _ = (coherentNat.reindex (unitalArrowIndex ⋙ lowIndex) B G ≫
          coherentNat.precomp (Functor.whiskerRight (heightFace j) B) _) ≫
            coherentNat.precomp (rowPoint K j h ≫ Functor.whiskerLeft S dB) _ := by
      rw [he, reindex_eqToHom e B G]
    _ = coherentNat.reindex lowIndex B G ≫ boundaryLowValues G dB j h := rfl

variable (x : B ⟶ F) [∀ d, Mono (x.app d)]
  (d : (Functor.const Shape).obj K ⟶ unitalCellIndex ⋙ F)
  (dB : paramSets K boundaryPlaces ⟶ unitalCellIndex ⋙ B)
  (y : paramSets K (⊤ : Subfunctor cellMaps) ⟶ F) (w : paramSets K properMaps ⟶ B)

omit [∀ d, Mono (x.app d)] in
/-- The faces of a family which restricts to one on the boundary. -/
theorem boundaryFamilyFace_comp
    (hdB : dB ≫ Functor.whiskerLeft unitalCellIndex x = constPoint boundaryPlaces ≫ d)
    (j : Fin 2) (h : rowPlaces j ≤ boundaryPlaces) :
    boundaryFamilyFace dB j h ≫ Functor.whiskerLeft (unitalArrowIndex ⋙ lowIndex) x =
      familyFace d j := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  have e₁ : B.map ((heightFace j).app a) ≫ x.app _ = x.app _ ≫ F.map ((heightFace j).app a) :=
    x.naturality _
  have e₂ : dB.app (some j, a) ≫ x.app (unitalCellIndex.obj (some j, a)) =
      (constPoint boundaryPlaces).app (some j, a) ≫ d.app (some j, a) :=
    NatTrans.congr_app hdB (some j, a)
  have e₃ : (rowPoint K j h).app a ≫ (constPoint boundaryPlaces).app (some j, a) = 𝟙 K :=
    CartesianMonoidalCategory.lift_snd _ _
  calc (boundaryFamilyFace dB j h ≫ Functor.whiskerLeft (unitalArrowIndex ⋙ lowIndex) x).app a
      = (rowPoint K j h).app a ≫ dB.app (some j, a) ≫ B.map ((heightFace j).app a) ≫ x.app _ :=
        (Category.assoc _ _ _).trans (congrArg ((rowPoint K j h).app a ≫ ·) (Category.assoc _ _ _))
    _ = (rowPoint K j h).app a ≫ dB.app (some j, a) ≫ x.app _ ≫ F.map ((heightFace j).app a) :=
        congrArg (fun t ↦ (rowPoint K j h).app a ≫ dB.app (some j, a) ≫ t) e₁
    _ = (rowPoint K j h).app a ≫
          ((constPoint boundaryPlaces).app (some j, a) ≫ d.app (some j, a)) ≫
            F.map ((heightFace j).app a) :=
        congrArg ((rowPoint K j h).app a ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) e₂))
    _ = (familyFace d j).app a :=
        (congrArg ((rowPoint K j h).app a ≫ ·) (Category.assoc _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) e₃).trans (Category.id_comp _)))

/-- Swapping a pair and mapping it maps its components. -/
theorem lift_pullbackSymmetry_map {V A A' Q Z A₁ Q₁ Z₁ : SSet.{0}} {f : A ⟶ Z} {g : Q ⟶ Z}
    {f' : A₁ ⟶ Z₁} {g' : Q₁ ⟶ Z₁} {a : A ⟶ A₁} {b : Q ⟶ Q₁} {c : Z ⟶ Z₁}
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') (s : V ⟶ Q) (t : V ⟶ A) (h : s ≫ g = t ≫ f)
    (u : A₁ ⟶ A') :
    (pullback.lift s t h ≫ (pullbackSymmetry g f).hom ≫ pullback.map f g f' g' a b c h₁ h₂) ≫
          pullback.fst f' g' ≫ u = t ≫ a ≫ u ∧
      (pullback.lift s t h ≫ (pullbackSymmetry g f).hom ≫ pullback.map f g f' g' a b c h₁ h₂) ≫
          pullback.snd f' g' = s ≫ b := by
  constructor <;>
    simp only [pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_snd_assoc]

section Boundary

variable {L : SSet.{0}} (g : L ⟶ arrowsOn K G ⊗ arrowsOn K G)

/-- Pairs with a family on the boundary are their other components. -/
theorem isWeakEquivalence_snd_paramRows (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG₀ : ∀ k, IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit (G.obj (((0 : ℕ), k) : Index 2))))
    [SSet.KanComplex L] : Canon.IsWeakEquivalence (pullback.snd (paramRows K G) g) := by
  have := fibration_paramRows (K := K) hG
  have := HigherCat.Bridge.kanComplex_coherentNat (G := unitalArrowIndex ⋙ lowIndex ⋙ G)
    ((Functor.const UnitalArrowShape).obj K) fun _ ↦ hG _
  have : SSet.KanComplex (arrowsOn K G ⊗ arrowsOn K G) := kanComplex_tensor _ _
  have hm := Canon.IsWeakEquivalence.pullback_map (f := paramRows K G) (g := g)
    (f' := 𝟙 (arrowsOn K G ⊗ arrowsOn K G)) (g' := g) (a := paramRows K G) (b := 𝟙 _)
    (c := 𝟙 _) rfl (by simp)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_paramRows hG hG₀))
    (Canon.IsWeakEquivalence.of_isIso _) (Canon.IsWeakEquivalence.of_isIso _)
  rw [show pullback.snd (paramRows K G) g =
      pullback.map (paramRows K G) g (𝟙 _) g (paramRows K G) (𝟙 _) (𝟙 _) rfl (by simp) ≫
        pullback.snd (𝟙 _) g from ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm]
  exact hm.comp (Canon.IsWeakEquivalence.of_isIso _)

variable (K G) in
/-- From the proper faces to the sides of the shape. -/
def properSides : paramNat K G properMaps ⟶ paramNat K (unitalCellIndex ⋙ G) (onShape sideMaps) :=
  paramRestrict K G (le_sup_left : sideMaps ≤ properMaps) ≫ paramShape K G sideMaps

/-- **The proper faces are the sides of the shape.** -/
theorem isWeakEquivalence_properSides (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG₀ : ∀ k, IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit (G.obj (((0 : ℕ), k) : Index 2)))) :
    IsWeakEquivalence (properSides K G) :=
  (isWeakEquivalence_paramRestrict (H := G) (le_sup_left : sideMaps ≤ properMaps)
    (isWeakEquivalence_setsRestrict_sides (kanComplex_ihom_levels hG K) fun k ↦
      isWeakEquivalence_from_ihom (hG _) (hG₀ k))).comp (isWeakEquivalence_paramShape_sides hG)

/-- Pairs with a family on the shape are pairs with a family on the boundary and one on the
square with the same sides. -/
theorem exists_isPullback_boundary :
    ∃ m : pullback (lift (faceOn K G 0) (faceOn K G 1)) g ⟶ pullback (paramRows K G) g,
      m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ cellsPart K G boundaryPlaces ∧
      m ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      IsPullback (pullback.fst (lift (faceOn K G 0) (faceOn K G 1)) g ≫
          cellsPart K G (onShape ⊤)) m
        (paramRestrict K (unitalCellIndex ⋙ G) onShape_sideMaps_le_top)
        (pullback.fst (paramRows K G) g ≫
          paramRestrict K (unitalCellIndex ⋙ G) onShape_sideMaps_le) := by
  let m : pullback (lift (faceOn K G 0) (faceOn K G 1)) g ⟶ pullback (paramRows K G) g :=
    pullback.lift (pullback.fst _ _ ≫ cellsPart K G boundaryPlaces)
      (pullback.snd _ _) (by rw [Category.assoc, cellsPart_paramRows, pullback.condition])
  refine ⟨m, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  have sqM : IsPullback (pullback.fst (lift (faceOn K G 0) (faceOn K G 1)) g) m
      (cellsPart K G boundaryPlaces) (pullback.fst (paramRows K G) g) :=
    IsPullback.of_bot (by
      rw [pullback.lift_snd, cellsPart_paramRows]
      exact IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback _ _)
  exact IsPullback.paste_horiz sqM isPullback_cellsPart.flip

/-- Restriction to the sides of the shape is natural. -/
theorem paramRestrict_properSides :
    paramRestrict K G (le_top : properMaps ≤ ⊤) ≫ properSides K G =
      paramShape K G ⊤ ≫ paramRestrict K (unitalCellIndex ⋙ G) onShape_sideMaps_le_top := by
  rw [properSides, ← Category.assoc, ← coherentNat.precomp_comp]
  exact paramRestrict_paramShape (le_top : sideMaps ≤ ⊤) onShape_sideMaps_le_top

end Boundary

/-- The restriction of a theory on the subdiagram to the sides is that of its family on the
boundary. -/
theorem precomp_properSides
    (hdB : dB ≫ Functor.whiskerLeft unitalCellIndex x = constPoint boundaryPlaces ≫ d)
    (hy : shapeMap K ⊤ ≫ Functor.whiskerLeft unitalCellIndex y = constPoint (onShape ⊤) ≫ d)
    (hw : w ≫ x = Functor.whiskerRight (Functor.whiskerRight
      (Subfunctor.homOfLe (le_top : properMaps ≤ ⊤)) discrete) (tensorRight K) ≫ y) :
    coherentNat.precomp w G ≫ properSides K G =
      (coherentNat.reindex unitalCellIndex B G ≫ coherentNat.precomp dB _) ≫
        paramRestrict K (unitalCellIndex ⋙ G) onShape_sideMaps_le := by
  let ι := Functor.whiskerRight (Functor.whiskerRight
    (Subfunctor.homOfLe (le_sup_left : sideMaps ≤ properMaps)) discrete) (tensorRight K)
  let ι' := Functor.whiskerRight (Functor.whiskerRight
    (Subfunctor.homOfLe onShape_sideMaps_le) discrete) (tensorRight K)
  have e : shapeMap K sideMaps ≫ Functor.whiskerLeft unitalCellIndex (ι ≫ w) = ι' ≫ dB := by
    have : ∀ a, Mono ((Functor.whiskerLeft unitalCellIndex x).app a) :=
      fun a ↦ inferInstanceAs (Mono (x.app _))
    have := NatTrans.mono_of_mono_app (Functor.whiskerLeft unitalCellIndex x)
    rw [← cancel_mono (Functor.whiskerLeft unitalCellIndex x), Category.assoc, Category.assoc,
      hdB, ← Functor.whiskerLeft_comp, Category.assoc, hw]
    exact congrArg (Functor.whiskerRight (Functor.whiskerRight
      (Subfunctor.homOfLe onShape_sideMaps_le_top) discrete) (tensorRight K) ≫ ·) hy
  calc coherentNat.precomp w G ≫ properSides K G
      = coherentNat.reindex unitalCellIndex B G ≫
        coherentNat.precomp (shapeMap K sideMaps ≫ Functor.whiskerLeft unitalCellIndex (ι ≫ w))
          _ := rfl
    _ = coherentNat.reindex unitalCellIndex B G ≫ coherentNat.precomp (ι' ≫ dB) _ := by rw [e]
    _ = _ := rfl

/-- **Theories with one attached family of cells are evaluated by the family.** -/
theorem isWeakEquivalence_evalFamily_of_attached (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG₀ : ∀ k, IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit (G.obj (((0 : ℕ), k) : Index 2))))
    (hdB : dB ≫ Functor.whiskerLeft unitalCellIndex x = constPoint boundaryPlaces ≫ d)
    (hy : shapeMap K ⊤ ≫ Functor.whiskerLeft unitalCellIndex y = constPoint (onShape ⊤) ≫ d)
    (hw : w ≫ x = Functor.whiskerRight (Functor.whiskerRight
      (Subfunctor.homOfLe (le_top : properMaps ≤ ⊤)) discrete) (tensorRight K) ≫ y)
    (hpair : IsWeakEquivalence (pullback.lift (coherentNat.precomp x G) (coherentNat.precomp y G)
      (by rw [← coherentNat.precomp_comp, hw, coherentNat.precomp_comp]) :
        coherentNat F G ⟶ pullback (coherentNat.precomp w G)
          (paramRestrict K G (le_top : properMaps ≤ ⊤))))
    (hB : IsWeakEquivalence (coherentNat.reindex lowIndex B G))
    (hx : IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft lowIndex x) (lowIndex ⋙ G))) :
    IsWeakEquivalence (evalFamily d G) := by
  let H := unitalCellIndex ⋙ G
  have hH : ∀ a, SSet.KanComplex (H.obj a) := fun _ ↦ hG _
  have h₀ : rowPlaces 0 ≤ boundaryPlaces := le_sup_left.trans le_sup_left
  have h₁ : rowPlaces 1 ≤ boundaryPlaces := le_sup_right.trans le_sup_left
  let lB := lift (boundaryLowValues G dB 0 h₀) (boundaryLowValues G dB 1 h₁)
  have hlow : ∀ j h, coherentNat.precomp (Functor.whiskerLeft lowIndex x) (lowIndex ⋙ G) ≫
      boundaryLowValues G dB j h = lowValues d G j := fun j h ↦ by
    rw [boundaryLowValues, lowValues, ← boundaryFamilyFace_comp x d dB hdB j h,
      coherentNat.precomp_comp, ← Category.assoc, coherentNat.precomp_reindex, Category.assoc]
    rfl
  have := fibration_paramRows (K := K) hG
  have := fibration_lift_faceOn (K := K) hG
  have := fibration_paramRestrict (K := K) (H := G) (le_top : properMaps ≤ ⊤) hG
  have := fibration_paramRestrict (K := K) (H := H) onShape_sideMaps_le_top hH
  have := HigherCat.Bridge.kanComplex_coherentNat (G := H) (paramSets K (onShape sideMaps)) hH
  have := HigherCat.Bridge.kanComplex_coherentNat (G := G) (paramSets K properMaps) hG
  have := HigherCat.Bridge.kanComplex_coherentNat (G := G) B hG
  have := HigherCat.Bridge.kanComplex_coherentNat (G := lowIndex ⋙ G) (lowIndex ⋙ B) fun _ ↦ hG _
  have := HigherCat.Bridge.kanComplex_coherentNat (G := lowIndex ⋙ G) (lowIndex ⋙ F) fun _ ↦ hG _
  have := HigherCat.Bridge.kanComplex_coherentNat (G := unitalArrowIndex ⋙ lowIndex ⋙ G)
    ((Functor.const UnitalArrowShape).obj K) fun _ ↦ hG _
  have : SSet.KanComplex (arrowsOn K G ⊗ arrowsOn K G) := kanComplex_tensor _ _
  have : HomotopicalAlgebra.Fibration (pullback.snd (paramRows K G) lB) :=
    Canon.fibration_pullback_snd _ _
  have : SSet.KanComplex (pullback (paramRows K G) lB) :=
    HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd (paramRows K G) lB)
  let rB : coherentNat B G ⟶ pullback (paramRows K G) lB := pullback.lift
    (coherentNat.reindex unitalCellIndex B G ≫ coherentNat.precomp dB _)
    (coherentNat.reindex lowIndex B G)
    (CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_fst _ _)).trans ((boundary_rowFace dB 0 h₀).trans
          ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _).symm).trans
            (Category.assoc _ _ _).symm))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans ((boundary_rowFace dB 1 h₁).trans
          ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _).symm).trans
            (Category.assoc _ _ _).symm)))))
  have hrB : IsWeakEquivalence rB := by
    refine ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_snd_paramRows lB hG hG₀)).of_comp_right ?_
    rw [pullback.lift_snd]
    exact hB
  have hwR : coherentNat.precomp w G ≫ properSides K G =
      rB ≫ pullback.fst (paramRows K G) lB ≫ paramRestrict K H onShape_sideMaps_le := by
    rw [← Category.assoc rB, pullback.lift_fst]
    exact precomp_properSides x d dB y w hdB hy hw
  let p := paramRestrict K G (le_top : properMaps ≤ ⊤)
  let Φ : pullback p (coherentNat.precomp w G) ⟶ pullback
      (paramRestrict K H onShape_sideMaps_le_top)
      (pullback.fst (paramRows K G) lB ≫ paramRestrict K H onShape_sideMaps_le) :=
    pullback.map _ _ _ _ (paramShape K G ⊤) rB (properSides K G) paramRestrict_properSides hwR
  have hΦ : Canon.IsWeakEquivalence Φ :=
    Canon.IsWeakEquivalence.pullback_map paramRestrict_properSides hwR
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 isWeakEquivalence_paramShape_top)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hrB)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_properSides hG hG₀))
  obtain ⟨m, hm₁, hm₂, sq⟩ := exists_isPullback_boundary lB
  let toB : discLifts d G ⟶ pullback (lift (faceOn K G 0) (faceOn K G 1)) lB :=
    pullback.map _ _ _ _ (𝟙 _)
      (coherentNat.precomp (Functor.whiskerLeft lowIndex x) (lowIndex ⋙ G)) (𝟙 _) (by simp)
      ((Category.comp_id _).trans ((CartesianMonoidalCategory.comp_lift _ _ _).trans
        (congrArg₂ lift (hlow 0 h₀) (hlow 1 h₁))).symm)
  have htoB : Canon.IsWeakEquivalence toB :=
    Canon.IsWeakEquivalence.pullback_map _ _ (Canon.IsWeakEquivalence.of_isIso _)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hx) (Canon.IsWeakEquivalence.of_isIso _)
  have key : evalFamily d G ≫ toB ≫ sq.isoPullback.hom =
      (pullback.lift (coherentNat.precomp x G) (coherentNat.precomp y G)
        (by rw [← coherentNat.precomp_comp, hw, coherentNat.precomp_comp]) :
          coherentNat F G ⟶ pullback (coherentNat.precomp w G) p) ≫
        (pullbackSymmetry _ _).hom ≫ Φ := by
    obtain ⟨hfst, hsnd⟩ := lift_pullbackSymmetry_map paramRestrict_properSides hwR
      (coherentNat.precomp x G) (coherentNat.precomp y G)
      (by rw [← coherentNat.precomp_comp, hw, coherentNat.precomp_comp]) (𝟙 _)
    have e₁ : (evalFamily d G ≫ toB) ≫ pullback.fst _ _ = valuesOn d G := by
      simp only [evalFamily, toB, pullback.map, Category.assoc, pullback.lift_fst,
        Category.comp_id]
    have e₂ : (evalFamily d G ≫ toB) ≫ pullback.snd _ _ =
        coherentNat.reindex lowIndex F G ≫
          coherentNat.precomp (Functor.whiskerLeft lowIndex x) (lowIndex ⋙ G) := by
      simp only [evalFamily, toB, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.comp_id]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.comp_id, Category.comp_id] at hfst
      refine Eq.trans ?_ hfst.symm
      rw [← Category.assoc (evalFamily d G) toB, Category.assoc (evalFamily d G ≫ toB),
        sq.isoPullback_hom_fst, ← Category.assoc, e₁]
      calc valuesOn d G ≫ cellsPart K G (onShape ⊤)
          = coherentNat.reindex unitalCellIndex F G ≫
              coherentNat.precomp (constPoint (onShape ⊤) ≫ d) _ := rfl
        _ = coherentNat.precomp y G ≫ paramShape K G ⊤ := by rw [← hy]; rfl
    · refine Eq.trans ?_ hsnd.symm
      rw [← Category.assoc (evalFamily d G) toB, Category.assoc (evalFamily d G ≫ toB),
        sq.isoPullback_hom_snd]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hm₁, ← Category.assoc, e₁, Category.assoc, pullback.lift_fst]
        calc valuesOn d G ≫ cellsPart K G boundaryPlaces
            = coherentNat.reindex unitalCellIndex F G ≫
                coherentNat.precomp (constPoint boundaryPlaces ≫ d) _ := rfl
          _ = coherentNat.precomp x G ≫ coherentNat.reindex unitalCellIndex B G ≫
                coherentNat.precomp dB _ := by rw [← hdB]; rfl
      · rw [Category.assoc, hm₂, e₂, Category.assoc, pullback.lift_snd]
        exact (coherentNat.precomp_reindex lowIndex x G).symm
  refine ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (htoB.comp (Canon.IsWeakEquivalence.of_isIso sq.isoPullback.hom))).of_comp_right ?_
  rw [key]
  exact hpair.comp ((isWeakEquivalence_of_isIso _).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hΦ))

end CobordismProgram.Oriented

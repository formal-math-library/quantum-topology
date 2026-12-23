import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapElbows
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPairings
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapUnitEnd
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.FusionFieldTheory.Proofs.Caps.UnitTransport

/-!
# Adjoint elbows of a theory of curves

For an object whose theories of lists send the cup to a left adjoint of the cap, every theory of
coloured curves with that value at a point has, in one colour, a lower elbow left adjoint to the
upper one.

## Main definitions and results

* `CobordismLow.Slices.HasAdjointElbows`: the cup is left adjoint to the cap.
* `CobordismLow.Slices.nonempty_adjunction_lower_upper`: the same for elbows of one colour.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionOne (openBord toListBord Lists.Name Lists.posName)
open CobordismLow.DimensionOne.Lists (capFamily capPoints singlePoint familyVertex listsDiagram)
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open Canon.Bordism (frameType)
open scoped Bicategory SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **Adjunctions move along paths of two composable edges** whose middle ends move along one
path: the 1-morphisms between the outer ends correspond by the pinned paths of these ends. -/
theorem nonempty_adjunction_of_paths (Γ Δ' : ((Y _⦋1⦌) _⦋0⦌) _⦋1⦌)
    (hmid : ((Y.map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)).app (op ⦋1⦌) Γ =
      ((Y.map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app (op ⦋1⦌) Δ')
    {f f' g g' : levelPoint Y 1} (hf : ((Y _⦋1⦌) _⦋0⦌).δ 1 Γ = f)
    (hf' : ((Y _⦋1⦌) _⦋0⦌).δ 0 Γ = f') (hg : ((Y _⦋1⦌) _⦋0⦌).δ 1 Δ' = g)
    (hg' : ((Y _⦋1⦌) _⦋0⦌).δ 0 Δ' = g') {x y t x' y' t' : levelPoint Y 0}
    (hx : startOf f = x) (hy : endOf f = y) (hgy : startOf g = y) (ht : endOf g = t)
    (hx' : startOf f' = x') (hy' : endOf f' = y') (hgy' : startOf g' = y') (ht' : endOf g' = t')
    {g₀ g₂ : ((pinned Y _⦋0⦌) _⦋0⦌) _⦋1⦌}
    (h₀ : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g₀ =
      ((Y.map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app (op ⦋1⦌) Γ)
    (h₂ : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g₂ =
      ((Y.map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)).app (op ⦋1⦌) Δ')
    (hg₀ : ((pinned Y _⦋0⦌) _⦋0⦌).δ 1 g₀ = pinPoint x)
    (hg₂ : ((pinned Y _⦋0⦌) _⦋0⦌).δ 1 g₂ = pinPoint t)
    {p : valueObj hrows hcols x ⟶ valueObj hrows hcols x'}
    (hp : IsPinPath (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g₀) (pinPoint x') p.edge)
    {o' : valueObj hrows hcols t' ⟶ valueObj hrows hcols t}
    (ho' : IsPinPath (pinPoint t') (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g₂) o'.edge)
    {ε : valueObj hrows hcols t ⟶ valueObj hrows hcols x}
    {e : valueObj hrows hcols t' ⟶ valueObj hrows hcols x'} (n : o' ≫ ε ≫ p ≅ e)
    (adj : valueArr hrows hcols f' hx' hy' ⊣ valueArr hrows hcols g' hgy' ht' ≫ e) :
    Nonempty (valueArr hrows hcols f hx hy ⊣ valueArr hrows hcols g hgy ht ≫ ε) := by
  -- one lift of the path of the middle serves both edges
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    fibration_pinnedι_app hrows _ _
  let γ := ((Y.map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)).app (op ⦋1⦌) Γ
  have hγ₁ : ((Y _⦋0⦌) _⦋0⦌).δ 1 γ = y :=
    (SSet.δ_naturality_apply _ 1 Γ).symm.trans ((congrArg (levelMap _) hf).trans hy)
  have hγ₀ : ((Y _⦋0⦌) _⦋0⦌).δ 0 γ = y' :=
    (SSet.δ_naturality_apply _ 0 Γ).symm.trans ((congrArg (levelMap _) hf').trans hy')
  obtain ⟨g₁, hg₁₁, hg₁⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pinPoint y) 1 γ (hγ₁.trans (mapPoint_pinnedι_pinPoint y).symm)
  obtain ⟨q, q', ⟨i⟩, ⟨j⟩, hq, hq'⟩ := exists_equivalence_of_pins (hrows := hrows)
    (hcols := hcols) (a := valueObj hrows hcols y) (a' := valueObj hrows hcols y')
    (y := ((pinned Y _⦋0⦌) _⦋0⦌).δ 0 g₁) (y' := pinPoint y')
    (((SSet.δ_naturality_apply _ 0 g₁).trans (congrArg _ hg₁)).trans
      (hγ₀.trans (mapPoint_pinnedι_pinPoint y').symm))
    ((IsMarked.mark_eq_of_π₀_eq _ (SSet.π₀.sound (SSet.Edge.mk g₁ hg₁₁ rfl))).symm.trans
      (markOf_pinPoint y))
    (markOf_pinPoint y')
  obtain ⟨cf⟩ := exists_conj_valueArr_of_edge (hrows := hrows) (hcols := hcols) Γ hf hf' hx hy
    hx' hy' h₀ hg₁ hg₀ hg₁₁ hp hq'
  obtain ⟨cg⟩ := exists_conj_valueArr_of_edge (hrows := hrows) (hcols := hcols) Δ' hg hg' hgy ht
    hgy' ht' (hg₁.trans hmid) h₂ hg₁₁ hg₂ hq ho'
  obtain ⟨p', ⟨k⟩, ⟨l⟩⟩ :=
    isInvertible_of_isPinPath (hrows := hrows) (hcols := hcols) hp
  obtain ⟨adjp⟩ := Bicategory.nonempty_adjunction_of_iso_id k l
  obtain ⟨adjq⟩ := Bicategory.nonempty_adjunction_of_iso_id j.symm i.symm
  exact ⟨((adjp.comp (adj.comp adjq)).ofIsoLeft cf.symm).ofIsoRight
    (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso q (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      (Bicategory.whiskerRightIso n.symm p' ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso o'
        (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso ε k.symm ≪≫ ρ_ ε)) ≪≫ (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso cg.symm ε)⟩

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Slices

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- In every theory of lists with value `x` at the positive point the cup is left adjoint to the
cap. -/
def HasAdjointElbows (x : Bridge.levelPoint (labelCells Z 1) 0) : Prop :=
  ∀ (z : forgetLast ⋙ listsDiagram ⟶ Z) ⦃a b : Lists.Name⦄ (hab : a ≠ b),
    SSet.π₀.mk (familyValue z (singlePoint true Lists.posName)) = SSet.π₀.mk x →
      Nonempty ((familyArr hZ z (cupFamily hab.symm)
          (congrArg (familyObj hZ z) (cupFamily_face_one hab))
          ((congrArg (familyObj hZ z) (cupFamily_face_zero hab)).trans
            (labelMap_familyObj hZ z _ _).symm) :
            familyObj hZ z (DimensionOne.Lists.Family.empty 1 0) ⟶
              (labelMap hZ gammaFold).obj (familyObj hZ z (capPoints hab))) ⊣
        familyArr hZ z (capFamily hab)
          ((congrArg (familyObj hZ z) DimensionOne.Lists.capFamily_face_one).trans
            (labelMap_familyObj hZ z _ _).symm)
          (congrArg (familyObj hZ z) DimensionOne.Lists.capFamily_face_zero))

variable {Y : Type} [TopologicalSpace Y]

/-- Forgetting colours undoes reading colours. -/
theorem forgetOpen_eq_of_recolour {d : DimensionOne.Index} (y : Y)
    {c c' : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).obj d) _⦋0⦌}
    (h : ((recolour (ContinuousMap.const ℝ y)).app d).app (op ⦋0⦌) c.1 =
      ((recolour (ContinuousMap.const ℝ y)).app d).app (op ⦋0⦌) c'.1) :
    ((forgetOpen ℝ).app d).app (op ⦋0⦌) c = ((forgetOpen ℝ).app d).app (op ⦋0⦌) c' := by
  refine Subtype.ext ?_
  have e : recolour (ContinuousMap.const ℝ y) ≫ Opens.fieldBordMap
      (D := colouredFrameType Y) (E := frameType 1 1) ⟨Prod.fst, continuous_fst⟩
        (fun _ _ h ↦ h.1) =
      Opens.fieldBordMap (D := colouredFrameType ℝ) (E := frameType 1 1)
        ⟨Prod.fst, continuous_fst⟩ (fun _ _ h ↦ h.1) := rfl
  show ((DimensionOne.framesFieldIso.inv).app d).app _ _ =
    ((DimensionOne.framesFieldIso.inv).app d).app _ _
  refine congrArg _ ?_
  have k := fun c : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).obj d) _⦋0⦌ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e d) (op ⦋0⦌)) c.1
  refine (k c).symm.trans (Eq.trans ?_ (k c'))
  exact congrArg (((Opens.fieldBordMap (D := colouredFrameType Y) (E := frameType 1 1)
    ⟨Prod.fst, continuous_fst⟩ fun _ _ h ↦ h.1).app d).app (op ⦋0⦌)) h

/-- The theory of lists of the curves of one colour, and a homotopy to it. -/
theorem exists_plainTheory (hF : Canon.IsInjectivelyFibrant Z)
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (y : Y) :
    ∃ (z : forgetLast ⋙ listsDiagram ⟶ Z) (H : (forgetLast ⋙ openBord) ⋙
        MonoidalCategory.tensorRight Δ[1] ⟶ Z),
      (∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft forgetLast (plainColour y) ≫ u).app d) ∧
        ∀ d, SSet.ι₁ ≫ H.app d = (Functor.whiskerLeft forgetLast toListBord ≫ z).app d := by
  have hw := mapSpace.isWeakEquivalence_precomp_of_levelwise
    (f := Functor.whiskerLeft forgetLast toListBord)
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2
      (DimensionOne.isWeakEquivalence_toListBord_app (forgetLast.obj d))) hF
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2
    (.mk (mapSpace.ofHom (Functor.whiskerLeft forgetLast (plainColour y) ≫ u)))
  obtain ⟨c, rfl⟩ := c.mk_surjective
  obtain ⟨z, rfl⟩ := mapSpace.ofHom_surjective c
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  exact ⟨z, mapSpace.exists_homotopy_of_π₀_eq hF hc.symm⟩

variable {u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z} {y : Y}
  {z : forgetLast ⋙ listsDiagram ⟶ Z}
  {H : (forgetLast ⋙ openBord) ⋙ MonoidalCategory.tensorRight Δ[1] ⟶ Z} {m k : ℕ}

/-- Its paths start at the curves of that colour. -/
theorem δ_one_curvePath_plain
    (h : ∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft forgetLast (plainColour y) ≫ u).app d)
    (c : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).obj
      (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))).δ 1
        (curvePath H (((forgetOpen ℝ).app _).app (op ⦋0⦌) c)) =
      curveCell u (((recolour (ContinuousMap.const ℝ y)).app _).app (op ⦋0⦌) c.1) :=
  (δ_one_curvePath h _).trans ((curveCell_comp _ u _).trans (congrArg (curveCell u)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (forgetOpen_plainColour (X := ℝ) y) _) (op ⦋0⦌)) c)))

/-- They end at the values of the lists. -/
theorem δ_zero_curvePath_plain
    (h : ∀ d, SSet.ι₁ ≫ H.app d = (Functor.whiskerLeft forgetLast toListBord ≫ z).app d)
    {c : (openBord.obj (DimensionOne.Index.mk m k)) _⦋0⦌} {F : DimensionOne.Lists.Family m k}
    (hc : (toListBord.app _).app (op ⦋0⦌) c = familyVertex F) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))).δ 0 (curvePath H c) = familyValue z F :=
  (δ_zero_curvePath h c).trans ((curveCell_comp _ z c).trans
    ((congrArg (curveCell z) hc).trans (curveCell_familyVertex z F)))

omit H in
/-- The middle ends of the two elbows agree once the colours are forgotten. -/
theorem forgetOpen_middle (y : Y) :
    (openBord.map (curveArrow (𝟙 _) (SimplexCategory.δ (0 : Fin 2)))).app (op ⦋0⦌)
        (((forgetOpen ℝ).app _).app (op ⦋0⦌) openLowerVertex) =
      (openBord.map (curveArrow (𝟙 _) (SimplexCategory.δ (1 : Fin 2)))).app (op ⦋0⦌)
        (((forgetOpen ℝ).app _).app (op ⦋0⦌) openArrowVertex) := by
  have nat : ∀ {m m' k k' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (θ : ⦋k'⦌ ⟶ ⦋k⦌)
      (c : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).obj
        (DimensionOne.Index.mk m k)) _⦋0⦌),
      (openBord.map (curveArrow g θ)).app (op ⦋0⦌) (((forgetOpen ℝ).app _).app (op ⦋0⦌) c) =
        ((forgetOpen ℝ).app _).app (op ⦋0⦌)
          (((DimensionOne.openFieldBord (colouredFrameType ℝ)).map (curveArrow g θ)).app
            (op ⦋0⦌) c) := fun g θ c ↦ by
    rw [← NatTrans.comp_app_apply, ← (forgetOpen ℝ).naturality, NatTrans.comp_app_apply]
  have l : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).map
      (curveArrow (𝟙 _) (SimplexCategory.δ (0 : Fin 2)))).app (op ⦋0⦌) openLowerVertex =
      ((DimensionOne.openFieldBord (colouredFrameType ℝ)).map
        (curveArrow gammaFold (𝟙 ⦋0⦌))).app (op ⦋0⦌) openLowerEnds :=
    Subtype.ext map_lowerElbow_target
  have r : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).map
      (curveArrow (𝟙 _) (SimplexCategory.δ (1 : Fin 2)))).app (op ⦋0⦌) openArrowVertex =
      ((DimensionOne.openFieldBord (colouredFrameType ℝ)).map
        (curveArrow gammaFold (𝟙 ⦋0⦌))).app (op ⦋0⦌) openEndsVertex :=
    Subtype.ext map_lineElbow_source
  rw [nat, nat, l, r, ← nat, ← nat,
    forgetOpen_eq_of_recolour (c := openLowerEnds) (c' := openEndsVertex) y
      (by simpa using recolour_lowerEnds (ContinuousMap.const UnitCircle y))]

/-- An end of a coloured open curve without points is read from no label. -/
theorem openFieldBord_map_endArrow_eq {Y : Type} [TopologicalSpace Y]
    (c : ((DimensionOne.openFieldBord (colouredFrameType Y)).obj
      (DimensionOne.Index.mk 1 1)) _⦋0⦌) (i : Fin 2)
    {q : ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 0 0)) _⦋0⦌}
    (h : ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow i)).app (op ⦋0⦌)
        c.1 =
      ((Opens.fieldBord (colouredFrameType Y)).map DimensionOne.unitArrow).app (op ⦋0⦌) q) :
    ((DimensionOne.openFieldBord (colouredFrameType Y)).map (DimensionOne.endArrow i)).app
        (op ⦋0⦌) c =
      ((DimensionOne.openFieldBord (colouredFrameType Y)).map DimensionOne.unitArrow).app (op ⦋0⦌)
        (((DimensionOne.openFieldBord (colouredFrameType Y)).map (DimensionOne.endArrow i ≫
          ((SegalGamma.ofFun (m' := 0) ![0], 𝟙 _) :
            DimensionOne.Index.mk 1 0 ⟶ DimensionOne.Index.mk 0 0))).app (op ⦋0⦌) c) := by
  let d : DimensionOne.Index.mk 1 0 ⟶ DimensionOne.Index.mk 0 0 :=
    (SegalGamma.ofFun (m' := 0) ![0], 𝟙 _)
  have e : DimensionOne.unitArrow ≫ d = 𝟙 _ :=
    Prod.ext (SegalGamma.hom_ext (by decide)) (Category.comp_id _)
  refine Subtype.ext ?_
  show ((Opens.fieldBord _).map _).app _ c.1 =
    ((Opens.fieldBord _).map _).app _ (((Opens.fieldBord _).map _).app _ c.1)
  rw [Functor.map_comp, NatTrans.comp_app_apply, h, ← NatTrans.comp_app_apply
      ((Opens.fieldBord _).map DimensionOne.unitArrow), ← Functor.map_comp, e,
    CategoryTheory.Functor.map_id]
  rfl

include hZ in
/-- **The elbows of one colour are adjoint**, through every image of a 1-morphism over no label
between their outer ends. -/
theorem nonempty_adjunction_lower_upper (hF : Canon.IsInjectivelyFibrant Z)
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (y : Y)
    {x : Bridge.levelPoint (labelCells Z 1) 0} (hx : HasAdjointElbows hZ x)
    (hu : SSet.π₀.mk (curveCell u (((plainColour y).app _).app (op ⦋0⦌)
      DimensionOne.openPoint)) = SSet.π₀.mk x)
    {qs qt : Bridge.levelPoint (labelCells Z 0) 0} {m : Bridge.levelPoint (labelCells Z 1) 0}
    (hs : startOf (lowerCell u (ContinuousMap.const ℝ y)) =
      Bridge.mapPoint (Bridge.cellsMap 1
        ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) qs)
    (hm : endOf (lowerCell u (ContinuousMap.const ℝ y)) = m)
    (hm' : startOf (upperCell u (ContinuousMap.const ℝ y)) = m)
    (ht : endOf (upperCell u (ContinuousMap.const ℝ y)) =
      Bridge.mapPoint (Bridge.cellsMap 1
        ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) qt)
    (ε : (⟨qt⟩ : LabelBicat hZ noLabel) ⟶ ⟨qs⟩) :
    Nonempty (valueArr (isSegalSpace_cells_row hZ oneLabel)
          (isSegalSpace_cells_column hZ oneLabel) (lowerCell u (ContinuousMap.const ℝ y)) hs hm ⊣
        valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
          (upperCell u (ContinuousMap.const ℝ y)) hm' ht ≫
            (labelMap hZ (SegalGamma.unitHom oneLabel)).map ε) := by
  obtain ⟨z, H, h₀, h₁⟩ := exists_plainTheory hF u y
  have hab := sideName_true_ne_false
  let Γ := curvePath H (((forgetOpen ℝ).app _).app (op ⦋0⦌) openLowerVertex)
  let Δ' := curvePath H (((forgetOpen ℝ).app _).app (op ⦋0⦌) openArrowVertex)
  have hmid : (((labelCells Z 1).map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)).app
      (op ⦋1⦌) Γ = (((labelCells Z 1).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app
        (op ⦋1⦌) Δ' :=
    (map_level_curvePath H _ _).trans ((congrArg (curvePath H) (forgetOpen_middle y)).trans
      (map_level_curvePath H _ _).symm)
  have hp : SSet.π₀.mk (familyValue z (singlePoint true Lists.posName)) = SSet.π₀.mk x := by
    refine Eq.trans (Eq.symm ?_) hu
    refine (congrArg SSet.π₀.mk ((δ_one_curvePath h₀ DimensionOne.openPoint).trans
      (curveCell_comp _ u _)).symm).trans ?_
    refine Eq.trans ?_ (congrArg SSet.π₀.mk
      (δ_zero_curvePath_plain h₁ DimensionOne.toListBord_openPoint))
    exact SSet.π₀.sound (SSet.Edge.mk _ rfl rfl)
  obtain ⟨adj⟩ := hx z hab hp
  let T := Bridge.cellsMap 1 ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))
  -- the paths of the outer ends are read from no label
  have hout : ∀ (i : Fin 2) (c : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).obj
        (DimensionOne.Index.mk 1 1)) _⦋0⦌)
      (q : ((Opens.fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 0 0)) _⦋0⦌),
      ((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow i)).app (op ⦋0⦌) c.1 =
        ((Opens.fieldBord (colouredFrameType ℝ)).map DimensionOne.unitArrow).app (op ⦋0⦌) q →
      ∃ γ, (((T.app (op ⦋0⦌)).app (op ⦋0⦌))).app (op ⦋1⦌) γ =
        (((labelCells Z 1).map (SimplexCategory.δ i).op).app (op ⦋0⦌)).app (op ⦋1⦌)
          (curvePath H (((forgetOpen ℝ).app _).app (op ⦋0⦌) c)) := fun i c q h ↦ by
    let c₀ : (openBord.obj (DimensionOne.Index.mk 0 0)) _⦋0⦌ :=
      ((forgetOpen ℝ).app _).app (op ⦋0⦌)
        (((DimensionOne.openFieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow i ≫
          ((SegalGamma.ofFun (m' := 0) ![0], 𝟙 _) :
            DimensionOne.Index.mk 1 0 ⟶ DimensionOne.Index.mk 0 0))).app (op ⦋0⦌) c)
    refine ⟨curvePath H c₀, ?_⟩
    refine Eq.trans ?_ (map_level_curvePath H _ _).symm
    refine Eq.trans ?_ ((map_curvePath H (SegalGamma.unitHom oneLabel) (𝟙 ⦋0⦌) c₀).trans ?_)
    · rw [cellArrow_id_right]
      rfl
    rw [show curveArrow (SegalGamma.unitHom oneLabel) (𝟙 ⦋0⦌) =
      DimensionOne.unitArrow from Prod.ext (SegalGamma.hom_ext (by decide)) rfl,
      ← NatTrans.comp_app_apply, ← (forgetOpen ℝ).naturality, NatTrans.comp_app_apply,
      ← openFieldBord_map_endArrow_eq c i h, ← NatTrans.comp_app_apply,
      (forgetOpen ℝ).naturality, NatTrans.comp_app_apply]
    rfl
  obtain ⟨γ₀, hγ₀⟩ := hout 1 openLowerVertex _ map_lowerElbow_start
  obtain ⟨γ₂, hγ₂⟩ := hout 0 openArrowVertex _ map_lineElbow_target
  let E := familyObj hZ z (DimensionOne.Lists.Family.empty 1 0)
  have eΓ₁ := δ_one_curvePath_plain h₀ openLowerVertex
  have eΓ₀ := δ_zero_curvePath_plain h₁
    (toListBord_openLowerVertex (cupFamily hab.symm) (by simp [cupFamily]))
  have eΔ₁ := δ_one_curvePath_plain h₀ openArrowVertex
  have eΔ₀ := δ_zero_curvePath_plain h₁ toListBord_openArrowVertex
  -- their ends
  have hE₀ : startOf (familyValue z (cupFamily hab.symm)) = E.mark :=
    (levelMap_familyValue z _ _).trans (congrArg MarkedBicat.mark
      (congrArg (familyObj hZ z) (cupFamily_face_one hab)))
  have hE₂ : endOf (familyValue z (capFamily hab)) = E.mark :=
    (levelMap_familyValue z _ _).trans (congrArg MarkedBicat.mark
      (congrArg (familyObj hZ z) DimensionOne.Lists.capFamily_face_zero))
  have key : ∀ (i j : Fin 2) (Λ : ((labelCells Z 1 _⦋1⦌) _⦋0⦌) _⦋1⦌)
      (γ : ((labelCells Z 0 _⦋0⦌) _⦋0⦌) _⦋1⦌),
      ((T.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) γ =
        (((labelCells Z 1).map (SimplexCategory.δ i).op).app (op ⦋0⦌)).app (op ⦋1⦌) Λ →
      Bridge.mapPoint T (((labelCells Z 0 _⦋0⦌) _⦋0⦌).δ j γ) =
        Bridge.levelMap (SimplexCategory.δ i) (((labelCells Z 1 _⦋1⦌) _⦋0⦌).δ j Λ) :=
    fun i j Λ γ h ↦ (SSet.δ_naturality_apply _ j γ).trans
      ((congrArg _ h).trans (SSet.δ_naturality_apply _ j Λ).symm)
  have a₁ : ((labelCells Z 0 _⦋0⦌) _⦋0⦌).δ 1 γ₀ = qs := injective_mapPoint_unitHom _
    ((key 1 1 Γ γ₀ hγ₀).trans ((congrArg startOf eΓ₁).trans hs))
  have b₁ : ((labelCells Z 0 _⦋0⦌) _⦋0⦌).δ 1 γ₂ = qt := injective_mapPoint_unitHom _
    ((key 0 1 Δ' γ₂ hγ₂).trans ((congrArg endOf eΔ₁).trans ht))
  let q := ((labelCells Z 0 _⦋0⦌) _⦋0⦌).δ 0 γ₀
  have hq : Bridge.mapPoint T q = E.mark :=
    (key 1 0 Γ γ₀ hγ₀).trans ((congrArg startOf eΓ₀).trans hE₀)
  have b₀ : ((labelCells Z 0 _⦋0⦌) _⦋0⦌).δ 0 γ₂ = q := injective_mapPoint_unitHom _
    ((key 0 0 Δ' γ₂ hγ₂).trans (((congrArg endOf eΔ₀).trans hE₂).trans hq.symm))
  obtain ⟨g₀, p, -, hg₀, hg₀₁, hp₀, -⟩ :=
    exists_pin_lift_labelMap hZ (SegalGamma.unitHom oneLabel) γ₀ a₁ rfl
  obtain ⟨g₂, o, o', hg₂, hg₂₁, -, ho'⟩ :=
    exists_pin_lift_labelMap hZ (SegalGamma.unitHom oneLabel) γ₂ b₁ b₀
  obtain ⟨n₁⟩ := nonempty_iso_labelMap_comp hZ (SegalGamma.unitHom oneLabel) ε p (ε ≫ p)
  obtain ⟨n₂⟩ := nonempty_iso_labelMap_comp hZ (SegalGamma.unitHom oneLabel) o' (ε ≫ p) (𝟙 _)
  have main : ∀ (x' : Bridge.levelPoint (labelCells Z 1) 0) (_ : Bridge.mapPoint T q = x')
      hx' hy' hy'' ht',
      (valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
          (familyValue z (cupFamily hab.symm)) (x := x')
          (y := ((labelMap hZ gammaFold).obj (familyObj hZ z (capPoints hab))).mark) hx' hy' ⊣
        valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
          (familyValue z (capFamily hab)) (y := x') hy'' ht') →
      Nonempty (valueArr (isSegalSpace_cells_row hZ oneLabel)
          (isSegalSpace_cells_column hZ oneLabel) (lowerCell u (ContinuousMap.const ℝ y)) hs hm ⊣
        valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
          (upperCell u (ContinuousMap.const ℝ y)) hm' ht ≫
            (labelMap hZ (SegalGamma.unitHom oneLabel)).map ε) := by
    rintro _ rfl hx' hy' hy'' ht' adj'
    exact nonempty_adjunction_of_paths (Y := labelCells Z 1) Γ Δ' hmid eΓ₁ eΓ₀ eΔ₁ eΔ₀ hs hm hm' ht
      hx' hy' hy'' ht' (hg₀.trans hγ₀) (hg₂.trans hγ₂) hg₀₁ hg₂₁ hp₀ ho'
      (Bicategory.whiskerLeftIso _ n₁ ≪≫ n₂ ≪≫
        (labelMap hZ (SegalGamma.unitHom oneLabel)).mapId _)
      (adj'.ofIsoRight (Bicategory.rightUnitor _).symm)
  exact main E.mark hq hE₀
    ((levelMap_familyValue z _ _).trans (congrArg MarkedBicat.mark
      ((congrArg (familyObj hZ z) (cupFamily_face_zero hab)).trans
        (labelMap_familyObj hZ z _ _).symm)))
    ((levelMap_familyValue z _ _).trans (congrArg MarkedBicat.mark
      ((congrArg (familyObj hZ z) DimensionOne.Lists.capFamily_face_one).trans
        (labelMap_familyObj hZ z _ _).symm)))
    hE₂ adj

end CobordismLow.Slices

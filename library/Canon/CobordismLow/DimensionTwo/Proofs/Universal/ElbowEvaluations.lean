import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ListDuality
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowDuality
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ExchangeElbow
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.RegularRows
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeValue
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairingScalars

/-!
# The elbows of an exchange are evaluations

The row of the fold alone is joined, in a map out of the saddles, to the slice of an open curve
with the lists of a cap, so its value is carried by paths to the cap of a theory of lists, which is
an evaluation of its two ends in both orders.  A row whose first end is pinned by its two sheets is
then an evaluation, and so are the two elbows in the data of an exchange.

## Main results

* `CobordismLow.DimensionTwo.DualPart.IsEvaluation.of_path`: evaluations move along paths of edges
  whose first ends move over two labels.
* `CobordismLow.DimensionTwo.DualPart.isEvaluation_openCurve`: a curve with the lists of a cap is
  an evaluation.
* `CobordismLow.DimensionTwo.DualPart.isEvaluation_of_elbowPins`
* `CobordismLow.DimensionTwo.DualPart.SaddleExchange.isEvaluation_elbows`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}

variable {w w' : LabelBicat hC twoLabel} {u u' : LabelBicat hC oneLabel}
  {f : (labelMap hC gammaFold).obj w ⟶ u} {f' : (labelMap hC gammaFold).obj w' ⟶ u'}

/-- Pairings joined over their two labels are evaluations alike. -/
theorem IsEvaluation.of_foldIso {k : w' ⟶ w} (hk : IsInvertible k) {l : u ⟶ u'}
    (hl : IsInvertible l) (i : f' ≅ (labelHom hC gammaFold rfl rfl).obj k ≫ f ≫ l) :
    (IsEvaluation (ownPair w') f' → IsEvaluation (ownPair w) f) ∧
      (IsEvaluation (ownPair w').swap f' → IsEvaluation (ownPair w).swap f) := by
  let k₀ := (labelHom hC fstLabel (ownPair w').fst_eq (ownPair w).fst_eq).obj k
  let k₁ := (labelHom hC sndLabel (ownPair w').snd_eq (ownPair w).snd_eq).obj k
  have h₀ : IsInvertible k₀ := isInvertible_labelHom _ _ _ hk
  have h₁ : IsInvertible k₁ := isInvertible_labelHom _ _ _ hk
  let e : (TensorObj.tensor (ownPair w') (ownPair w)).obj (k₀, k₁) ≅
      (labelHom hC gammaFold rfl rfl).obj k :=
    (TensorObj.pairIso (ownPair w') (ownPair w)).app k
  let e' : (TensorObj.tensor (ownPair w').swap (ownPair w).swap).obj (k₁, k₀) ≅
      (labelHom hC gammaFold rfl rfl).obj k :=
    ((TensorObj.swapIso (ownPair w') (ownPair w)).app (k₀, k₁)).symm ≪≫ e
  exact ⟨fun h => h.of_iso _ (fy := k₀) (fx := k₁) h₀ h₁ hl
      (i ≪≫ Bicategory.whiskerRightIso e.symm _),
    fun h => h.of_iso _ (fy := k₁) (fx := k₀) h₁ h₀ hl
      (i ≪≫ Bicategory.whiskerRightIso e'.symm _)⟩

/-- An edge whose first end is the fold of pins over two labels is conjugate to the edge it lies
over by 1-morphisms over the two labels and at the end. -/
theorem exists_conj_of_fold_pins (f : (labelMap hC gammaFold).obj w ⟶ u)
    {ξ : levelPoint (pinned ((C.obj twoLabel).cells 1)) 0}
    (hξ : markOf (pinnedMark ((C.obj twoLabel).cells 1)) ξ = w.mark)
    (hf : levelMap (SimplexCategory.δ (1 : Fin 2)) f.edge =
      Bridge.mapPoint (pinnedMap (cellsMap 1 (C.map gammaFold))) ξ)
    {x : LabelBicat hC twoLabel} (hx : Bridge.mapPoint (pinnedι _) ξ = x.mark)
    {e : levelPoint ((C.obj oneLabel).cells 1) 1} (he : Bridge.mapPoint (pinnedι _) f.edge = e)
    {o : LabelBicat hC oneLabel} (hs : startOf e = ((labelMap hC gammaFold).obj x).mark)
    (ht : endOf e = o.mark) :
    ∃ (k : x ⟶ w) (l : u ⟶ o), IsInvertible k ∧ IsInvertible l ∧
      Nonempty (valueArr (isSegalSpace_cells_row hC oneLabel)
        (isSegalSpace_cells_column hC oneLabel) e hs ht ≅
          (labelHom hC gammaFold rfl rfl).obj k ≫ f ≫ l) := by
  let hr := isSegalSpace_cells_row hC oneLabel
  let hc := isSegalSpace_cells_column hC oneLabel
  obtain ⟨k, k', ⟨i₁⟩, ⟨i₂⟩, hk, -⟩ := exists_equivalence_of_pins
    (hrows := isSegalSpace_cells_row hC twoLabel) (hcols := isSegalSpace_cells_column hC twoLabel)
    (a := x) (a' := w) (y := pinPoint x.mark) (y' := ξ)
    ((mapPoint_pinnedι_pinPoint _).trans hx.symm) (markOf_pinPoint _) hξ
  have hend : Bridge.mapPoint (pinnedι _) (levelMap (SimplexCategory.δ (0 : Fin 2)) f.edge) =
      Bridge.mapPoint (pinnedι _) (pinPoint o.mark) := by
    rw [mapPoint_pinnedι_pinPoint, ← levelMap_mapPoint, he]
    exact ht
  obtain ⟨l, l', ⟨i₃⟩, ⟨i₄⟩, hl, -⟩ := exists_equivalence_of_pins (hrows := hr) (hcols := hc)
    (a := u) (a' := o) hend f.end_eq (markOf_pinPoint _)
  have hk' := hk.map (cellsMap 1 (C.map gammaFold))
  rw [mapPoint_pinnedMap_pinPoint, ← hf, ← edge_labelHom hC gammaFold rfl rfl k] at hk'
  have hLM : Bridge.mapPoint (pinnedι _) (pinAt e) = Bridge.mapPoint (pinnedι _) f.edge :=
    (mapPoint_pinnedι_pinAt e).trans he.symm
  refine ⟨k, l, ⟨k', ⟨i₁⟩, ⟨i₂⟩⟩, ⟨l', ⟨i₃⟩, ⟨i₄⟩⟩, ?_⟩
  refine exists_conj_iso (hrows := hr) (hcols := hc) (L := pinAt e) (M := f.edge) hLM
    (by decide : (0 : Fin 2) ≤ 1) (p := (labelHom hC gammaFold rfl rfl).obj k) (q' := l) ?_ ?_
    (eqToHom (congrArg HoPoint.mk (edgeOf_self (pinAt e))))
    (eqToHom (congrArg HoPoint.mk (edgeOf_self f.edge)))
  · rw [levelMap_const_pinAt, show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) =
      SimplexCategory.δ (1 : Fin 2) by decide, show levelMap _ e = _ from hs]
    exact hk'
  · rw [levelMap_const_pinAt, show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) =
      SimplexCategory.δ (0 : Fin 2) by decide, show levelMap _ e = _ from ht]
    exact hl

/-- The last edge of a path of edges whose first ends move over two labels starts at the fold. -/
theorem startOf_of_path (γ : ((((C.obj twoLabel).cells 1) _⦋0⦌) _⦋0⦌) _⦋1⦌)
    (hw' : ((((C.obj twoLabel).cells 1) _⦋0⦌) _⦋0⦌).δ 0 γ = w'.mark)
    (Γ : ((((C.obj oneLabel).cells 1) _⦋1⦌) _⦋0⦌) _⦋1⦌)
    {e' : levelPoint ((C.obj oneLabel).cells 1) 1}
    (he' : ((((C.obj oneLabel).cells 1) _⦋1⦌) _⦋0⦌).δ 0 Γ = e')
    (hΓ : ((((C.obj oneLabel).cells 1).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app
        (op ⦋1⦌) Γ = (((cellsMap 1 (C.map gammaFold)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) γ) :
    startOf e' = ((labelMap hC gammaFold).obj w').mark := by
  subst he'
  let φ := (((C.obj oneLabel).cells 1).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)
  let ψ := ((cellsMap 1 (C.map gammaFold)).app (op ⦋0⦌)).app (op ⦋0⦌)
  exact ((SSet.δ_naturality_apply φ 0 Γ).trans
    (congrArg (((((C.obj oneLabel).cells 1) _⦋0⦌) _⦋0⦌).δ 0) hΓ)).trans
      ((SSet.δ_naturality_apply ψ 0 γ).symm.trans (congrArg (ψ.app (op ⦋0⦌)) hw'))

/-- An edge moving with its first end over two labels keeps evaluations. -/
theorem IsEvaluation.of_path (γ : ((((C.obj twoLabel).cells 1) _⦋0⦌) _⦋0⦌) _⦋1⦌)
    (hw : ((((C.obj twoLabel).cells 1) _⦋0⦌) _⦋0⦌).δ 1 γ = w.mark)
    (hw' : ((((C.obj twoLabel).cells 1) _⦋0⦌) _⦋0⦌).δ 0 γ = w'.mark)
    (Γ : ((((C.obj oneLabel).cells 1) _⦋1⦌) _⦋0⦌) _⦋1⦌)
    {e e' : levelPoint ((C.obj oneLabel).cells 1) 1}
    (he : ((((C.obj oneLabel).cells 1) _⦋1⦌) _⦋0⦌).δ 1 Γ = e)
    (he' : ((((C.obj oneLabel).cells 1) _⦋1⦌) _⦋0⦌).δ 0 Γ = e')
    (hΓ : ((((C.obj oneLabel).cells 1).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app
        (op ⦋1⦌) Γ = (((cellsMap 1 (C.map gammaFold)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) γ)
    (hs : startOf e = ((labelMap hC gammaFold).obj w).mark) (ht : endOf e = u.mark)
    (hs' : startOf e' = ((labelMap hC gammaFold).obj w').mark) (ht' : endOf e' = u'.mark) :
    (IsEvaluation (ownPair w') (valueArr (isSegalSpace_cells_row hC oneLabel)
        (isSegalSpace_cells_column hC oneLabel) e' hs' ht') →
      IsEvaluation (ownPair w) (valueArr (isSegalSpace_cells_row hC oneLabel)
        (isSegalSpace_cells_column hC oneLabel) e hs ht)) ∧
    (IsEvaluation (ownPair w').swap (valueArr (isSegalSpace_cells_row hC oneLabel)
        (isSegalSpace_cells_column hC oneLabel) e' hs' ht') →
      IsEvaluation (ownPair w).swap (valueArr (isSegalSpace_cells_row hC oneLabel)
        (isSegalSpace_cells_column hC oneLabel) e hs ht)) := by
  obtain ⟨p, j, ⟨p', ⟨a₁⟩, ⟨a₂⟩⟩, ⟨j', ⟨b₁⟩, ⟨b₂⟩⟩, ⟨i⟩⟩ :=
    exists_conj_edgeArr_of_source gammaFold γ hw hw' Γ he he' hΓ hs ht hs' ht'
  let T := labelMap hC gammaFold
  let back : T.map p' ≫ T.map p ≅ 𝟙 _ :=
    (T.mapComp p' p).symm ≪≫ T.map₂Iso a₂ ≪≫ T.mapId _
  exact IsEvaluation.of_foldIso ⟨p, ⟨a₂.symm⟩, ⟨a₁.symm⟩⟩ ⟨j, ⟨b₂.symm⟩, ⟨b₁.symm⟩⟩
    ((Bicategory.rightUnitor _).symm ≪≫ (Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso back.symm _ ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ b₁) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.associator _ _ _ ≪≫ i.symm) j'))

/-- Pairings with one pair and one edge are evaluations alike. -/
theorem IsEvaluation.congr {y x m y' x' m' : LabelBicat hC oneLabel} {v : TensorObj hC y x m}
    {v' : TensorObj hC y' x' m'} {ev : m ⟶ u} {ev' : m' ⟶ u'} (h : IsEvaluation v ev)
    (hv : v.pair = v'.pair) (hu : u = u') (he : ev.edge = ev'.edge) : IsEvaluation v' ev' := by
  obtain ⟨p, rfl, rfl, rfl⟩ := v
  obtain ⟨p', rfl, rfl, rfl⟩ := v'
  subst hv hu
  obtain rfl : ev = ev' := MarkedArr.ext' he
  exact h

section Lists

open CobordismLow.DimensionOne.Lists (capFamily capPoints Name listsDiagram faceLevels)

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (z : Slices.forgetLast ⋙ listsDiagram ⟶ Z) {a b : Name}

/-- Five distinct names with two given ones. -/
theorem exists_names (hab : a ≠ b) :
    ∃ n : Fin 5 → Name, Function.Injective n ∧ n 1 = a ∧ n 2 = b := by
  classical
  let base : Fin 5 → Name := fun i => Pi.single 0 ((i : ℕ) : ℝ)
  have hbase : Function.Injective base := fun i i' h => Fin.ext (by
    have h₀ := congrFun h 0
    simpa [base] using h₀)
  let σ := Equiv.swap (base 1) a
  let τ := Equiv.swap (σ (base 2)) b
  have hne : σ (base 2) ≠ a := fun h => by
    have := σ.injective (h.trans (Equiv.swap_apply_left (base 1) a).symm)
    exact absurd (hbase this) (by decide)
  refine ⟨fun i => τ (σ (base i)), τ.injective.comp (σ.injective.comp hbase), ?_, ?_⟩
  · show τ (σ (base 1)) = a
    rw [show σ (base 1) = a from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hab
  · exact Equiv.swap_apply_left _ _

/-- **The cap of lists is an evaluation in both orders.** -/
theorem isEvaluation_capFamily (hab : a ≠ b) {A : LabelBicat hZ twoLabel}
    {o : LabelBicat hZ oneLabel}
    (hA : familyObj hZ z (capPoints hab) = A) {hs ht} :
    IsEvaluation (ownPair A) (familyArr hZ z (capFamily hab) hs ht :
        (labelMap hZ gammaFold).obj A ⟶ o) ∧
      IsEvaluation (ownPair A).swap (familyArr hZ z (capFamily hab) hs ht :
        (labelMap hZ gammaFold).obj A ⟶ o) := by
  obtain ⟨n, hn, h₁, h₂⟩ := exists_names hab
  obtain ⟨n', hn', h₁', h₂'⟩ := exists_names hab.symm
  subst hA
  constructor
  · subst h₁ h₂
    refine ((negativeData hn hZ z).isEvaluation (isInvertible_leftZigzag_negativeData hn hZ z)
      (isInvertible_rightZigzag_negativeData hn hZ z)).congr ?_ ?_ rfl
    · refine (labelMap_familyObj hZ z _ _).trans (congrArg (familyObj hZ z) ?_)
      rw [DimensionOne.Lists.Family.pull_pull]
      exact DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · exact Eq.trans (Eq.symm (familyObj_pull_eq hZ z
        (v := ![[DimensionOne.Lists.upAt 0 (n 1), DimensionOne.Lists.downAt 0 (n 2)]])
        (Fin.forall_fin_one.2 rfl))) ht
  · subst h₁' h₂'
    refine ((positiveData hn' hZ z).isEvaluation (isInvertible_leftZigzag_positiveData hn' hZ z)
      (isInvertible_rightZigzag_positiveData hn' hZ z)).congr ?_ ?_ rfl
    · refine (labelMap_familyObj hZ z _ _).trans (Eq.trans ?_ (labelMap_familyObj hZ z _ _).symm)
      refine congrArg (familyObj hZ z) ?_
      rw [DimensionOne.Lists.Family.pull_pull]
      exact DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · exact Eq.trans (Eq.symm (familyObj_pull_eq hZ z
        (v := ![[DimensionOne.Lists.upAt 0 (n' 2), DimensionOne.Lists.downAt 0 (n' 1)]])
        (Fin.forall_fin_one.2 rfl))) ht

end Lists

/-- The indices of curves read as those of cells. -/
def cellUnread (m k : ℕ) :
    Slices.forgetLast.obj (Local.Index.mk m (cellIndex k 0)) ⟶ DimensionOne.Index.mk m k :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 ⦋k⦌)

/-- Reading again changes nothing. -/
theorem cellUnread_cellRead (m k : ℕ) : cellUnread m k ≫ Slices.cellRead m k = 𝟙 _ := by
  refine Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  match i with
  | 0 =>
    show 𝟙 ⦋k⦌ ≫ 𝟙 ⦋k⦌ = 𝟙 ⦋k⦌
    exact Category.comp_id _

/-- Unreading is natural. -/
theorem map_comp_cellUnread {m m' k k' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    cellUnread m k ≫ Slices.curveArrow g θ =
      Slices.forgetLast.map (Slices.cellArrow g θ) ≫ cellUnread m' k' := by
  refine Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  match i with
  | 0 => exact (Category.comp_id θ).trans (Category.id_comp θ).symm

section Elbows

open CobordismLow.Sites.Exchange CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne (openFieldBord openFieldι toListBord)
open Canon (mapSpace)

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (hF : Canon.IsInjectivelyFibrant Z)
  (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌) {v : Fin 2 → Fin 2 → ℝ}
  (hv : LinearIndependent ℝ v) (j i : Fin 2)

/-- A map of diagrams is natural at a vertex. -/
theorem app_map_vertex {F G : Local.Diagram 1} (α : F ⟶ G) {d d' : Local.Index 1} (u : d ⟶ d')
    (x : (F.obj d) _⦋0⦌) :
    (α.app d').app (op ⦋0⦌) ((F.map u).app (op ⦋0⦌) x) =
      (G.map u).app (op ⦋0⦌) ((α.app d).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality u) (op ⦋0⦌)) x

variable {m k : ℕ} (d : ((openFieldBord (Slices.colouredFrameType ℝ)).obj
  (Slices.forgetLast.obj (Local.Index.mk m (cellIndex k 0)))) _⦋0⦌)

/-- Unreading keeps the lists of a curve. -/
theorem toList_cellUnread (F : Family m k)
    (h : ((Slices.forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) d = familyVertex F) :
    ((Slices.forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌)
      (((openFieldBord _).map (cellUnread m k)).app (op ⦋0⦌) d) = familyVertex F := by
  rw [app_map_vertex, h]
  refine ComposableArrows.ext₀ ?_
  show F.pull (DimensionOne.Lists.labelMap (𝟙 _)) OrderHom.id = F
  rw [DimensionOne.Lists.labelMap_id]
  exact Family.pull_id

/-- The faces of an unread curve are the unread faces. -/
theorem map_curveArrow_cellUnread {m' k' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m')
    (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    ((openFieldBord _).map (Slices.curveArrow φ θ)).app (op ⦋0⦌)
        (((openFieldBord _).map (cellUnread m k)).app (op ⦋0⦌) d) =
      ((openFieldBord _).map (cellUnread m' k')).app (op ⦋0⦌)
        (((openFieldBord _).map (Slices.forgetLast.map (Slices.cellArrow φ θ))).app (op ⦋0⦌)
          d) := by
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, map_comp_cellUnread, Functor.map_comp,
    NatTrans.comp_app_apply]

/-- The cell of an unread curve is the value at the curve. -/
theorem curveCell_cellUnread
    (X : Slices.forgetLast ⋙ Opens.fieldBord (Slices.colouredFrameType Slices.Directions) ⟶ Z)
    (f : C(ℝ, Slices.Directions)) :
    Slices.curveCell X (((Slices.recolour f).app _).app (op ⦋0⦌)
        (((openFieldBord _).map (cellUnread m k)).app (op ⦋0⦌) d).1) =
      (X.app _).app (op ⦋0⦌)
        (((openFieldι (Slices.colouredFrameType ℝ) ≫ Slices.recolour f).app _).app (op ⦋0⦌) d) := by
  refine congrArg ((X.app _).app (op ⦋0⦌)) ?_
  show ((Opens.fieldBord _).map (Slices.cellRead m k)).app (op ⦋0⦌)
      (((openFieldι (Slices.colouredFrameType ℝ) ≫ Slices.recolour f).app _).app (op ⦋0⦌)
        (((openFieldBord _).map (cellUnread m k)).app (op ⦋0⦌) d)) = _
  rw [← app_map_vertex]
  congr 1
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, cellUnread_cellRead,
    CategoryTheory.Functor.map_id]
  rfl

include hF in
/-- A curve without compact piece whose lists are a cap is an evaluation of its two ends, in
every theory of coloured curves and with its colours read along any path. -/
theorem isEvaluation_openCurve
    (X : Slices.forgetLast ⋙ Opens.fieldBord (Slices.colouredFrameType Slices.Directions) ⟶ Z)
    (f : C(ℝ, Slices.Directions))
    {c : ((openFieldBord (Slices.colouredFrameType ℝ)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌}
    {c₂ : ((openFieldBord (Slices.colouredFrameType ℝ)).obj (DimensionOne.Index.mk 2 0)) _⦋0⦌}
    (hface : ((openFieldBord _).map
        (Slices.curveArrow (𝟙 _) (SimplexCategory.δ (1 : Fin 2)))).app (op ⦋0⦌) c =
      ((openFieldBord _).map (Slices.curveArrow gammaFold (𝟙 ⦋0⦌))).app (op ⦋0⦌) c₂)
    {a b : Name} (hab : a ≠ b)
    (hc : ((Slices.forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) c =
      familyVertex (capFamily hab))
    (hc₂ : ((Slices.forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) c₂ =
      familyVertex (capPoints hab))
    {x : LabelBicat hZ twoLabel}
    (hx : x.mark = Slices.curveCell X (((Slices.recolour f).app _).app (op ⦋0⦌) c₂.1))
    {e : levelPoint (labelCells Z 1) 1}
    (he : Slices.curveCell X (((Slices.recolour f).app _).app (op ⦋0⦌) c.1) = e)
    {o : LabelBicat hZ oneLabel} (hs : startOf e = ((labelMap hZ gammaFold).obj x).mark)
    (ht : endOf e = o.mark) :
    IsEvaluation (ownPair x) (valueArr (isSegalSpace_cells_row hZ oneLabel)
        (isSegalSpace_cells_column hZ oneLabel) e hs ht) ∧
      IsEvaluation (ownPair x).swap (valueArr (isSegalSpace_cells_row hZ oneLabel)
        (isSegalSpace_cells_column hZ oneLabel) e hs ht) := by
  obtain ⟨z, H, hH₀, hH₁⟩ := Slices.exists_listTheory hF X f
  let E : levelPoint (labelCells Z 1) 1 := familyValue z (capFamily hab)
  let A : LabelBicat hZ twoLabel := familyObj hZ z (capPoints hab)
  have hA : familyObj hZ z ((capFamily hab).pull some (faceLevels 0 1)) =
      (labelMap hZ gammaFold).obj A := by
    refine Eq.trans (congrArg (familyObj hZ z) ?_)
      (labelMap_familyObj hZ z gammaFold (capPoints hab)).symm
    exact Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)
  have hcap := isEvaluation_capFamily hZ z hab (o := ⟨endOf E⟩) (A := A) rfl (hs := hA)
    (ht := congrArg MarkedBicat.mk (levelMap_familyValue z _ _).symm)
  have hs₂ : startOf E = ((labelMap hZ gammaFold).obj A).mark :=
    (levelMap_familyValue z _ _).trans (congrArg MarkedBicat.mark hA)
  have hΓ := (Slices.map_level_curvePath H (SimplexCategory.δ (1 : Fin 2)) c).trans
    ((congrArg (Slices.curvePath H) hface).trans (Slices.mapPoint_curvePath H gammaFold c₂).symm)
  obtain ⟨k, k'⟩ := IsEvaluation.of_path (hC := hZ) (w := x) (w' := A) (u := o)
    (u' := ⟨endOf E⟩) (Slices.curvePath H c₂)
    ((Slices.δ_one_curvePath_open c₂ hH₀).trans hx.symm)
    (Slices.δ_zero_curvePath_open c₂ hH₁ hc₂) (Slices.curvePath H c)
    ((Slices.δ_one_curvePath_open c hH₀).trans he) (Slices.δ_zero_curvePath_open c hH₁ hc)
    hΓ hs ht hs₂ rfl
  exact ⟨k hcap.1, k' hcap.2⟩

/-- The first end of the fold alone on a level is its two sheets at the cut, folded. -/
theorem map_fold_elbowRow {g : Fin 3 → Option (Fin 2)}
    (hg : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none]) :
    (Generation.saddleSub.toDiagram.map (firstIndex 1 (SimplexCategory.δ (1 : Fin 2)) 0)
      ).app (op ⦋0⦌) (Slices.elbowRow hv j i) =
      (Generation.saddleSub.toDiagram.map (labelIndex gammaFold (cellIndex 0 0))).app (op ⦋0⦌)
        (Slices.elbowEnds hv j i g) := by
  refine (map_first_rightSquare_zero (f' := ![some 0, some 0, none]) rfl (by decide)).trans
    (Eq.symm (map_label_middleMember _ ?_))
  rcases hg with rfl | rfl <;> decide

include hF in
/-- The rows of the fold, with their two labels as they come, are evaluations. -/
theorem exists_isEvaluation_elbowRow :
    ∃ g, (g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none]) ∧
      ∀ (x : LabelBicat hZ twoLabel), x.mark = saddleValue y (Slices.elbowEnds hv j i g) →
      ∀ (o : LabelBicat hZ oneLabel) (hs : startOf (saddleValue y (Slices.elbowRow hv j i)) =
          ((labelMap hZ gammaFold).obj x).mark)
        (ht : endOf (saddleValue y (Slices.elbowRow hv j i)) = o.mark),
        IsEvaluation (ownPair x) (valueArr (isSegalSpace_cells_row hZ oneLabel)
            (isSegalSpace_cells_column hZ oneLabel)
            (saddleValue y (Slices.elbowRow hv j i)) hs ht) ∧
          IsEvaluation (ownPair x).swap (valueArr (isSegalSpace_cells_row hZ oneLabel)
            (isSegalSpace_cells_column hZ oneLabel)
            (saddleValue y (Slices.elbowRow hv j i)) hs ht) := by
  let θ : Generation.noCriticalSub.toDiagram ⟶ Z :=
    { app := fun d ↦ (Local.Sub.homOfLE (Generation.noCriticalSub_le.trans
        Generation.minimumSub_le)).app d ≫ Generation.vertexApp y d
      naturality := fun d d' a ↦ by
        rw [Category.assoc, ← Generation.vertexApp_naturality, ← Category.assoc,
          (Local.Sub.homOfLE _).naturality, Category.assoc] }
  obtain ⟨g, hg, h₁, h₂, f, c, c₂, a, b, hab, hc, hc₂, hl, hl₂, hface⟩ :=
    Slices.exists_openCurve_elbowRow hv j i
  obtain ⟨X, e, he, hnat⟩ := Slices.exists_curveEdges hF θ
  refine ⟨g, hg, fun x hx o hs ht ↦ ?_⟩
  -- the members without critical points and their paths to the slices
  let r : (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌ :=
    ⟨(Slices.elbowRow hv j i).1, h₁⟩
  let r₂ : (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 2 (cellIndex 0 0))) _⦋0⦌ :=
    ⟨(Slices.elbowEnds hv j i g).1, h₂⟩
  have hfold : (Generation.noCriticalSub.toDiagram.map
      (firstIndex 1 (SimplexCategory.δ (1 : Fin 2)) 0)).app (op ⦋0⦌) r =
      (Generation.noCriticalSub.toDiagram.map (labelIndex gammaFold (cellIndex 0 0))).app
        (op ⦋0⦌) r₂ :=
    Subtype.ext (congrArg Subtype.val (map_fold_elbowRow hv j i hg) :)
  -- the curves at the indices of cells
  let c' : ((openFieldBord (Slices.colouredFrameType ℝ)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌ :=
    ((openFieldBord _).map (cellUnread 1 1)).app (op ⦋0⦌) c
  let c₂' : ((openFieldBord (Slices.colouredFrameType ℝ)).obj (DimensionOne.Index.mk 2 0)) _⦋0⦌ :=
    ((openFieldBord _).map (cellUnread 2 0)).app (op ⦋0⦌) c₂
  have hface' : ((openFieldBord _).map
      (Slices.curveArrow (𝟙 _) (SimplexCategory.δ (1 : Fin 2)))).app (op ⦋0⦌) c' =
      ((openFieldBord _).map (Slices.curveArrow gammaFold (𝟙 ⦋0⦌))).app (op ⦋0⦌) c₂' := by
    refine (map_curveArrow_cellUnread c (𝟙 _) _).trans
      (Eq.trans ?_ (map_curveArrow_cellUnread c₂ gammaFold (𝟙 ⦋0⦌)).symm)
    rw [Slices.cellArrow_id_right]
    exact congrArg (((openFieldBord _).map (cellUnread 1 0)).app (op ⦋0⦌)) hface
  let x₁ : LabelBicat hZ twoLabel :=
    ⟨(X.app _).app (op ⦋0⦌)
      (((Slices.curveSlice (Local.Index.mk 2 (cellIndex 0 0))).app (op ⦋0⦌) r₂))⟩
  let E₁ : levelPoint (labelCells Z 1) 1 :=
    (X.app _).app (op ⦋0⦌) ((Slices.curveSlice (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) r)
  have hΓ₁ : (((labelCells Z 1).map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌)).app
        (op ⦋1⦌) (e r) =
      (((cellsMap 1 ((Functor.curry.obj Z).map gammaFold)).app (op ⦋0⦌)).app (op ⦋0⦌)).app
        (op ⦋1⦌) (e r₂) :=
    (hnat (firstIndex 1 (SimplexCategory.δ (1 : Fin 2)) 0) r).trans
      ((congrArg e hfold).trans (hnat (labelIndex gammaFold (cellIndex 0 0)) r₂).symm)
  have hs₁ : startOf E₁ = ((labelMap hZ gammaFold).obj x₁).mark :=
    startOf_of_path (hC := hZ) (e r₂) (he r₂).2 (e r) (he r).2 hΓ₁
  obtain ⟨k₁, k₁'⟩ := IsEvaluation.of_path (hC := hZ) (w := x) (w' := x₁) (u := o)
    (u' := ⟨endOf E₁⟩) (e r₂) ((he r₂).1.trans hx.symm) (he r₂).2 (e r) (he r).1 (he r).2 hΓ₁
    hs ht hs₁ rfl
  obtain ⟨h, h'⟩ := isEvaluation_openCurve hZ hF X f hface' hab (toList_cellUnread c _ hl)
    (toList_cellUnread c₂ _ hl₂)
    (x := x₁) ((congrArg ((X.app _).app (op ⦋0⦌)) hc₂).trans (curveCell_cellUnread c₂ X f).symm)
    (e := E₁) ((curveCell_cellUnread c X f).trans (congrArg ((X.app _).app (op ⦋0⦌)) hc).symm)
    (o := ⟨endOf E₁⟩) hs₁ rfl
  exact ⟨k₁ h, k₁' h'⟩

include hF in
/-- **The rows of the fold are evaluations in both orders**, with pins at their first ends from
two labels. -/
theorem isEvaluation_of_elbowPins {w : LabelBicat hZ twoLabel} {u : LabelBicat hZ oneLabel}
    (f : (labelMap hZ gammaFold).obj w ⟶ u) {ξ : levelPoint (pinned (labelCells Z 2)) 0}
    (hξ : markOf (pinnedMark (labelCells Z 2)) ξ = w.mark)
    (hf : levelMap (SimplexCategory.δ (1 : Fin 2)) f.edge =
      Bridge.mapPoint (pinnedMap (cellsMap 1 ((Functor.curry.obj Z).map gammaFold))) ξ)
    {g : Fin 3 → Option (Fin 2)} (hg : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none])
    (hx : Bridge.mapPoint (pinnedι _) ξ = saddleValue y (Slices.elbowEnds hv j i g))
    (he : Bridge.mapPoint (pinnedι _) f.edge = saddleValue y (Slices.elbowRow hv j i)) :
    IsEvaluation (ownPair w) f ∧ IsEvaluation (ownPair w).swap f := by
  let x : LabelBicat hZ twoLabel := ⟨Bridge.mapPoint (pinnedι _) ξ⟩
  let e := saddleValue y (Slices.elbowRow hv j i)
  have hs : startOf e = ((labelMap hZ gammaFold).obj x).mark := by
    refine (congrArg _ he.symm).trans ((levelMap_mapPoint (pinnedι _) _ f.edge).trans ?_)
    rw [hf]
    exact congrArg (fun k => ((k.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ξ)
      (pinnedMap_comp_pinnedι (cellsMap 1 ((Functor.curry.obj Z).map gammaFold)))
  obtain ⟨k, l, hk, hl, ⟨q⟩⟩ :=
    exists_conj_of_fold_pins f hξ hf (x := x) rfl he (o := ⟨endOf e⟩) hs rfl
  obtain ⟨g', hg', h⟩ := exists_isEvaluation_elbowRow hZ hF y hv j i
  suffices key : IsEvaluation (ownPair x) (valueArr (isSegalSpace_cells_row hZ oneLabel)
        (isSegalSpace_cells_column hZ oneLabel) e hs (rfl : endOf e = _)) ∧
      IsEvaluation (ownPair x).swap (valueArr (isSegalSpace_cells_row hZ oneLabel)
        (isSegalSpace_cells_column hZ oneLabel) e hs rfl) from
    ⟨(IsEvaluation.of_foldIso hk hl q).1 key.1, (IsEvaluation.of_foldIso hk hl q).2 key.2⟩
  by_cases hgg : g = g'
  · subst hgg
    exact h x hx ⟨endOf e⟩ hs rfl
  let x' : LabelBicat hZ twoLabel := (labelMap hZ TensorObj.swapLabel).obj x
  have hx' : x'.mark = saddleValue y (Slices.elbowEnds hv j i g') :=
    (congrArg (Bridge.mapPoint _) hx).trans ((imageAt_saddleValue y _ _).trans
      (congrArg (saddleValue y) (map_label_middleMember _ (by
        rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;>
          first | (exact absurd rfl hgg) | decide))))
  have hfold : (labelMap hZ gammaFold).obj x' = (labelMap hZ gammaFold).obj x :=
    (ownPair x).swap.fold_eq
  obtain ⟨h₀, h₁⟩ := h x' hx' ⟨endOf e⟩ (hs.trans (congrArg MarkedBicat.mark hfold.symm)) rfl
  refine ⟨h₁.congr ?_ rfl rfl, h₀.congr rfl rfl rfl⟩
  exact (labelMap_obj_comp hZ (h := 𝟙 twoLabel) (SegalGamma.hom_ext (by decide +revert))
    x).symm.trans
    (obj_idLabel x)

/-- A row of the column at the cut is the column over its level. -/
theorem rowAt_middleMember {m : ℕ} [NeZero m] {f : Fin 3 → Option (Fin m)} :
    (Generation.saddleSub.toDiagram.map
      (secondIndex m 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌)
        (middleMember hv j (atStart 0) OrderHom.id f) =
      middleMember hv j (atStart 0) (OrderHom.const _ i) f :=
  map_keptMember _ (isStrip_middleLines (fun _ ↦ rfl) (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩)
    (isStrip_middleLines (fun _ ↦ rfl) (sideSign_eq j) fun _ ↦ ⟨rfl, rfl⟩) (𝟙 _) _
    (strandGrid_map _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl) fun _ _ ↦ rfl) id
    fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩

/-- A row of the fold alone is the fold alone on its level. -/
theorem rowAt_elbowMember :
    (Generation.saddleSub.toDiagram.map
      (secondIndex 1 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌) (elbowMember hv j) =
      Slices.elbowRow hv j i :=
  map_keptMember _ (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j)
      fun i ↦ ⟨le_rightLines i, le_rightLines i⟩)
    (isStrip_cutRight (fun _ ↦ rfl) (sideSign_eq j)
      fun i ↦ ⟨le_rightLines i, le_rightLines i⟩) (𝟙 _) _
    (strandGrid_map _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl) fun _ _ ↦ rfl) id
    fun _ _ _ h ↦ ⟨h, (bind_labelFun_id _).symm⟩

include hF in
/-- An edge over the fold, pinned by a column over the two sheets, is an evaluation in both
orders. -/
theorem isEvaluation_of_foldColumn {a b P e : LabelBicat hZ oneLabel} (t : TensorObj hZ a b P)
    (f : P ⟶ e) {c : ((pinned (labelCells Z 2) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hmark : columnMark c = t.pair.mark) {g : Fin 3 → Option (Fin 2)}
    (hg : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none])
    (hc : imageAt (pinnedι _) c = saddleValue y (middleMember hv j (atStart 0) OrderHom.id g))
    (hstart : columnAt 0 f.edge =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (labelImage gammaFold c))
    (himage : Bridge.mapPoint (pinnedι _) f.edge =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (saddleValue y (elbowMember hv j))) :
    IsEvaluation t f ∧ IsEvaluation t.swap f := by
  obtain ⟨w, rfl, rfl, rfl⟩ := t
  have hf : levelMap (SimplexCategory.δ (1 : Fin 2)) f.edge =
      Bridge.mapPoint (pinnedMap (cellsMap 1 ((Functor.curry.obj Z).map gammaFold)))
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) c) := by
    rw [show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) by decide]
    exact hstart.trans (rowAt_imageAt _ _ c)
  exact isEvaluation_of_elbowPins hZ hF y hv j i f ((columnMark_rowAt _ c).trans hmark) hf hg
    ((rowAt_imageAt _ _ c).symm.trans ((congrArg (rowAt _) hc).trans
      ((rowAt_saddleValue y _ _).trans (congrArg (saddleValue y) (rowAt_middleMember hv j i)))))
    (himage.trans ((rowAt_saddleValue y _ _).trans
      (congrArg (saddleValue y) (rowAt_elbowMember hv j i))))

include hF in
/-- **The two elbows of an exchange are evaluations in both orders.** -/
theorem SaddleExchange.isEvaluation_elbows (S : SaddleExchange hZ y hv) :
    (IsEvaluation S.data.left S.data.leftElbow ∧
        IsEvaluation S.data.left.swap S.data.leftElbow) ∧
      (IsEvaluation S.data.right S.data.rightElbow ∧
        IsEvaluation S.data.right.swap S.data.rightElbow) :=
  ⟨isEvaluation_of_foldColumn hZ hF y hv 0 0 S.data.left S.data.leftElbow S.mark_leftPins
      (Or.inl rfl) S.leftPins_eq S.start_leftElbow S.leftElbow_image,
    isEvaluation_of_foldColumn hZ hF y hv 1 0 S.data.right S.data.rightElbow S.mark_rightPins
      (Or.inr rfl) S.rightPins_eq S.start_rightElbow S.rightElbow_image⟩

end Elbows

end CobordismLow.DimensionTwo.DualPart

/-
The squares of the two signs as bent squares with values on their rows, and the cells between them.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowSquare
import Canon.FusionFieldTheory.Proofs.Extension.SignRows

/-!
# The exchange of the saddle passing a cusp, with values

For each sign of the saddle passing a cusp the outer square of the whole member is the saddle on
one pair bent by the elbow of the other, and along the same isomorphisms values on its two rows
which are pastings of values on the short rows are bent values.

## Main results

* `FusionFieldTheory.Extension.edgeOf_of_rows`: the edges of the triangle of a row.
* `FusionFieldTheory.Extension.exists_isos_bendValue_of_folds`: two folded squares of pairs.
* `FusionFieldTheory.Extension.exists_isos_bendValue_first`,
  `exists_isos_bendValue_second`: the outer squares of the signs one and minus one, with values.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Folds

/-- The edges of the triangle of a row of a square of triangles are the rows of its faces. -/
theorem edgeOf_of_rows {W : SimplicialObject (SimplicialObject SSet.{u})}
    (K : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌) :
    (edgeOf W (edgeSource _ K) 0 1 =
        edgeSource _ (squareImage (SimplexCategory.δ (2 : Fin 3)) K) ∧
      edgeOf W (edgeSource _ K) 1 2 =
        edgeSource _ (squareImage (SimplexCategory.δ (0 : Fin 3)) K) ∧
      edgeOf W (edgeSource _ K) 0 2 =
        edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K)) ∧
    edgeOf W (edgeTarget _ K) 0 1 =
        edgeTarget _ (squareImage (SimplexCategory.δ (2 : Fin 3)) K) ∧
      edgeOf W (edgeTarget _ K) 1 2 =
        edgeTarget _ (squareImage (SimplexCategory.δ (0 : Fin 3)) K) ∧
      edgeOf W (edgeTarget _ K) 0 2 =
        edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) := by
  have h : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 3},
      (∀ ω : levelPoint W 2, levelMap θ (triangleOf W ω 0 1 2) = edgeOf W ω i j) →
      ∀ ω : levelPoint W 2, edgeOf W ω i j = levelMap θ ω := fun θ {i j} hθ ω ↦
    (hθ ω).symm.trans (congrArg (levelMap θ) (triangleOf_self ω))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | exact (h _ (fun ω ↦ IsPinned.levelMap_δ_two ω 0 1 2) _).trans
        (edgeSource_squareImage _ K).1.symm
    | exact (h _ (fun ω ↦ IsPinned.levelMap_δ_zero ω (by decide : (0 : Fin 3) ≤ 1) (by decide))
        _).trans (edgeSource_squareImage _ K).1.symm
    | exact (h _ (fun ω ↦ IsPinned.levelMap_δ_one ω (by decide : (0 : Fin 3) ≤ 1) (by decide))
        _).trans (edgeSource_squareImage _ K).1.symm
    | exact (h _ (fun ω ↦ IsPinned.levelMap_δ_two ω 0 1 2) _).trans
        (edgeSource_squareImage _ K).2.symm
    | exact (h _ (fun ω ↦ IsPinned.levelMap_δ_zero ω (by decide : (0 : Fin 3) ≤ 1) (by decide))
        _).trans (edgeSource_squareImage _ K).2.symm
    | exact (h _ (fun ω ↦ IsPinned.levelMap_δ_one ω (by decide : (0 : Fin 3) ≤ 1) (by decide))
        _).trans (edgeSource_squareImage _ K).2.symm

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T o x y a' b' : LabelBicat hC oneLabel} (ue : TensorObj hC e e e)
  (wP : TensorObj hC P z T) (v : TensorObj hC x y T) (w' : TensorObj hC a' b' o)
  (F : ue.pair ⟶ wP.pair) {FT : e ⟶ T}
  (ρ : (labelHom hC gammaFold ue.fold_eq wP.fold_eq).obj F ≅ FT) {fo : e ⟶ o}

/-- **Two folded squares with values.** When the left short square of a square of triangles is the
fold of a square over a pair, idle in the second component, and the right one that of an
invertible square over a pair, the long square is the first component of the left one bent by the
source row of the right one, and along the same isomorphisms the pastings are bent values. -/
theorem exists_isos_bendValue_of_folds
    (K : ((pinned ((C.obj oneLabel).cells 1) _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (KL KR : ((pinned ((C.obj twoLabel).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hL : squareImage (SimplexCategory.δ (2 : Fin 3)) K =
      imageAt (pinnedMap (cellsMap 1 (C.map gammaFold))) KL)
    (hR : squareImage (SimplexCategory.δ (0 : Fin 3)) K =
      imageAt (pinnedMap (cellsMap 1 (C.map gammaFold))) KR)
    {θ θ' : wP.pair ⟶ wP.pair} {k k' : v.pair ⟶ w'.pair} {l l' : T ⟶ o}
    (hθ : edgeSource _ KL = θ.edge) (hθ' : edgeTarget _ KL = θ'.edge)
    (hk : edgeSource _ KR = k.edge) (hk' : edgeTarget _ KR = k'.edge)
    (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l.edge)
    (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l'.edge)
    (hf₀ : edgeOf _ (edgeSource _ K) 0 1 =
      ((labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ).edge)
    (hg₀ : edgeOf _ (edgeSource _ K) 1 2 =
      ((labelHom hC gammaFold v.fold_eq w'.fold_eq).obj k).edge)
    (hl₀ : edgeOf _ (edgeSource _ K) 0 2 = l.edge)
    (hf₁ : edgeOf _ (edgeTarget _ K) 0 1 =
      ((labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ').edge)
    (hg₁ : edgeOf _ (edgeTarget _ K) 1 2 =
      ((labelHom hC gammaFold v.fold_eq w'.fold_eq).obj k').edge)
    (hl₁ : edgeOf _ (edgeTarget _ K) 0 2 = l'.edge)
    (ψ : k ≅ k') (hψ : ψ.hom = (HoPoint.edgeHom (p := k.point) (q := k'.point) KR hk hk' :
      k ⟶ k'))
    [IsIso ((labelHom hC sndLabel wP.snd_eq wP.snd_eq).map
      (HoPoint.edgeHom (p := θ.point) (q := θ'.point) KL hθ hθ' : θ ⟶ θ'))]
    (αp : F ≫ θ ⟶ F) (αp' : F ≫ θ' ⟶ F)
    (hsnd : sndValue ue wP F αp = _ ◁ (labelHom hC sndLabel wP.snd_eq wP.snd_eq).map
      (HoPoint.edgeHom (p := θ.point) (q := θ'.point) KL hθ hθ' : θ ⟶ θ') ≫ sndValue ue wP F αp')
    (q : (labelHom hC sndLabel wP.snd_eq wP.snd_eq).obj θ ≅ 𝟙 z)
    (hq : sndValue ue wP F αp = _ ◁ q.hom ≫ (ρ_ _).hom)
    (A : FT ≫ (labelHom hC gammaFold v.fold_eq w'.fold_eq).obj k ⟶ fo)
    (A' : FT ≫ (labelHom hC gammaFold v.fold_eq w'.fold_eq).obj k' ⟶ fo)
    (hA : A = FT ◁ (labelHom hC gammaFold v.fold_eq w'.fold_eq).map
      (HoPoint.edgeHom (p := k.point) (q := k'.point) KR hk hk' : k ⟶ k') ≫ A')
    {V : FT ≫ l ⟶ fo} (hV : V = FT ◁ (isoOfCell (rowComp hf₀ hg₀ hl₀)).hom ≫ (α_ _ _ _).inv ≫
      foldValue ue wP F ρ αp ▷ _ ≫ A)
    {V' : FT ≫ l' ⟶ fo} (hV' : V' = FT ◁ (isoOfCell (rowComp hf₁ hg₁ hl₁)).hom ≫
      (α_ _ _ _).inv ≫ foldValue ue wP F ρ αp' ▷ _ ≫ A') :
    ∃ (i : l ≅ (TensorObj.bendBefore wP wP
          ((TensorObj.tensor v w').obj ((TensorObj.pairFun v w').obj k))).obj
        ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ))
      (j : l' ≅ (TensorObj.bendBefore wP wP
          ((TensorObj.tensor v w').obj ((TensorObj.pairFun v w').obj k))).obj
        ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ')),
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') =
        i.hom ≫ (TensorObj.bendBefore wP wP
            ((TensorObj.tensor v w').obj ((TensorObj.pairFun v w').obj k))).map
          ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).map
            (HoPoint.edgeHom (p := θ.point) (q := θ'.point) KL hθ hθ' : θ ⟶ θ')) ≫ j.inv ∧
      (boundaryIso ue wP F ρ).hom ▷ l ≫ V = _ ◁ i.hom ≫ bendValue ue wP _ _
        (elbowValue ue wP _ F ρ ((TensorObj.pairIso v w').app k) A) (fstValue ue wP F αp) ∧
      (boundaryIso ue wP F ρ).hom ▷ l' ≫ V' = _ ◁ j.hom ≫ bendValue ue wP _ _
        (elbowValue ue wP _ F ρ ((TensorObj.pairIso v w').app k) A) (fstValue ue wP F αp') := by
  obtain ⟨hs, ht, eR⟩ := labelHom_map_edgeHom gammaFold v.fold_eq w'.fold_eq KR hk hk'
  refine exists_isos_bendValue_of_triangles ue wP _ F ρ K KL hL rfl rfl hθ hθ'
    ((congrArg (edgeSource _) hR).trans hs) ((congrArg (edgeTarget _) hR).trans ht) hl hl' hf₀ hg₀
    hl₀ hf₁ hg₁ hl₁ ((labelHom hC gammaFold v.fold_eq w'.fold_eq).mapIso ψ) ?_ _ αp αp' hsnd q hq
    A A' (hA.trans (by rw [Functor.mapIso_hom, hψ])) hV hV'
  refine ((congrArg (labelHom hC gammaFold v.fold_eq w'.fold_eq).map hψ).trans eR).trans
    (HoPoint.arrow_injective ?_)
  exact ((HoPoint.arrow_edgeHom _ _ _).trans (congrArg HoArrow.ofEdge hR.symm)).trans
    (HoPoint.arrow_edgeHom _ _ _).symm

end Folds

section Signs

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌} {v : Fin 2 → Fin 2 → ℝ}
  {hv : LinearIndependent ℝ v} {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌} {M : LabelBicat hZ threeLabel}
  {e : LabelBicat hZ oneLabel} (ue : TensorObj hZ e e e)

/-- **Sign one with values.** The outer square is the saddle of the last two objects bent by the
elbow of the first two beside the strand of the third, with bent values on its rows. -/
theorem exists_isos_bendValue_first (S : SignSquares y hv 0 cL cR)
    (F : ue.pair ⟶ (outerRightTensor M).swap.pair) {FT : e ⟶ (labelMap hZ foldThree).obj M}
    (ρ : (labelHom hZ gammaFold ue.fold_eq (outerRightTensor M).swap.fold_eq).obj F ≅ FT)
    {fo : e ⟶ (labelMap hZ lastLabel).obj M}
    {θ θ' : (outerRightTensor M).swap.pair ⟶ (outerRightTensor M).swap.pair}
    {k k' : (outerLeftTensor M).pair ⟶ (unitFirst ((labelMap hZ lastLabel).obj M)).pair}
    {l l' : (labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M}
    (hθ : edgeSource _ (labelImage TensorObj.swapLabel S.left) = θ.edge)
    (hθ' : edgeTarget _ (labelImage TensorObj.swapLabel S.left) = θ'.edge)
    (hk : edgeSource _ S.right = k.edge) (hk' : edgeTarget _ S.right = k'.edge)
    (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l.edge)
    (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l'.edge)
    (hf₀ : edgeOf _ (edgeSource _ S.total) 0 1 = ((labelHom hZ gammaFold
      (outerRightTensor M).swap.fold_eq (outerRightTensor M).swap.fold_eq).obj θ).edge)
    (hg₀ : edgeOf _ (edgeSource _ S.total) 1 2 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj k).edge)
    (hl₀ : edgeOf _ (edgeSource _ S.total) 0 2 = l.edge)
    (hf₁ : edgeOf _ (edgeTarget _ S.total) 0 1 = ((labelHom hZ gammaFold
      (outerRightTensor M).swap.fold_eq (outerRightTensor M).swap.fold_eq).obj θ').edge)
    (hg₁ : edgeOf _ (edgeTarget _ S.total) 1 2 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj k').edge)
    (hl₁ : edgeOf _ (edgeTarget _ S.total) 0 2 = l'.edge)
    (αp : F ≫ θ ⟶ F) (αp' : F ≫ θ' ⟶ F)
    (hsnd : sndValue ue (outerRightTensor M).swap F αp = _ ◁ (labelHom hZ sndLabel
      (outerRightTensor M).swap.snd_eq (outerRightTensor M).swap.snd_eq).map
        (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ') ≫
      sndValue ue (outerRightTensor M).swap F αp')
    (q : (labelHom hZ sndLabel (outerRightTensor M).swap.snd_eq
      (outerRightTensor M).swap.snd_eq).obj θ ≅ 𝟙 _)
    (hq : sndValue ue (outerRightTensor M).swap F αp = _ ◁ q.hom ≫ (ρ_ _).hom)
    (A : FT ≫ (labelHom hZ gammaFold (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj k ⟶
      fo)
    (A' : FT ≫ (labelHom hZ gammaFold (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj k' ⟶
      fo)
    (hA : A = FT ◁ (labelHom hZ gammaFold (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).map
      (HoPoint.edgeHom (p := k.point) (q := k'.point) S.right hk hk' : k ⟶ k') ≫ A')
    {V : FT ≫ l ⟶ fo} (hV : V = FT ◁ (isoOfCell (rowComp hf₀ hg₀ hl₀)).hom ≫ (α_ _ _ _).inv ≫
      foldValue ue (outerRightTensor M).swap F ρ αp ▷ _ ≫ A)
    {V' : FT ≫ l' ⟶ fo} (hV' : V' = FT ◁ (isoOfCell (rowComp hf₁ hg₁ hl₁)).hom ≫
      (α_ _ _ _).inv ≫ foldValue ue (outerRightTensor M).swap F ρ αp' ▷ _ ≫ A') :
    ∃ (i : l ≅ (TensorObj.bendBefore (outerRightTensor M).swap (outerRightTensor M).swap
          ((TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj
            ((TensorObj.pairFun _ _).obj k))).obj
        ((labelHom hZ fstLabel (outerRightTensor M).swap.fst_eq
          (outerRightTensor M).swap.fst_eq).obj θ))
      (j : l' ≅ (TensorObj.bendBefore (outerRightTensor M).swap (outerRightTensor M).swap
          ((TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj
            ((TensorObj.pairFun _ _).obj k))).obj
        ((labelHom hZ fstLabel (outerRightTensor M).swap.fst_eq
          (outerRightTensor M).swap.fst_eq).obj θ')),
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') =
        i.hom ≫ (TensorObj.bendBefore (outerRightTensor M).swap (outerRightTensor M).swap
          ((TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj
            ((TensorObj.pairFun _ _).obj k))).map
          ((labelHom hZ fstLabel (outerRightTensor M).swap.fst_eq
            (outerRightTensor M).swap.fst_eq).map
            (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ')) ≫ j.inv ∧
      (boundaryIso ue (outerRightTensor M).swap F ρ).hom ▷ l ≫ V =
        _ ◁ i.hom ≫ bendValue ue (outerRightTensor M).swap _ _
          (elbowValue ue _ _ F ρ ((TensorObj.pairIso (outerLeftTensor M) (unitFirst _)).app k) A)
          (fstValue ue _ F αp) ∧
      (boundaryIso ue (outerRightTensor M).swap F ρ).hom ▷ l' ≫ V' =
        _ ◁ j.hom ≫ bendValue ue (outerRightTensor M).swap _ _
          (elbowValue ue _ _ F ρ ((TensorObj.pairIso (outerLeftTensor M) (unitFirst _)).app k) A)
          (fstValue ue _ F αp') := by
  have hu := S.exists_π₀_mk_right.choose_spec
  have ht := (S.exists_π₀_mk_left_sheet fstLabel (by decide)).choose_spec
  have := isIso_edgeHom_of_π₀_mk_eq_σ (isSegalSpace_cells_row hZ twoLabel)
    (isSegalSpace_cells_column hZ twoLabel) S.right (p := k.point) (q := k'.point) hk hk' hu
  let ψ : k ≅ k' := isoOfCell (@asIso _ _ _ _ _ this)
  have := isIso_labelHom_map_edgeHom sndLabel (outerRightTensor M).swap.snd_eq
    (outerRightTensor M).swap.snd_eq _ hθ hθ' ((congrArg SSet.π₀.mk (congrArg (imageAt _)
      (labelImage_labelImage (φ := TensorObj.swapLabel) (ψ := sndLabel) (χ := fstLabel)
        (SegalGamma.hom_ext (by decide +revert)) S.left))).trans ht)
  have hL := S.face_left.trans (labelImage_labelImage (φ := TensorObj.swapLabel)
    (ψ := gammaFold) (χ := gammaFold) (SegalGamma.hom_ext (by decide +revert)) S.left).symm
  exact exists_isos_bendValue_of_folds (C := Functor.curry.obj Z) (hC := hZ) ue
    (outerRightTensor M).swap (outerLeftTensor M) (unitFirst _) F ρ S.total
    (labelImage TensorObj.swapLabel S.left) S.right hL
    S.face_right hθ hθ' hk hk' hl hl' hf₀ hg₀ hl₀ hf₁ hg₁ hl₁ ψ rfl αp αp' hsnd q hq A A' hA hV hV'

/-- **Sign minus one with values.** The outer square is the saddle of the first two objects bent
by the strand of the first beside the elbow of the last two, with bent values on its rows. -/
theorem exists_isos_bendValue_second (S : SignSquares y hv 1 cL cR)
    (F : ue.pair ⟶ (outerLeftTensor M).pair) {FT : e ⟶ (labelMap hZ foldThree).obj M}
    (ρ : (labelHom hZ gammaFold ue.fold_eq (outerLeftTensor M).fold_eq).obj F ≅ FT)
    {fo : e ⟶ (labelMap hZ lastLabel).obj M}
    {θ θ' : (outerLeftTensor M).pair ⟶ (outerLeftTensor M).pair}
    {k k' : (outerRightTensor M).pair ⟶ (unitLast ((labelMap hZ lastLabel).obj M)).pair}
    {l l' : (labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M}
    (hθ : edgeSource _ S.left = θ.edge) (hθ' : edgeTarget _ S.left = θ'.edge)
    (hk : edgeSource _ S.right = k.edge) (hk' : edgeTarget _ S.right = k'.edge)
    (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l.edge)
    (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l'.edge)
    (hf₀ : edgeOf _ (edgeSource _ S.total) 0 1 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (outerLeftTensor M).fold_eq).obj θ).edge)
    (hg₀ : edgeOf _ (edgeSource _ S.total) 1 2 = ((labelHom hZ gammaFold
      (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj k).edge)
    (hl₀ : edgeOf _ (edgeSource _ S.total) 0 2 = l.edge)
    (hf₁ : edgeOf _ (edgeTarget _ S.total) 0 1 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (outerLeftTensor M).fold_eq).obj θ').edge)
    (hg₁ : edgeOf _ (edgeTarget _ S.total) 1 2 = ((labelHom hZ gammaFold
      (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj k').edge)
    (hl₁ : edgeOf _ (edgeTarget _ S.total) 0 2 = l'.edge)
    (αp : F ≫ θ ⟶ F) (αp' : F ≫ θ' ⟶ F)
    (hsnd : sndValue ue (outerLeftTensor M) F αp = _ ◁ (labelHom hZ sndLabel
      (outerLeftTensor M).snd_eq (outerLeftTensor M).snd_eq).map
        (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ') ≫
      sndValue ue (outerLeftTensor M) F αp')
    (q : (labelHom hZ sndLabel (outerLeftTensor M).snd_eq (outerLeftTensor M).snd_eq).obj θ ≅ 𝟙 _)
    (hq : sndValue ue (outerLeftTensor M) F αp = _ ◁ q.hom ≫ (ρ_ _).hom)
    (A : FT ≫ (labelHom hZ gammaFold (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj k ⟶
      fo)
    (A' : FT ≫ (labelHom hZ gammaFold (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj k' ⟶
      fo)
    (hA : A = FT ◁ (labelHom hZ gammaFold (outerRightTensor M).fold_eq (unitLast _).fold_eq).map
      (HoPoint.edgeHom (p := k.point) (q := k'.point) S.right hk hk' : k ⟶ k') ≫ A')
    {V : FT ≫ l ⟶ fo} (hV : V = FT ◁ (isoOfCell (rowComp hf₀ hg₀ hl₀)).hom ≫ (α_ _ _ _).inv ≫
      foldValue ue (outerLeftTensor M) F ρ αp ▷ _ ≫ A)
    {V' : FT ≫ l' ⟶ fo} (hV' : V' = FT ◁ (isoOfCell (rowComp hf₁ hg₁ hl₁)).hom ≫
      (α_ _ _ _).inv ≫ foldValue ue (outerLeftTensor M) F ρ αp' ▷ _ ≫ A') :
    ∃ (i : l ≅ (TensorObj.bendBefore (outerLeftTensor M) (outerLeftTensor M)
          ((TensorObj.tensor (outerRightTensor M) (unitLast _)).obj
            ((TensorObj.pairFun _ _).obj k))).obj
        ((labelHom hZ fstLabel (outerLeftTensor M).fst_eq (outerLeftTensor M).fst_eq).obj θ))
      (j : l' ≅ (TensorObj.bendBefore (outerLeftTensor M) (outerLeftTensor M)
          ((TensorObj.tensor (outerRightTensor M) (unitLast _)).obj
            ((TensorObj.pairFun _ _).obj k))).obj
        ((labelHom hZ fstLabel (outerLeftTensor M).fst_eq (outerLeftTensor M).fst_eq).obj θ')),
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') =
        i.hom ≫ (TensorObj.bendBefore (outerLeftTensor M) (outerLeftTensor M)
          ((TensorObj.tensor (outerRightTensor M) (unitLast _)).obj
            ((TensorObj.pairFun _ _).obj k))).map
          ((labelHom hZ fstLabel (outerLeftTensor M).fst_eq (outerLeftTensor M).fst_eq).map
            (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ')) ≫ j.inv ∧
      (boundaryIso ue (outerLeftTensor M) F ρ).hom ▷ l ≫ V =
        _ ◁ i.hom ≫ bendValue ue (outerLeftTensor M) _ _
          (elbowValue ue _ _ F ρ ((TensorObj.pairIso (outerRightTensor M) (unitLast _)).app k) A)
          (fstValue ue _ F αp) ∧
      (boundaryIso ue (outerLeftTensor M) F ρ).hom ▷ l' ≫ V' =
        _ ◁ j.hom ≫ bendValue ue (outerLeftTensor M) _ _
          (elbowValue ue _ _ F ρ ((TensorObj.pairIso (outerRightTensor M) (unitLast _)).app k) A)
          (fstValue ue _ F αp') := by
  have hu := S.exists_π₀_mk_right.choose_spec
  have ht := (S.exists_π₀_mk_left_sheet sndLabel (by decide)).choose_spec
  have := isIso_edgeHom_of_π₀_mk_eq_σ (isSegalSpace_cells_row hZ twoLabel)
    (isSegalSpace_cells_column hZ twoLabel) S.right (p := k.point) (q := k'.point) hk hk' hu
  let ψ : k ≅ k' := isoOfCell (@asIso _ _ _ _ _ this)
  have := isIso_labelHom_map_edgeHom sndLabel (outerLeftTensor M).snd_eq
    (outerLeftTensor M).snd_eq _ hθ hθ' ht
  exact exists_isos_bendValue_of_folds (C := Functor.curry.obj Z) (hC := hZ) ue
    (outerLeftTensor M) (outerRightTensor M) (unitLast _) F ρ S.total S.left S.right S.face_left
    S.face_right hθ hθ' hk hk' hl hl' hf₀ hg₀ hl₀ hf₁ hg₁ hl₁ ψ rfl αp αp' hsnd q hq A A' hA hV hV'

end Signs

end FusionFieldTheory.Extension

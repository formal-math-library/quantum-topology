/-
The saddles of the two signs have two different arrows between their values together.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeGood
import Canon.FusionFieldTheory.Proofs.Extension.ClosingCells
import Canon.FusionFieldTheory.Proofs.Extension.SignExchange

/-!
# The saddles of the two signs

Let a saddle pass a cusp. For either sign the outer square is the saddle on one pair bent by the
elbow of the other, with bent values on its rows. If cells of the rows carry the one outer square
and its values to the other, and closing by either elbow keeps two different arrows, then the
values on the rows of the saddle of sign one have two different arrows between them exactly when
those of sign minus one have. The values of sign minus one may be read at other boundaries, moved
to those of sign one by invertible cells.

## Main results

* `FusionFieldTheory.Extension.foldValue_trans`, `elbowValue_trans`, `bendValue_comp`,
  `pasting_foldValue_trans`: values read at moved boundaries.
* `FusionFieldTheory.Extension.hasTwoCells_bendValue_trans_iff`: moving keeps two different
  arrows.
* `FusionFieldTheory.Extension.hasTwoCells_saddles_iff`: **the saddle relation**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe u

section Moved

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) (wP : TensorObj hC P z T)
  (F : ue.pair ⟶ wP.pair) {FT FT' : e ⟶ T}
  (ρ : (labelHom hC gammaFold ue.fold_eq wP.fold_eq).obj F ≅ FT) (w : FT ≅ FT') {fo fo' : e ⟶ o}

/-- The fold of a triangle read at a moved boundary. -/
theorem foldValue_trans {θ : wP.pair ⟶ wP.pair} (αp : F ≫ θ ⟶ F) :
    foldValue ue wP F (ρ ≪≫ w) αp = w.inv ▷ _ ≫ foldValue ue wP F ρ αp ≫ w.hom := by
  simp [foldValue]

/-- The value of the elbow read at moved boundaries. -/
theorem elbowValue_trans (R : T ⟶ o) {g : T ⟶ o} (πg : R ≅ g) (A : FT ≫ g ⟶ fo) (x : fo ⟶ fo') :
    elbowValue ue wP R F (ρ ≪≫ w) πg (w.inv ▷ g ≫ A ≫ x) = elbowValue ue wP R F ρ πg A ≫ x := by
  have h : (boundaryIso ue wP F (ρ ≪≫ w)).hom ▷ R =
      (boundaryIso ue wP F ρ).hom ▷ R ≫ w.hom ▷ R := by
    rw [← Bicategory.comp_whiskerRight]
    simp [boundaryIso]
  change (boundaryIso ue wP F (ρ ≪≫ w)).hom ▷ R ≫ FT' ◁ πg.hom ≫ w.inv ▷ g ≫ A ≫ x =
    ((boundaryIso ue wP F ρ).hom ▷ R ≫ FT ◁ πg.hom ≫ A) ≫ x
  refine (congrArg (· ≫ FT' ◁ πg.hom ≫ w.inv ▷ g ≫ A ≫ x) h).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg ((boundaryIso ue wP F ρ).hom ▷ R ≫ ·) ?_
  simp [Bicategory.whisker_exchange_assoc]

/-- The value on a bent 1-morphism follows the moves of the value of the elbow. -/
theorem bendValue_comp {R : T ⟶ o} {fz : e ⟶ z} (fP : e ⟶ P)
    (α : (sideBend ue wP R fz).obj fP ⟶ fo) (x : fo ⟶ fo') {θ : P ⟶ P} (Y : fP ≫ θ ⟶ fP) :
    bendValue ue wP R fP (α ≫ x) Y = bendValue ue wP R fP α Y ≫ x := by
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- A pasting of values on short rows, read at moved boundaries. -/
theorem pasting_foldValue_trans {θ : wP.pair ⟶ wP.pair} (αp : F ≫ θ ⟶ F) {g l : T ⟶ o}
    (β : l ≅ (labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ ≫ g) (B : FT ≫ g ⟶ fo)
    (x : fo ⟶ fo') {V : FT ≫ l ⟶ fo}
    (hV : V = FT ◁ β.hom ≫ (α_ _ _ _).inv ≫ foldValue ue wP F ρ αp ▷ g ≫ B) :
    w.inv ▷ l ≫ V ≫ x = FT' ◁ β.hom ≫ (α_ _ _ _).inv ≫
      foldValue ue wP F (ρ ≪≫ w) αp ▷ g ≫ (w.inv ▷ g ≫ B ≫ x) := by
  subst hV
  simp only [foldValue_trans, Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc]
  simp

/-- A value natural in a cell, read at moved boundaries. -/
theorem whiskerLeft_trans {g g' : T ⟶ o} (η : g ⟶ g') {B : FT ≫ g ⟶ fo} {B' : FT ≫ g' ⟶ fo}
    (x : fo ⟶ fo') (hB : B = FT ◁ η ≫ B') :
    w.inv ▷ g ≫ B ≫ x = FT' ◁ η ≫ w.inv ▷ g' ≫ B' ≫ x := by
  subst hB
  simp [Bicategory.whisker_exchange_assoc]

variable {AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C)

/-- Moving the boundaries of the elbow keeps two different arrows between bent values. -/
theorem hasTwoCells_bendValue_trans_iff (R : T ⟶ o) {g : T ⟶ o} (πg : R ≅ g) (A : FT ≫ g ⟶ fo)
    (x : fo ≅ fo') {θ : P ⟶ P}
    (Y Y' : ((TensorObj.pairFun ue wP).obj F).1 ≫ θ ⟶ ((TensorObj.pairFun ue wP).obj F).1) :
    HasTwoCells hA hs ht
        (bendValue ue wP R _
          (elbowValue ue wP R F (ρ ≪≫ w) πg (w.inv ▷ g ≫ A ≫ x.hom)) Y)
        (bendValue ue wP R _
          (elbowValue ue wP R F (ρ ≪≫ w) πg (w.inv ▷ g ≫ A ≫ x.hom)) Y') ↔
      HasTwoCells hA hs ht (bendValue ue wP R _ (elbowValue ue wP R F ρ πg A) Y)
        (bendValue ue wP R _ (elbowValue ue wP R F ρ πg A) Y') := by
  rw [elbowValue_trans, bendValue_comp, bendValue_comp]
  simpa using hasTwoCells_conj_iff hs ht (Iso.refl _) x _ _

end Moved

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {ι : Functor.curry.obj Z ⟶ AR} {src tgt : AR ⟶ Functor.curry.obj Z}
  (hs : ι ≫ src = 𝟙 _) (ht : ι ≫ tgt = 𝟙 _)
  {y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌} {v : Fin 2 → Fin 2 → ℝ}
  {hv : LinearIndependent ℝ v} {cL₀ cL₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {cR₀ cR₁ : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌} {M : LabelBicat hZ threeLabel}
  {e : LabelBicat hZ oneLabel} (ue : TensorObj hZ e e e)

set_option maxHeartbeats 800000 in
/-- **The saddle relation.** Through the outer squares of the two signs, two different arrows pass
between the saddle of the last two objects and that of the first two. -/
theorem hasTwoCells_saddles_iff (S₀ : SignSquares y hv 0 cL₀ cR₀) (S₁ : SignSquares y hv 1 cL₁ cR₁)
    (F : ue.pair ⟶ (outerRightTensor M).swap.pair) {FT : e ⟶ (labelMap hZ foldThree).obj M}
    (ρ : (labelHom hZ gammaFold ue.fold_eq (outerRightTensor M).swap.fold_eq).obj F ≅ FT)
    {fo : e ⟶ (labelMap hZ lastLabel).obj M}
    {θ θ' : (outerRightTensor M).swap.pair ⟶ (outerRightTensor M).swap.pair}
    {k k' : (outerLeftTensor M).pair ⟶ (unitFirst ((labelMap hZ lastLabel).obj M)).pair}
    {l l' : (labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M}
    (hθ : edgeSource _ (labelImage TensorObj.swapLabel S₀.left) = θ.edge)
    (hθ' : edgeTarget _ (labelImage TensorObj.swapLabel S₀.left) = θ'.edge)
    (hk : edgeSource _ S₀.right = k.edge) (hk' : edgeTarget _ S₀.right = k'.edge)
    (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S₀.total) = l.edge)
    (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S₀.total) = l'.edge)
    (hf₀ : edgeOf _ (edgeSource _ S₀.total) 0 1 = ((labelHom hZ gammaFold
      (outerRightTensor M).swap.fold_eq (outerRightTensor M).swap.fold_eq).obj θ).edge)
    (hg₀ : edgeOf _ (edgeSource _ S₀.total) 1 2 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj k).edge)
    (hl₀ : edgeOf _ (edgeSource _ S₀.total) 0 2 = l.edge)
    (hf₁ : edgeOf _ (edgeTarget _ S₀.total) 0 1 = ((labelHom hZ gammaFold
      (outerRightTensor M).swap.fold_eq (outerRightTensor M).swap.fold_eq).obj θ').edge)
    (hg₁ : edgeOf _ (edgeTarget _ S₀.total) 1 2 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj k').edge)
    (hl₁ : edgeOf _ (edgeTarget _ S₀.total) 0 2 = l'.edge)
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
    (A' : FT ≫ (labelHom hZ gammaFold (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj
      k' ⟶ fo)
    (hA₀ : A = FT ◁
      (labelHom hZ gammaFold (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).map
      (HoPoint.edgeHom (p := k.point) (q := k'.point) S₀.right hk hk' : k ⟶ k') ≫ A')
    {V : FT ≫ l ⟶ fo} (hV : V = FT ◁ (isoOfCell (rowComp hf₀ hg₀ hl₀)).hom ≫
      (α_ _ _ _).inv ≫
      foldValue ue (outerRightTensor M).swap F ρ αp ▷ _ ≫ A)
    {V' : FT ≫ l' ⟶ fo} (hV' : V' = FT ◁ (isoOfCell (rowComp hf₁ hg₁ hl₁)).hom ≫
      (α_ _ _ _).inv ≫ foldValue ue (outerRightTensor M).swap F ρ αp' ▷ _ ≫ A')
    {FT₁ : e ⟶ (labelMap hZ foldThree).obj M} {fo₁ : e ⟶ (labelMap hZ lastLabel).obj M}
    (wa : FT ≅ FT₁) (wb : fo ≅ fo₁) (G : ue.pair ⟶ (outerLeftTensor M).pair)
    (ρG : (labelHom hZ gammaFold ue.fold_eq (outerLeftTensor M).fold_eq).obj G ≅ FT₁)
    {χ χ' : (outerLeftTensor M).pair ⟶ (outerLeftTensor M).pair}
    {n n' : (outerRightTensor M).pair ⟶ (unitLast ((labelMap hZ lastLabel).obj M)).pair}
    {m m' : (labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M}
    (hχ : edgeSource _ S₁.left = χ.edge) (hχ' : edgeTarget _ S₁.left = χ'.edge)
    (hn : edgeSource _ S₁.right = n.edge) (hn' : edgeTarget _ S₁.right = n'.edge)
    (hm : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S₁.total) = m.edge)
    (hm' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S₁.total) = m'.edge)
    (hχ₀ : edgeOf _ (edgeSource _ S₁.total) 0 1 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (outerLeftTensor M).fold_eq).obj χ).edge)
    (hn₀ : edgeOf _ (edgeSource _ S₁.total) 1 2 = ((labelHom hZ gammaFold
      (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj n).edge)
    (hm₀ : edgeOf _ (edgeSource _ S₁.total) 0 2 = m.edge)
    (hχ₁ : edgeOf _ (edgeTarget _ S₁.total) 0 1 = ((labelHom hZ gammaFold
      (outerLeftTensor M).fold_eq (outerLeftTensor M).fold_eq).obj χ').edge)
    (hn₁ : edgeOf _ (edgeTarget _ S₁.total) 1 2 = ((labelHom hZ gammaFold
      (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj n').edge)
    (hm₁ : edgeOf _ (edgeTarget _ S₁.total) 0 2 = m'.edge)
    (βp : G ≫ χ ⟶ G) (βp' : G ≫ χ' ⟶ G)
    (hsndG : sndValue ue (outerLeftTensor M) G βp = _ ◁ (labelHom hZ sndLabel
      (outerLeftTensor M).snd_eq (outerLeftTensor M).snd_eq).map
        (HoPoint.edgeHom (p := χ.point) (q := χ'.point) _ hχ hχ' : χ ⟶ χ') ≫
      sndValue ue (outerLeftTensor M) G βp')
    (r : (labelHom hZ sndLabel (outerLeftTensor M).snd_eq (outerLeftTensor M).snd_eq).obj χ ≅
      𝟙 _)
    (hr : sndValue ue (outerLeftTensor M) G βp = _ ◁ r.hom ≫ (ρ_ _).hom)
    (B : FT₁ ≫ (labelHom hZ gammaFold (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj n ⟶
      fo₁)
    (B' : FT₁ ≫ (labelHom hZ gammaFold (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj
      n' ⟶ fo₁)
    (hB : B = FT₁ ◁ (labelHom hZ gammaFold (outerRightTensor M).fold_eq (unitLast _).fold_eq).map
      (HoPoint.edgeHom (p := n.point) (q := n'.point) S₁.right hn hn' : n ⟶ n') ≫ B')
    {W : FT₁ ≫ m ⟶ fo₁} (hW : W = FT₁ ◁ (isoOfCell (rowComp hχ₀ hn₀ hm₀)).hom ≫
      (α_ _ _ _).inv ≫
      foldValue ue (outerLeftTensor M) G ρG βp ▷ _ ≫ B)
    {W' : FT₁ ≫ m' ⟶ fo₁} (hW' : W' = FT₁ ◁ (isoOfCell (rowComp hχ₁ hn₁ hm₁)).hom ≫
      (α_ _ _ _).inv ≫ foldValue ue (outerLeftTensor M) G ρG βp' ▷ _ ≫ B')
    (a : m ≅ l) (b : m' ≅ l')
    (hab : (HoPoint.edgeHom (p := m.point) (q := m'.point) _ hm hm' : m ⟶ m') ≫ b.hom =
      a.hom ≫ (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l'))
    (ha : wa.hom ▷ m ≫ W = (FT ◁ a.hom ≫ V) ≫ wb.hom)
    (hb : wa.hom ▷ m' ≫ W' = (FT ◁ b.hom ≫ V') ≫ wb.hom)
    (hS : ∀ Y Y' : ((TensorObj.pairFun ue (outerRightTensor M).swap).obj F).1 ≫
        (labelHom hZ fstLabel (outerRightTensor M).swap.fst_eq
          (outerRightTensor M).swap.fst_eq).obj θ ⟶
          ((TensorObj.pairFun ue (outerRightTensor M).swap).obj F).1,
      HasTwoCells hA hs ht
          (bendValue ue (outerRightTensor M).swap _ _ (elbowValue ue _ _ F ρ
            ((TensorObj.pairIso (outerLeftTensor M) (unitFirst _)).app k) A) Y)
          (bendValue ue (outerRightTensor M).swap _ _ (elbowValue ue _ _ F ρ
            ((TensorObj.pairIso (outerLeftTensor M) (unitFirst _)).app k) A) Y') ↔
        HasTwoCells hA hs ht Y Y')
    (hS₁ : ∀ Y Y' : ((TensorObj.pairFun ue (outerLeftTensor M)).obj G).1 ≫
        (labelHom hZ fstLabel (outerLeftTensor M).fst_eq (outerLeftTensor M).fst_eq).obj χ ⟶
          ((TensorObj.pairFun ue (outerLeftTensor M)).obj G).1,
      HasTwoCells hA hs ht
          (bendValue ue (outerLeftTensor M) _ _ (elbowValue ue _ _ G ρG
            ((TensorObj.pairIso (outerRightTensor M) (unitLast _)).app n) B) Y)
          (bendValue ue (outerLeftTensor M) _ _ (elbowValue ue _ _ G ρG
            ((TensorObj.pairIso (outerRightTensor M) (unitLast _)).app n) B) Y') ↔
        HasTwoCells hA hs ht Y Y') :
    HasTwoCells hA hs ht (fstValue ue _ F αp)
        (_ ◁ (labelHom hZ fstLabel (outerRightTensor M).swap.fst_eq
            (outerRightTensor M).swap.fst_eq).map
          (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ') ≫
          fstValue ue _ F αp') ↔
      HasTwoCells hA hs ht (fstValue ue _ G βp)
        (_ ◁ (labelHom hZ fstLabel (outerLeftTensor M).fst_eq (outerLeftTensor M).fst_eq).map
          (HoPoint.edgeHom (p := χ.point) (q := χ'.point) _ hχ hχ' : χ ⟶ χ') ≫
          fstValue ue _ G βp') := by
  obtain ⟨i, j, hK, h₀, h₀'⟩ := exists_isos_bendValue_first (hZ := hZ) (M := M) (e := e) ue S₀
    F ρ hθ hθ' hk hk' hl hl' hf₀ hg₀ hl₀ hf₁ hg₁ hl₁ αp αp' hsnd q hq A A' hA₀ hV hV'
  obtain ⟨i', j', hL, h₁, h₁'⟩ := exists_isos_bendValue_second (hZ := hZ) (M := M) (e := e) ue S₁
    G (ρG ≪≫ wa.symm) hχ hχ' hn hn' hm hm' hχ₀ hn₀ hm₀ hχ₁ hn₁ hm₁ βp βp' hsndG r hr
    (wa.symm.inv ▷ _ ≫ B ≫ wb.inv) (wa.symm.inv ▷ _ ≫ B' ≫ wb.inv)
    (whiskerLeft_trans wa.symm _ wb.inv hB)
    (pasting_foldValue_trans ue _ G ρG wa.symm βp _ B wb.inv hW)
    (pasting_foldValue_trans ue _ G ρG wa.symm βp' _ B' wb.inv hW')
  obtain ⟨σ, τ, hu, h, h'⟩ := exists_exchange_of_rows _ _ i j hK i' j' hL h₁ h₁' h₀ h₀' a b hab
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ wb.inv) ha).trans
      (wb.comp_inv_eq.2 rfl)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ wb.inv) hb).trans
      (wb.comp_inv_eq.2 rfl)))
  refine hasTwoCells_exchange_iff hs ht ue (outerLeftTensor M) ue (outerRightTensor M).swap _ _ _ _
    _ _ _ _ _ σ τ hu _ _ _ _ h h' (fun Y Y' ↦ ?_) hS
  exact (hasTwoCells_bendValue_trans_iff ue _ G ρG wa.symm hs ht _ _ B wb.symm Y Y').trans
    (hS₁ Y Y')

end FusionFieldTheory.Extension

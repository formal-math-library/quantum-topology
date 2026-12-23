/-
The multiplication of the monad of a strict adjunction read in the homotopy bicategory.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LegReading
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictImage

/-!
# The multiplication of a strict adjunction

The word of two letters goes to the letter by the left adjoint whiskering the counit followed by
the right adjoint. Its cell has all objects at the source of the left adjoint, so it is the same
for two adjunctions with one monad.

## Main definitions

* `HigherFusion.AdjunctionCells.doubleLetter`, `HigherFusion.AdjunctionCells.multiplication`
* `HigherFusion.SplitColimits.multiplicationHom`

## Main results

* `HigherFusion.SplitColimits.exists_multiplication_reading`
* `HigherFusion.SplitColimits.multiplicationHom_eq`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

namespace HigherFusion

namespace FreeAdjunctionCell

/-- A cell of the walking adjunction with all objects `1`, as a cell of the monad. -/
def toMonad {a b : ℕ} (w : FreeAdjunctionCell a b) (h : ∀ i, w.obj i = 1) :
    MonadModulesCell a b where
  obj := w.obj
  obj_monotone i j _ := (h i).le.trans (h j).ge
  len := w.len
  map := w.map
  len_add r i j k hij hjk := by rw [w.len_add]; simp [h]
  map_refl := w.map_refl
  map_trans := w.map_trans
  map_fst := w.map_fst
  map_snd r s hrs i j k hij hjk x y e := by
    have := w.map_snd r s hrs i j k hij hjk x y (by simpa [h] using e)
    simpa [h] using this
  first_pos r i j hij hi := absurd ((h i).symm.trans hi) (by decide)
  map_first r s hrs i j hij x hi := absurd ((h i).symm.trans hi) (by decide)
  last_pos r i j hij _ hj := absurd ((h j).symm.trans hj) (by decide)
  map_last r s hrs i j hij x _ hj := absurd ((h j).symm.trans hj) (by decide)
  two_le r i j hij hi := absurd ((h i).symm.trans hi) (by decide)
  len_idle r i j hij hi := absurd (h i) hi

/-- Maps out of the walking adjunction with one monad agree at the cells with all objects `1`. -/
theorem app_eq_of_monad_eq {X : NUpleSimplicialSpace.{0} 3} {a a' : adjunctionShape ⟶ X}
    (ha : monadToAdjunction ≫ a = monadToAdjunction ≫ a') {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (w : adjunctionCells.obj K) (h : ∀ i, w.obj i = 1) :
    (a.app K).app (op ⦋0⦌) w = (a'.app K).app (op ⦋0⦌) w := by
  have e : (monadToAdjunction.app K).app (op ⦋0⦌)
      (⟨toMonad w h, fun i => h i⟩ : (moduleCells {1}).obj K) = w :=
    ext_of_val rfl rfl fun _ _ _ _ _ _ _ _ e => by cases Fin.ext e; rfl
  rw [← e]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app ha K) (op ⦋0⦌)) _

end FreeAdjunctionCell

namespace AdjunctionCells

/-- The left adjoint, followed by the counit and the right adjoint. -/
def leftCounitRight : FreeAdjunctionCell 2 1 :=
  FreeAdjunctionCell.shifted ![1, 2, 1]
    ![![![0, 1, 2], ![0, 1, 2], ![0, 0, 0]], ![![0, 1, 1], ![0, 1, 1], ![0, 0, 0]]]
    (fun _ _ _ _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The word of two letters. -/
def doubleLetter : (adjunctionShape.homSpace one one).Obj :=
  arrow (segCell 0 4 (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem homCell_doubleLetter :
    homCell (K := op (zeroIndex 2)) doubleLetter = segCell 0 4 (by decide) :=
  homCell_arrow _ _ _

/-- The multiplication of the monad. -/
def multiplication :
    ((adjunctionShape.homSpace one one).homSpace doubleLetter letter).Obj :=
  twoArrow (stepCell leftCounitRight 0 2 (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_doubleLetter]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_letter]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem twoCell_multiplication :
    twoCell multiplication = stepCell leftCounitRight 0 2 (by decide) :=
  twoCell_twoArrow _ _ _ _ _

/-- The witness of the left adjoint and the word from it to the letter. -/
theorem exists_witness_leftRightWord :
    ∃ t : (adjunctionShape.compSpace one two one).Obj,
      witnessCell (K := op (zeroIndex 2)) t = triCell 0 1 4 (by decide) (by decide) ∧
      objMap (adjunctionShape.compFirst one two one) t = left ∧
      objMap (adjunctionShape.compSecond one two one) t = rightWord ∧
      objMap (adjunctionShape.compComposite one two one) t = doubleLetter := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_rightWord])
  all_goals (try rw [homCell_doubleLetter])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The left adjoint whiskering the counit followed by the right adjoint is the multiplication. -/
theorem exists_multiplication_arrow {t t' : (adjunctionShape.compSpace one two one).Obj}
    (ht : witnessCell (K := op (zeroIndex 2)) t = triCell 0 1 4 (by decide) (by decide))
    (ht' : witnessCell (K := op (zeroIndex 2)) t' = triCell 0 1 2 (by decide) (by decide))
    (ha : objMap (adjunctionShape.compFirst one two one) t = left)
    (ha' : objMap (adjunctionShape.compFirst one two one) t' = left)
    (hb : objMap (adjunctionShape.compSecond one two one) t = rightWord)
    (hb' : objMap (adjunctionShape.compSecond one two one) t' = right)
    (hd : objMap (adjunctionShape.compComposite one two one) t = doubleLetter)
    (hd' : objMap (adjunctionShape.compComposite one two one) t' = letter) :
    ∃ v : ((adjunctionShape.compSpace one two one).homSpace t t').Obj,
      objMap (homSpaceMapOfEq (adjunctionShape.compFirst one two one) ha ha') v =
        (adjunctionShape.homSpace one two).idHom left ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compSecond one two one) hb hb') v = rightCounit ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compComposite one two one) hd hd') v =
        multiplication :=
  exists_witnessArrow
    (leftCounitRight :
      (((adjunctionShape.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ht]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ht']; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    ha ha' hb hb' hd hd'
    (by
      rw [twoCell_idHom, homCell_left]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_rightCounit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_multiplication]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

end AdjunctionCells

namespace SplitColimits

open AdjunctionCells (one two segCell triCell doubleLetter multiplication)

/-- The image of an arrow between witnesses whose first side is an identity. -/
theorem exists_whiskerArrow_image {n : ℕ} {S X : NUpleSimplicialSpace.{0} (n + 3)} (f : S ⟶ X)
    {o p i : S.Obj} {t t' : (S.compSpace o p i).Obj} {A : (S.homSpace o p).Obj}
    {B B' : (S.homSpace p i).Obj} {D D' : (S.homSpace o i).Obj}
    (ha : objMap (S.compFirst o p i) t = A) (ha' : objMap (S.compFirst o p i) t' = A)
    (hb : objMap (S.compSecond o p i) t = B) (hb' : objMap (S.compSecond o p i) t' = B')
    (hd : objMap (S.compComposite o p i) t = D) (hd' : objMap (S.compComposite o p i) t' = D')
    {t₁ t₁' : (X.compSpace (objMap f o) (objMap f p) (objMap f i)).Obj}
    (ht : objMap (compSpaceMap f o p i) t = t₁) (ht' : objMap (compSpaceMap f o p i) t' = t₁')
    {A₁ : (X.homSpace (objMap f o) (objMap f p)).Obj}
    {B₁ B₁' : (X.homSpace (objMap f p) (objMap f i)).Obj}
    {D₁ D₁' : (X.homSpace (objMap f o) (objMap f i)).Obj}
    (hA : objMap (homSpaceMap f o p) A = A₁) (hB : objMap (homSpaceMap f p i) B = B₁)
    (hB' : objMap (homSpaceMap f p i) B' = B₁') (hD : objMap (homSpaceMap f o i) D = D₁)
    (hD' : objMap (homSpaceMap f o i) D' = D₁')
    (ka : objMap (X.compFirst _ _ _) t₁ = A₁) (ka' : objMap (X.compFirst _ _ _) t₁' = A₁)
    (kb : objMap (X.compSecond _ _ _) t₁ = B₁) (kb' : objMap (X.compSecond _ _ _) t₁' = B₁')
    (kd : objMap (X.compComposite _ _ _) t₁ = D₁) (kd' : objMap (X.compComposite _ _ _) t₁' = D₁')
    (v : ((S.compSpace o p i).homSpace t t').Obj)
    (hv : objMap (homSpaceMapOfEq (S.compFirst o p i) ha ha') v = (S.homSpace o p).idHom A) :
    ∃ v₁ : ((X.compSpace (objMap f o) (objMap f p) (objMap f i)).homSpace t₁ t₁').Obj,
      objMap (homSpaceMapOfEq (X.compFirst _ _ _) ka ka') v₁ =
        (X.homSpace (objMap f o) (objMap f p)).idHom A₁ ∧
      objMap (homSpaceMapOfEq (X.compSecond _ _ _) kb kb') v₁ =
        objMap (homSpaceMapOfEq (homSpaceMap f p i) hB hB')
          (objMap (homSpaceMapOfEq (S.compSecond o p i) hb hb') v) ∧
      objMap (homSpaceMapOfEq (X.compComposite _ _ _) kd kd') v₁ =
        objMap (homSpaceMapOfEq (homSpaceMap f o i) hD hD')
          (objMap (homSpaceMapOfEq (S.compComposite o p i) hd hd') v) := by
  subst ht ht' hA hB hB' hD hD'
  refine ⟨objMap (homSpaceMap (compSpaceMap f o p i) t t') v, ?_, ?_, ?_⟩
  · refine (objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compFirst f o p i) ha ha' ka ka'
      v).trans ((congrArg _ hv).trans ?_)
    exact objMap_homSpaceMap_idHom (homSpaceMap f o p) A
  · refine (objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compSecond f o p i) hb hb' kb kb'
      v).trans ?_
    exact (congrArg (fun φ => objMap φ _) (homSpaceMapOfEq_rfl (homSpaceMap f p i) B B')).symm
  · refine (objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compComposite f o p i) hd hd' kd
      kd' v).trans ?_
    exact (congrArg (fun φ => objMap φ _) (homSpaceMapOfEq_rfl (homSpaceMap f o i) D D')).symm

/-- The image of an arrow between witnesses whose first side is an identity, for 3-fold spaces. -/
theorem exists_whiskerArrow_image₃ {S X : NUpleSimplicialSpace.{0} 3} (f : S ⟶ X)
    {o p i : S.Obj} {t t' : (S.compSpace o p i).Obj} {A : (S.homSpace o p).Obj}
    {B B' : (S.homSpace p i).Obj} {D D' : (S.homSpace o i).Obj}
    (ha : objMap (S.compFirst o p i) t = A) (ha' : objMap (S.compFirst o p i) t' = A)
    (hb : objMap (S.compSecond o p i) t = B) (hb' : objMap (S.compSecond o p i) t' = B')
    (hd : objMap (S.compComposite o p i) t = D) (hd' : objMap (S.compComposite o p i) t' = D')
    {t₁ t₁' : (X.compSpace (objMap f o) (objMap f p) (objMap f i)).Obj}
    (ht : objMap (compSpaceMap f o p i) t = t₁) (ht' : objMap (compSpaceMap f o p i) t' = t₁')
    {A₁ : (X.homSpace (objMap f o) (objMap f p)).Obj}
    {B₁ B₁' : (X.homSpace (objMap f p) (objMap f i)).Obj}
    {D₁ D₁' : (X.homSpace (objMap f o) (objMap f i)).Obj}
    (hA : objMap (homSpaceMap f o p) A = A₁) (hB : objMap (homSpaceMap f p i) B = B₁)
    (hB' : objMap (homSpaceMap f p i) B' = B₁') (hD : objMap (homSpaceMap f o i) D = D₁)
    (hD' : objMap (homSpaceMap f o i) D' = D₁')
    (ka : objMap (X.compFirst _ _ _) t₁ = A₁) (ka' : objMap (X.compFirst _ _ _) t₁' = A₁)
    (kb : objMap (X.compSecond _ _ _) t₁ = B₁) (kb' : objMap (X.compSecond _ _ _) t₁' = B₁')
    (kd : objMap (X.compComposite _ _ _) t₁ = D₁) (kd' : objMap (X.compComposite _ _ _) t₁' = D₁')
    (v : ((S.compSpace o p i).homSpace t t').Obj)
    (hv : objMap (homSpaceMapOfEq (S.compFirst o p i) ha ha') v = (S.homSpace o p).idHom A) :
    ∃ v₁ : ((X.compSpace (objMap f o) (objMap f p) (objMap f i)).homSpace t₁ t₁').Obj,
      objMap (homSpaceMapOfEq (X.compFirst _ _ _) ka ka') v₁ =
        (X.homSpace (objMap f o) (objMap f p)).idHom A₁ ∧
      objMap (homSpaceMapOfEq (X.compSecond _ _ _) kb kb') v₁ =
        objMap (homSpaceMapOfEq (homSpaceMap f p i) hB hB')
          (objMap (homSpaceMapOfEq (S.compSecond o p i) hb hb') v) ∧
      objMap (homSpaceMapOfEq (X.compComposite _ _ _) kd kd') v₁ =
        objMap (homSpaceMapOfEq (homSpaceMap f o i) hD hD')
          (objMap (homSpaceMapOfEq (S.compComposite o p i) hd hd') v) := by
  with_reducible
    exact exists_whiskerArrow_image f ha ha' hb hb' hd hd' ht ht' hA hB hB' hD hD' ka ka' kb kb'
      kd kd' v hv

variable {X : NUpleSimplicialSpace.{0} 3}

/-- An arrow between witnesses that is an identity on the first sides is a whiskering, in a
3-fold space. -/
theorem readIso₃_whiskerLeft (hX : IsCompleteNFoldSegal X) {x y w : X.Obj}
    {t t' : (X.compSpace x y w).Obj} {A : (X.homSpace x y).Obj} {B B' : (X.homSpace y w).Obj}
    {D D' : (X.homSpace x w).Obj} (ha : objMap (X.compFirst x y w) t = A)
    (hb : objMap (X.compSecond x y w) t = B) (hd : objMap (X.compComposite x y w) t = D)
    (ha' : objMap (X.compFirst x y w) t' = A) (hb' : objMap (X.compSecond x y w) t' = B')
    (hd' : objMap (X.compComposite x y w) t' = D') {b : ((X.homSpace y w).homSpace B B').Obj}
    {d : ((X.homSpace x w).homSpace D D').Obj} (v : ((X.compSpace x y w).homSpace t t').Obj)
    (va : objMap (homSpaceMapOfEq (X.compFirst x y w) ha ha') v = (X.homSpace x y).idHom A)
    (vb : objMap (homSpaceMapOfEq (X.compSecond x y w) hb hb') v = b)
    (vd : objMap (homSpaceMapOfEq (X.compComposite x y w) hd hd') v = d)
    {fb : hoCat.mk B ⟶ hoCat.mk B'} {fd : hoCat.mk D ⟶ hoCat.mk D'} (hfb : hoCat.homMk b = fb)
    (hfd : hoCat.homMk d = fd) :
    (readHom hX (𝟙 X) x w).map fd ≫ (readIso₃ hX t' ha' hb' hd').hom =
      (readIso₃ hX t ha hb hd).hom ≫
        (readHom hX (𝟙 X) x y).obj (hoCat.mk A) ◁ (readHom hX (𝟙 X) y w).map fb := by
  subst hfb hfd
  with_reducible exact readHom_map_whiskerLeft hX (𝟙 X) ha hb hd ha' hb' hd' v va vb vd

variable (a : adjunctionShape ⟶ X) {u z : X.Obj}
  (hu : objMap a one = u) (hz : objMap a two = z)

/-- The images of the letter and of the word of two letters. -/
theorem objMap_letters :
    objMap (homSpaceMapOfEq a hu hu) doubleLetter = segArrow a 0 4 (by decide) hu hu ∧
      objMap (homSpaceMapOfEq a hu hu) AdjunctionCells.letter = letterArrow a hu := by
  subst hu
  rw [homSpaceMapOfEq_rfl]
  exact ⟨objMap_segArrow a 0 4 _ rfl rfl _ AdjunctionCells.homCell_doubleLetter,
    objMap_segArrow a 0 2 _ rfl rfl _ AdjunctionCells.homCell_letter⟩

/-- The multiplication of the monad, between named arrows. -/
def multiplicationHom {N T : (X.homSpace u u).Obj}
    (hN : segArrow a 0 4 (by decide) hu hu = N) (hT : letterArrow a hu = T) :
    hoCat.mk N ⟶ hoCat.mk T :=
  hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMapOfEq a hu hu)
    ((objMap_letters a hu).1.trans hN) ((objMap_letters a hu).2.trans hT)) multiplication)

/-- The composable triple of the left adjoint, the right one and the letter. -/
theorem exists_letterTriple :
    ∃ σ : (X.tripleSpace u z u u).Obj,
      objMap (X.tripleFace₃ u z u u) σ = letterWitness a hu hz ∧
      objMap (X.tripleFace₂ u z u u) σ =
        triWitness a 0 1 4 (by decide) (by decide) hu hz hu ∧
      objMap (X.tripleFace₁ u z u u) σ =
        triWitness a 0 2 4 (by decide) (by decide) hu hu hu ∧
      objMap (X.tripleFace₀ u z u u) σ = wordWitness a hu hz := by
  let c : ((adjunctionShape.curry _⦋3⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
    FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌) (SimplexCategory.δ (3 : Fin 5)) (𝟙 _)
      AdjunctionCells.letters
  have hc : ∀ e, cellEnd X e (imageCell a c) = objVertex X (![u, z, u, u] e) _ := fun e => by
    have hs : cellEnd adjunctionShape e c =
        objVertex adjunctionShape (![one, two, one, one] e) (op (zeroIndex 2)) := by
      refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
      fin_cases e <;>
        exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
    exact (cellEnd_imageCell a e hs).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases e <;> assumption))
  exact ⟨tripleAt (imageCell a c) hc,
    (tripleFace₃_tripleAt _ _).trans (witnessAt_congr ((map_imageCell a _ _).trans
      (congrArg (imageCell a)
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))) _ _),
    (tripleFace₂_tripleAt _ _).trans (witnessAt_congr ((map_imageCell a _ _).trans
      (congrArg (imageCell a)
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))) _ _),
    (tripleFace₁_tripleAt _ _).trans (witnessAt_congr ((map_imageCell a _ _).trans
      (congrArg (imageCell a)
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))) _ _),
    (tripleFace₀_tripleAt _ _).trans (witnessAt_congr ((map_imageCell a _ _).trans
      (congrArg (imageCell a)
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))) _ _)⟩

/-- **The multiplication read**: it is the left adjoint whiskering the counit followed by the
right adjoint. -/
theorem exists_multiplication_reading (hX : IsCompleteNFoldSegal X) {g W : (X.homSpace z u).Obj}
    {l : (X.homSpace u z).Obj} {T N : (X.homSpace u u).Obj} (hg : rightArrow a hu hz = g)
    (hl : leftArrow a hu hz = l) (hT : letterArrow a hu = T) (hW : wordArrow a hu hz = W)
    (hN : segArrow a 0 4 (by decide) hu hu = N)
    {t₂ : (X.compSpace z u u).Obj} {t₀ : (X.compSpace u z u).Obj} {t₁ : (X.compSpace u u u).Obj}
    (e₂ : wordWitness a hu hz = t₂) (e₀ : letterWitness a hu hz = t₀)
    (e₁ : triWitness a 0 2 4 (by decide) (by decide) hu hu hu = t₁)
    (h₂a : objMap (X.compFirst z u u) t₂ = g) (h₂b : objMap (X.compSecond z u u) t₂ = T)
    (h₂d : objMap (X.compComposite z u u) t₂ = W) (h₀a : objMap (X.compFirst u z u) t₀ = l)
    (h₀b : objMap (X.compSecond u z u) t₀ = g) (h₀d : objMap (X.compComposite u z u) t₀ = T)
    (h₁a : objMap (X.compFirst u u u) t₁ = T) (h₁b : objMap (X.compSecond u u u) t₁ = T)
    (h₁d : objMap (X.compComposite u u u) t₁ = N)
    {f : hoCat.mk W ⟶ hoCat.mk g} (hf : f = eqToHom (congrArg hoCat.mk hW.symm) ≫
      counitHom a hu hz ≫ eqToHom (congrArg hoCat.mk hg)) :
    ∃ θ : (readHom hX (𝟙 X) u u).obj (hoCat.mk N) ≅
        (readHom hX (𝟙 X) u z).obj (hoCat.mk l) ≫ (readHom hX (𝟙 X) z u).obj (hoCat.mk W),
      (readIso₃ hX t₁ h₁a h₁b h₁d).hom ≫
          (readIso₃ hX t₀ h₀a h₀b h₀d).hom ▷ _ ≫ (α_ _ _ _).hom =
        θ.hom ≫ _ ◁ (readIso₃ hX t₂ h₂a h₂b h₂d).hom ∧
      (readHom hX (𝟙 X) u u).map (multiplicationHom a hu hN hT) ≫
          (readIso₃ hX t₀ h₀a h₀b h₀d).hom =
        θ.hom ≫ (readHom hX (𝟙 X) u z).obj (hoCat.mk l) ◁ (readHom hX (𝟙 X) z u).map f := by
  subst hu hz hg hl hT hW hN e₂ e₀ e₁
  obtain rfl : f = _ := hf.trans ((Category.id_comp _).trans
    ((Category.comp_id _).trans (counitHom_eq a)))
  refine Exists.elim AdjunctionCells.exists_witness_leftRightWord fun t ht => ?_
  refine Exists.elim AdjunctionCells.exists_witness_letter fun t' ht' => ?_
  refine Exists.elim (AdjunctionCells.exists_multiplication_arrow ht.1 ht'.1 ht.2.1 ht'.2.1
    ht.2.2.1 ht'.2.2.1 ht.2.2.2 ht'.2.2.2) fun v hv => ?_
  refine Exists.elim (exists_letterTriple a rfl rfl) fun σ hσ => ?_
  let w := triWitness a 0 1 4 (by decide) (by decide) (p := objMap a one) (q := objMap a two)
    (r := objMap a one) rfl rfl rfl
  have et : objMap (compSpaceMap a one two one) t = w :=
    objMap_compSpaceMap_of_witnessCell a AdjunctionCells.hasConstantPaths t _ ht.1
      (fun j => (cellEnd_triCell 0 1 4 (by decide) (by decide) j).trans
        (congrArg (fun o => objVertex adjunctionShape o _) (by fin_cases j <;> rfl))) _
  have et' : objMap (compSpaceMap a one two one) t' = letterWitness a rfl rfl :=
    objMap_compSpaceMap_of_witnessCell a AdjunctionCells.hasConstantPaths t' _ ht'.1
      (fun j => (cellEnd_triCell 0 1 2 (by decide) (by decide) j).trans
        (congrArg (fun o => objVertex adjunctionShape o _) (by fin_cases j <;> rfl))) _
  have wa : objMap (X.compFirst _ _ _) w = leftArrow a rfl rfl :=
    compFirst_triWitness a 0 1 4 _ _ rfl rfl rfl
  have wb : objMap (X.compSecond _ _ _) w = wordArrow a rfl rfl :=
    compSecond_triWitness a 0 1 4 _ _ rfl rfl rfl
  have wd : objMap (X.compComposite _ _ _) w = segArrow a 0 4 (by decide) rfl rfl :=
    compComposite_triWitness a 0 1 4 _ _ rfl rfl rfl
  have eL : objMap (homSpaceMap a one two) AdjunctionCells.left = leftArrow a rfl rfl :=
    objMap_segArrow a 0 1 (by decide) rfl rfl _ AdjunctionCells.homCell_left
  have eM : objMap (homSpaceMap a one one) doubleLetter = segArrow a 0 4 (by decide) rfl rfl :=
    objMap_segArrow a 0 4 _ rfl rfl _ AdjunctionCells.homCell_doubleLetter
  have eT : objMap (homSpaceMap a one one) AdjunctionCells.letter = letterArrow a rfl :=
    objMap_segArrow a 0 2 _ rfl rfl _ AdjunctionCells.homCell_letter
  refine Exists.elim (exists_whiskerArrow_image₃ a ht.2.1 ht'.2.1 ht.2.2.1 ht'.2.2.1 ht.2.2.2
    ht'.2.2.2 et et' eL (objMap_homSpaceMap_words a).1 (objMap_homSpaceMap_words a).2 eM eT
    wa h₀a wb h₀b wd h₀d v hv.1) fun v₁ h₁ => ?_
  refine ⟨readIso₃ hX w wa wb wd, ?_, ?_⟩
  · with_reducible
      exact readIso_assoc hX (𝟙 X) σ hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2 h₀a h₀b h₀d wa wb wd
        h₁a h₁b h₁d h₂a h₂b h₂d
  · have hm : multiplicationHom a rfl rfl rfl =
        hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap a one one) eM eT) multiplication) := by
      have key : ∀ {F : adjunctionShape.homSpace one one ⟶ X.homSpace (objMap a one) (objMap a one)}
          (_ : F = homSpaceMap a one one) (h₁ : objMap F doubleLetter = _) (h₂ : objMap F _ = _),
          hoCat.homMk (objMap (homSpaceMapOfEq F h₁ h₂) multiplication) =
            hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap a one one) eM eT)
              multiplication) := by
        rintro F rfl _ _
        rfl
      exact key (homSpaceMapOfEq_rfl a one one) _ _
    refine (eq_whisker (congrArg _ hm) _).trans ?_
    exact readIso₃_whiskerLeft hX wa wb wd h₀a h₀b h₀d v₁ h₁.1
        (h₁.2.1.trans (congrArg _ hv.2.1)) (h₁.2.2.trans (congrArg _ hv.2.2)) rfl rfl

variable {a} {aP : adjunctionShape ⟶ X} (ha : monadToAdjunction ≫ a = monadToAdjunction ≫ aP)
include ha

/-- Two adjunctions with one monad have one object, one letter, one word of two letters and one
witness of it. -/
theorem shared_points (hu' : objMap aP one = u) :
    letterArrow a hu = letterArrow aP hu' ∧
      segArrow a 0 4 (by decide) hu hu = segArrow aP 0 4 (by decide) hu' hu' ∧
      triWitness a 0 2 4 (by decide) (by decide) hu hu hu =
        triWitness aP 0 2 4 (by decide) (by decide) hu' hu' hu' :=
  ⟨arrowAt_congr (FreeAdjunctionCell.app_eq_of_monad_eq ha _ (by decide)) _ _,
    arrowAt_congr (FreeAdjunctionCell.app_eq_of_monad_eq ha _ (by decide)) _ _,
    witnessAt_congr (FreeAdjunctionCell.app_eq_of_monad_eq ha _ (by decide)) _ _⟩

omit hu in
/-- The sources of the left adjoints agree. -/
theorem objMap_one_eq : objMap a one = objMap aP one :=
  FreeAdjunctionCell.app_eq_of_monad_eq ha _ (by decide)

/-- **Two adjunctions with one monad have one multiplication.** -/
theorem multiplicationHom_eq (hu' : objMap aP one = u) {N T : (X.homSpace u u).Obj}
    (hN : segArrow a 0 4 (by decide) hu hu = N) (hT : letterArrow a hu = T)
    (hN' : segArrow aP 0 4 (by decide) hu' hu' = N) (hT' : letterArrow aP hu' = T) :
    multiplicationHom a hu hN hT = multiplicationHom aP hu' hN' hT' :=
  congrArg hoCat.homMk (objMap_twoArrow_congr AdjunctionCells.hasConstantPaths hu hu hu' hu'
    _ _ _ _ multiplication (FreeAdjunctionCell.app_eq_of_monad_eq ha _ (by
      rw [AdjunctionCells.twoCell_multiplication]
      decide)))

end SplitColimits

end HigherFusion

end

/-
The counit edge is natural for endomorphisms of the right adjoint, in the homotopy bicategory.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CounitEdge
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LevelZero

/-!
# The leg of a strict adjunction

For a strict adjunction `l ⊣ g` in a complete 3-fold Segal space the counit followed by `g` carries
the endomorphism that `E : g ⟶ g` gives of `g` followed by the letter to a conjugate of `E`.

## Main results

* `HigherFusion.SplitColimits.exists_conj_of_counit`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two segCell triCell rowCell counitRight)

section Image

variable {n : ℕ} {S X : NUpleSimplicialSpace.{0} (n + 3)} (f : S ⟶ X)

/-- The image of an arrow between witnesses whose middle side is an identity. -/
theorem exists_witnessArrow_image {o p i : S.Obj} {t t' : (S.compSpace o p i).Obj}
    {A A' : (S.homSpace o p).Obj} {B : (S.homSpace p i).Obj} {D D' : (S.homSpace o i).Obj}
    (_ha : objMap (S.compFirst o p i) t = A) (_ha' : objMap (S.compFirst o p i) t' = A')
    (hb : objMap (S.compSecond o p i) t = B) (hb' : objMap (S.compSecond o p i) t' = B)
    (hd : objMap (S.compComposite o p i) t = D) (hd' : objMap (S.compComposite o p i) t' = D')
    {t₁ t₁' : (X.compSpace (objMap f o) (objMap f p) (objMap f i)).Obj}
    (ht : objMap (compSpaceMap f o p i) t = t₁) (ht' : objMap (compSpaceMap f o p i) t' = t₁')
    {A₁ A₁' : (X.homSpace (objMap f o) (objMap f p)).Obj}
    {B₁ : (X.homSpace (objMap f p) (objMap f i)).Obj}
    {D₁ D₁' : (X.homSpace (objMap f o) (objMap f i)).Obj}
    (hA : objMap (homSpaceMap f o p) A = A₁) (hA' : objMap (homSpaceMap f o p) A' = A₁')
    (hB : objMap (homSpaceMap f p i) B = B₁) (hD : objMap (homSpaceMap f o i) D = D₁)
    (hD' : objMap (homSpaceMap f o i) D' = D₁')
    (ka : objMap (X.compFirst _ _ _) t₁ = A₁) (ka' : objMap (X.compFirst _ _ _) t₁' = A₁')
    (kb : objMap (X.compSecond _ _ _) t₁ = B₁) (kb' : objMap (X.compSecond _ _ _) t₁' = B₁)
    (kd : objMap (X.compComposite _ _ _) t₁ = D₁) (kd' : objMap (X.compComposite _ _ _) t₁' = D₁')
    (v : ((S.compSpace o p i).homSpace t t').Obj)
    (hv : objMap (homSpaceMapOfEq (S.compSecond o p i) hb hb') v = (S.homSpace p i).idHom B) :
    ∃ (v₁ : ((X.compSpace (objMap f o) (objMap f p) (objMap f i)).homSpace t₁ t₁').Obj)
      (ε : ((X.homSpace (objMap f o) (objMap f p)).homSpace A₁ A₁').Obj),
      objMap (homSpaceMapOfEq (X.compFirst _ _ _) ka ka') v₁ = ε ∧
      objMap (homSpaceMapOfEq (X.compSecond _ _ _) kb kb') v₁ =
        (X.homSpace (objMap f p) (objMap f i)).idHom B₁ ∧
      objMap (homSpaceMapOfEq (X.compComposite _ _ _) kd kd') v₁ =
        objMap (homSpaceMapOfEq (homSpaceMap f o i) hD hD')
          (objMap (homSpaceMapOfEq (S.compComposite o p i) hd hd') v) := by
  subst ht ht' hA hA' hB hD hD'
  refine ⟨objMap (homSpaceMap (compSpaceMap f o p i) t t') v, _, rfl, ?_, ?_⟩
  · refine (objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compSecond f o p i) hb hb' kb kb'
      v).trans ((congrArg _ hv).trans ?_)
    exact objMap_homSpaceMap_idHom (homSpaceMap f p i) B
  · refine (objMap_homSpaceMapOfEq_readPoint f (compSpaceMap_comp_compComposite f o p i) hd hd' kd
      kd' v).trans ?_
    exact (congrArg (fun φ => objMap φ _) (homSpaceMapOfEq_rfl (homSpaceMap f o i) D D')).symm

/-- The image of an arrow between witnesses, for 3-fold spaces. -/
theorem exists_witnessArrow_image₃ {S X : NUpleSimplicialSpace.{0} 3} (f : S ⟶ X)
    {o p i : S.Obj} {t t' : (S.compSpace o p i).Obj}
    {A A' : (S.homSpace o p).Obj} {B : (S.homSpace p i).Obj} {D D' : (S.homSpace o i).Obj}
    (ha : objMap (S.compFirst o p i) t = A) (ha' : objMap (S.compFirst o p i) t' = A')
    (hb : objMap (S.compSecond o p i) t = B) (hb' : objMap (S.compSecond o p i) t' = B)
    (hd : objMap (S.compComposite o p i) t = D) (hd' : objMap (S.compComposite o p i) t' = D')
    {t₁ t₁' : (X.compSpace (objMap f o) (objMap f p) (objMap f i)).Obj}
    (ht : objMap (compSpaceMap f o p i) t = t₁) (ht' : objMap (compSpaceMap f o p i) t' = t₁')
    {A₁ A₁' : (X.homSpace (objMap f o) (objMap f p)).Obj}
    {B₁ : (X.homSpace (objMap f p) (objMap f i)).Obj}
    {D₁ D₁' : (X.homSpace (objMap f o) (objMap f i)).Obj}
    (hA : objMap (homSpaceMap f o p) A = A₁) (hA' : objMap (homSpaceMap f o p) A' = A₁')
    (hB : objMap (homSpaceMap f p i) B = B₁) (hD : objMap (homSpaceMap f o i) D = D₁)
    (hD' : objMap (homSpaceMap f o i) D' = D₁')
    (ka : objMap (X.compFirst _ _ _) t₁ = A₁) (ka' : objMap (X.compFirst _ _ _) t₁' = A₁')
    (kb : objMap (X.compSecond _ _ _) t₁ = B₁) (kb' : objMap (X.compSecond _ _ _) t₁' = B₁)
    (kd : objMap (X.compComposite _ _ _) t₁ = D₁) (kd' : objMap (X.compComposite _ _ _) t₁' = D₁')
    (v : ((S.compSpace o p i).homSpace t t').Obj)
    (hv : objMap (homSpaceMapOfEq (S.compSecond o p i) hb hb') v = (S.homSpace p i).idHom B) :
    ∃ (v₁ : ((X.compSpace (objMap f o) (objMap f p) (objMap f i)).homSpace t₁ t₁').Obj)
      (ε : ((X.homSpace (objMap f o) (objMap f p)).homSpace A₁ A₁').Obj),
      objMap (homSpaceMapOfEq (X.compFirst _ _ _) ka ka') v₁ = ε ∧
      objMap (homSpaceMapOfEq (X.compSecond _ _ _) kb kb') v₁ =
        (X.homSpace (objMap f p) (objMap f i)).idHom B₁ ∧
      objMap (homSpaceMapOfEq (X.compComposite _ _ _) kd kd') v₁ =
        objMap (homSpaceMapOfEq (homSpaceMap f o i) hD hD')
          (objMap (homSpaceMapOfEq (S.compComposite o p i) hd hd') v) := by
  with_reducible
    exact exists_witnessArrow_image f ha ha' hb hb' hd hd' ht ht' hA hA' hB hD hD' ka ka' kb kb'
      kd kd' v hv

/-- The cell under a witness with constant paths. -/
theorem witnessCell_witnessAt {m : ℕ} {S : NUpleSimplicialSpace.{0} (m + 1)} {x y z : S.Obj}
    {K : (Fin m → SimplexCategory)ᵒᵖ} (v : ((S.curry _⦋2⦌).obj K) _⦋0⦌)
    (h : ∀ j, cellEnd S j v = objVertex S (![x, y, z] j) K) :
    witnessCell (witnessAt v h) = v :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (Equiv.apply_symm_apply _ _))

/-- The image of a witness of a shape without paths has constant paths. -/
theorem objMap_compSpaceMap_of_witnessCell {m : ℕ} {S Y : NUpleSimplicialSpace.{0} (m + 1)}
    (f : S ⟶ Y) (hS : ∀ L, HasConstantPaths (S.obj L)) {x y z : S.Obj}
    (t : (S.compSpace x y z).Obj) (v : (S.curry _⦋2⦌).Obj)
    (ht : witnessCell (K := op (zeroIndex m)) t = v)
    (h : ∀ j, cellEnd S j v = objVertex S (![x, y, z] j) (op (zeroIndex m)))
    (h' : ∀ j, cellEnd Y j (imageCell f v) =
      objVertex Y (![objMap f x, objMap f y, objMap f z] j) (op (zeroIndex m))) :
    objMap (compSpaceMap f x y z) t = witnessAt (imageCell f v) h' := by
  obtain rfl : t = witnessAt v h :=
    witnessCell_injective hS (ht.trans (witnessCell_witnessAt v h).symm)
  exact compSpaceMap_witnessAt f v h h'

end Image

variable {X : NUpleSimplicialSpace.{0} 3}

-- `readIso` has the dimensions `0 + 2`, `0 + 3`: at default transparency their comparison with
-- `2`, `3` unfolds the homotopy fibres, hence `with_reducible`.
/-- The comparison at a witness of a 3-fold space with named sides. -/
abbrev readIso₃ (hX : IsCompleteNFoldSegal X) {x y w : X.Obj} (t : (X.compSpace x y w).Obj)
    {A : (X.homSpace x y).Obj} {B : (X.homSpace y w).Obj} {D : (X.homSpace x w).Obj}
    (ha : objMap (X.compFirst x y w) t = A) (hb : objMap (X.compSecond x y w) t = B)
    (hd : objMap (X.compComposite x y w) t = D) :
    (readHom hX (𝟙 X) x w).obj (hoCat.mk D) ≅
      (readHom hX (𝟙 X) x y).obj (hoCat.mk A) ≫ (readHom hX (𝟙 X) y w).obj (hoCat.mk B) := by
  with_reducible exact readIso hX (𝟙 X) t ha hb hd

variable (a : adjunctionShape ⟶ X) {u z : X.Obj}

/-- Segments over one cell agree. -/
theorem segArrow_congr {i j i' j' : Fin 5} {h : i ≤ j} {h' : i' ≤ j'}
    (e : segCell i j h = segCell i' j' h') {p q : X.Obj} (hp hq hp' hq') :
    segArrow a i j h (p := p) (q := q) hp hq = segArrow a i' j' h' hp' hq' :=
  arrowAt_congr (congrArg (imageCell a) e) _ _

variable (hu : objMap a one = u) (hz : objMap a two = z)

/-- The second side of the witness of the word is the letter. -/
theorem compSecond_wordWitness :
    objMap (X.compSecond z u u) (wordWitness a hu hz) = letterArrow a hu :=
  (compSecond_triWitness a 1 2 4 _ _ hz hu hu).trans (segArrow_congr a
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) _ _ _ _)

/-- The vertices of the row of the counit followed by the right adjoint at the right adjoint. -/
theorem cellEnd_rightRow (e : Fin 3) :
    cellEnd adjunctionShape e (rowCell counitRight 1) =
      objVertex adjunctionShape (![two, two, one] e) (op (zeroIndex 2)) := by
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  fin_cases e <;> exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the identity followed by the right adjoint. -/
def rightIdWitness : (X.compSpace z z u).Obj :=
  witnessAt (imageCell a (rowCell counitRight 1)) fun e =>
    (cellEnd_imageCell a e (cellEnd_rightRow e)).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases e <;> assumption))

/-- The sides of that witness. -/
theorem rightIdWitness_sides :
    objMap (X.compSecond z z u) (rightIdWitness a hu hz) = rightArrow a hu hz ∧
      objMap (X.compComposite z z u) (rightIdWitness a hu hz) = rightArrow a hu hz :=
  ⟨(compSecond_witnessAt _ _).trans (arrowAt_congr ((map_imageCell a _ _).trans
      (congrArg (imageCell a)
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))) _ _),
    (compComposite_witnessAt _ _).trans (arrowAt_congr ((map_imageCell a _ _).trans
      (congrArg (imageCell a)
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))) _ _)⟩

/-- The composable triple of the right adjoint, the left one and the right one, in the target. -/
theorem exists_triple_image :
    ∃ σ : (X.tripleSpace z u z u).Obj,
      objMap (X.tripleFace₃ z u z u) σ =
        triWitness a 1 2 3 (by decide) (by decide) hz hu hz ∧
      objMap (X.tripleFace₂ z u z u) σ = wordWitness a hu hz ∧
      objMap (X.tripleFace₁ z u z u) σ =
        triWitness a 1 3 4 (by decide) (by decide) hz hz hu ∧
      objMap (X.tripleFace₀ z u z u) σ = letterWitness a hu hz := by
  let c : ((adjunctionShape.curry _⦋3⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
    FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌) (SimplexCategory.δ (0 : Fin 5)) (𝟙 _)
      AdjunctionCells.letters
  have hc : ∀ e, cellEnd X e (imageCell a c) = objVertex X (![z, u, z, u] e) _ := fun e => by
    have hs : cellEnd adjunctionShape e c =
        objVertex adjunctionShape (![two, one, two, one] e) (op (zeroIndex 2)) := by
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

/-- The second side of the witness of the counit word is the left adjoint. -/
theorem compSecond_counitWitness :
    objMap (X.compSecond z u z) (triWitness a 1 2 3 (by decide) (by decide) hz hu hz) =
      leftArrow a hu hz :=
  (compSecond_triWitness a 1 2 3 _ _ hz hu hz).trans (segArrow_congr a
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) _ _ _ _)

/-- The composable triple of the right adjoint, the left one and the right one, and the arrow
between witnesses given by the counit and an identity, at named points. -/
theorem exists_counit_points {g W : (X.homSpace z u).Obj} {l : (X.homSpace u z).Obj}
    {T : (X.homSpace u u).Obj} (hg : rightArrow a hu hz = g) (hl : leftArrow a hu hz = l)
    (hT : letterArrow a hu = T) (hW : wordArrow a hu hz = W) {t₂ : (X.compSpace z u u).Obj}
    {t₀ : (X.compSpace u z u).Obj} (e₂ : wordWitness a hu hz = t₂)
    (e₀ : letterWitness a hu hz = t₀) {f : hoCat.mk W ⟶ hoCat.mk g}
    (hf : f = eqToHom (congrArg hoCat.mk hW.symm) ≫ counitHom a hu hz ≫
      eqToHom (congrArg hoCat.mk hg)) :
    ∃ (σ : (X.tripleSpace z u z u).Obj) (c : (X.homSpace z z).Obj) (tc : (X.compSpace z u z).Obj)
      (t₁ tJ : (X.compSpace z z u).Obj) (ε : ((X.homSpace z z).homSpace c (X.idHom z)).Obj)
      (r : ((X.homSpace z u).homSpace W g).Obj) (h₁a : objMap (X.compFirst z z u) t₁ = c)
      (h₁b : objMap (X.compSecond z z u) t₁ = g) (h₁d : objMap (X.compComposite z z u) t₁ = W)
      (hJa : objMap (X.compFirst z z u) tJ = X.idHom z)
      (hJb : objMap (X.compSecond z z u) tJ = g) (hJd : objMap (X.compComposite z z u) tJ = g)
      (v : ((X.compSpace z z u).homSpace t₁ tJ).Obj),
      objMap (X.tripleFace₃ z u z u) σ = tc ∧ objMap (X.tripleFace₂ z u z u) σ = t₂ ∧
      objMap (X.tripleFace₁ z u z u) σ = t₁ ∧ objMap (X.tripleFace₀ z u z u) σ = t₀ ∧
      objMap (X.compFirst z u z) tc = g ∧ objMap (X.compSecond z u z) tc = l ∧
      objMap (X.compComposite z u z) tc = c ∧ hoCat.homMk r = f ∧
      objMap (homSpaceMapOfEq (X.compFirst z z u) h₁a hJa) v = ε ∧
      objMap (homSpaceMapOfEq (X.compSecond z z u) h₁b hJb) v = (X.homSpace z u).idHom g ∧
      objMap (homSpaceMapOfEq (X.compComposite z z u) h₁d hJd) v = r := by
  subst hu hz hg hl hT hW e₂ e₀
  obtain rfl : f = _ := hf.trans ((Category.id_comp _).trans
    ((Category.comp_id _).trans (counitHom_eq a)))
  -- the shape's witnesses before and after the counit, and the arrow between them
  refine Exists.elim AdjunctionCells.exists_witness_counitWordRight fun t hta => ?_
  refine Exists.elim AdjunctionCells.exists_witness_twoRight fun tJ hJ => ?_
  refine Exists.elim (exists_rightCounit_arrow hta.1 hJ.1 hta.2.1 hJ.2.1 hta.2.2.1 hJ.2.2.1
    hta.2.2.2 hJ.2.2.2) fun v hv => ?_
  refine Exists.elim (exists_triple_image a rfl rfl) fun σ hσ => ?_
  have et : objMap (compSpaceMap a two two one) t =
      triWitness a 1 3 4 (by decide) (by decide) rfl rfl rfl :=
    objMap_compSpaceMap_of_witnessCell a AdjunctionCells.hasConstantPaths t _ hta.1
      (fun j => (cellEnd_triCell 1 3 4 (by decide) (by decide) j).trans
        (congrArg (fun o => objVertex adjunctionShape o _) (by fin_cases j <;> rfl))) _
  have eJ : objMap (compSpaceMap a two two one) tJ = rightIdWitness a rfl rfl :=
    objMap_compSpaceMap_of_witnessCell a AdjunctionCells.hasConstantPaths tJ _ hJ.1
      cellEnd_rightRow _
  have kJa : objMap (X.compFirst _ _ _) (rightIdWitness a rfl rfl) = X.idHom (objMap a two) :=
    (congrArg _ eJ.symm).trans ((congrArg (fun φ : _ ⟶ _ => objMap φ tJ)
      (compSpaceMap_comp_compFirst a two two one)).trans ((congrArg _ hJ.2.1).trans
        (objMap_homSpaceMap_idHom a two)))
  have k₁b : objMap (X.compSecond _ _ _) (triWitness a 1 3 4 (by decide) (by decide) rfl rfl rfl) =
      rightArrow a rfl rfl :=
    (compSecond_triWitness a 1 3 4 _ _ rfl rfl rfl).trans (segArrow_congr a
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) _ _ _ _)
  refine Exists.elim (exists_witnessArrow_image₃ a hta.2.1 hJ.2.1 hta.2.2.1 hJ.2.2.1 hta.2.2.2
    hJ.2.2.2 et eJ (objMap_segArrow a 1 3 (by decide) rfl rfl _ AdjunctionCells.homCell_counitWord)
    (objMap_homSpaceMap_idHom a two) (objMap_homSpaceMap_words a).2 (objMap_homSpaceMap_words a).1
    (objMap_homSpaceMap_words a).2 (compFirst_triWitness a 1 3 4 _ _ rfl rfl rfl) kJa k₁b
    (rightIdWitness_sides a rfl rfl).1 (compComposite_triWitness a 1 3 4 _ _ rfl rfl rfl)
    (rightIdWitness_sides a rfl rfl).2 v hv.2.1) fun v₁ h₁ => ?_
  refine Exists.elim h₁ fun ε h₁ => ?_
  exact ⟨σ, _, _, _, _, ε, _, compFirst_triWitness a 1 3 4 _ _ rfl rfl rfl, k₁b,
    compComposite_triWitness a 1 3 4 _ _ rfl rfl rfl, kJa, (rightIdWitness_sides a rfl rfl).1,
    (rightIdWitness_sides a rfl rfl).2, v₁, hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2,
    compFirst_triWitness a 1 2 3 _ _ rfl rfl rfl, compSecond_counitWitness a rfl rfl,
    compComposite_triWitness a 1 2 3 _ _ rfl rfl rfl, rfl, h₁.1, h₁.2.1,
    h₁.2.2.trans (congrArg _ hv.2.2)⟩

/-- **The leg is natural for endomorphisms of the right adjoint**, up to a fixed automorphism. -/
theorem exists_conj_of_counit (hX : IsCompleteNFoldSegal X) {g W : (X.homSpace z u).Obj}
    {l : (X.homSpace u z).Obj} {T : (X.homSpace u u).Obj} (hg : rightArrow a hu hz = g)
    (hl : leftArrow a hu hz = l) (hT : letterArrow a hu = T) (hW : wordArrow a hu hz = W)
    {t₂ : (X.compSpace z u u).Obj} {t₀ : (X.compSpace u z u).Obj}
    (e₂ : wordWitness a hu hz = t₂) (e₀ : letterWitness a hu hz = t₀)
    (h₂a : objMap (X.compFirst z u u) t₂ = g) (h₂b : objMap (X.compSecond z u u) t₂ = T)
    (h₂d : objMap (X.compComposite z u u) t₂ = W) (h₀a : objMap (X.compFirst u z u) t₀ = l)
    (h₀b : objMap (X.compSecond u z u) t₀ = g) (h₀d : objMap (X.compComposite u z u) t₀ = T)
    {f : hoCat.mk W ⟶ hoCat.mk g} (hf : f = eqToHom (congrArg hoCat.mk hW.symm) ≫
      counitHom a hu hz ≫ eqToHom (congrArg hoCat.mk hg)) :
    ∃ θ : (readHom hX (𝟙 X) z u).obj (hoCat.mk g) ≅ (readHom hX (𝟙 X) z u).obj (hoCat.mk g),
      ∀ E : (readHom hX (𝟙 X) z u).obj (hoCat.mk g) ⟶ (readHom hX (𝟙 X) z u).obj (hoCat.mk g),
        ((readIso₃ hX t₂ h₂a h₂b h₂d).hom ≫
            _ ◁ ((readIso₃ hX t₀ h₀a h₀b h₀d).hom ≫ _ ◁ E ≫
              (readIso₃ hX t₀ h₀a h₀b h₀d).inv) ≫
            (readIso₃ hX t₂ h₂a h₂b h₂d).inv) ≫ (readHom hX (𝟙 X) z u).map f =
        (readHom hX (𝟙 X) z u).map f ≫ θ.hom ≫ E ≫ θ.inv := by
  refine Exists.elim (exists_counit_points a hu hz hg hl hT hW e₂ e₀ hf) ?_
  rintro σ ⟨c, tc, t₁, tJ, ε, r, h₁a, h₁b, h₁d, hJa, hJb, hJd, v, k₃, k₂, k₁, k₀, hca, hcb, hcd,
    hr, hv₁, hv₂, hv₃⟩
  subst hr
  with_reducible
    exact exists_conj_of_witnesses hX (𝟙 X) σ k₃ k₂ k₁ k₀ hca hcb hcd h₂a h₂b h₂d h₁a h₁b h₁d
      h₀a h₀b h₀d hJa hJb hJd v hv₁ hv₂ hv₃

end HigherFusion.SplitColimits

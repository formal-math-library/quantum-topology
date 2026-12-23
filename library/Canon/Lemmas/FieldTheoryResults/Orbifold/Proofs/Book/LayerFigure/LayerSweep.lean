/-
The value of two layers round a region, on the letters of the sweep.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerRegion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowWindow

/-!
# The layers of a region in the sweep

The strands of a region with their crossings by a layer are the letters of a block, and the word
of the block, read as letters of the sweep, is the block at rest.

## Main definitions

* `FieldTheoryResults.Orbifold.regionPair`: the crossings of a strand of a region by a layer.

## Main results

* `FieldTheoryResults.Orbifold.map_regionOrder_pair`: with them the strands are the letters of a block.
* `FieldTheoryResults.Orbifold.blockWordIso_eq_restWord`: the two readings of the block at rest agree.
* `FieldTheoryResults.Orbifold.regionOp_eq`: an operator of the block on the letters of the sweep.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The crossing and the crossing back of a strand of a region** by a layer. -/
def regionPair {g : ℕ} (sl : Fin g → C) (i : Fin 2) (x : RegionStrand g) :
    (signedObj (regionFactor D.T sl x) ⊗ D.T ⟶ D.T ⊗ signedObj (regionFactor D.T sl x)) ×
      (D.T ⊗ signedObj (regionFactor D.T sl x) ⟶ signedObj (regionFactor D.T sl x) ⊗ D.T) :=
  regionLetter_fst D sl i x ▸ (regionLetter D sl i x).2

/-- **In the order of the sweep the strands are the letters of a block.** -/
theorem map_regionOrder_pair {g : ℕ} (sl : Fin g → C) (i : Fin 2) :
    ((regionOrder g).map fun x =>
      (⟨regionFactor D.T sl x, regionPair D sl i x⟩ : LineLetter (C := C) D.T)) =
      blockLetters D sl i true := by
  rw [← map_regionOrder_blockLetters D sl i]
  refine List.map_congr_left fun x _ => ?_
  have key : ∀ (q : LineLetter (C := C) D.T) {b : C × Bool} (h : q.1 = b),
      (⟨b, h ▸ q.2⟩ : LineLetter (C := C) D.T) = q := by
    rintro q _ rfl
    rfl
  exact key _ (regionLetter_fst D sl i x)

/-- The word of a block and the word of a region show the same objects. -/
theorem blockWord_obj : ∀ {g : ℕ} (sl : Fin g → C),
    listObj signedObj (blockWord D sl) = listObj sweepObj (regionWord D.T sl)
  | 0, _ => by simp [blockWord, regionWord, gapWord]
  | g + 1, sl => by
    rw [regionWord_succ]
    exact congrArg (fun R => D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (((sl 0)ᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ R)))))
      (blockWord_obj fun s => sl s.succ)

/-- **The two readings of a block at rest agree.** -/
theorem blockWordIso_eq_restWord : ∀ {g : ℕ} (sl : Fin g → C)
    (e : listObj signedObj (blockWord D sl) = listObj sweepObj (regionWord D.T sl)),
    (blockWordIso D sl).hom = eqToHom e ≫ (restWord D sl).hom
  | 0, sl, e => by
    have key : ∀ {A B X : C} (p : A = B) (q : B = A) (F : A ≅ X),
        F.hom = eqToHom p ≫ eqToHom q ≫ F.hom := by
      intro A B X p q F
      subst p
      simp
    exact key e (congrArg (listObj sweepObj) (show regionWord D.T sl = gapWord D.T by
      simp [regionWord])) (whiskerLeftIso D.T (ρ_ (D.Tᘁ : C)))
  | g + 1, sl, e => by
    have key : ∀ {X Y A M W R R' Q Z : C} (r : R = R') (B : R' ≅ Q) (G : R ≅ Q)
        (_ : G.hom = eqToHom r ≫ B.hom) (p : X ⊗ (Y ⊗ (A ⊗ (M ⊗ (W ⊗ R)))) = Z)
        (q : Z = X ⊗ (Y ⊗ (A ⊗ (M ⊗ (W ⊗ R'))))),
        (gapSlotIso G).hom = eqToHom p ≫ eqToHom q ≫ X ◁ Y ◁ A ◁ M ◁ W ◁ B.hom ≫
          (⊗𝟙 : X ⊗ (Y ⊗ (A ⊗ (M ⊗ (W ⊗ Q)))) ≅ (X ⊗ Y) ⊗ (((A ⊗ M) ⊗ W) ⊗ Q)).hom := by
      intro X Y A M W R R' Q Z r B G hG p q
      subst r p
      simp only [gapSlotIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, hG, eqToHom_refl,
        Category.id_comp]
      monoidal
    exact key (blockWord_obj D fun s => sl s.succ) (restWord D fun s => sl s.succ)
      (blockWordIso D fun s => sl s.succ)
      (blockWordIso_eq_restWord (fun s => sl s.succ) (blockWord_obj D fun s => sl s.succ)) e
      (congrArg (listObj sweepObj) (regionWord_succ D.T sl))

/-- **An operator of a block on the letters of the sweep.** -/
theorem regionOp_eq {g : ℕ} (sl : Fin g → C)
    (X : restBlock D (fun s => ((sl s)ᘁ : C)) ⟶ restBlock D fun s => ((sl s)ᘁ : C)) :
    regionOp D sl X = eqToHom (blockWord_obj D sl).symm ≫
      ((blockWordIso D sl).hom ≫ X ≫ (blockWordIso D sl).inv) ≫
        eqToHom (blockWord_obj D sl) := by
  have h : blockWordIso D sl = eqToIso (blockWord_obj D sl) ≪≫ restWord D sl :=
    Iso.ext (blockWordIso_eq_restWord D sl (blockWord_obj D sl))
  rw [h]
  simp [regionOp]

end FieldTheoryResults.Orbifold

end

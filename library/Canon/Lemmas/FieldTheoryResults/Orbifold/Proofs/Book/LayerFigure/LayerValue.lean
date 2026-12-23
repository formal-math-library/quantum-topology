/-
The value of two layers drawn round a block.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerWord
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunValue

/-!
# The value of two layers round a block

Each layer is a run below a block and a run back above it, one layer outside the other.  When the
five pieces have these values, the piece over all of them is the two loops at rest, between the
weights of the gaps under the layers.

## Main definitions

* `FieldTheoryResults.Orbifold.runOpen`, `runShut`: a run below a block and a run above it.

## Main results

* `FieldTheoryResults.Orbifold.runs_eq_loop`: the two runs round a morphism are its loop.
* `FieldTheoryResults.Orbifold.planarValue_layerRuns`: the value of the two layers.
-/

open CategoryTheory MonoidalCategory BraidedCategory Set Autonomous RibbonGraphB
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue)

universe z w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {ι : Type z} {a : ι → V × Bool} {T : V}

/-- **A run below a block**: a line is born on the right and crosses the block to the left. -/
def runOpen (c : ∀ i, signedObj (a i) ⊗ T ⟶ T ⊗ signedObj (a i)) (l : List ι) :
    listObj signedObj (l.map a) ⟶
      listObj signedObj ([(T, true)] ++ (l.map a ++ [(T, false)])) :=
  (castIso signedObj (by simp)).hom ≫
    blockOp signedObj (l.map a) (cupOp signedObj (t := (T, true)) (t' := (T, false))
      (η_ T (Tᘁ : V))) [] ≫ (castIso signedObj (by simp)).hom ≫
    blockOp signedObj [] (wordCrossing signedObj a (T, true) c l) [(T, false)] ≫
      (castIso signedObj (by simp)).hom

variable [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **A run above a block**: the line crosses back and dies on the right. -/
def runShut (θ : 𝟭 V ≅ 𝟭 V) (c : ∀ i, T ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ T) (l : List ι) :
    listObj signedObj ([(T, true)] ++ (l.map a ++ [(T, false)])) ⟶
      listObj signedObj (l.map a) :=
  (castIso signedObj (by simp)).hom ≫
    blockOp signedObj [] (wordCrossingBar signedObj a (T, true) c l) [(T, false)] ≫
      (castIso signedObj (by simp)).hom ≫
    blockOp signedObj (l.map a) (capOp signedObj (t := (T, true)) (t' := (T, false))
      (evaluationTwisted θ T)) [] ≫ (castIso signedObj (by simp)).hom

/-- **Two runs round a morphism are the loop round it.** -/
theorem runs_eq_loop (c : ∀ i, signedObj (a i) ⊗ T ⟶ T ⊗ signedObj (a i))
    (c' : ∀ i, T ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ T) (l : List ι)
    (f : listObj signedObj (l.map a) ⟶ listObj signedObj (l.map a)) :
    runOpen c l ≫ blockOp signedObj [(T, true)] f [(T, false)] ≫ runShut θ c' l =
      loop θ (lineCrossing signedObj a (T, true) c l ≫ T ◁ f ≫
        lineCrossingBar signedObj a (T, true) c' l) := by
  have hG := loopBlocks_eq signedObj a (T, true) c c' l (𝟙 T) f
  have hid : listWhiskerLeft signedObj (l.map a) (a := [(T, true)]) (b := [(T, true)])
      ((ρ_ (signedObj (T, true))).hom ≫ 𝟙 (signedObj (T, true)) ≫
        (ρ_ (signedObj (T, true))).inv) = 𝟙 _ :=
    (congrArg (listWhiskerLeft signedObj (l.map a)) (show _ = 𝟙 (listObj signedObj [(T, true)]) by
      exact (congrArg _ (Category.id_comp _)).trans (Iso.hom_inv_id _))).trans
        (listWhiskerLeft_id _ _ _)
  erw [hid, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp] at hG
  have hclosed := closedBlocks_eq signedObj (t := (T, true)) (t' := (T, false)) (l.map a)
    (l.map a) (η_ T (Tᘁ : V)) (evaluationTwisted θ T)
    (wordCrossing signedObj a (T, true) c l ≫ T ◁ f ≫
      wordCrossingBar signedObj a (T, true) c' l)
    (by simp) (by simp) (by simp) (by simp)
  rw [loop]
  erw [← hG]
  refine Eq.trans ?_ hclosed
  rw [blockOp_comp]
  erw [blockOp_comp signedObj [] (a := (T, true) :: l.map a) (b := (T, true) :: l.map a)
    (c := l.map a ++ [(T, true)]) (T ◁ f) (wordCrossingBar signedObj a (T, true) c' l)]
  erw [show blockOp signedObj [] (a := (T, true) :: l.map a) (b := (T, true) :: l.map a) (T ◁ f)
      [(T, false)] = _ from blockOp_listWhiskerLeft signedObj [(T, true)] f [(T, false)]]
  simp only [runOpen, runShut, Category.assoc]

variable [Preadditive V] [MonoidalPreadditive V] {k : Type w} [Field k] [Linear k V]
  [MonoidalLinear k V] {A B : Boundary V}

/-- **Two layers drawn round a block.**  When the pieces between six levels are, from the bottom,
the run of layer `i`, inside it the run of layer `j`, inside both a morphism `f`, and the two runs
back, the piece over all of them is the loops at rest round `f` between the weights of the
gaps. -/
theorem planarValue_layerRuns (hθ : TensorCat.IsRibbon θ) (D : SpecialOrbifoldDatum k θ) {n : ℕ}
    {sl : Fin n → V} {i j : Fin 2} (hij : i ≠ j) {l : List ι}
    {c d : ∀ x, signedObj (a x) ⊗ D.T ⟶ D.T ⊗ signedObj (a x)}
    {c' d' : ∀ x, D.T ⊗ signedObj (a x) ⟶ signedObj (a x) ⊗ D.T}
    (hi : (l.map fun x => (⟨a x, c x, c' x⟩ : LineLetter (C := V) D.T)) =
      blockLetters D sl i true)
    (hj : (l.map fun x => (⟨a x, d x, d' x⟩ : LineLetter (C := V) D.T)) =
      blockLetters D sl j true)
    (f : listObj signedObj (l.map a) ⟶ listObj signedObj (l.map a))
    (E : Diagram A B) {z : Fin 6 → ℝ} (hz : StrictMono z) (h0 : 0 ≤ z 0) (h1 : z 5 ≤ 1)
    {X : Fin 6 → Boundary V} (hX : ∀ k, (X k).IsCentred)
    (hcut : ∀ k, E.toSurface.IsCut (z k) ∧
      (X k).toSurface.IsSection E.toSurface.figure (z k))
    (hend : (X 0).colWord = l.map a ∧ (X 5).colWord = l.map a)
    (hout : (X 1).colWord = [(D.T, true)] ++ (l.map a ++ [(D.T, false)]) ∧
      (X 4).colWord = [(D.T, true)] ++ (l.map a ++ [(D.T, false)]))
    (hin : (X 2).colWord =
        [(D.T, true)] ++ (([(D.T, true)] ++ (l.map a ++ [(D.T, false)])) ++ [(D.T, false)]) ∧
      (X 3).colWord =
        [(D.T, true)] ++ (([(D.T, true)] ++ (l.map a ++ [(D.T, false)])) ++ [(D.T, false)]))
    (h₀ : ∀ P : Diagram (X 0) (X 1), IsPiece P E (z 0) (z 1) →
      planarValue hθ P (hX 0) (hX 1) = (castIso signedObj hend.1).hom ≫ runOpen c l ≫
        (castIso signedObj hout.1.symm).hom)
    (h₁ : ∀ P : Diagram (X 1) (X 2), IsPiece P E (z 1) (z 2) →
      planarValue hθ P (hX 1) (hX 2) = (castIso signedObj hout.1).hom ≫
        blockOp signedObj [(D.T, true)] (runOpen d l) [(D.T, false)] ≫
          (castIso signedObj hin.1.symm).hom)
    (h₂ : ∀ P : Diagram (X 2) (X 3), IsPiece P E (z 2) (z 3) →
      planarValue hθ P (hX 2) (hX 3) = (castIso signedObj hin.1).hom ≫
        blockOp signedObj [(D.T, true)] (blockOp signedObj [(D.T, true)] f [(D.T, false)])
          [(D.T, false)] ≫ (castIso signedObj hin.2.symm).hom)
    (h₃ : ∀ P : Diagram (X 3) (X 4), IsPiece P E (z 3) (z 4) →
      planarValue hθ P (hX 3) (hX 4) = (castIso signedObj hin.2).hom ≫
        blockOp signedObj [(D.T, true)] (runShut θ d' l) [(D.T, false)] ≫
          (castIso signedObj hout.2.symm).hom)
    (h₄ : ∀ P : Diagram (X 4) (X 5), IsPiece P E (z 4) (z 5) →
      planarValue hθ P (hX 4) (hX 5) = (castIso signedObj hout.2).hom ≫ runShut θ c' l ≫
        (castIso signedObj hend.2.symm).hom)
    (P : Diagram (X 0) (X 5)) (hP : IsPiece P E (z 0) (z 5)) :
    let S := fun s => ((sl s)ᘁ : V)
    let e := castIso signedObj (map_eq_blockWord D hi) ≪≫ blockWordIso D sl
    let U := blockWeight D S i ≪≫ blockWeight D S j
    planarValue hθ P (hX 0) (hX 5) = (castIso signedObj hend.1).hom ≫
      (e.hom ≫ U.hom ≫ restLoop D S i (restLoop D S j (U.inv ≫ (e.inv ≫ f ≫ e.hom) ≫ U.hom)) ≫
        U.inv ≫ e.inv) ≫ (castIso signedObj hend.2.symm).hom := by
  intro S e U
  have cut := fun p q r (hpq : z p < z q) (hqr : z q < z r) (hp : 0 ≤ z p) (hr : z r ≤ 1)
      {φ : listObj signedObj (X p).colWord ⟶ listObj signedObj (X q).colWord}
      {ψ : listObj signedObj (X q).colWord ⟶ listObj signedObj (X r).colWord}
      (hφ : ∀ T : Diagram (X p) (X q), IsPiece T E (z p) (z q) →
        planarValue hθ T (hX p) (hX q) = φ)
      (hψ : ∀ T : Diagram (X q) (X r), IsPiece T E (z q) (z r) →
        planarValue hθ T (hX q) (hX r) = ψ) (T : Diagram (X p) (X r))
      (hT : IsPiece T E (z p) (z r)) =>
    Diagram.planarValue_of_cuts hθ hp hpq hqr hr (hcut p).1 (hcut q).1 (hcut r).1 (hX p) (hX q) (hX r)
      (hcut p).2 (hcut q).2 (hcut r).2 hφ hψ hT
  have lt : ∀ {p q : Fin 6}, p < q → z p < z q := fun h => hz h
  have le0 : ∀ p, 0 ≤ z p := fun p => h0.trans (hz.monotone (Fin.zero_le p))
  have le1 : ∀ p, z p ≤ 1 := fun p => (hz.monotone (Fin.le_last p)).trans h1
  rw [cut 0 4 5 (lt (by decide)) (lt (by decide)) (le0 _) (le1 _)
    (fun P hP => cut 0 1 4 (lt (by decide)) (lt (by decide)) (le0 _) (le1 _) h₀
      (fun P hP => cut 1 3 4 (lt (by decide)) (lt (by decide)) (le0 _) (le1 _)
        (fun P hP => cut 1 2 3 (lt (by decide)) (lt (by decide)) (le0 _) (le1 _) h₁ h₂ P hP)
        h₃ P hP) P hP) h₄ P hP]
  simp only [Category.assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp]
  rw [← reassoc_of% blockOp_comp, ← reassoc_of% blockOp_comp]
  simp only [Category.assoc]
  rw [runs_eq_loop, loop_lineCrossing_eq_layerLoop D hj f, ← Category.assoc (runOpen c l),
    ← Category.assoc (runOpen c l ≫ _), Category.assoc (runOpen c l), runs_eq_loop,
    loop_lineCrossing_eq_layerLoop D hi]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [layerLoop_layerLoop D _ hij]
  simp [e, U, S]

end FieldTheoryResults.Orbifold

end

/-
The value of two layers round a region, on the letters of its sweep.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerSweep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockBoundary

/-!
# Two layers round a region

A picture over the letters of a region is cut at six levels.  Between them are the runs of the
layer outside, of the layer inside, any morphism within, and the two runs back, with the crossings
of the strands of a region.  Its value on the letters of the sweep is then that of the two loops
at rest between the weights of the gaps.

## Main results

* `FieldTheoryResults.Orbifold.exists_sweepValue_layerRuns`: the value of such a picture.
-/

open CategoryTheory MonoidalCategory BraidedCategory Set Autonomous RibbonGraphB
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookPicture (signedIso)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k]
  [Linear k C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Two layers round a region.**  With any morphisms within, and the runs of a layer `i` and
inside it of a layer `j` on the two sides, the value on the letters of the sweep is that of the
loops at rest. -/
theorem exists_sweepValue_layerRuns (hθ : TensorCat.IsRibbon θ) (D : SpecialOrbifoldDatum k θ)
    {g : ℕ} (sl : Fin g → C) {i j : Fin 2} (hij : i ≠ j) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred) (E : Diagram A B)
    (hwA : A.colWord = (regionOrder g).map (regionFactor D.T sl))
    (hwB : B.colWord = (regionOrder g).map (regionFactor D.T sl))
    {z : Fin 4 → ℝ} (hz : StrictMono z) (h0 : 0 < z 0) (h1 : z 3 < 1)
    {X : Fin 4 → Boundary C} (hX : ∀ p, (X p).IsCentred)
    (hcut : ∀ p, E.toSurface.IsCut (z p) ∧
      (X p).toSurface.IsSection E.toSurface.figure (z p))
    (hout : (X 0).colWord = [(D.T, true)] ++
        ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)]) ∧
      (X 3).colWord = [(D.T, true)] ++
        ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)]))
    (hin : (X 1).colWord = [(D.T, true)] ++ (([(D.T, true)] ++
        ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)])) ++ [(D.T, false)]) ∧
      (X 2).colWord = [(D.T, true)] ++ (([(D.T, true)] ++
        ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)])) ++ [(D.T, false)]))
    (h₀ : ∀ P : Diagram A (X 0), IsPiece P E 0 (z 0) → planarValue hθ P hA (hX 0) =
      (castIso signedObj hwA).hom ≫
        runOpen (fun x => (regionPair D sl i x).1) (regionOrder g) ≫
          (castIso signedObj hout.1.symm).hom)
    (h₁ : ∀ P : Diagram (X 0) (X 1), IsPiece P E (z 0) (z 1) →
      planarValue hθ P (hX 0) (hX 1) = (castIso signedObj hout.1).hom ≫
        blockOp signedObj [(D.T, true)]
          (runOpen (fun x => (regionPair D sl j x).1) (regionOrder g)) [(D.T, false)] ≫
          (castIso signedObj hin.1.symm).hom)
    (h₂ : ∃ f : listObj signedObj ((regionOrder g).map (regionFactor D.T sl)) ⟶
        listObj signedObj ((regionOrder g).map (regionFactor D.T sl)),
      ∀ P : Diagram (X 1) (X 2), IsPiece P E (z 1) (z 2) →
        planarValue hθ P (hX 1) (hX 2) = (castIso signedObj hin.1).hom ≫
          blockOp signedObj [(D.T, true)] (blockOp signedObj [(D.T, true)] f [(D.T, false)])
            [(D.T, false)] ≫ (castIso signedObj hin.2.symm).hom)
    (h₃ : ∀ P : Diagram (X 2) (X 3), IsPiece P E (z 2) (z 3) →
      planarValue hθ P (hX 2) (hX 3) = (castIso signedObj hin.2).hom ≫
        blockOp signedObj [(D.T, true)]
          (runShut θ (fun x => (regionPair D sl j x).2) (regionOrder g)) [(D.T, false)] ≫
          (castIso signedObj hout.2.symm).hom)
    (h₄ : ∀ P : Diagram (X 3) B, IsPiece P E (z 3) 1 → planarValue hθ P (hX 3) hB =
      (castIso signedObj hout.2).hom ≫
        runShut θ (fun x => (regionPair D sl i x).2) (regionOrder g) ≫
          (castIso signedObj hwB.symm).hom) :
    let S := fun s => ((sl s)ᘁ : C)
    let U := blockWeight D S i ≪≫ blockWeight D S j
    ∃ M : restBlock D S ⟶ restBlock D S,
      ∀ (eA : A.colWord.map signedObj = (regionWord D.T sl).map sweepObj)
        (eB : B.colWord.map signedObj = (regionWord D.T sl).map sweepObj),
        (Boundary.evalObjIso A ≪≫ signedIso sweepObj eA).inv ≫ E.presentedVal hθ hA hB ≫
            (Boundary.evalObjIso B ≪≫ signedIso sweepObj eB).hom =
          (restWord D sl).hom ≫ (U.hom ≫ restLoop D S i (restLoop D S j M) ≫ U.inv) ≫
            (restWord D sl).inv := by
  intro S U
  obtain ⟨f, h₂⟩ := h₂
  let z' : Fin 6 → ℝ := ![0, z 0, z 1, z 2, z 3, 1]
  let X' : Fin 6 → Boundary C := ![A, X 0, X 1, X 2, X 3, B]
  have hz' : StrictMono z' := by
    refine Fin.strictMono_iff_lt_succ.2 fun p => ?_
    fin_cases p
    exacts [h0, hz (by decide), hz (by decide), hz (by decide), h1]
  have hX' : ∀ p, (X' p).IsCentred := fun p => by
    fin_cases p
    exacts [hA, hX 0, hX 1, hX 2, hX 3, hB]
  have hcut' : ∀ p, E.toSurface.IsCut (z' p) ∧
      (X' p).toSurface.IsSection E.toSurface.figure (z' p) := fun p => by
    fin_cases p
    exacts [⟨by simpa [z', level] using E.toSurface.isCut_level false,
        by simpa [z', X', level] using E.toSurface.isSection_level false⟩,
      hcut 0, hcut 1, hcut 2, hcut 3,
      ⟨by simpa [z', level] using E.toSurface.isCut_level true,
        by simpa [z', X', level] using E.toSurface.isSection_level true⟩]
  have hE : IsPiece E E 0 1 := by
    rw [DefectTQFT.FrobeniusNetwork.IsPiece, ← E.figure_toSurface, SurfaceDiagram.slabPart_figure]
  set e := castIso signedObj (map_eq_blockWord D (map_regionOrder_pair D sl i)) ≪≫
    blockWordIso D sl with he
  have hv : planarValue hθ E hA hB = (castIso signedObj hwA).hom ≫
      (e.hom ≫ U.hom ≫ restLoop D S i (restLoop D S j (U.inv ≫ (e.inv ≫ f ≫ e.hom) ≫ U.hom)) ≫
        U.inv ≫ e.inv) ≫ (castIso signedObj hwB.symm).hom :=
    planarValue_layerRuns (z := z') (X := X') hθ D hij (map_regionOrder_pair D sl i)
      (map_regionOrder_pair D sl j) f E hz' le_rfl le_rfl hX' hcut' ⟨hwA, hwB⟩ hout hin
      h₀ h₁ h₂ h₃ h₄ E hE
  refine ⟨U.inv ≫ (e.inv ≫ f ≫ e.hom) ≫ U.hom, fun eA eB => ?_⟩
  have hsweep : (Boundary.evalObjIso A ≪≫ signedIso sweepObj eA).inv ≫ E.presentedVal hθ hA hB ≫
      (Boundary.evalObjIso B ≪≫ signedIso sweepObj eB).hom =
      (signedIso sweepObj eA).inv ≫ planarValue hθ E hA hB ≫ (signedIso sweepObj eB).hom := by
    simp [planarValue]
  rw [hsweep, hv]
  have he' : e = eqToIso ((congrArg (listObj signedObj)
      (map_eq_blockWord D (map_regionOrder_pair D sl i))).trans (blockWord_obj D sl)) ≪≫
        restWord D sl :=
    Iso.ext (by simp [he, castIso, blockWordIso_eq_restWord D sl (blockWord_obj D sl)])
  simp [he', castIso, signedIso, U, S]

end FieldTheoryResults.Orbifold

end

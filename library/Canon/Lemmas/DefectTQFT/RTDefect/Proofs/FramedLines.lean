import Canon.Lemmas.DefectTQFT.RTDefect.Proofs.SourceData
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.FurtherTheory.RTDefect.FramedMultimodule

/-!
# Framed lines

If all lines have frames, a line over a list of algebras is any module over their tensor product,
and a line that meets no surface any object.  Here such a line has one more surface, which is
labelled by the unit and gives the frame.

* `DefectTQFT.RTDefect.exists_framedLabel`: every framed line is exactly one label.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory FurtherTheory.RTDefect
open FurtherNotions.RTDefect

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open CyclicMultimodule

variable {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)

attribute [local instance] FrobeniusObj.instTensorUnit in
/-- The unit as the algebra of transparent surfaces. -/
def SourceSurface.unit : SourceSurface B :=
  letI := twistPivotal B.twist B.isRibbon.1
  { obj := 𝟙_ B.Obj
    isDeltaSeparableSymmetric := isDeltaSeparableSymmetric_tensorUnit B.isRibbon.1 }

/-- **Framed lines.**  For one ribbon category every module over the tensor product of a list of
algebras with signs, in particular every object for the empty list, is the object of exactly one
label of lines with one more transparent surface before those of the list. -/
theorem exists_framedLabel [Limits.HasFiniteBiproducts B.Obj] (hB : IsSplitSemisimple k B.Obj) :
    ∃ (P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist)
      (E : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}), RegionProduct k fun _ : Fin n => B.twist)
      (hP : Function.Injective (algebraWall P (fun _ => B.isRibbon) ⟨⟩))
      (W : Set (WallLabel P)) (f : DefectMap (sourceData B) (rtDefectData P E (some W))),
      (∀ i, i ≠ 0 → (f.label i).Bijective) ∧
      (∀ x : Σ n, SourceLine B n, (f.label 1 x).1 = regionLine _ _ ((lineFunctor P E
        (fun _ => B.isRibbon) ⟨⟩ x.2.surfaces fun _ _ h => hP h).obj x.2.multimodule)) ∧
      ∀ {n : ℕ} (a : Fin n → SourceSurface B × ℤˣ), ∃ s : ℤˣ,
        ∀ N : CategoryTheory.Mod B.Obj
            (tensorAlgebra fun i => signedAlgebra B SourceSurface.algebra (a i)).X,
          ∃! x : (rtDefectData P E (some W)).Label 1,
            ∃ M : CyclicMultimodule B SourceSurface.algebra
                (Fin.cons (SourceSurface.unit B, s) a : Fin (n + 1) → SourceSurface B × ℤˣ),
              M.tailMod = N ∧ x.1 = regionLine _ _ ((lineFunctor P E
                (fun _ => B.isRibbon) ⟨⟩ _ fun _ _ h => hP h).obj M) := by
  obtain ⟨P, E, hP, _, f, rfl, hf, -, hx⟩ := exists_defectMap_sourceData B hB
  refine ⟨P, E, hP, _, f, hf, hx, fun {n} a => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, IsAsymmetric (Fin.cons (SourceSurface.unit B, s) a : Fin (n + 1) → _) :=
    (isAsymmetric_cons_or a fun h => absurd (congrArg Prod.snd h : (1 : ℤˣ) = -1)
      (by decide)).elim (⟨1, ·⟩) (⟨-1, ·⟩)
  have hb := bijective_tailMod (B := B) (alg := SourceSurface.algebra)
    (inferInstanceAs (IsIso (𝟙 (𝟙_ B.Obj)))) hs
  refine ⟨s, fun N => ?_⟩
  obtain ⟨M, hM, hM'⟩ := hb.existsUnique N
  refine ⟨⟨_, fun _ => ⟨_, rfl⟩⟩, ⟨M, hM, rfl⟩, ?_⟩
  rintro x ⟨M', h, hx'⟩
  obtain rfl := hM' M' h
  exact Subtype.ext hx'

end DefectTQFT.RTDefect

end

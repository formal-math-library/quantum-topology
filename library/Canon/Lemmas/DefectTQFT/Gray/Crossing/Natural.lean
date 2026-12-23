/-
Naturality of the crossing.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Atoms
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Gray.Crossing.HoledComp
import Canon.Lemmas.DefectTQFT.Gray.Crossing.HoledConvert
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripsStraight
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripsSwapped
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Rows
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws

/-!
# Naturality of the crossing

Two spheres in strips, composed in either order with the crossing on the other side, are holed
balls with the shares of the two orders at the two ends, so they are equal.

## Main results

* `DefectTQFT.Presentation.crossing_natural`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

namespace Presentation

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)
  (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')

include hglyph in
/-- Strips in the order of the Gray product make a holed ball. -/
theorem isHoledBall_straightStrips :
    P.IsHoledBall
      ((((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil (f := g))).toHom) ≫
            (P.box X X' (.nil (f := g)) (.nil (f := g))).toHom) ⊗ₘ
          ((λ_ _).inv ≫ ((P.idBall (.nil (f := f'))).toHom ▷ P.sphere Y Y') ≫
            (P.box (.nil (f := f')) (.nil (f := f')) Y Y').toHom)) ≫
        (P.hcomp (X.box (.nil (f := g))) (X'.box (.nil (f := g)))
          (StepSequence.box (.nil (f := f')) Y) (StepSequence.box (.nil (f := f')) Y')).toHom)
      (crossingShare X Y false) (crossingShare X' Y' false) := by
  obtain ⟨F, hF, ε, hε, hsh⟩ := P.exists_isFrameNormal_straightStrips hglyph X X' Y Y'
  refine IsHoledBall.of_frame (F := F) (k₀ := 0) (k₁ := 0) (N := 3) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by simpa using hF) ⟨ε, hε, fun r => ?_⟩
  simp only [StepSequence.length_gens_comp, StepSequence.length_gens_box_nil,
    StepSequence.length_gens_nil_box, Nat.cast_add, sub_zero]
  exact hsh r

include hglyph in
/-- Strips in the opposite order, after a braiding, make a holed ball. -/
theorem isHoledBall_swappedStrips :
    P.IsHoledBall
      ((β_ (P.sphere X X') (P.sphere Y Y')).hom ≫
        (((λ_ _).inv ≫ ((P.idBall (.nil (f := f))).toHom ▷ P.sphere Y Y') ≫
              (P.box (.nil (f := f)) (.nil (f := f)) Y Y').toHom) ⊗ₘ
            ((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil (f := g'))).toHom) ≫
              (P.box X X' (.nil (f := g')) (.nil (f := g'))).toHom)) ≫
          (P.hcomp (StepSequence.box (.nil (f := f)) Y) (StepSequence.box (.nil (f := f)) Y')
            (X.box (.nil (f := g'))) (X'.box (.nil (f := g')))).toHom)
      (crossingShare X Y true) (crossingShare X' Y' true) := by
  obtain ⟨k₀, k₁, N, ε, F, hε, h₀, h₀', h₁, h₁', hF, hbot, htop⟩ :=
    P.exists_isFrameNormal_stripsSwapped hglyph X X' Y Y'
  refine IsHoledBall.of_frame (F := F) h₀ h₀' (by linarith) (by linarith) hF.braiding
    ⟨ε, hε, fun r => ?_⟩
  simp only [StepSequence.length_gens_comp, StepSequence.length_gens_box_nil,
    StepSequence.length_gens_nil_box, Nat.cast_add]
  exact ⟨fun hr => hbot r hr, fun hr => htop r hr⟩

include hglyph in
/-- The crossing is natural. -/
theorem crossing_natural :
    (((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil (f := g))).toHom) ≫
          (P.box X X' (.nil (f := g)) (.nil (f := g))).toHom) ⊗ₘ
        ((λ_ _).inv ≫ ((P.idBall (.nil (f := f'))).toHom ▷ P.sphere Y Y') ≫
          (P.box (.nil (f := f')) (.nil (f := f')) Y Y').toHom)) ≫
      (P.hcomp (X.box (.nil (f := g))) (X'.box (.nil (f := g)))
        (StepSequence.box (.nil (f := f')) Y) (StepSequence.box (.nil (f := f')) Y')).toHom ≫
      (ρ_ _).inv ≫ (_ ◁ (P.crossing X' Y').toHom) ≫ (P.vcomp _ _ _).toHom =
    (β_ (P.sphere X X') (P.sphere Y Y')).hom ≫
      (((λ_ _).inv ≫ ((P.idBall (.nil (f := f))).toHom ▷ P.sphere Y Y') ≫
            (P.box (.nil (f := f)) (.nil (f := f)) Y Y').toHom) ⊗ₘ
          ((ρ_ _).inv ≫ (P.sphere X X' ◁ (P.idBall (.nil (f := g'))).toHom) ≫
            (P.box X X' (.nil (f := g')) (.nil (f := g'))).toHom)) ≫
        (P.hcomp (StepSequence.box (.nil (f := f)) Y) (StepSequence.box (.nil (f := f)) Y')
          (X.box (.nil (f := g'))) (X'.box (.nil (f := g')))).toHom ≫
        (λ_ _).inv ≫ ((P.crossing X Y).toHom ▷ _) ≫ (P.vcomp _ _ _).toHom := by
  have e := ((P.isHoledBall_straightStrips hglyph X X' Y Y').after hglyph
    (P.isLaneBall_crossing hglyph X' Y')).eq
    ((IsHoledBall.before hglyph (P.isLaneBall_crossing hglyph X Y)
      (P.isHoledBall_swappedStrips hglyph X X' Y Y')))
  simpa only [Category.assoc] using e

end Presentation

end DefectTQFT

end

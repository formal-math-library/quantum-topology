/-
A cut along a circle at a smaller width.
-/
import Canon.Lemmas.DefectTQFT.FRS.FoldedData

/-!
# A cut at a smaller width

A world sheet cut along a circle at the width `r` is one cut at every smaller width, with the
same sheet, rest and caps: the parts of the caps left out are in the rest.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.CircleCut.narrow`: the cut at a smaller width.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.narrow`: the collar at a smaller width.
* `DefectTQFT.FRS.CircleCut.IsFoldedData.narrow`: it has the same data of the handles.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Cut

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C}
  {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

/-- A collar of a circle is one at every smaller width. -/
theorem IsCircleCollar.narrow (hf : IsCircleCollar X f r) {w : ℝ} (hw : 0 < w) (hwr : w ≤ r) :
    IsCircleCollar X f w :=
  have hsub : equatorialAnnulus w ⊆ equatorialAnnulus r := fun _ hp =>
    ⟨hp.1, hp.2.trans_le hwr⟩
  { width := ⟨hw, hwr.trans_lt hf.width.2⟩
    contMDiffOn :=
      let ⟨O, hO, hsO, h⟩ := hf.contMDiffOn
      ⟨O, hO, hsub.trans hsO, h⟩
    injOn := hf.injOn.mono hsub
    positive := fun p hp => hf.positive p (hsub hp)
    interior := (image_mono hsub).trans hf.interior
    bulk_notMem := hf.bulk_notMem }

/-- A cut at a smaller width. -/
def CircleCut.narrow (Y : CircleCut X f r i j i' j' φ φ') (hf : IsCircleCollar X f r) {w : ℝ}
    (hw : 0 < w) (hwr : w ≤ r) : CircleCut X f w i j i' j' φ φ' :=
  have hsub : ∀ b, sphereCap w b ⊆ sphereCap r b := fun _ _ hp =>
    ⟨hp.1, (neg_le_neg hwr).trans_lt hp.2⟩
  { Y with
    collar := hf.narrow hw hwr
    cap_smooth := fun b =>
      let ⟨O, hO, hsO, h⟩ := Y.cap_smooth b
      ⟨O, hO, (hsub b).trans hsO, h⟩
    cap_positive := fun b p hp => Y.cap_positive b p (hsub b hp)
    cap_injective := fun b c p q hp hq h => Y.cap_injective b c p q (hsub b hp) (hsub c hq) h
    overlap := fun x hx b p hp => Y.overlap x hx b p (hsub b hp)
    cover := fun y => by
      rcases Y.cover y with h | ⟨b, p, hp, h⟩
      · exact Or.inl h
      by_cases hw' : -w < side b * p.2.2
      · exact Or.inr ⟨b, p, ⟨hp.1, hw'⟩, h⟩
      have hneg : side b * p.2.2 < 0 := by linarith
      have hlt : |p.2.2| < r := by
        have h2 := hp.2
        rw [abs_lt]
        cases b <;> simp [side] at h2 hneg <;> constructor <;> linarith
      have hne : f p ∉ f '' equator := by
        rintro ⟨q, hq, e⟩
        have e' : q = p := hf.injOn
          (show q ∈ equatorialAnnulus r from ⟨hq.1, by rw [hq.2, abs_zero]; exact hf.width.1⟩)
          (show p ∈ equatorialAnnulus r from ⟨hp.1, hlt⟩) e
        rw [← e', hq.2, mul_zero] at hneg
        exact lt_irrefl _ hneg
      exact Or.inl ⟨f p, hne, ((Y.overlap _ hne b p hp).2 ⟨hneg, rfl⟩).trans h⟩ }

end Cut

section Handles

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier}
  {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {Y : CircleCut X f r i j i' j' φ φ'} {θ : 𝟭 C ≅ 𝟭 C} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ}
  {D : Double X} {D' : Double Y.sheet} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

/-- The cut at a smaller width has the same data of the handles. -/
theorem CircleCut.IsFoldedData.narrow (hH : Y.IsFoldedData θ e e' D D' P glue)
    (hf : IsCircleCollar X f r) {w : ℝ} (hw : 0 < w) (hwr : w ≤ r) :
    (Y.narrow hf hw hwr).IsFoldedData θ e e' D D' P glue :=
  hH

end Handles

end DefectTQFT.FRS

end

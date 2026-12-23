/-
A loop between seams, turned half way round.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleAssoc

/-!
# Turning a segment

An endomorphism of `m ≫ d` turns half way round by the two pairs of adjunctions of `m` and `d`.
A loop between the seams of one side turns into the loop between the seams of the other side: the
segment twists made with the two Frobeniusators are the rotations of one another.

## Main definitions

* `BordismPresentation.rotate`: the rotation of an endomorphism of `m ≫ d`.

## Main results

* `BordismPresentation.rotate_segment`: the rotation of a loop between seams.
-/

universe w v u

open CategoryTheory Bicategory

namespace BordismPresentation

open Planar

variable {B : Type u} [Bicategory.{w, v} B] {a b s t : B} {m : b ⟶ a} {d : a ⟶ b}
  {dr : b ⟶ s} {mr : s ⟶ b} {dl : b ⟶ t} {ml : t ⟶ b} {a₀ : s ⟶ t} {a₁ : t ⟶ s}

/-- An endomorphism of `m ≫ d` turned half way round. -/
def rotate (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
    (X : m ≫ d ⟶ m ≫ d) : m ≫ d ⟶ m ≫ d :=
  𝟙 _ ⊗≫ (m ≫ d) ◁ η ⊗≫ (m ≫ d) ◁ (m ◁ εd) ▷ d ⊗≫ (m ≫ d) ◁ X ▷ (m ≫ d) ⊗≫
    m ◁ ε ▷ (d ≫ m ≫ d) ⊗≫ ηd ▷ (m ≫ d) ⊗≫ 𝟙 _

/-- **A loop between the seams of one side turns into the loop between those of the other.** -/
theorem rotate_segment (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d)
    (ε : d ≫ m ⟶ 𝟙 a) (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (ur : 𝟙 b ⟶ dr ≫ mr) (cr : dr ≫ mr ⟶ 𝟙 b) (ηr : 𝟙 s ⟶ mr ≫ dr)
    (hzr : leftZigzag ηr cr = (λ_ mr).hom ≫ (ρ_ mr).inv)
    (ul : 𝟙 b ⟶ dl ≫ ml) (cl : dl ≫ ml ⟶ 𝟙 b)
    (α : mr ≫ m ≅ a₀ ≫ ml ≫ m) (β : ml ≫ m ≅ a₁ ≫ mr ≫ m) (k : a₁ ≫ a₀ ≅ 𝟙 t)
    (hβ : β.hom = 𝟙 _ ⊗≫ k.inv ▷ (ml ≫ m) ⊗≫ a₁ ◁ α.inv)
    (hr : closeSeam η cr α.inv ≫ openSeam ηd ur α.hom = 𝟙 _)
    (hl : openSeam ηd ul β.hom ≫ closeSeam η cl β.inv = 𝟙 _)
    {e : 𝟙 t ⟶ 𝟙 t} {f : 𝟙 s ⟶ 𝟙 s} (hmove : inLoop f a₀ = outLoop a₀ e) :
    rotate εd ηd η ε
        (openSeam ηd ul β.hom ≫ dl ◁ inLoop e (a₁ ≫ mr) ≫ closeSeam η cl β.inv) =
      openSeam ηd ur α.hom ≫ dr ◁ inLoop f (a₀ ≫ ml) ≫ closeSeam η cr α.inv := by
  have hC := seamMate_closeSeam ηd η ε ηr cr hzr cl α β k hβ (ul ≫ dl ◁ inLoop e ml)
  have hG := openSeam_eq_seamMate εd ηd η ε hd h' ur cr ηr hzr ul cl α β k hβ hr hl
  generalize seamMate η ε ηr cl β k = σ at hC hG
  have hf : dr ◁ inLoop f (a₀ ≫ ml) = 𝟙 _ ⊗≫ (dr ≫ a₀) ◁ inLoop e ml ⊗≫ 𝟙 _ := by
    rw [inLoop_comp₁, hmove, outLoop_whiskerRight]; bicategory
  have hopen : openSeam ηd ur α.hom ≫ dr ◁ inLoop f (a₀ ≫ ml) =
      𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ (ul ≫ dl ◁ inLoop e ml) ⊗≫ m ◁ σ ▷ ml ⊗≫
        ηd ▷ (dr ≫ a₀ ≫ ml) ⊗≫ 𝟙 (dr ≫ a₀ ≫ ml) := by
    rw [hG, hf]
    generalize inLoop e ml = L
    calc _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ ul ⊗≫ m ◁ σ ▷ ml ⊗≫
          (ηd ▷ ((dr ≫ a₀) ≫ ml) ≫ 𝟙 b ◁ ((dr ≫ a₀) ◁ L)) ⊗≫ 𝟙 (dr ≫ a₀ ≫ ml) := by bicategory
      _ = 𝟙 (m ≫ d) ⊗≫ (m ≫ d) ◁ ul ⊗≫ m ◁ (σ ▷ ml ≫ (d ≫ dr ≫ a₀) ◁ L) ⊗≫
          ηd ▷ (dr ≫ a₀ ≫ ml) ⊗≫ 𝟙 (dr ≫ a₀ ≫ ml) := by
          rw [← whisker_exchange]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  conv_rhs => rw [← Category.assoc, hopen, hC]
  have hm : (𝟙 m ⊗≫ (ul ≫ dl ◁ inLoop e ml) ▷ m ⊗≫ dl ◁ β.hom ⊗≫
      𝟙 ((dl ≫ a₁ ≫ mr) ≫ m)) =
      𝟙 m ⊗≫ m ◁ εd ⊗≫ (openSeam ηd ul β.hom ≫ dl ◁ inLoop e (a₁ ≫ mr)) ▷ m ⊗≫
        𝟙 ((dl ≫ a₁ ≫ mr) ≫ m) := by
    calc _ = 𝟙 m ⊗≫ ul ▷ m ⊗≫ dl ◁ (inLoop e (ml ≫ m) ≫ β.hom) ⊗≫
          𝟙 ((dl ≫ a₁ ≫ mr) ≫ m) := by rw [inLoop_comp₁]; bicategory
      _ = (𝟙 m ⊗≫ ul ▷ m ⊗≫ dl ◁ β.hom ⊗≫ 𝟙 ((dl ≫ a₁ ≫ mr) ≫ m)) ⊗≫
          (dl ◁ inLoop e (a₁ ≫ mr)) ▷ m ⊗≫ 𝟙 ((dl ≫ a₁ ≫ mr) ≫ m) := by
          rw [inLoop_natural e β.hom]; simp only [inLoop]; bicategory
      _ = _ := by rw [← openSeam_whiskerRight εd ηd hd]; bicategory
  rw [hm]
  simp only [rotate]
  bicategory

end BordismPresentation

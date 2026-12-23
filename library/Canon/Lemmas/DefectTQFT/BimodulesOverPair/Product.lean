/-
The idempotent of the tensor product of two bimodules over a pair of algebras.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Actions
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Averaging

/-!
# The idempotent of a product of bimodules over a pair

For commutative Δ-separable Frobenius algebras `A` and `B` and two `A`–`B`-bimodules `X`, `Y`,
averaging the actions of `A` and of `B` on `X ⊗ Y` gives an idempotent bimodule endomorphism
after which the actions are balanced and which fixes every balanced morphism.

* `DefectTQFT.pairProjector`: this endomorphism.
* `DefectTQFT.pairBimod`, `DefectTQFT.pairProjectorHom`: as a map of bimodules.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B]

/-- The projector of the tensor product over `(A, B)`: the legs of the copairing of `A` act
from the left, one on each factor, and those of `B` from the right. -/
def pairProjector (X Y : Bimod (Mon.mk A) (Mon.mk B)) : X.X ⊗ Y.X ⟶ X.X ⊗ Y.X :=
  averageLeft (pairLeftFst X Y) (pairLeftSnd X Y) ≫
    averageRight (pairRightFst X Y) (pairRightSnd X Y)

/-- `X ⊗ Y` as a bimodule through the outer actions. -/
abbrev pairBimod (X Y : Bimod (Mon.mk A) (Mon.mk B)) : Bimod (Mon.mk A) (Mon.mk B) where
  X := X.X ⊗ Y.X
  actLeft := pairLeftFst X Y
  actRight := pairRightSnd X Y
  one_actLeft := pairLeftFst_one X Y
  left_assoc := pairLeftFst_mul X Y
  actRight_one := pairRightSnd_one X Y
  right_assoc := pairRightSnd_mul X Y
  middle_assoc := pairLeftFst_pairRightSnd X Y

variable (X Y : Bimod (Mon.mk A) (Mon.mk B))

/-- The two averages commute. -/
theorem averageRight_averageLeft :
    averageRight (pairRightFst X Y) (pairRightSnd X Y) ≫
        averageLeft (pairLeftFst X Y) (pairLeftSnd X Y) =
      averageLeft (pairLeftFst X Y) (pairLeftSnd X Y) ≫
        averageRight (pairRightFst X Y) (pairRightSnd X Y) := by
  have h₁ := act_averageRight (pairLeftFst_pairRightFst X Y) (pairLeftFst_pairRightSnd X Y)
  have h₂ := act_averageRight (pairLeftSnd_pairRightFst X Y) (pairLeftSnd_pairRightSnd X Y)
  generalize averageRight (pairRightFst X Y) (pairRightSnd X Y) = r at *
  simp only [averageLeft, Category.assoc]
  rw [← h₁, ← whiskerLeft_comp_assoc A (pairLeftSnd X Y) r, ← h₂, whiskerLeft_comp_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

variable (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

include hA hB in
/-- The projector fixes balanced morphisms. -/
theorem pairProjector_comp {Z : E} (h : X.X ⊗ Y.X ⟶ Z) (hh : IsBalancedOverPair X Y h) :
    pairProjector X Y ≫ h = h := by
  rw [pairProjector, Category.assoc,
    averageRight_comp hB (pairRightFst_one X Y) (pairRightFst_mul X Y) h hh.2,
    averageLeft_comp hA (pairLeftSnd_one X Y) (pairLeftSnd_mul X Y) h hh.1]

include hA hB in
/-- The projector, whiskered, fixes morphisms that are balanced in the first two factors. -/
theorem pairProjector_whiskerRight_comp {L Z : E} (h : (X.X ⊗ Y.X) ⊗ L ⟶ Z)
    (hl : pairLeftFst X Y ▷ L ≫ h = pairLeftSnd X Y ▷ L ≫ h)
    (hr : pairRightFst X Y ▷ L ≫ h = pairRightSnd X Y ▷ L ≫ h) :
    pairProjector X Y ▷ L ≫ h = h := by
  rw [pairProjector, comp_whiskerRight, Category.assoc,
    averageRight_whiskerRight_comp hB (pairRightFst_one X Y) (pairRightFst_mul X Y) h hr,
    averageLeft_whiskerRight_comp hA (pairLeftSnd_one X Y) (pairLeftSnd_mul X Y) h hl]

include hA hB in
/-- The projector, whiskered, fixes morphisms that are balanced in the last two factors. -/
theorem pairProjector_whiskerLeft_comp {L Z : E} (h : L ⊗ X.X ⊗ Y.X ⟶ Z)
    (hl : L ◁ pairLeftFst X Y ≫ h = L ◁ pairLeftSnd X Y ≫ h)
    (hr : L ◁ pairRightFst X Y ≫ h = L ◁ pairRightSnd X Y ≫ h) :
    L ◁ pairProjector X Y ≫ h = h := by
  rw [pairProjector, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    averageRight_whiskerLeft_comp hB (pairRightFst_one X Y) (pairRightFst_mul X Y) h hr,
    averageLeft_whiskerLeft_comp hA (pairLeftSnd_one X Y) (pairLeftSnd_mul X Y) h hl]

variable [IsCommMonObj A] [IsCommMonObj B]

/-- The projector is balanced. -/
theorem pairProjector_balanced : IsBalancedOverPair X Y (pairProjector X Y) := by
  have hl := averageLeft_balanced (pairLeftSnd_mul X Y) (pairLeftFst_mul X Y) (pairLeft_comm X Y)
  have hr := averageRight_balanced (pairRightFst_mul X Y) (pairRightSnd_mul X Y)
    (pairRight_comm X Y)
  constructor
  · simp only [pairProjector]
    rw [reassoc_of% hl]
  · have h₁ := averageLeft_act (pairLeftFst_pairRightFst X Y) (pairLeftSnd_pairRightFst X Y)
    have h₂ := averageLeft_act (pairLeftFst_pairRightSnd X Y) (pairLeftSnd_pairRightSnd X Y)
    simp only [pairProjector]
    rw [← reassoc_of% h₁, ← reassoc_of% h₂, hr]

include hA hB in
/-- The projector is idempotent. -/
theorem pairProjector_idem : pairProjector X Y ≫ pairProjector X Y = pairProjector X Y :=
  pairProjector_comp X Y hA hB _ (pairProjector_balanced X Y)

omit [IsCommMonObj B] in
/-- The projector commutes with the outer action of `A`. -/
theorem pairProjector_actLeft :
    A ◁ pairProjector X Y ≫ pairLeftFst X Y = pairLeftFst X Y ≫ pairProjector X Y := by
  have h₁ := act_averageRight (pairLeftFst_pairRightFst X Y) (pairLeftFst_pairRightSnd X Y)
  have h₂ : A ◁ averageLeft (pairLeftFst X Y) (pairLeftSnd X Y) ≫ pairLeftFst X Y =
      pairLeftFst X Y ≫ averageLeft (pairLeftFst X Y) (pairLeftSnd X Y) :=
    (averageLeft_comp_first (pairLeftFst_mul X Y)).trans
      (first_comp_averageLeft (pairLeftFst_mul X Y) (pairLeft_comm X Y)).symm
  simp only [pairProjector, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h₁, reassoc_of% h₂]

omit [IsCommMonObj A] in
/-- The projector commutes with the outer action of `B`. -/
theorem pairProjector_actRight :
    pairProjector X Y ▷ B ≫ pairRightSnd X Y = pairRightSnd X Y ≫ pairProjector X Y := by
  have h₁ := averageLeft_act (pairLeftFst_pairRightSnd X Y) (pairLeftSnd_pairRightSnd X Y)
  have h₂ : averageRight (pairRightFst X Y) (pairRightSnd X Y) ▷ B ≫ pairRightSnd X Y =
      pairRightSnd X Y ≫ averageRight (pairRightFst X Y) (pairRightSnd X Y) :=
    (averageRight_comp_second (pairRightSnd_mul X Y)).trans
      (second_comp_averageRight (pairRightSnd_mul X Y) (pairRight_comm X Y)).symm
  simp only [pairProjector, comp_whiskerRight, Category.assoc]
  rw [h₂, reassoc_of% h₁]

/-- The projector as a map of bimodules. -/
def pairProjectorHom : pairBimod X Y ⟶ pairBimod X Y where
  hom := pairProjector X Y
  left_act_hom := (pairProjector_actLeft X Y).symm
  right_act_hom := (pairProjector_actRight X Y).symm

end DefectTQFT

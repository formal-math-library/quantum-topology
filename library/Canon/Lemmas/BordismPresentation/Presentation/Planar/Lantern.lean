/-
The lantern of twists on three inputs of a multiplication with a braiding and a twist.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Segments

/-!
# The lantern of twists

For a multiplication `m` with associator, braiding `c` and twist `θ` which satisfy the balance
equation and the hexagon equation, for `c` and for the reverse braiding, the twists of the three
inputs and of the output of `(m ⊗ 1) ≫ m` are the product of the twists of the three pairs of
inputs, the first and the third being read past the second.  The product
commutes with every 2-cell.

## Main definitions

* `BordismPresentation.Planar.reverseBraid`: the inverse of `c` as a braiding.
* `BordismPresentation.Planar.firstPair`, `lastPair`, `skipPair`: the twists of the pairs.

## Main results

* `BordismPresentation.Planar.atLeft_doubleBraid`: the double braiding of an input with the
  product of the other two.
* `BordismPresentation.Planar.lantern`: the relation.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {A : B}
  {β : Braiding S} (σ : Syllepsis β) (m : S.tensorObj A A ⟶ A)
  (α : leftProduct m ≅ S.assocApp A A A ≫ rightProduct m) (c : m ≅ β.bApp A A ≫ m)

/-- The reverse braiding: `c` undone after the symmetry and its syllepsis. -/
def reverseBraid : m ≅ β.bApp A A ≫ m :=
  (whiskerLeftIso (β.bApp A A) c ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (σ.fullTwistIso A A) m ≪≫ λ_ m).symm

/-- A braiding followed by the inverse of the reverse one is the double braiding. -/
theorem hom_comp_reverseBraid_inv :
    c.hom ≫ (reverseBraid σ m c).inv =
      (BalancedPseudomonoid.doubleBraid σ m c).hom := rfl

/-- The balance equation in terms of loops. -/
theorem outLoop_eq_loops (θ : 𝟙 A ≅ 𝟙 A) (hb : BalancedPseudomonoid.BalanceLaw σ m c θ) :
    outLoop m θ.hom = firstLoop m θ.hom ≫ secondLoop m θ.hom ≫
      (BalancedPseudomonoid.doubleBraid σ m c).hom := by
  refine hb.trans ?_
  conv_rhs => rw [firstLoop, secondLoop, ← Category.assoc, ← inLoop_comp, ← pairLoop_comp,
    Category.comp_id, Category.id_comp]
  simp [inLoop, pairLoop, TensorAssociator.tensorHomIso]

section Hexagon

variable (c' : m ≅ β.bApp A A ≫ m) (H : Hexagonators β)

/-- A braiding of the first input past the product of the other two. -/
def outerBraid : rightProduct m ≅
    β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A ≫ rightProduct m :=
  whiskerLeftIso (S.tensorHom (𝟙 A) m) c' ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (β.bNat (𝟙 A) m) m ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ α

/-- A braiding on the last two inputs. -/
def lastBraid : rightProduct m ≅ S.tensorHom (𝟙 A) (β.bApp A A) ≫ rightProduct m :=
  whiskerRightIso (S.tensorHomIso (Iso.refl (𝟙 A)) c' ≪≫ S.tensorCompLeft A (β.bApp A A) m) m ≪≫
    α_ _ _ _

/-- The side of the hexagon which braids past a product. -/
def hexagonOuter : leftProduct m ≅
    S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A ≫ rightProduct m :=
  α ≪≫ whiskerLeftIso (S.assocApp A A A) (outerBraid m α c')

/-- The side of the hexagon which braids past each factor. -/
def hexagonInner : leftProduct m ≅
    S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A ≫ rightProduct m :=
  innerBraid m c' ≪≫ whiskerLeftIso _ (α ≪≫ whiskerLeftIso _ (lastBraid m c')) ≪≫
    (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
    whiskerRightIso (H.hexR A A A).symm (rightProduct m) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

/-- The hexagon equation says that the two sides agree. -/
theorem hexagonLaw_iff : BalancedPseudomonoid.HexagonLaw H m α c' ↔
    (hexagonOuter m α c').hom = (hexagonInner m α c' H).hom := by
  refine iff_of_eq (congrArg₂ Eq ?_ ?_)
  · simp [hexagonOuter, outerBraid]; bicategory
  · simp [hexagonInner, innerBraid, lastBraid]; bicategory

end Hexagon

variable {σ m α c} {H : Hexagonators β} (hc : BalancedPseudomonoid.HexagonLaw H m α c)
  (hr : BalancedPseudomonoid.HexagonLaw H m α (reverseBraid σ m c))

include hc hr in
/-- The double braiding of the first input with the product of the other two is that with the
third, carried past the second, followed by that with the second. -/
theorem atLeft_doubleBraid :
    atLeft m α (rightOuter m (BalancedPseudomonoid.doubleBraid σ m c).hom) =
      skipFirst m c (atLeft m α (rightInner m (BalancedPseudomonoid.doubleBraid σ m c).hom)) ≫
        leftInner m (BalancedPseudomonoid.doubleBraid σ m c).hom := by
  set d := reverseBraid σ m c with hd
  have hi : (hexagonOuter m α d).inv = (hexagonInner m α d H).inv := by
    rw [Iso.ext ((hexagonLaw_iff m α d H).1 hr)]
  have h : (hexagonOuter m α c).hom ≫ (hexagonOuter m α d).inv =
      (hexagonInner m α c H).hom ≫ (hexagonInner m α d H).inv := by
    rw [(hexagonLaw_iff m α c H).1 hc, hi]
  have houter : (outerBraid m α c).hom ≫ (outerBraid m α d).inv =
      rightOuter m (BalancedPseudomonoid.doubleBraid σ m c).hom := by
    simp [outerBraid, rightOuter, ← hom_comp_reverseBraid_inv, hd]
  have hlast : (lastBraid m c).hom ≫ (lastBraid m d).inv =
      rightInner m (BalancedPseudomonoid.doubleBraid σ m c).hom := by
    simp [lastBraid, rightInner, ← hom_comp_reverseBraid_inv, hd,
      TensorAssociator.tensorHomIso, ← comp_whiskerRight]
    conv_rhs => rw [← Category.comp_id (𝟙 (𝟙 A)), tensorMap₂_comp]
  have hinner : (innerBraid m c).hom ≫ (innerBraid m d).inv =
      leftInner m (BalancedPseudomonoid.doubleBraid σ m c).hom := by
    simp [innerBraid, leftInner, ← hom_comp_reverseBraid_inv, hd,
      TensorAssociator.tensorHomIso, ← comp_whiskerRight]
    conv_rhs => rw [← Category.comp_id (𝟙 (𝟙 A)), tensorMap₂_comp]
  have hl : (hexagonOuter m α c).hom ≫ (hexagonOuter m α d).inv =
      atLeft m α (rightOuter m (BalancedPseudomonoid.doubleBraid σ m c).hom) := by
    rw [atLeft, ← houter]
    simp [hexagonOuter]
  have hrr : (hexagonInner m α c H).hom ≫ (hexagonInner m α d H).inv =
      skipFirst m c (atLeft m α (rightInner m (BalancedPseudomonoid.doubleBraid σ m c).hom)) ≫
        leftInner m (BalancedPseudomonoid.doubleBraid σ m c).hom := by
    rw [skipFirst, atLeft, ← hlast, ← hinner]
    simp [hexagonInner]
  rw [← hl, h, hrr]

variable (m α c) (θ : 𝟙 A ≅ 𝟙 A)

/-- The twist of the first two inputs. -/
def firstPair : leftProduct m ⟶ leftProduct m := leftInner m (outLoop m θ.hom)

/-- The twist of the last two inputs. -/
def lastPair : leftProduct m ⟶ leftProduct m := atLeft m α (rightInner m (outLoop m θ.hom))

/-- The twist of the first and last inputs, the first carried past the second. -/
def skipPair : leftProduct m ⟶ leftProduct m := skipFirst m c (lastPair m α θ)

variable {m α c θ} (hb : BalancedPseudomonoid.BalanceLaw σ m c θ)

include hc hr hb in
/-- **The lantern**: the twists of the three pairs of inputs are the twists of the inputs and of
the output. -/
theorem lantern :
    lastPair m α θ ≫ skipPair m α c θ ≫ firstPair m θ =
      loop₁ m θ.hom ≫ loop₂ m θ.hom ≫ loop₃ m θ.hom ≫ outLoop (leftProduct m) θ.hom := by
  have hlast : lastPair m α θ = loop₂ m θ.hom ≫ loop₃ m θ.hom ≫
      atLeft m α (rightInner m (BalancedPseudomonoid.doubleBraid σ m c).hom) := by
    rw [lastPair, outLoop_eq_loops σ m c θ hb, rightInner_comp, rightInner_comp, atLeft_comp,
      atLeft_comp, atLeft_rightInner_firstLoop, atLeft_rightInner_secondLoop]
  have hskip : skipPair m α c θ = loop₁ m θ.hom ≫ loop₃ m θ.hom ≫
      skipFirst m c (atLeft m α (rightInner m (BalancedPseudomonoid.doubleBraid σ m c).hom)) := by
    rw [skipPair, hlast, skipFirst_comp, skipFirst_comp, skipFirst_loop₂, skipFirst_loop₃]
  have hfirst : firstPair m θ = loop₁ m θ.hom ≫ loop₂ m θ.hom ≫
      leftInner m (BalancedPseudomonoid.doubleBraid σ m c).hom := by
    rw [firstPair, outLoop_eq_loops σ m c θ hb, leftInner_comp, leftInner_comp,
      leftInner_firstLoop, leftInner_secondLoop]
  have hout : outLoop (leftProduct m) θ.hom = loop₁ m θ.hom ≫ lastPair m α θ ≫
      skipFirst m c (atLeft m α (rightInner m (BalancedPseudomonoid.doubleBraid σ m c).hom)) ≫
        leftInner m (BalancedPseudomonoid.doubleBraid σ m c).hom := by
    rw [← atLeft_doubleBraid hc hr, ← atLeft_rightOuter_outLoop m α,
      outLoop_eq_loops σ m c θ hb, rightOuter_comp, rightOuter_comp, atLeft_comp, atLeft_comp,
      atLeft_rightOuter_firstLoop, atLeft_rightOuter_secondLoop]
    rfl
  have h₁ : ∀ η, loop₁ m θ.hom ≫ η = η ≫ loop₁ m θ.hom := fun η => inLoop_natural _ η
  have h₂ : ∀ η, loop₂ m θ.hom ≫ η = η ≫ loop₂ m θ.hom := fun η => inLoop_natural _ η
  have h₃ : ∀ η, loop₃ m θ.hom ≫ η = η ≫ loop₃ m θ.hom := fun η => inLoop_natural _ η
  rw [hout, hskip, hfirst]
  simp only [Category.assoc]
  rw [reassoc_of% h₃ (loop₁ m θ.hom), reassoc_of% h₂ (loop₁ m θ.hom)]
  generalize hK : skipFirst m c (atLeft m α (rightInner m
    (BalancedPseudomonoid.doubleBraid σ m c).hom)) = K
  rw [← reassoc_of% h₁ K, ← reassoc_of% h₂ K, reassoc_of% h₃ (loop₁ m θ.hom),
    reassoc_of% h₃ (loop₂ m θ.hom), ← reassoc_of% h₁ (lastPair m α θ),
    ← reassoc_of% h₁ (lastPair m α θ), ← reassoc_of% h₂ (lastPair m α θ),
    ← reassoc_of% h₃ (lastPair m α θ)]

end BordismPresentation.Planar

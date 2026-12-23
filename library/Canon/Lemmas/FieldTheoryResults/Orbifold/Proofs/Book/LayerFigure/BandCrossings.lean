/-
Bands with the coupon of a layer have the crossings of a region as values.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingTurn
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerSweep

/-!
# The crossings of a layer in bands

A band whose four legs carry one line has as value the coupon, or the coupon turned right or left,
on its two letters.  These and the braidings are the crossings of the strands of a region by a
layer, kind by kind.

## Main results

* `FieldTheoryResults.Orbifold.CrossingBand.exists_plain_line`, `exists_turnRight_line`,
  `exists_turnLeft_line`: the values for one line.
* `FieldTheoryResults.Orbifold.blockOp_regionPair`, `blockOp_regionPair_bar`: the crossings of a strand
  among other letters.
-/

open CategoryTheory MonoidalCategory BraidedCategory Set RibbonGraphB RibbonGraphB.Diagram
open Autonomous DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary V} {Δ : Diagram A B} {lo up : ℝ}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} {X : V}

namespace CrossingBand

/-- **A band of one line without a turn** is its coupon on two letters. -/
theorem exists_plain_line (S : CrossingBand Δ lo up fun _ => false) (hcol : ∀ k, S.colour k = X)
    (hW : ∀ x ∈ Icc lo up, ∀ w ∈ W, x ∉ Icc w.1 w.2) (g : X ⊗ X ⟶ X ⊗ X)
    (hg : Arrow.mk g = Arrow.mk (Δ.colouring.coupon S.coupon)) :
    ∃ P Q : Δ.Row, P.height = lo ∧ Q.height = up ∧
      ∃ (e : P.word = S.leftWord ++ ([(X, true), (X, true)] ++ S.rightWord))
        (e' : S.leftWord ++ ([(X, true), (X, true)] ++ S.rightWord) = Q.word),
        HasSlabValue hθ Δ W L P Q ((castIso signedObj e).hom ≫
          blockOp signedObj S.leftWord (pairOp signedObj (x := (X, true)) (y := (X, true))
            (x' := (X, true)) (y' := (X, true)) g) S.rightWord ≫
            (castIso signedObj e').hom) := by
  have h := S.exists_hasSlabValue_plain (hθ := hθ) (W := W) (L := L) hW
  have h₀₀ := hcol (false, false)
  have h₀₁ := hcol (false, true)
  have h₁₀ := hcol (true, false)
  have h₁₁ := hcol (true, true)
  generalize S.colour (false, false) = c₀₀ at h h₀₀
  generalize S.colour (false, true) = c₀₁ at h h₀₁
  generalize S.colour (true, false) = c₁₀ at h h₁₀
  generalize S.colour (true, true) = c₁₁ at h h₁₁
  subst h₀₀ h₀₁ h₁₀ h₁₁
  exact h g hg

/-- **A band of one line turning up on the right** is its coupon turned right. -/
theorem exists_turnRight_line (S : CrossingBand Δ lo up (turnBent true))
    (hcol : ∀ k, S.colour k = X) (hW : ∀ x ∈ Icc lo up, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hL : L ⊆ Ioo 0 1) (hlo : lo ∈ insert 0 L) (h₁ : S.below ∈ L)
    (h₂ : S.above ∈ L) (hup : up ∈ insert 1 L) (g : X ⊗ X ⟶ X ⊗ X)
    (hg : Arrow.mk g = Arrow.mk (Δ.colouring.coupon S.coupon)) :
    ∃ P Q : Δ.Row, P.height = lo ∧ Q.height = up ∧
      ∃ (e : P.word = S.leftWord ++ ([(X, false), (X, true)] ++ S.rightWord))
        (e' : S.leftWord ++ ([(X, true), (X, false)] ++ S.rightWord) = Q.word),
        HasSlabValue hθ Δ W L P Q ((castIso signedObj e).hom ≫
          blockOp signedObj S.leftWord (pairOp signedObj (x := (X, false)) (y := (X, true))
            (x' := (X, true)) (y' := (X, false)) (rightTurn θ X g)) S.rightWord ≫
            (castIso signedObj e').hom) := by
  have h := S.exists_hasSlabValue_turnRight (hθ := hθ) (W := W) (L := L) hW hL hlo h₁ h₂ hup
  have h₀₀ := hcol (false, false)
  have h₀₁ := hcol (false, true)
  have h₁₀ := hcol (true, false)
  have h₁₁ := hcol (true, true)
  generalize S.colour (false, false) = c₀₀ at h h₀₀
  generalize S.colour (false, true) = c₀₁ at h h₀₁
  generalize S.colour (true, false) = c₁₀ at h h₁₀
  generalize S.colour (true, true) = c₁₁ at h h₁₁
  subst h₀₀ h₀₁ h₁₀ h₁₁
  exact h g hg

/-- **A band of one line turning down on the right** is its coupon turned left. -/
theorem exists_turnLeft_line (S : CrossingBand Δ lo up (turnBent false))
    (hcol : ∀ k, S.colour k = X) (hW : ∀ x ∈ Icc lo up, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hL : L ⊆ Ioo 0 1) (hlo : lo ∈ insert 0 L) (h₁ : S.below ∈ L)
    (h₂ : S.above ∈ L) (hup : up ∈ insert 1 L) (g : X ⊗ X ⟶ X ⊗ X)
    (hg : Arrow.mk g = Arrow.mk (Δ.colouring.coupon S.coupon)) :
    ∃ P Q : Δ.Row, P.height = lo ∧ Q.height = up ∧
      ∃ (e : P.word = S.leftWord ++ ([(X, true), (X, false)] ++ S.rightWord))
        (e' : S.leftWord ++ ([(X, false), (X, true)] ++ S.rightWord) = Q.word),
        HasSlabValue hθ Δ W L P Q ((castIso signedObj e).hom ≫
          blockOp signedObj S.leftWord (pairOp signedObj (x := (X, true)) (y := (X, false))
            (x' := (X, false)) (y' := (X, true)) (leftTurn θ X g)) S.rightWord ≫
            (castIso signedObj e').hom) := by
  have h := S.exists_hasSlabValue_turnLeft (hθ := hθ) (W := W) (L := L) hW hL hlo h₁ h₂ hup
  have h₀₀ := hcol (false, false)
  have h₀₁ := hcol (false, true)
  have h₁₀ := hcol (true, false)
  have h₁₁ := hcol (true, true)
  generalize S.colour (false, false) = c₀₀ at h h₀₀
  generalize S.colour (false, true) = c₀₁ at h h₀₁
  generalize S.colour (true, false) = c₁₀ at h h₁₀
  generalize S.colour (true, true) = c₁₁ at h h₁₁
  subst h₀₀ h₀₁ h₁₀ h₁₁
  exact h g hg

end CrossingBand

variable {k : Type w} [Field k] [Linear k V] [MonoidalLinear k V]
  (D : SpecialOrbifoldDatum k θ) {g : ℕ} (sl : Fin g → V) (i : Fin 2) (x : RegionStrand g)
  (pre post : List (V × Bool))

/-- **The crossing of a strand among other letters** is that of its kind. -/
theorem blockOp_regionPair :
    blockOp signedObj pre (pairOp signedObj (x := regionFactor D.T sl x) (y := (D.T, true))
        (x' := (D.T, true)) (y' := regionFactor D.T sl x) (regionPair D sl i x).1) post =
      (castIso signedObj (by rw [regionLetter_fst])).hom ≫
        blockOp signedObj pre (pairOp signedObj (x := (regionLetter D sl i x).1) (y := (D.T, true))
          (x' := (D.T, true)) (y' := (regionLetter D sl i x).1) (regionLetter D sl i x).2.1) post ≫
          (castIso signedObj (by rw [regionLetter_fst])).hom := by
  have key : ∀ (q : LineLetter (C := V) D.T) {b : V × Bool} (h : q.1 = b),
      blockOp signedObj pre (pairOp signedObj (x := b) (y := (D.T, true)) (x' := (D.T, true))
          (y' := b) (h ▸ q.2).1) post =
        (castIso signedObj (by rw [h])).hom ≫
          blockOp signedObj pre (pairOp signedObj (x := q.1) (y := (D.T, true)) (x' := (D.T, true))
            (y' := q.1) q.2.1) post ≫ (castIso signedObj (by rw [h])).hom := by
    rintro q _ rfl
    simp
  exact key _ (regionLetter_fst D sl i x)

/-- **The crossing back of a strand among other letters** is that of its kind. -/
theorem blockOp_regionPair_bar :
    blockOp signedObj pre (pairOp signedObj (x := (D.T, true)) (y := regionFactor D.T sl x)
        (x' := regionFactor D.T sl x) (y' := (D.T, true)) (regionPair D sl i x).2) post =
      (castIso signedObj (by rw [regionLetter_fst])).hom ≫
        blockOp signedObj pre (pairOp signedObj (x := (D.T, true)) (y := (regionLetter D sl i x).1)
          (x' := (regionLetter D sl i x).1) (y' := (D.T, true)) (regionLetter D sl i x).2.2) post ≫
          (castIso signedObj (by rw [regionLetter_fst])).hom := by
  have key : ∀ (q : LineLetter (C := V) D.T) {b : V × Bool} (h : q.1 = b),
      blockOp signedObj pre (pairOp signedObj (x := (D.T, true)) (y := b) (x' := b)
          (y' := (D.T, true)) (h ▸ q.2).2) post =
        (castIso signedObj (by rw [h])).hom ≫
          blockOp signedObj pre (pairOp signedObj (x := (D.T, true)) (y := q.1) (x' := q.1)
            (y' := (D.T, true)) q.2.2) post ≫ (castIso signedObj (by rw [h])).hom := by
    rintro q _ rfl
    simp
  exact key _ (regionLetter_fst D sl i x)

end FieldTheoryResults.Orbifold

end

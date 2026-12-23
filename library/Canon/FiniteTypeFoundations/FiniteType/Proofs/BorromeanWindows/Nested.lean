/-
Composites with two differences for a window on a clasp of another.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Additivity
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.NestedSlot

/-!
# A window nested in another

On four strands, the commutator of the window of the first three with the clasp of the last two
is inserted by a composite with two juxtaposed differences: three arcs hook the first three
strands, and three more hook the last leg of these, the third strand and the fourth.

## Main definitions

* `FiniteTypeFoundations.FourStrands.nestedBelow`, `nestedAbove`, `nestedSlabs`: the word.

## Main results

* `FiniteTypeFoundations.WordPresentation.compL_nested`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Matrix
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

namespace FourStrands

/-- The four strands with the band of the window on the left. -/
abbrev outer : RibbonCat :=
  ThreeStrands.strands ⊗ pt true

/-- An element as a morphism of these. -/
abbrev upOuter (p : (Aut strands)ᵐᵒᵖ) : outer ⟶ outer :=
  upHom p

theorem upOuter_mul (p q : (Aut strands)ᵐᵒᵖ) : upOuter (p * q) = upOuter p ≫ upOuter q :=
  rfl

/-- The cups and shuffles below the strands. -/
def openOuter : 𝟙_ RibbonCat ⟶ outer ⊗ rest :=
  ofWord (openingSlabs 4) (show IsPath [] (openingSlabs 4)
      (List.replicate 4 true ++ List.replicate 4 false) by repeat' first | rfl | constructor)

/-- The shuffles above the strands. -/
def closeOuter : outer ⊗ rest ⟶ ofList (pairSigns 4) :=
  ofWord (closingSlabs 4) (show IsPath (List.replicate 4 true ++ List.replicate 4 false)
      (closingSlabs 4) (pairSigns 4) by repeat' first | rfl | constructor)

theorem upOuter_window :
    ThreeStrands.window ▷ pt true = upOuter (squareWindow left middle) := by
  simp only [ThreeStrands.window, borromean, clasp, Pivotal.monodromy, Bool.not_true,
    braiding_pt_pt]
  rfl

theorem upOuter_claspInv :
    (𝟙 outer ⊗≫ (pt true ⊗ pt true) ◁ clasp false (pt true) (pt true) ⊗≫ 𝟙 outer) =
      upOuter (right * right)⁻¹ := by
  simp only [clasp, braiding_pt_pt]
  rfl

/-- The word up to the inner slot. -/
abbrev nestedBelow (p : (Aut strands)ᵐᵒᵖ) :=
  outerBelow (pt true) (pt (!true)) (openOuter ≫ upOuter p ▷ rest)

/-- The word from the inner slot on. -/
abbrev nestedAbove (q : (Aut strands)ᵐᵒᵖ) :=
  outerAbove (cap' true) (upOuter q ▷ rest ≫ closeOuter)

/-- The left of the inner slot. -/
abbrev gapSigns : List Bool :=
  [true, false, true, true, false, true, true]

/-- Three hooks on a downward and two upward strands. -/
def legHookSlabs (l r : List Bool) : List (Slab RibbonCat.sig) :=
  [⟨l ++ pairSigns 3 ++ [false], .box (true, true, true), r⟩,
    ⟨l ++ pairSigns 3, .box (true, false, true), [true] ++ r⟩,
    ⟨l ++ pairSigns 3 ++ [true], .box (true, false, true), r⟩] ++
    hookBandSlabs (l ++ [true, false, true, false]) ([true, false] ++ r) ++
    RibbonCat.braidSlabs (l ++ [true, false]) [true, false] [true] ([true, false] ++ r) ++
    hookBandSlabs (l ++ [true, false, true]) ([false] ++ r) ++
    RibbonCat.braidSlabs l [true, false] [true, true] ([false] ++ r) ++
    [⟨l ++ [true, true, true], .box (false, false, false), r⟩,
      ⟨l ++ [true, true, true], .box (false, false, false), r⟩,
      ⟨l ++ [true, true], .cap false, [false] ++ r⟩,
      ⟨l ++ [true], .box (false, true, false), r⟩, ⟨l, .box (false, true, false), [true] ++ r⟩,
      ⟨l ++ [false], .box (false, true, true), r⟩]

/-- The arcs from below passed under the first two bands. -/
def passSlabs (r : List Bool) : List (Slab RibbonCat.sig) :=
  [⟨[true, false, true, false, true], .box (false, false, true), [true] ++ r⟩,
    ⟨[true, false, true, false], .box (false, true, true), [false, true] ++ r⟩,
    ⟨[true, false, true], .box (false, false, true), [true, false, true] ++ r⟩,
    ⟨[true, false], .box (false, true, true), [false, true, false, true] ++ r⟩,
    ⟨[true, false, true, true, false, true], .box (false, false, true), r⟩,
    ⟨[true, false, true, true, false], .box (false, true, true), [false] ++ r⟩]

/-- A clasp of the downward leg with the strand beside it. -/
def legClaspSlabs (p : Bool) (l r : List Bool) : List (Slab RibbonCat.sig) :=
  [⟨l, .box (p, false, true), r⟩, ⟨l, .box (p, true, false), r⟩]

/-- A clasp of two strands. -/
def strandClaspSlabs (p : Bool) (l r : List Bool) : List (Slab RibbonCat.sig) :=
  [⟨l, .box (p, true, true), r⟩, ⟨l, .box (p, true, true), r⟩]

/-- The word of the nested windows around given crossings. -/
def nestedSlabs (p q : List (ℕ × Bool)) : List (Slab RibbonCat.sig) :=
  let r := List.replicate 4 false
  (openingSlabs 4 ++ upwardCrossings 4 [] r p).map (Slab.addLeft (pairSigns (3 + 3))) ++
    (passSlabs ([true, true] ++ r) ++ legClaspSlabs false gapSigns ([true] ++ r) ++
      strandClaspSlabs false (gapSigns ++ [false]) r).map (Slab.addLeft (pairSigns 3)) ++
    RibbonCat.braidSlabs [] (pairSigns 3) gapSigns ([false, true, true] ++ r) ++
    legHookSlabs gapSigns r ++
    strandClaspSlabs true (gapSigns ++ [false]) r ++ legClaspSlabs true gapSigns ([true] ++ r) ++
    strandClaspSlabs false (gapSigns ++ [false]) r ++ legClaspSlabs false gapSigns ([true] ++ r) ++
    [⟨gapSigns.take 6, .cap false, [true, true] ++ r⟩] ++
    hookBandSlabs [] ([true, false, true, true, true] ++ r) ++
    hookBandSlabs [true] ([true, true] ++ r) ++
    upwardCrossings 4 [] r q ++ closingSlabs 4

theorem isPath_legHookSlabs :
    IsPath (pairSigns 3 ++ [false, true, true]) (legHookSlabs [] []) [false, true, true] := by
  repeat' first | rfl | constructor

/-- The hooks on a downward and two upward strands are the word. -/
theorem hooks_leg :
    hooks (pt (!true)) (pt true) (pt true) = ofWord _ isPath_legHookSlabs := by
  simp only [hooks, hookSlot, reverseBands, reverseBandsInv, hookBands, hookBand, clasp,
    braiding_inv_pt_tensor, braiding_pt_pt]
  rfl

end FourStrands

open FourStrands

variable {Pres : ∀ {n m : ℕ}, (ofList (pairSigns m) ⟶ ofList (pairSigns n)) →
  LagrangianClass n m → Prop}

variable (Pres) in
/-- The combination of the class of an element between the cups and the caps. -/
abbrev elementVec (p : (Aut FourStrands.strands)ᵐᵒᵖ) : ClassSpan 4 0 :=
  presVec Pres (openOuter ≫ upOuter p ▷ rest ≫ closeOuter)

/-- The word of three arcs hooking the first three strands below a clasp. -/
abbrev outerWordBelow (p q : (Aut FourStrands.strands)ᵐᵒᵖ) :
    ofList (pairSigns 3) ⟶ ofList (pairSigns 4) :=
  hookedWord (L := 𝟙_ RibbonCat)
    ((openOuter ≫ upOuter p ▷ rest) ≫
      (𝟙 outer ⊗≫ (pt true ⊗ pt true) ◁ clasp false (pt true) (pt true) ⊗≫ 𝟙 outer) ▷ rest ⊗≫
        𝟙 ((𝟙_ RibbonCat ⊗ ThreeStrands.strands) ⊗ (pt true ⊗ rest)))
    (𝟙 ((𝟙_ RibbonCat ⊗ ThreeStrands.strands) ⊗ (pt true ⊗ rest)) ⊗≫
      upOuter q ▷ rest ≫ closeOuter)

/-- The word of three arcs hooking the first three strands above a clasp. -/
abbrev outerWordAbove (p q : (Aut FourStrands.strands)ᵐᵒᵖ) :
    ofList (pairSigns 3) ⟶ ofList (pairSigns 4) :=
  hookedWord (L := 𝟙_ RibbonCat)
    ((openOuter ≫ upOuter p ▷ rest) ⊗≫
        𝟙 ((𝟙_ RibbonCat ⊗ ThreeStrands.strands) ⊗ (pt true ⊗ rest)))
    (𝟙 ((𝟙_ RibbonCat ⊗ ThreeStrands.strands) ⊗ (pt true ⊗ rest)) ⊗≫
      (𝟙 outer ⊗≫ (pt true ⊗ pt true) ◁ clasp false (pt true) (pt true) ⊗≫ 𝟙 outer) ▷ rest ≫
        upOuter q ▷ rest ≫ closeOuter)

variable (hW : WordPresentation Pres) {E B : LagrangianClass 3 0} (hE : Pres capsWord E)
  (hB : Pres windowWord B)

include hW hE hB

/-- The composite which hooks the first three strands below the clasp. -/
theorem WordPresentation.compL_outerBelow (p q : (Aut FourStrands.strands)ᵐᵒᵖ)
    {y : LagrangianClass 4 3} (hy : Pres (outerWordBelow p q) y) :
    compL (classVec y) (pairVec E B) =
      elementVec Pres (p * (FourStrands.right * FourStrands.right)⁻¹ * q) -
        elementVec Pres (p * (FourStrands.right * FourStrands.right)⁻¹ *
          squareWindow FourStrands.left middle * q) := by
  refine (hW.compL_hooked hE hB hy).trans ?_
  refine congrArg₂ (fun u v => u - v) (congrArg (presVec Pres) ?_) (congrArg (presVec Pres) ?_)
  · rw [upOuter_claspInv]
    simp only [upOuter_mul, comp_whiskerRight]
    generalize upOuter p = p', upOuter q = q'
    generalize upOuter (FourStrands.right * FourStrands.right)⁻¹ = c'
    monoidal
  · rw [upOuter_claspInv]
    simp only [upOuter_mul, comp_whiskerRight, ← upOuter_window]
    generalize upOuter p = p', upOuter q = q'
    generalize upOuter (FourStrands.right * FourStrands.right)⁻¹ = c'
    monoidal

/-- The composite which hooks the first three strands above the clasp. -/
theorem WordPresentation.compL_outerAbove (p q : (Aut FourStrands.strands)ᵐᵒᵖ)
    {y : LagrangianClass 4 3} (hy : Pres (outerWordAbove p q) y) :
    compL (classVec y) (pairVec E B) =
      elementVec Pres (p * (FourStrands.right * FourStrands.right)⁻¹ * q) -
        elementVec Pres (p * squareWindow FourStrands.left middle *
          (FourStrands.right * FourStrands.right)⁻¹ * q) := by
  refine (hW.compL_hooked hE hB hy).trans ?_
  refine congrArg₂ (fun u v => u - v) (congrArg (presVec Pres) ?_) (congrArg (presVec Pres) ?_)
  · rw [upOuter_claspInv]
    simp only [upOuter_mul, comp_whiskerRight]
    generalize upOuter p = p', upOuter q = q'
    generalize upOuter (FourStrands.right * FourStrands.right)⁻¹ = c'
    monoidal
  · rw [upOuter_claspInv]
    simp only [upOuter_mul, comp_whiskerRight, ← upOuter_window]
    generalize upOuter p = p', upOuter q = q'
    generalize upOuter (FourStrands.right * FourStrands.right)⁻¹ = c'
    monoidal

/-- **A window on a clasp of another is inserted by two juxtaposed differences.** -/
theorem WordPresentation.compL_nested {Q Z : (Aut FourStrands.strands)ᵐᵒᵖ}
    {x : LagrangianClass 4 (3 + 3)} {y₁ y₂ : LagrangianClass 4 3}
    (hx : Pres (hookedWordTwo (nestedBelow (Q * (FourStrands.right * FourStrands.right)))
      (nestedAbove Z)) x)
    (hy₁ : Pres (outerWordBelow (Q * (FourStrands.right * FourStrands.right)) Z) y₁)
    (hy₂ : Pres (outerWordAbove (Q * (FourStrands.right * FourStrands.right)) Z) y₂) :
    compL (classVec x) (tensorL (pairVec E B) (pairVec E B)) =
      elementVec Pres (Q * (FourStrands.right * FourStrands.right) *
          squareWindow FourStrands.left middle * (FourStrands.right * FourStrands.right)⁻¹ * Z) -
        elementVec Pres (Q * squareWindow FourStrands.left middle * Z) := by
  obtain ⟨p, hp⟩ : ∃ p, p = Q * (FourStrands.right * FourStrands.right) := ⟨_, rfl⟩
  rw [← hp] at hx hy₁ hy₂ ⊢
  have e₁ : Pres (nestedBelow p ≫ nestedAbove Z) y₁ :=
    (congrArg (fun φ => Pres φ y₁) (outer_comp (cap' true) _ _)).mpr hy₁
  have e₂ : Pres (nestedBelow p ≫ (_ ◁ borromean true true (pt (!true)) (pt true) (pt true)) ▷
      rest ≫ nestedAbove Z) y₂ :=
    (congrArg (fun φ => Pres φ y₂) (outer_window_comp (cap' true) _ _)).mpr hy₂
  rw [hW.compL_hooked_two hE hB hx e₁ e₂, LinearMap.map_sub₂, hW.compL_outerBelow hE hB p Z hy₁,
    hW.compL_outerAbove hE hB p Z hy₂, hp, mul_inv_cancel_right]
  abel

end FiniteTypeFoundations

end

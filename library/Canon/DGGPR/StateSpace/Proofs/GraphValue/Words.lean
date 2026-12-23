import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.Lyubashenko.Proofs.Bichrome.CutDrawing

/-!
# Words with a colour for every red cycle

The word of a closed bichrome graph that is opened at one place of each of its `n` red cycles has
one new colour for each cycle. Its coupons are blue, without ends of a new colour, or bichrome.
Filling in labels gives the words of the labelled graphs.

## Main definitions

* `DGGPR.CycleBox`: the coupons.
* `DGGPR.filledWord`: the word with the labels filled in.
* `DGGPR.IsCycleWord`: every new colour is that of one cycle.
* `DGGPR.toCycles`: a word with a colour for every ribbon as one with a colour for every cycle.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge (BracketedColour)

noncomputable section

universe w v u

namespace DGGPR

section Shapes

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} (δ : κ)

/-- The choices `S` below a word and `Us` above its slices are equal at all ends of the colour `δ`
of each coupon. -/
def AgreeAtCoupons : List Bool → List (Slice κ Coupon) → List (List Bool) → Prop
  | S, x :: w, U :: Us => (∀ (s t : List (TangleEnd κ)) (f : Coupon s t), x.gen = .coupon f →
      ∃ b, (S.drop x.left.length).take s.length = ColourSplit.constPattern δ b s ∧
        (U.drop x.left.length).take t.length = ColourSplit.constPattern δ b t) ∧
      AgreeAtCoupons U w Us
  | _, _, _ => True

end Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The coupons of a word with a new colour for each of `n` red cycles: blue ones, those of the
legs of the coend `F`, and those of the legs of the end `Fᘁ`. -/
inductive CycleBox (F : C) (n : ℕ) :
    List (TangleEnd (C ⊕ Fin n)) → List (TangleEnd (C ⊕ Fin n)) → Type (max u v)
  /-- A blue coupon. -/
  | blue {s t : List (TangleEnd (C ⊕ Fin n))} (f : UncutColour C n s t) : CycleBox F n s t
  /-- A leg of the coend. -/
  | coend (j : Fin n) : CycleBox F n [(.inr j, false), (.inr j, true)] [(.inl F, true)]
  /-- A leg of the end. -/
  | endLeg (j : Fin n) : CycleBox F n [(.inl (Fᘁ : C), true)] [(.inr j, true), (.inr j, false)]

variable {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {n : ℕ} (X : Fin n → C)

/-- A coupon with the labels `X` of the cycles. -/
def fillBox : ∀ {s t : List (TangleEnd (C ⊕ Fin n))}, CycleBox F n s t →
    CouponColour C (s.map (Prod.map (Sum.elim _root_.id X) _root_.id))
      (t.map (Prod.map (Sum.elim _root_.id X) _root_.id))
  | _, _, .blue f => fillCoupon X f
  | _, _, .coend j => show ((X j)ᘁ : C) ⊗ (X j ⊗ 𝟙_ C) ⟶ F ⊗ 𝟙_ C from
      ((X j)ᘁ : C) ◁ (ρ_ (X j)).hom ≫ TensorCat.toRightCoendLeg i (X j) ≫ (ρ_ F).inv
  | _, _, .endLeg j => show (Fᘁ : C) ⊗ 𝟙_ C ⟶ X j ⊗ (((X j)ᘁ : C) ⊗ 𝟙_ C) from
      (ρ_ (Fᘁ : C)).hom ≫ endLeg i (X j) ≫ X j ◁ (ρ_ ((X j)ᘁ : C)).inv

variable (n) in
/-- The line below an opened word: a pair of ends for each cycle, then the strand of `V`. -/
abbrev cycleLine (V : C) : List (TangleEnd (C ⊕ Fin n)) :=
  redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)]

/-- The opened word with the labels `X` of the cycles, with nested rows at its coupons. -/
abbrev filledWord [BraidedCategory C] [Canon.RibbonCategory C] (V : C)
    (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)]) :
    SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)] :=
  fillWith (fillBox i X) V W

/-- **Every new colour is that of one cycle**, opened at its pair: choices at the ends of this
colour that are carried along crossings, minima, maxima and coupons, and are equal at the two ends
of the pair, are constant. -/
def IsCycleWord (V : C) (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V)
    [(.inl V, true)]) : Prop :=
  ∀ (j : Fin n) (b : Bool), ∀ Us ∈ ColourSplit.chains (Sum.inr j) W.slices,
    ColourSplit.IsChain (ColourSplit.constPattern (Sum.inr j) b (cycleLine n V)) W.slices Us →
      AgreeAtCoupons (Sum.inr j) (ColourSplit.constPattern (Sum.inr j) b (cycleLine n V))
        W.slices Us → Us = ColourSplit.constChain (Sum.inr j) b W.slices

section Ribbons

variable {R : ℕ} {q : Fin R → Fin n}

variable (C) in
/-- The colours with one for each ribbon, read with those of the cycles `q`. -/
abbrev ribbonToCycle (q : Fin R → Fin n) : C ⊕ Fin R → C ⊕ Fin n :=
  Sum.map _root_.id q

/-- The coupons of a word with a colour for each ribbon, given for the colours of their cycles. -/
abbrev RibbonBox (F : C) (q : Fin R → Fin n) (s t : List (TangleEnd (C ⊕ Fin R))) :
    Type (max u v) :=
  CycleBox F n (s.map (Prod.map (ribbonToCycle C q) _root_.id))
    (t.map (Prod.map (ribbonToCycle C q) _root_.id))

variable (C) in
/-- The line below a word opened at the ribbons `ρ`: a pair of ends for each of them, then the
strand of `V`. -/
abbrev ribbonLine (ρ : Fin n → Fin R) (V : C) : List (TangleEnd (C ⊕ Fin R)) :=
  redPairs (List.ofFn fun j => (Sum.inr (ρ j) : C ⊕ Fin R)) ++ [(.inl V, true)]

/-- A word with a colour for each ribbon, with those of the cycles `q` instead. -/
def toCycles {ρ : Fin n → Fin R} (h : ∀ j, q (ρ j) = j) {V : C}
    (W : SlicedTangle (C ⊕ Fin R) (RibbonBox F q) (ribbonLine C ρ V) [(.inl V, true)]) :
    SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)] :=
  (W.mapColours (ribbonToCycle C q) (fun {_ _} f => f)).copy
    (by rw [List.map_append, map_redPairs, List.map_ofFn]; simp [Function.comp_def, h]) rfl

end Ribbons

end DGGPR

end

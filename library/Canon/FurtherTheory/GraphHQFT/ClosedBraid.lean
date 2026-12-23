/-
Closed braids with coupons as coloured G-graphs.
-/
import Canon.FurtherTheory.GraphHQFT.GraphDiagram
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# Closed braids with coupons as coloured `G`-graphs

A `G`-graph is coloured by the choice of one track of each arc and of each coupon, with an object or
a morphism for it.  The graphs here are drawn as closures of braids with coupons.

* `FurtherTheory.GraphHQFT.closedBraid`: the coloured `G`-graph of such a choice.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (moveLabel)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The labels of the slots on a page, if `l c` are the labels at the coupon `c` and are moved by
`shift c`. -/
def pageRow {G : Type w'} [Group G] {ι : Type} {m : ℕ} (l : Fin m → List (G × ι))
    (shift : Fin m → G) (page : List (Fin m ⊕ (G × ι))) : List (G × ι) :=
  page.flatMap (Sum.elim (fun c => (l c).map (moveLabel (shift c))) fun a => [a])

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {d : ι → G} {V : ι → C} (hV : ∀ a, S.grading.component (d a) (V a))

/-- The strand with the label `(g, i)`: its colour is the object `V i`, on which `g` acts. -/
def strand (a : G × ι) : Row S :=
  .of ((a.1, ⟨d a.2, V a.2, hV a.2⟩), true)

/-- The row of strands with given labels. -/
def strandRow (r : List (G × ι)) : Row S :=
  r.foldr (fun a => (strand hV a).tensor) .unit

/-- The row of two lists of labels, one after the other. -/
def strandRowAppend (r r' : List (G × ι)) :
    strandRow hV (r ++ r') ≅ strandRow hV r ⊗ strandRow hV r' :=
  r.rec (λ_ (strandRow hV r')).symm fun a r e =>
    whiskerLeftIso (strand hV a) e ≪≫ (α_ _ (strandRow hV r) (strandRow hV r')).symm

/-- The row of strands with moved labels. -/
theorem strandRow_map_moveLabel (g : G) : ∀ r : List (G × ι),
    strandRow hV (r.map (moveLabel g)) = (moveRow S g).obj (strandRow hV r)
  | [] => rfl
  | a :: r => congrArg (strand hV (moveLabel g a)).tensor (strandRow_map_moveLabel g r)

/-- A strand that comes out from behind the strand `b` with the label `a`. -/
theorem moveRow_strand (a b : G × ι) :
    (moveRow S (rowDegree (strand hV b))).obj (strand hV ((strandDegree d b)⁻¹ * a.1, a.2)) =
      strand hV a :=
  congrArg (fun t => strand hV (t, a.2)) (mul_inv_cancel_left (strandDegree d b) a.1)

variable [RightRigidCategory C]

/-- The diagram of a crossing of the first two strands. -/
def swapDiagram : ∀ (e : Bool) (r : List (G × ι)),
    GraphDiagram S (strandRow hV r) (strandRow hV (crossRow d 0 e r))
  | true, a :: b :: r => (GraphDiagram.strands (α_ _ _ _).inv).comp <|
      ((GraphDiagram.crossing (strand hV a) (strand hV b) _ rfl).tensor
        (.id (strandRow hV r))).comp <| .strands (α_ _ _ _).hom
  | false, a :: b :: r => (GraphDiagram.strands (α_ _ _ _).inv).comp <|
      ((GraphDiagram.crossingInv (strand hV b) _ (strand hV a) (moveRow_strand hV a b)).tensor
        (.id (strandRow hV r))).comp <| .strands (α_ _ _ _).hom
  | true, [] | true, [_] | false, [] | false, [_] => .id _

/-- The diagram of one letter of a braid word. -/
def crossDiagram : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    GraphDiagram S (strandRow hV r) (strandRow hV (crossRow d i e r))
  | 0, e, r => swapDiagram hV e r
  | i + 1, e, a :: r => (GraphDiagram.id (strand hV a)).tensor (crossDiagram i e r)
  | _ + 1, _, [] => .id _

/-- The diagram of a braid word, from its bottom to its top. -/
def wordDiagram {n : ℕ} (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)) :
    GraphDiagram S (strandRow hV r) (strandRow hV (wordRow d w r)) :=
  w.rec (.id _) fun a w D => D.comp (crossDiagram hV a.1.val a.2 (wordRow d w r))

variable {m : ℕ} {inputs outputs : Fin m → List (G × ι)}
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) (shift : Fin m → G)

/-- The object of a row of strands is that of its labels. -/
theorem obj_strandRow : ∀ r : List (G × ι), (rowFunctor S).obj (strandRow hV r) = rowObj S V r
  | [] => rfl
  | a :: r => congrArg (((S.action.F a.1).obj (V a.2)) ⊗ ·) (obj_strandRow r)

/-- The diagram of a coupon, coloured along its own track. -/
def couponDiagram (c : Fin m) :
    GraphDiagram S (strandRow hV (inputs c)) (strandRow hV (outputs c)) :=
  .coupon _ _ (eqToHom (obj_strandRow hV (inputs c)) ≫ f c ≫
    eqToHom (obj_strandRow hV (outputs c)).symm)

/-- The diagram of the page of the coupons, from their inputs to their outputs: each coupon is
conjugated by the element of the detour to its track, and the other strands pass. -/
def pageDiagram : ∀ page : List (Fin m ⊕ (G × ι)),
    GraphDiagram S (strandRow hV (pageRow inputs shift page))
      (strandRow hV (pageRow outputs shift page))
  | [] => .id _
  | .inl c :: r => (GraphDiagram.strands ((strandRowAppend hV _ _).hom ≫
        eqToHom (strandRow_map_moveLabel hV (shift c) (inputs c)) ▷ _)).comp <|
      (((couponDiagram hV f c).conj (shift c)).tensor (pageDiagram r)).comp <|
        .strands (eqToHom (strandRow_map_moveLabel hV (shift c) (outputs c)).symm ▷ _ ≫
          (strandRowAppend hV _ _).inv)
  | .inr a :: r => (GraphDiagram.id (strand hV a)).tensor (pageDiagram r)

/-- The **coloured `G`-graph given by a system of tracks**, for a graph in the strip that is drawn
as the closure of a braid with all its coupons on one page.  The system consists of a track of each
arc `i`, of degree `d i`, with an object `V i`, and of a track of each coupon `c` with a morphism
`f c`.

The braid word `w` leads from the outputs of the coupons to their inputs.  The page lists, from left
to right, the coupons and the strands that pass.  The label `(g, i)` stands for a strand of the arc
`i` whose straight track is the chosen one after a detour of element `g`, and `shift c` is the element
of such a detour for the coupon `c`.

See more: turaev-virelizier-3-dimensional-homotopy p.16
See more: turaev-virelizier-3-dimensional-homotopy p.17
Convention: `n` only bounds the letters of the braid word; a letter beyond the end of a row of strands does nothing. -/
def closedBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (pageRow outputs shift page) = pageRow inputs shift page) :
    GraphDiagram S FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  ((wordDiagram hV w (pageRow outputs shift page)).comp <|
    (GraphDiagram.strands (eqToHom (congrArg (strandRow hV) h))).comp
      (pageDiagram hV f shift page)).closure

end FurtherTheory.GraphHQFT

end

/-
The functor of coloured G-graphs on braids with coupons.
-/
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# Coloured braids with coupons

A coloured `G`-graph in the strip from a row of strands to itself is drawn as one page of coupons
and a braid above it.  Its value under the functor to the crossed category is an endomorphism of the
object of the row.

* `FurtherTheory.GraphHQFT.couponBraidHom`: this endomorphism.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (rowAppendIso)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The labels of the slots on a page of coupons and strands, where `l c` are those at the coupon
`c`. -/
def pageLabels {α κ : Type*} (l : κ → List α) (page : List (κ ⊕ α)) : List α :=
  page.flatMap (Sum.elim l fun a => [a])

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {d : ι → G} {V : ι → C} (hV : ∀ a, S.grading.component (d a) (V a)) {κ : Type*}
  {inputs outputs : κ → List (G × ι)} (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))

/-- The coupons of a page side by side with the strands that pass, from their inputs to their
outputs. -/
def pageHom : ∀ page : List (κ ⊕ (G × ι)),
    rowObj S V (pageLabels inputs page) ⟶ rowObj S V (pageLabels outputs page)
  | [] => 𝟙 _
  | .inl c :: r => (rowAppendIso S V (inputs c) (pageLabels inputs r)).hom ≫ (f c ⊗ₘ pageHom r) ≫
      (rowAppendIso S V (outputs c) (pageLabels outputs r)).inv
  | .inr a :: r => (S.action.F a.1).obj (V a.2) ◁ pageHom r

/-- The labels of the strands on top of the braid `w` above a page. -/
def topLabels (outputs : κ → List (G × ι)) (d : ι → G) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (page : List (κ ⊕ (G × ι))) : List (G × ι) :=
  wordRow d w (pageLabels outputs page)

/-- The value `F(Ω)` of a coloured `G`-graph in the strip from a row of `n` strands to itself, drawn
as one page of coupons with a braid above it, from their outputs back to the row.  The strand with
the label `(g, i)` has the colour `V i` of degree `d i`, moved by `g`, and the coupon `c` has the
colour `f c`.

See more: turaev-virelizier-3-dimensional-homotopy p.28
See more: turaev-virelizier-3-dimensional-homotopy p.16
See more: turaev-virelizier-3-dimensional-homotopy p.17
Convention: the functor `F` on graphs drawn in this way only; all arcs run down and stand for their colours; a generator `σ i` is the crossed braiding, as for `DefectTQFT.colouredBraidTrace`, so the strand that passes over keeps its colour. -/
def couponBraidHom {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (κ ⊕ (G × ι)))
    (label : Fin n → G × ι) (h : pageLabels inputs page = List.ofFn label)
    (h' : topLabels outputs d w page = List.ofFn label) :
    End (rowObj S V (List.ofFn label)) :=
  eqToHom (congrArg (rowObj S V) h.symm) ≫ pageHom f page ≫ wordHom S d V hV w _ ≫
    eqToHom (congrArg (rowObj S V) h')

end FurtherTheory.GraphHQFT

end

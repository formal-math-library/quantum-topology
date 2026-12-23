/-
The invariant of closed braids with coupons coloured in a crossed category.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant

/-!
# Closed braids with coupons in a crossed category

A row of a closed braid is cut at one level, where some runs of neighbouring strands end in
coupons.  The colours along the braid change at the crossings as for `DefectTQFT.colouredBraidTrace`;
a coupon carries a morphism between the objects of its inputs and of its outputs, moved by a
group element.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.layerTop`, `FieldTheoryResults.SurgeryHQFT.layerBottom`: the rows above the word,
  where the coupons have their inputs, and below it, where they have their outputs.
* `FieldTheoryResults.SurgeryHQFT.couponBraidTrace`: the invariant of the coloured closed braid with coupons.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  (V : ι → C)

/-- A label moved by a further group element. -/
def moveLabel (g : G) (a : G × ι) : G × ι :=
  (g * a.1, a.2)

/-- The object of two rows side by side. -/
def rowAppendIso : ∀ r r' : List (G × ι),
    rowObj S V (r ++ r') ≅ rowObj S V r ⊗ rowObj S V r'
  | [], _ => (λ_ _).symm
  | a :: r, r' => whiskerLeftIso ((S.action.F a.1).obj (V a.2)) (rowAppendIso r r') ≪≫ (α_ _ _ _).symm

/-- The object of a row whose labels are moved by `g` is the image under `g` of that of the row. -/
def rowMoveIso (g : G) : ∀ r : List (G × ι),
    rowObj S V (r.map (moveLabel g)) ≅ (S.action.F g).obj (rowObj S V r)
  | [] => Functor.Monoidal.εIso (S.action.F g)
  | a :: r =>
    tensorIso ((S.action.γ g a.1).app (V a.2)).symm (rowMoveIso g r) ≪≫
      Functor.Monoidal.μIso (S.action.F g) ((S.action.F a.1).obj (V a.2)) (rowObj S V r)

/-- Renaming the labels of a row by `f` gives the row of the colours composed with `r`. -/
theorem rowObj_map {ι' : Type} (f : ι' → ι) : ∀ r : List (G × ι'),
    rowObj S V (r.map (Prod.map id f)) = rowObj S (fun a => V (f a)) r
  | [] => rfl
  | a :: r => congrArg ((S.action.F a.1).obj (V (f a.2)) ⊗ ·) (rowObj_map f r)

variable {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)

/-- The row just above the word: a segment is a coupon, with the labels of its inputs moved by its
group element, or a strand that passes the level of the coupons. -/
def layerTop : List (Fin m ⊕ (G × ι)) → List (G × ι)
  | [] => []
  | .inl c :: r => (inputs c).map (moveLabel (shift c)) ++ layerTop r
  | .inr a :: r => [a] ++ layerTop r

/-- The row just below the word, with the outputs of the coupons. -/
def layerBottom : List (Fin m ⊕ (G × ι)) → List (G × ι)
  | [] => []
  | .inl c :: r => (outputs c).map (moveLabel (shift c)) ++ layerBottom r
  | .inr a :: r => [a] ++ layerBottom r

variable (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))

/-- The morphism of the level of the coupons: the moved morphisms of the coupons side by side with
the identities of the strands that pass. -/
def layerHom : ∀ segs : List (Fin m ⊕ (G × ι)),
    rowObj S V (layerTop inputs shift segs) ⟶ rowObj S V (layerBottom outputs shift segs)
  | [] => 𝟙 _
  | .inl c :: r =>
    (rowAppendIso S V _ _).hom ≫
      (((rowMoveIso S V (shift c) (inputs c)).hom ≫ (S.action.F (shift c)).map (f c) ≫
        (rowMoveIso S V (shift c) (outputs c)).inv) ⊗ₘ layerHom r) ≫
      (rowAppendIso S V _ _).inv
  | .inr a :: r =>
    (rowAppendIso S V [a] _).hom ≫ (𝟙 _ ⊗ₘ layerHom r) ≫ (rowAppendIso S V [a] _).inv

variable (d : ι → G) (hV : ∀ c, S.grading.component (d c) (V c))
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The invariant `F(Ω)` of the closure of the braid word `w` with coupons on one level: the
trace of the morphism of the word followed by the moved morphisms `f` of the coupons.  The word
leads from the outputs, at its bottom, to the inputs, at its top; with no coupon it is
`DefectTQFT.colouredBraidTrace`.

See more: turaev-virelizier-3-dimensional-homotopy p.28
See more: turaev-virelizier-3-dimensional-homotopy p.16
Convention: the functor `F` of coloured `G`-graphs on closed braids with one level of coupons, as a pivotal trace; all arcs run down and stand for their colours; the colours of a coupon's tracks are moved by the action of the element of the detour. -/
def couponBraidTrace {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs) : k :=
  PivotalCategoryB.scalarTrace k
    (wordHom S d V hV w (layerBottom outputs shift segs) ≫ eqToHom (congrArg (rowObj S V) h) ≫
      layerHom S V inputs outputs shift f segs)

end FieldTheoryResults.SurgeryHQFT

end

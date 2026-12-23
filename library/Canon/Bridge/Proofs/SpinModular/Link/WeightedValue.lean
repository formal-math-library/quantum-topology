import Canon.Bridge.Proofs.SpinModular.Pair.Loops
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationFunctor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.LoopLink

/-!
# Values of framed links with weighted colours

A framed link in space whose components carry formal combinations of colours has the value of the
empty graph with these coloured loops.  It is the weighted sum over colourings of the evaluations
of every diagram numbered by the components of the link.

## Main definitions

* `Canon.RibbonValue.weightedValue`

## Main results

* `Canon.RibbonValue.value_loops_eq_eval`
* `Canon.RibbonValue.weightedValue_eq_sum_eval`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open EmbeddedRibbonGraph Skein Skein.RibbonLevel SlicedTangle

universe w v u

section Graph

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closed graph with nothing in it. -/
abbrev emptyGraph : ClosedGraph C := ClosedEmbeddedRibbonGraph.empty _ _ _ _

variable {C}

/-- A link is disjoint from the empty graph. -/
theorem disjoint_emptyGraph (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    Disjoint L.image (emptyGraph C).1.image := by
  refine disjoint_left.2 fun x _ hx => ?_
  rcases hx with hx | hx <;> obtain ⟨e, -⟩ := mem_iUnion.1 hx
  · rcases e with e | e <;> exact e.elim0
  · exact e.elim0

/-- The loops of a link with their labels replaced by colours are those loops beside the empty
graph. -/
theorem substitute_loops_isIsotopic (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → C)
    (g : ∀ {s t : List (TangleEnd (Fin L.numComponents))}, NoCoupon (Fin L.numComponents) s t →
      CouponColour C (s.map (Prod.map c _root_.id)) (t.map (Prod.map c _root_.id))) :
    ((L.toRibbonGraph (Coupon := NoCoupon (Fin L.numComponents)) _root_.id).substitute c
        g).IsIsotopic (withLoops (emptyGraph C) L c (disjoint_emptyGraph L)) := by
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
    ⟨(finCongr (show L.numComponents = L.numComponents + 0 from rfl)), Equiv.refl _, Equiv.refl _,
      fun i => ?_, fun i => i.elim0, fun i => i.elim0, fun i t => ?_, fun i => i.elim0,
      fun i => i.elim0⟩)
  · show Fin.append c _ (Fin.castAdd 0 i) = c i
    exact Fin.append_left c _ i
  · show Fin.append L.band _ (Fin.castAdd 0 i) t = L.band i t
    exact congrFun (Fin.append_left L.band _ i) t

end Graph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

variable (k) in
/-- The value of a framed link whose component `i` carries the colours `col a` with the weights
`w i a`. -/
def weightedValue {ι : Type*} [Fintype ι] (L : SpatialFramedLink) (col : ι → C)
    (w : Fin L.numComponents → ι → k) : k :=
  valueWithLoops k (emptyGraph C) L.toFramedLink col w

/-- The value of a framed link in given colours is the evaluation of every diagram numbered by
its components. -/
theorem value_loops_eq_eval (L : SpatialFramedLink)
    {d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (c : Fin L.numComponents → C) :
    value k (withLoops (emptyGraph C) L.toFramedLink c (disjoint_emptyGraph _)) =
      endScalar k (X := 𝟙_ C) (d.eval c (noCouponMap c)) := by
  obtain ⟨T, d₀, hiso, hdraw, hnum⟩ :=
    SpatialFramedLink.exists_isIsotopic_isDrawing_isNumberedDiagram L
  let g : ∀ {s t : List (TangleEnd (Fin L.numComponents))},
      NoCoupon (Fin L.numComponents) s t →
        CouponColour C (s.map (Prod.map c _root_.id)) (t.map (Prod.map c _root_.id)) :=
    fun b => b.elim
  have hT : (withLoops (emptyGraph C) L.toFramedLink c (disjoint_emptyGraph _)).IsIsotopic
      (T.substitute c g) :=
    .trans _ _ _ (.symm _ _ (substitute_loops_isIsotopic L.toFramedLink c g)) hiso.substitute
  have hd' : IsDrawing (RibbonPicture.ofGraph (T.substitute c g).1) (d₀.mapColours c g) := by
    rw [RibbonPicture.ofGraph_substitute]
    exact hdraw.mapColours
  rw [value_eq_of_isDrawing hT hd', diagramValue,
    eval_eq_of_equivalent (respectsCouponMoves_noCoupon _) (hd.equivalent hnum)]
  refine congrArg (endScalar k) ?_
  have hmap := evalPath_mapColours (F := _root_.id (α := C)) (σ := c)
    (fun ⦃_ _⦄ (b : CouponColour C _ _) => b) g d₀.isPath
  rw [show pullCoupon (_root_.id (α := C)) c (fun ⦃_ _⦄ (b : CouponColour C _ _) => b) g =
    noCouponMap c from funext fun _ => funext fun _ => funext fun b => b.elim] at hmap
  refine (Eq.trans hmap ?_).symm
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The value with weighted colours is the weighted sum of the evaluations of a numbered
diagram. -/
theorem weightedValue_eq_sum_eval {ι : Type*} [Fintype ι] (L : SpatialFramedLink)
    {d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (col : ι → C) (w : Fin L.numComponents → ι → k) :
    weightedValue k L col w = ∑ f : Fin L.numComponents → ι, (∏ i, w i (f i)) *
      endScalar k (X := 𝟙_ C) (d.eval (col ∘ f) (noCouponMap (col ∘ f))) := by
  classical
  refine (valueWithLoops_of_disjoint (disjoint_emptyGraph L.toFramedLink) col w).trans ?_
  exact Finset.sum_congr rfl fun f _ => congrArg _ (value_loops_eq_eval L hd (col ∘ f))

end Canon.RibbonValue

end

/-
The disjointness graph of the essential curves of a surface.
-/
import Canon.Surface.CurveGraph
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.FlagWalks

/-!
# The graph of essential curves

The vertices are the essential simple closed curves themselves, not their classes, and two
different ones are adjacent when they are disjoint, parallel ones included.

## Main definitions

* `BordismPresentation.CurveComplex.literalGraph`: the graph.

## Main results

* `BordismPresentation.CurveComplex.literalGraphCongr`: a homeomorphism gives an isomorphism.
-/

open Set Surface

namespace BordismPresentation.CurveComplex

variable (S : Type*) [TopologicalSpace S]

/-- The essential simple closed curves, two different ones adjacent when they are disjoint. -/
def literalGraph : SimpleGraph {C : Set S // IsEssentialCurve C} where
  Adj C D := C ≠ D ∧ Disjoint C.1 D.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {S}

theorem literalGraph_adj {C D : {C : Set S // IsEssentialCurve C}} :
    (literalGraph S).Adj C D ↔ C ≠ D ∧ Disjoint C.1 D.1 :=
  Iff.rfl

/-- An essential curve is not disjoint from itself. -/
theorem ne_of_disjoint {C D : {C : Set S // IsEssentialCurve C}} (h : Disjoint C.1 D.1) :
    C ≠ D := by
  rintro rfl
  obtain ⟨γ, -, hγ⟩ := C.2.1
  exact (range_nonempty γ).ne_empty (hγ ▸ disjoint_self.1 h)

/-- Disjoint essential curves are adjacent. -/
theorem literalGraph_adj_of_disjoint {C D : {C : Set S // IsEssentialCurve C}}
    (h : Disjoint C.1 D.1) : (literalGraph S).Adj C D :=
  ⟨ne_of_disjoint h, h⟩

/-- A homeomorphism gives an isomorphism of the graphs of essential curves. -/
def literalGraphCongr {T : Type*} [TopologicalSpace T] (e : S ≃ₜ T) :
    literalGraph S ≃g literalGraph T where
  toFun C := ⟨e '' C.1, C.2.image e⟩
  invFun D := ⟨e.symm '' D.1, D.2.image e.symm⟩
  left_inv C := Subtype.ext (by simp [image_image])
  right_inv D := Subtype.ext (by simp [image_image])
  map_rel_iff' {C D} := by
    show (literalGraph T).Adj ⟨e '' C.1, _⟩ ⟨e '' D.1, _⟩ ↔ (literalGraph S).Adj C D
    simp only [literalGraph_adj, ne_eq, Subtype.ext_iff, e.injective.image_injective.eq_iff,
      disjoint_image_iff e.injective]

end BordismPresentation.CurveComplex

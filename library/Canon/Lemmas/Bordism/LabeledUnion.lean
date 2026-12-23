/-
The disjoint union of labelled marked surfaces.
-/
import Canon.Bordism.LabeledMarkedSurface
import Canon.Bordism.MarkedSurfaceUnion

/-!
# The disjoint union of labelled marked surfaces

Disjoint union is an operation on marked surfaces, and it extends to marked surfaces whose marked
points carry labels: each marked point keeps its label.  Modular functors turn this operation into
the tensor product of vector spaces.

## Main definitions

* `BordismB.MarkedSurface.Labeled.mk S l`: the labelled marked surface `(S, l)`.
* `BordismB.MarkedSurface.Labeled.sum X Y`: the disjoint union of two labelled marked surfaces.
-/

noncomputable section

namespace BordismB.MarkedSurface.Labeled

variable {Λ : Type}

/-- The labelled marked surface `(Σ, λ)` of a marked surface `Σ` and a labelling `λ` of its
marked points. -/
def mk (S : MarkedSurface) (l : S.points → Λ) : Labeled Λ :=
  ⟨S, l⟩

/-- The **disjoint union** `(Σ₁, λ₁) ⊔ (Σ₂, λ₂)` of two labelled marked surfaces: the disjoint union
`Σ₁ ⊔ Σ₂` of the marked surfaces, with the orientations, marked points and tangent rays of both and
the direct sum of the two Lagrangian subgroups, each marked point with the label that it has in its
own surface.

See more: andersen-ueno-rt-from-cft p.6
See more: andersen-ueno-rt-from-cft p.5
Convention: `Λ` is any type of labels, the involution and the trivial label of a label set playing no part here; `L₁ ⊕ L₂` is given in `H¹`, as for marked surfaces, by the classes whose restrictions to `Σ₁` and to `Σ₂` lie in `L₁` and `L₂`. -/
def sum (X Y : Labeled Λ) : Labeled Λ :=
  mk (X.1.union Y.1) fun p =>
    match p with
    | ⟨Sum.inl a, h⟩ => X.label ⟨a, Finset.inl_mem_disjSum.1 h⟩
    | ⟨Sum.inr b, h⟩ => Y.label ⟨b, Finset.inr_mem_disjSum.1 h⟩

end BordismB.MarkedSurface.Labeled

end

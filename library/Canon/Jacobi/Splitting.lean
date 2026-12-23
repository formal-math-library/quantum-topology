import Canon.Lemmas.Jacobi.SplitCopies
import Canon.RingTheory.GradedCompletion

/-!
# The splitting map on the diagrams on two copies of a skeleton

Let `X` be a skeleton and `X ⊔ X` the disjoint union of two copies of it. A diagram on `X ⊔ X`
whose graph does not join the two copies is the disjoint union of a diagram `D₁` on the first
copy and a diagram `D₂` on the second copy. The splitting map of Le, Murakami and Ohtsuki sends
such a diagram to `D₁ ⊗ D₂` and a diagram whose graph joins the two copies to zero. It keeps the
degree, and is extended to the completions degree by degree: it goes from the completed space of
diagrams on `X ⊔ X` to the completed tensor square of the space of diagrams on `X`, the product
over `d` of the sums of the `A_i(X) ⊗ A_j(X)` with `i + j = d`.

## Main definitions

* `Jacobi.splitting k κ hκ`: the splitting map `p : Â(X ⊔ X) → Â(X) ⊗̂ Â(X)`.
-/

noncomputable section

namespace Jacobi

open TensorProduct

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The part of total degree `d` of the tensor square of the space of diagrams: the sum, over
the pairs `(i, j)` with `i + j = d`, of the span of the tensors `a ⊗ b` with `a` of degree `i`
and `b` of degree `j`. -/
def tensorDegreePart (d : ℕ) : Submodule k (TangleSpace k κ ⊗[k] TangleSpace k κ) :=
  ⨆ p ∈ Finset.antidiagonal d,
    Submodule.map₂ (TensorProduct.mk k (TangleSpace k κ) (TangleSpace k κ))
      (degreePart k κ p.1) (degreePart k κ p.2)

variable {k κ}

/-- The tensor product of an element of degree `i` and an element of degree `j` has total degree
`i + j`. -/
theorem tmul_mem_tensorDegreePart {i j : ℕ} {a b : TangleSpace k κ}
    (ha : a ∈ degreePart k κ i) (hb : b ∈ degreePart k κ j) :
    a ⊗ₜ[k] b ∈ tensorDegreePart k κ (i + j) :=
  Submodule.mem_iSup_of_mem (i, j) (Submodule.mem_iSup_of_mem
    (Finset.mem_antidiagonal.mpr rfl) (Submodule.apply_mem_map₂ _ ha hb))

end TangleSpace

namespace TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The graph of a diagram on two copies of a set of sites joins the two copies: some leg on the
first copy is joined by a chain of edges to a leg on the second copy. -/
def LinksCopies (D : TangleDiagram (S ⊕ S)) : Prop :=
  ∃ (l l' : D.L) (s s' : S), l ∈ D.legs (Sum.inl s) ∧ l' ∈ D.legs (Sum.inr s') ∧
    D.graph.Linked (Sum.inr l) (Sum.inr l')

open Classical in
/-- The value of the splitting map on a diagram `D` on two copies of a set of sites: zero when
the graph of `D` joins the two copies, and otherwise `[D₁] ⊗ [D₂]`, where `D₁` is the part of
`D` that is not joined to the second copy, a diagram on the first copy, and `D₂` is the part
joined to the second copy, a diagram on the second copy. -/
def splitClass (D : TangleDiagram (S ⊕ S)) : TangleSpace k κ ⊗[k] TangleSpace k κ :=
  if D.LinksCopies then 0
  else
    TangleSpace.firstCopy k κ
        (TangleSpace.of k _ (D.part D.copyColoring D.isNodeColoring_copyColoring 0)) ⊗ₜ[k]
      TangleSpace.secondCopy k κ
        (TangleSpace.of k _ (D.part D.copyColoring D.isNodeColoring_copyColoring 1))

variable {k κ}

/-- The value of the splitting map on a diagram is the split sum of the diagram for the two
projections: only the colouring by the copies contributes, and its summand is zero when the
graph joins the two copies. -/
theorem splitClass_eq_splitSum (D : TangleDiagram (S ⊕ S)) :
    splitClass k κ D = splitSum ((TensorProduct.mk k (TangleSpace k κ) (TangleSpace k κ)).compl₁₂
      (TangleSpace.firstCopy k κ) (TangleSpace.secondCopy k κ)) D := by
  rw [splitSum_copies, TensorProduct.mk_apply]
  unfold splitClass
  split_ifs with hD
  · obtain ⟨l, l', s, s', hl, hl', hll'⟩ := hD
    rw [secondCopy_part_copyColoring_eq_zero D hl hl' hll', TensorProduct.tmul_zero]
  · rfl

/-- The value of the splitting map on a diagram has the degree of the diagram. -/
theorem splitClass_mem_tensorDegreePart (D : TangleDiagram (S ⊕ S)) :
    splitClass k κ D ∈ TangleSpace.tensorDegreePart k κ D.degree := by
  unfold splitClass
  split_ifs with h
  · exact Submodule.zero_mem _
  · rw [← D.degree_part_add D.copyColoring D.isNodeColoring_copyColoring]
    exact TangleSpace.tmul_mem_tensorDegreePart (TangleSpace.firstCopy_of_mem_degreePart _)
      (TangleSpace.secondCopy_of_mem_degreePart _)

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The splitting map on the space of diagrams on two copies of a set of sites none of which is
a colour with link relations: the linear map to the tensor square of the space of diagrams on
the sites that sends the class of a diagram whose graph joins the two copies to zero, and the
class of any other diagram to the tensor product of the classes of its part on the first copy
and of its part on the second copy. -/
def splitCopies (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) :
    TangleSpace k (Sum.elim κ κ) →ₗ[k] TangleSpace k κ ⊗[k] TangleSpace k κ :=
  lift (splitClass k κ)
    (fun D E h => by
      rw [splitClass_eq_splitSum, splitClass_eq_splitSum]
      exact splitSum_iso _ h)
    (fun D v i j hij => by
      rw [splitClass_eq_splitSum, splitClass_eq_splitSum]
      exact splitSum_swapSlots _ D v i j hij)
    (fun D v w hD hvw => by
      rw [splitClass_eq_splitSum, splitClass_eq_splitSum, splitClass_eq_splitSum]
      exact splitSum_ihx _ D v w hD hvw)
    (fun D s l₁ l₂ p q hpq hs hl => by
      rw [splitClass_eq_splitSum, splitClass_eq_splitSum, splitClass_eq_splitSum]
      exact splitSum_stu _ D s l₁ l₂ p q hpq hs hl)
    (fun _ s _ hs _ => by
      rcases s with s | s <;> exact absurd hs (hκ s))

variable {k κ}

/-- The splitting map keeps the degree: it sends the part of degree `d` of the space of diagrams
on the two copies into the part of total degree `d` of the tensor square. -/
theorem splitCopies_mem_tensorDegreePart (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) {d : ℕ}
    {x : TangleSpace k (Sum.elim κ κ)} (hx : x ∈ degreePart k (Sum.elim κ κ) d) :
    splitCopies k κ hκ x ∈ tensorDegreePart k κ d := by
  have h : degreePart k (Sum.elim κ κ) d ≤
      (tensorDegreePart k κ d).comap (splitCopies k κ hκ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, rfl, rfl⟩
    have hD : splitCopies k κ hκ (of k _ D) = splitClass k κ D := lift_of _ _ _ _ _ _ D
    rw [SetLike.mem_coe, Submodule.mem_comap, hD]
    exact splitClass_mem_tensorDegreePart D
  exact h hx

end TangleSpace

/-- The **splitting map** `p : Â(X ⊔ X) → Â(X) ⊗̂ Â(X)` of Le, Murakami and Ohtsuki, for a
skeleton `X` with components `S` of the kinds `κ`. A formal sum `∑ x_d` of elements `x_d` of
degree `d` of the space of diagrams on two copies of `X` goes to the formal sum `∑ p(x_d)`,
where `p` is linear and its value on the class of a diagram `D` is: zero, when the graph of `D`
joins a leg on the first copy to a leg on the second copy; and otherwise `[D₁] ⊗ [D₂]`, where
`D₁` is the part of `D` on the first copy and `D₂` the part of `D` on the second copy, both read
as diagrams on `X`. The degrees of `D₁` and `D₂` add up to the degree of `D`, so `p(x_d)` lies in
the sum of the `A_i(X) ⊗ A_j(X)` with `i + j = d`, and the values are the formal sums of such
elements: the completed tensor square, completed for the total degree.

See more: le-murakami-ohtsuki p.10
See more: le-murakami-ohtsuki p.10
Convention: every connected component of a graph has a leg, as in `Jacobi.TangleSpace`: a component without legs lies on neither copy, so with one the rule would give different `D₁ ⊗ D₂`; components may be intervals, circles or asterisks, not colours with link relations; any commutative ring of scalars. -/
def splitting (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) :
    GradedCompletion.space (TangleSpace.degreePart k (Sum.elim κ κ)) →ₗ[k]
      GradedCompletion.space (TangleSpace.tensorDegreePart k κ) where
  toFun x := ⟨fun d => TangleSpace.splitCopies k κ hκ (x.1 d),
    fun d => TangleSpace.splitCopies_mem_tensorDegreePart hκ (x.2 d)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (TangleSpace.splitCopies k κ hκ) _ _)
  map_smul' r _ := Subtype.ext (funext fun _ => map_smul (TangleSpace.splitCopies k κ hκ) r _)

end Jacobi

end

/-
The state sum of an oriented diagram over the colourings of its over-arcs.
-/
import Canon.Lemmas.Checks.Diagram.OverArcColouring

/-!
# The state sum over colourings of over-arcs

Let `f` be a colouring of the over-arcs of an oriented diagram by a quandle `X`. At a crossing with
the over-arc `r`, let `r₁` be the under-arc on the right of `r`. The weight of the crossing is
`φ (f r₁) (f r)`, or its inverse if the crossing is negative (`arcWeight`), and the state sum adds
up the products of the weights over all colourings. This is `Diagram.PD.quandleStateSum`, whose
colourings are functions on the darts (`quandleStateSum_eq`).
-/

open Diagram Quandles

namespace Checks.Quandle

variable {D : PD} {o : D.Orientation} {X : Type*} {G : Type*} [CommGroup G]

/-- The over strand leaves a crossing at one dart only. -/
theorem eq_of_isOver_out {d e : D.Dart} (h : d.1 = e.1) (hd : D.isOver d = true)
    (he : D.isOver e = true) (hod : o.out d = true) (hoe : o.out e = true) : d = e := by
  have h1 := rightUnderDart_eq o hd hod
  have h2 := rightUnderDart_eq o he hoe
  rw [← rot_opp_rot d, ← rot_opp_rot e, ← h1, ← h2, h]

/-- The weight of the crossing `c` for the function `f` on the over-arcs: `φ` at the colours of the
under-arc on the right of the over-arc and of the over-arc, or the inverse at a negative
crossing. -/
noncomputable def arcWeight (o : D.Orientation) (φ : X → X → G)
    (f : OverArc D ⊕ Fin D.loops → X) (c : D.Crossing) : G :=
  φ (f (.inl (Quot.mk _ (D.opp (D.rot (exists_isOver_out o c).choose)))))
    (f (.inl (Quot.mk _ (exists_isOver_out o c).choose))) ^ D.sign o c

/-- The weight of a crossing, read at the dart `d` at which the over strand leaves. -/
theorem arcWeight_eq (φ : X → X → G) (f : OverArc D ⊕ Fin D.loops → X) {d : D.Dart}
    (hd : D.isOver d = true) (ho : o.out d = true) :
    arcWeight o φ f d.1 =
      φ (f (.inl (Quot.mk _ (D.opp (D.rot d))))) (f (.inl (Quot.mk _ d))) ^ D.sign o d.1 := by
  obtain ⟨h, h', h''⟩ := (exists_isOver_out o d.1).choose_spec
  rw [arcWeight, eq_of_isOver_out h h' hd h'' ho]

/-- **The weights on over-arcs**: the weight of a crossing in a colouring of the darts is that of
the function on the over-arcs. -/
theorem weight_eq_arcWeight [Quandle X] (φ : X → X → G) (C : D.QuandleColouring o X)
    {f : OverArc D ⊕ Fin D.loops → X} (hf : ∀ d, f (.inl (Quot.mk _ d)) = C.dart d)
    (c : D.Crossing) : C.weight φ c = arcWeight o φ f c := by
  obtain ⟨d, rfl, hd, ho⟩ := exists_isOver_out o c
  rw [arcWeight_eq φ f hd ho, hf, hf, PD.QuandleColouring.weight, rightUnderDart_eq o hd ho,
    rot_opp_rot]

/-- **The state sum on over-arcs**: the sum, over all colourings of the over-arcs, of the products
of the weights of the crossings. -/
theorem quandleStateSum_eq [Quandle X] [Finite X] (φ : X → X → G)
    [Fintype {f : OverArc D ⊕ Fin D.loops → X // IsColouring o f}] :
    D.quandleStateSum φ o =
      ∑ f : {f : OverArc D ⊕ Fin D.loops → X // IsColouring o f},
        MonoidAlgebra.single (∏ c, arcWeight o φ f.1 c) (1 : ℤ) := by
  obtain ⟨e, he⟩ := exists_equiv D o X
  let := Fintype.ofFinite (D.QuandleColouring o X)
  refine Fintype.sum_equiv e _ _ fun C => ?_
  simp_rw [weight_eq_arcWeight φ C (he C).1]

end Checks.Quandle

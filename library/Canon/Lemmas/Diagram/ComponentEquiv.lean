/-
The components of a code placed on a plane diagram are matched with the curves of the diagram.
-/
import Canon.Diagram.Component
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# Components of a code and curves of a plane diagram

* `Diagram.exists_equiv_castAdd`: a numbering of a part of a finite set extends to a numbering
  of a larger part, the new elements being numbered last.
* `Diagram.PD.IsMarking.exists_componentEquiv_of_loops`: a marking of a code on a plane diagram
  with `k` curves matches the components of the code with the `k` curves, and the components
  without crossings can be matched with the curves without crossings in any prescribed way.
* `Diagram.PD.IsMarking.exists_componentEquiv`: a marking of a code on a plane diagram with `k`
  curves matches the components of the code with the `k` curves.
-/

namespace Diagram

/-- A numbering by `Fin a` of the elements with a property `P` of a finite type extends to a
numbering by `Fin (a + b)` of the elements with a weaker property `Q`, when these are `a + b` in
number: the elements with `P` keep their numbers, and the numbers from `a` on go to the
elements without `P`. -/
theorem exists_equiv_castAdd {X : Type*} [Finite X] {P Q : X → Prop} (hPQ : ∀ x, P x → Q x)
    {a b : ℕ} (γ : Fin a ≃ {x // P x}) (hcard : a + b = Nat.card {x // Q x}) :
    ∃ g : Fin (a + b) ≃ {x // Q x},
      (∀ l : Fin a, (g (Fin.castAdd b l)).1 = (γ l).1) ∧
        ∀ l : Fin (a + b), a ≤ l.1 → ¬ P (g l).1 := by
  classical
  let γ' : Fin a ≃ {y : {x // Q x} // P y.1} :=
    γ.trans (Equiv.subtypeSubtypeEquivSubtype fun {x} => hPQ x).symm
  have hb : Nat.card {y : {x // Q x} // ¬ P y.1} = b := by
    have h1 : Nat.card {x // Q x} =
        Nat.card {y : {x // Q x} // P y.1} + Nat.card {y : {x // Q x} // ¬ P y.1} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl _).symm
    have h2 : Nat.card {y : {x // Q x} // P y.1} = a := by
      rw [Nat.card_congr γ'.symm, Nat.card_fin]
    omega
  let δ : Fin b ≃ {y : {x // Q x} // ¬ P y.1} := (Finite.equivFinOfCardEq hb).symm
  refine ⟨finSumFinEquiv.symm.trans ((γ'.sumCongr δ).trans (Equiv.sumCompl _)),
    fun l => ?_, fun l hl => ?_⟩
  · simp [γ']
  · obtain ⟨j, rfl⟩ : ∃ j : Fin b, l = Fin.natAdd a j :=
      ⟨⟨l.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    simpa using (δ j).2

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-- A marking of the darts of a code on a plane diagram with `k` curves extends to a matching of
the components of the code with the `k` curves: a component through a dart goes to the curve on
which the dart is placed, and the components without crossings go to the curves without
crossings, in the way prescribed by any given matching of the two. -/
theorem IsMarking.exists_componentEquiv_of_loops {D : PlaneDiagram k} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (h : P.IsMarking o D comp par)
    (g : Fin P.loops ≃ {i : Fin k // ∀ t, D i t ∉ D.crossings}) :
    ∃ e : P.Component ≃ Fin k,
      (∀ d, e (P.componentOf d) = comp d) ∧ ∀ l, e (P.loopComponent l) = (g l).1 := by
  classical
  let f : Quotient P.componentSetoid → {i : Fin k // ∃ t, D i t ∈ D.crossings} :=
    Quotient.lift (fun d => ⟨comp d, par d, h.mem_crossings d⟩)
      (fun d d' hr => Subtype.ext (h.comp_eq_of_rel hr))
  have hf : Function.Bijective f := by
    constructor
    · intro q q' hq
      induction q using Quotient.inductionOn with
      | h d =>
        induction q' using Quotient.inductionOn with
        | h d' =>
          exact Quotient.sound (h.rel_of_comp_eq (congrArg Subtype.val hq))
    · rintro ⟨i, t, ht⟩
      obtain ⟨d, hd⟩ := h.exists_comp_eq ht
      exact ⟨Quotient.mk _ d, Subtype.ext hd⟩
  let g' : Fin P.loops ≃ {i : Fin k // ¬ ∃ t, D i t ∈ D.crossings} :=
    g.trans (Equiv.subtypeEquivRight fun i => not_exists.symm)
  let e : P.Component ≃ Fin k :=
    ((Equiv.ofBijective f hf).sumCongr g').trans
      (Equiv.sumCompl fun i : Fin k => ∃ t, D i t ∈ D.crossings)
  exact ⟨e, fun d => rfl, fun l => rfl⟩

/-- A marking of the darts of a code on a plane diagram with `k` curves extends to a matching of
the components of the code with the `k` curves: a component through a dart goes to the curve on
which the dart is placed, and the components without crossings go to the curves without
crossings. -/
theorem IsMarking.exists_componentEquiv {D : PlaneDiagram k} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (h : P.IsMarking o D comp par) :
    ∃ e : P.Component ≃ Fin k, ∀ d, e (P.componentOf d) = comp d := by
  obtain ⟨e, he, -⟩ := h.exists_componentEquiv_of_loops
    (Finite.equivFinOfCardEq h.2.2.2.2.2.2.symm).symm
  exact ⟨e, he⟩

end PD

end Diagram

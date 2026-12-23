/-
Labels of pairs of curves with near classes.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Literal
import Canon.Lemmas.Links2.Proofs.FinePattern.Holonomy

/-!
# Labels of near curves

Label the pairs of disjoint essential curves of a punctured surface by elements of a group, so that
the labels cancel round triangles.  Then two curves whose classes are equal or have disjoint
members have a label, too: the product of the labels along any walk of curves whose classes stay
near one class.  The labels of three curves with near classes cancel.

## Main definitions

* `AdditionalLemmas.Lego.curveComplex S`: the essential curves of `S`, with triangles of disjoint curves.
* `AdditionalLemmas.Lego.nearLabel L C D`: the label of two curves with near classes.

## Main results

* `AdditionalLemmas.Lego.nearLabel_eq`: the labels of disjoint curves.
* `AdditionalLemmas.Lego.nearLabel_mul`: the labels of three curves.
-/

noncomputable section

open Set Surface SimpleGraph
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks Published2.Links.TwoComplex

namespace AdditionalLemmas.Lego

/-- The essential curves of a surface, two different ones adjacent when they are disjoint, with the
triangles as two-cells. -/
abbrev curveComplex (S : Type*) [TopologicalSpace S] :
    TwoComplex {C : Set S // IsEssentialCurve C} :=
  ⟨literalGraph S, triangleCells (literalGraph S)⟩

variable {g : ℕ} {U : TopologicalSpace.Opens (standard g)} [CompactSpace (standard g)]
  [ConnectedSpace U] {Γ : Type*} [Group Γ] {L : {C : Set U // IsEssentialCurve C} →
    {C : Set U // IsEssentialCurve C} → Γ} {A B C D : {C : Set U // IsEssentialCurve C}}

/-- Curves with near classes are joined by a walk of curves of the two classes. -/
theorem exists_walk_of_near (h : Near (curveGraph U) (classOf C) (classOf D)) :
    ∃ p : (curveComplex U).Walk C D,
      ∀ x ∈ p.support, classOf x = classOf C ∨ classOf x = classOf D :=
  exists_walk_near (fun _ _ => exists_walk_isotopic) h

open Classical in
/-- The label of two curves with near classes: the product of the labels along a walk of curves of
the two classes. -/
def nearLabel (L : {C : Set U // IsEssentialCurve C} → {C : Set U // IsEssentialCurve C} → Γ)
    (C D : {C : Set U // IsEssentialCurve C}) : Γ :=
  if h : Near (curveGraph U) (classOf C) (classOf D) then holonomy L (exists_walk_of_near h).choose
  else 1

/-- **Walks near one class** with the same ends have the same product of labels. -/
theorem holonomy_eq_of_near (hL : IsCocycle (curveComplex U) L) {a : EssentialCurveClass U}
    {p q : (curveComplex U).Walk C D} (hp : ∀ x ∈ p.support, Near (curveGraph U) (classOf x) a)
    (hq : ∀ x ∈ q.support, Near (curveGraph U) (classOf x) a) : holonomy L p = holonomy L q := by
  have h : ∀ p : (curveComplex U).Walk C D, (∀ x ∈ p.support, Near (curveGraph U) (classOf x) a) →
      holonomy L p * holonomy L q.reverse = 1 := fun p hp => by
    rw [← holonomy_append]
    refine hL.holonomy_eq (nil_of_near (a := a) _ fun x hx => ?_)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    exact hx.elim (hp x) (hq x)
  exact mul_right_cancel ((h p hp).trans (h q hq).symm)

/-- The label of two curves is the product of the labels along any walk of curves near one class. -/
theorem nearLabel_eq_holonomy (hL : IsCocycle (curveComplex U) L)
    (h : Near (curveGraph U) (classOf C) (classOf D)) {a : EssentialCurveClass U}
    {p : (curveComplex U).Walk C D} (hp : ∀ x ∈ p.support, Near (curveGraph U) (classOf x) a) :
    nearLabel L C D = holonomy L p := by
  rw [nearLabel, dif_pos h]
  refine holonomy_eq_of_near hL (fun x hx => ?_) hp
  rcases (exists_walk_of_near h).choose_spec x hx with e | e <;> rw [e]
  exacts [hp C p.start_mem_support, hp D p.end_mem_support]

/-- **The labels of disjoint curves** are the given ones. -/
theorem nearLabel_eq (hL : IsCocycle (curveComplex U) L) (h : Disjoint C.1 D.1) :
    nearLabel L C D = L C D := by
  have hCD := literalGraph_adj_of_disjoint h
  refine (nearLabel_eq_holonomy hL (near_classOf hCD) (a := classOf C) (p := .cons hCD .nil)
    fun x hx => ?_).trans (mul_one _)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [.refl _, (near_classOf hCD).symm]

/-- **The labels of three curves** with near classes cancel. -/
theorem nearLabel_mul (hL : IsCocycle (curveComplex U) L)
    (hBC : Near (curveGraph U) (classOf B) (classOf C))
    (hCD : Near (curveGraph U) (classOf C) (classOf D))
    (hBD : Near (curveGraph U) (classOf B) (classOf D)) :
    nearLabel L B C * nearLabel L C D = nearLabel L B D := by
  obtain ⟨p, hp⟩ := exists_walk_of_near hBC
  obtain ⟨q, hq⟩ := exists_walk_of_near hCD
  have hp' : ∀ x ∈ p.support, Near (curveGraph U) (classOf x) (classOf C) := fun x hx => by
    rcases hp x hx with e | e <;> rw [e]
    exacts [hBC, .refl _]
  have hq' : ∀ x ∈ q.support, Near (curveGraph U) (classOf x) (classOf C) := fun x hx => by
    rcases hq x hx with e | e <;> rw [e]
    exacts [.refl _, hCD.symm]
  rw [nearLabel_eq_holonomy hL hBC hp', nearLabel_eq_holonomy hL hCD hq', ← holonomy_append]
  refine (nearLabel_eq_holonomy hL hBD (a := classOf C) fun x hx => ?_).symm
  rw [Walk.mem_support_append_iff] at hx
  exact hx.elim (hp' x) (hq' x)

/-- A curve has the label `1` with itself. -/
theorem nearLabel_self (hL : IsCocycle (curveComplex U) L) : nearLabel L C C = 1 :=
  mul_left_cancel ((nearLabel_mul hL (.refl _) (.refl _) (.refl _)).trans (mul_one _).symm)

/-- The labels of two curves with near classes are inverse to each other. -/
theorem nearLabel_mul_symm (hL : IsCocycle (curveComplex U) L)
    (h : Near (curveGraph U) (classOf C) (classOf D)) : nearLabel L C D * nearLabel L D C = 1 :=
  (nearLabel_mul hL h h.symm (.refl _)).trans (nearLabel_self hL)

/-- **The labels over a middle curve.**  Between two curves the product of the labels over a third
one does not change with the third one, as long as its class stays near. -/
theorem nearLabel_mul_congr (hL : IsCocycle (curveComplex U) L)
    (hAC : Near (curveGraph U) (classOf A) (classOf C))
    (hCB : Near (curveGraph U) (classOf C) (classOf B))
    (hAD : Near (curveGraph U) (classOf A) (classOf D))
    (hDB : Near (curveGraph U) (classOf D) (classOf B))
    (hCD : Near (curveGraph U) (classOf C) (classOf D)) :
    nearLabel L A C * nearLabel L C B = nearLabel L A D * nearLabel L D B := by
  rw [← nearLabel_mul hL hAD hCD.symm hAC, ← nearLabel_mul hL hCD hDB hCB, mul_assoc,
    ← mul_assoc (nearLabel L D C), nearLabel_mul_symm hL hCD.symm, one_mul]

end AdditionalLemmas.Lego

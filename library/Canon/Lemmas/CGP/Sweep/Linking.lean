/-
The framing scalar of a closed sweep in terms of the linking matrix of the link diagram that it
draws.
-/
import Canon.Lemmas.CGP.Sweep.Crossings
import Canon.Lemmas.CGP.Sweep.Framing
import Canon.Diagram.Linking

/-!
# The framing scalar and the linking matrix

The framing scalar of a closed sweep is `i ^ (∑_{a, a'} ((A_a A_a' - 1) / 2) lk_{a a'})`, where
`lk` is the linking matrix of the link diagram drawn by the sweep, with the writhes of the
components on the diagonal, and `A_a` is the value of `A` on the colour of the component `a`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

section Product

variable {C : Type u}

/-- The power `q ^ x` of a sum of exponents is the product of the powers. -/
theorem qPow_sum_eq_prod (r : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    CGP.qPow r (∑ i ∈ s, f i) = ∏ i ∈ s, CGP.qPow r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, CGP.QPow.zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, CGP.QPow.add, ih]

/-- The framing scalar of an event is the scalar of the crossing that it draws, if it draws
one: `i ^ (ε (A V * A W - 1) / 2)` for the colours `V`, `W` of the two strands and the sign `ε`
of the crossing. -/
theorem SweepStep.framing_eq_prod (A : C → ℂ) :
    ∀ {r r' : List (C × Bool)} (s : SweepStep C r r'),
      s.framing A = (s.crossingData.map fun q =>
        CGP.qPow 2 ((if (q.1.2 == q.2.1.2) != q.2.2 then 1 else -1) *
          ((A q.1.1 * A q.2.1.1 - 1) / 2))).prod
  | _, _, SweepStep.cup _ _ => by simp [SweepStep.framing, SweepStep.crossingData]
  | _, _, SweepStep.cap _ _ => by simp [SweepStep.framing, SweepStep.crossingData]
  | _, _, SweepStep.cross _ _ _ _ => by simp [SweepStep.framing, SweepStep.crossingData]
  | _, _, SweepStep.curl o _ _ => by
    cases o <;> simp [SweepStep.framing, SweepStep.crossingData]
  | _, _, SweepStep.shift _ s => SweepStep.framing_eq_prod A s

/-- The framing scalar of a sweep is the product of the scalars of the crossings that it
draws. -/
theorem Sweep.framing_eq_prod (A : C → ℂ) :
    ∀ {r r' : List (C × Bool)} (S : Sweep C r r'),
      S.framing A = (S.crossingData.map fun q =>
        CGP.qPow 2 ((if (q.1.2 == q.2.1.2) != q.2.2 then 1 else -1) *
          ((A q.1.1 * A q.2.1.1 - 1) / 2))).prod
  | _, _, Sweep.nil _ => by simp [Sweep.framing, Sweep.crossingData]
  | _, _, Sweep.cons s S => by
    rw [Sweep.framing, Sweep.crossingData, List.map_append, List.prod_append,
      SweepStep.framing_eq_prod, Sweep.framing_eq_prod A S]

end Product

/-- The sum of the entries of the linking matrix of an oriented link diagram, each multiplied by
a function of its two components, is the sum over the crossings of their signs, each multiplied
by the function of the components of the lower and of the upper strand. -/
theorem sum_mul_linkingMatrix (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → D.Component → ℂ) :
    ∑ a : D.Component, ∑ a' : D.Component, f a a' * (D.linkingMatrix o a a' : ℂ) =
      ∑ e : D.Crossing, f (D.underComponent e) (D.overComponent e) * (D.sign o e : ℂ) := by
  classical
  have h1 : ∀ a a' : D.Component, f a a' * (D.linkingMatrix o a a' : ℂ) =
      ∑ e : D.Crossing, if D.overComponent e = a' then
        (if D.underComponent e = a then
          f (D.underComponent e) (D.overComponent e) * (D.sign o e : ℂ) else 0) else 0 := by
    intro a a'
    show f a a' * ((D.linking o a' a : ℤ) : ℂ) = _
    rw [Diagram.PD.linking, Int.cast_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : D.overComponent e = a'
    · by_cases h2 : D.underComponent e = a
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, h1, h2]
      · rw [if_neg fun h => h2 h.2, if_pos h1, if_neg h2]
    · rw [if_neg fun h => h1 h.1, if_neg h1]
  simp only [h1]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The framing scalar of a closed sweep is given by the linking matrix of the link diagram
that it draws. -/
theorem Sweep.framing_eq_qPow_linking (S : Sweep C [] []) {D : Diagram.PD}
    {o : D.Orientation} {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩)
    (A : C → ℂ) :
    S.framing A = CGP.qPow 2 (∑ a : D.Component, ∑ a' : D.Component,
      (A (c a) * A (c a') - 1) / 2 * (D.linkingMatrix o a a' : ℂ)) := by
  obtain ⟨q, hq, hspec⟩ := S.exists_crossings h
  -- the contribution of a crossing
  have hterm : ∀ e : D.Crossing,
      (A (c (D.underComponent e)) * A (c (D.overComponent e)) - 1) / 2 * (D.sign o e : ℂ) =
        (if ((q e).1.2 == (q e).2.1.2) != (q e).2.2 then 1 else -1) *
          ((A (q e).1.1 * A (q e).2.1.1 - 1) / 2) := by
    intro e
    have he := hspec e
    revert he
    generalize q e = k
    obtain ⟨⟨ca, sa⟩, ⟨cb, sb⟩, ob⟩ := k
    rintro ⟨hodd, hout, hcol⟩
    have hs : D.sign o e = if ((!sa) == (!sb)) != ob then 1 else -1 := by
      rw [Diagram.PD.sign, hout 0, hout 1, hodd]
      rfl
    have hu : c (D.underComponent e) = if ob then ca else cb := by
      rw [Diagram.PD.underComponent, hodd, hcol]
      cases ob <;> rfl
    have hv : c (D.overComponent e) = if ob then cb else ca := by
      rw [Diagram.PD.overComponent, hodd, hcol]
      cases ob <;> rfl
    rw [hs, hu, hv]
    cases ob <;> cases sa <;> cases sb <;> simp <;> ring
  rw [S.framing_eq_prod, ← hq, List.map_ofFn, List.prod_ofFn,
    sum_mul_linkingMatrix D o fun a a' => (A (c a) * A (c a') - 1) / 2,
    Finset.sum_congr rfl fun e _ => hterm e, qPow_sum_eq_prod]
  rfl

end RibbonDiagramB

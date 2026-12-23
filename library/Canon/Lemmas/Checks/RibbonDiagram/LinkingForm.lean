import Canon.Diagram.Linking
import Canon.Lemmas.CGP.Sweep.Crossings
import Canon.Lemmas.CGP.Sweep.Flat
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.TensorCat.PointedExamples

/-!
# Ribbon graphs without coupons are framed oriented links

A closed ribbon graph without coupons is a framed oriented link with coloured components, and
`RibbonDiagramB.linkCode` draws it as an oriented link diagram with the framing of the plane.  This
file tests the drawing, with its signs of crossings, framings and colours, against the
Reshetikhin–Turaev functor.  In the pointed ribbon category of a bicharacter `b` on an abelian group
the invariant of a framed link is known in closed form: it is the product of the values of `b` on
the colours of all pairs of components, each to the power of the linking number of the pair, where
the linking number of a component with itself is its framing.  The functor `RibbonDiagramB.eval` has
this value, with the linking matrix of the drawn diagram.

## Main results

* `Checks.RibbonDiagram.scalar_eval_eq_prod_linkingMatrix`: the value of the functor on a closed
  graph without coupons, by the linking matrix of the link diagram that it draws.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB TensorCat TensorCat.Pointed

namespace Checks.RibbonDiagram

/-- The power of a group element with a sum of integers as exponent is the product of the powers. -/
theorem zpow_sum {M ι : Type*} [CommGroup M] (x : M) (s : Finset ι) (n : ι → ℤ) :
    x ^ ∑ i ∈ s, n i = ∏ i ∈ s, x ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, zpow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

/-- The product over all pairs of components of a function of the two components, to the power of
the entry of the linking matrix, is the product over the crossings of the function of the components
of the lower and of the upper strand, to the power of the sign of the crossing. -/
theorem prod_pow_linkingMatrix {M : Type*} [CommGroup M] (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → D.Component → M) :
    ∏ a : D.Component, ∏ a' : D.Component, f a a' ^ D.linkingMatrix o a a' =
      ∏ e : D.Crossing, f (D.underComponent e) (D.overComponent e) ^ D.sign o e := by
  classical
  have h1 : ∀ a a' : D.Component, f a a' ^ D.linkingMatrix o a a' =
      ∏ e : D.Crossing, if D.overComponent e = a' then
        (if D.underComponent e = a then
          f (D.underComponent e) (D.overComponent e) ^ D.sign o e else 1) else 1 := by
    intro a a'
    show f a a' ^ D.linking o a' a = _
    rw [Diagram.PD.linking, zpow_sum, Finset.prod_filter]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h1 : D.overComponent e = a'
    · by_cases h2 : D.underComponent e = a
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, h1, h2]
      · rw [if_neg fun h => h2 h.2, if_pos h1, if_neg h2]
    · rw [if_neg fun h => h1 h.1, if_neg h1]
  simp only [h1]
  rw [Finset.prod_congr rfl fun a _ => Finset.prod_comm, Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- The scalar of a crossing in the pointed category of `b`.  The crossing is given by the signed
colours of the strands that arrive from the bottom left and from the bottom right, and by the mark
that is true when the second strand passes over the first. -/
def crossingUnit (q : (Pointed b × Bool) × (Pointed b × Bool) × Bool) : Rˣ :=
  if q.2.2 then (b.toFun (signedObj q.2.1).deg (signedObj q.1).deg)⁻¹
  else b.toFun (signedObj q.1).deg (signedObj q.2.1).deg

/-- The functor sends an elementary event of a sweep to the scalar of the crossing that the event
draws, and to `1` if it draws none. -/
theorem scalar_eval_step : ∀ {r r' : List (Pointed b × Bool)} (s : SweepStep (Pointed b) r r'),
    scalar (eval (quadraticTwist b) s.diagram) =
      ((s.crossingData.map (crossingUnit b)).prod : Rˣ)
  | _, _, SweepStep.cup V r => by
    change ((1 : Rˣ)⁻¹ : Rˣ) * ((1 : R) * 1 * (1 : Rˣ)) = ((1 : Rˣ) : R)
    simp
  | _, _, SweepStep.cap V r => by
    change ((1 : Rˣ)⁻¹ : Rˣ) * ((1 : R) * 1 * (1 : Rˣ)) = ((1 : Rˣ) : R)
    simp
  | _, _, SweepStep.cross false x y r => by
    change ((1 : Rˣ)⁻¹ : Rˣ) * ((crossingUnit b (x, y, false) : R) * 1 * (1 : Rˣ)) =
      ((crossingUnit b (x, y, false) * 1 : Rˣ) : R)
    simp
  | _, _, SweepStep.cross true x y r => by
    change ((1 : Rˣ)⁻¹ : Rˣ) * ((crossingUnit b (x, y, true) : R) * 1 * (1 : Rˣ)) =
      ((crossingUnit b (x, y, true) * 1 : Rˣ) : R)
    simp
  | _, _, SweepStep.curl false x r => by
    change (crossingUnit b (x, x, false) : R) * 1 = ((crossingUnit b (x, x, false) * 1 : Rˣ) : R)
    simp
  | _, _, SweepStep.curl true x r => by
    change (crossingUnit b (x, x, true) : R) * 1 = ((crossingUnit b (x, x, true) * 1 : Rˣ) : R)
    simp
  | _, _, SweepStep.shift x s => (one_mul _).trans (scalar_eval_step s)

/-- The functor sends a sweep to the product of the scalars of its crossings. -/
theorem scalar_eval_sweep : ∀ {r r' : List (Pointed b × Bool)} (S : Sweep (Pointed b) r r'),
    scalar (eval (quadraticTwist b) S.diagram) =
      ((S.crossingData.map (crossingUnit b)).prod : Rˣ)
  | _, _, Sweep.nil _ => rfl
  | _, _, Sweep.cons s S => by
    rw [Sweep.crossingData, List.map_append, List.prod_append, Units.val_mul,
      ← scalar_eval_step b s, ← scalar_eval_sweep S]
    rfl

/-- **The invariant of a framed link in a pointed category.**  Let `L` be a closed ribbon graph
without coupons, coloured by the pointed category of a bicharacter `b` with the twist `b(x, x)`, and
let `D` be the oriented link diagram that `L` draws, with the colour `c a` of every component `a`.
The Reshetikhin–Turaev functor sends `L` to the product, over all pairs of components `a`, `a'`, of
`b(c a', c a)` to the power of the linking number of `a` and `a'`.  The factor of a pair of equal
components is `b(c a, c a)` to the power of the framing of `a`. -/
theorem scalar_eval_eq_prod_linkingMatrix
    (L : RibbonDiagramB (Pointed b) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    {D : Diagram.PD} {o : D.Orientation} {c : D.Component → Pointed b}
    (h : linkCode L = some ⟨D, o, c⟩) :
    scalar (eval (quadraticTwist b) L) =
      ((∏ a : D.Component, ∏ a' : D.Component,
        b.toFun (c a').deg (c a).deg ^ D.linkingMatrix o a a' : Rˣ) : R) := by
  obtain ⟨S, hS, hc⟩ := exists_sweep_linkCode L (by rw [h]; exact Option.some_ne_none _)
  rw [h] at hc
  obtain ⟨q, hq, hspec⟩ := S.exists_crossings hc
  rw [eval_eq_of_isotopic (isRibbon_quadraticTwist b) hS,
    prod_pow_linkingMatrix D o fun a a' => b.toFun (c a').deg (c a).deg]
  refine (scalar_eval_sweep b S).trans (congrArg Units.val ?_)
  rw [← hq, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun e _ => ?_
  have he := hspec e
  simp only [Function.comp_apply]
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
  cases ob <;> cases sa <;> cases sb <;>
    simp [crossingUnit, signedObj, Bicharacter.neg_left, Bicharacter.neg_right]

end Checks.RibbonDiagram

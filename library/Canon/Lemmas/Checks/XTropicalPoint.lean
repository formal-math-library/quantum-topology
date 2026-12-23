/-
The integral tropical points of the `X`-space are its part in the tropical semifield of the
integers, as the source defines the part of a positive scheme in a semifield.
-/
import Canon.FockGoncharov.CanonicalX
import Canon.Lemmas.FockGoncharov.PositiveAtlas

/-!
# The tropical part of a positive space

The source defines the part `X(P)` of a positive scheme `X` in a semifield `P` as the set of the
collections of points `p i` of `P ^ E`, one for each chart `i`, which the transition map between
any two charts carries into one another.  A transition map acts on points of `P ^ E` because its
components are written without subtraction: such an expression has a value in every semifield.

Here `P` is the tropical semifield of the integers, with `max` as sum and `+` as product.  The
points `FockGoncharov.XTropicalPoint Γ` are asked to be compatible with the transition maps from
the chart of `Γ` only, and through tropical values of rational functions; they are the same as
the collections of the source.

## Main definitions

* `Checks.PositiveExpression E`: the expressions without subtraction in variables indexed by `E`.
* `Checks.tropicalPart T`: the part, in the tropical semifield of the integers, of the space with
  the charts `T`.

## Main results

* `Checks.isPositiveIn_iff_exists_value`: the positive rational functions are the values of these
  expressions.
* `Checks.exists_transition`: on a positive atlas every transition map is given by them.
* `Checks.bijOn_chart_tropicalPart`: a tropical point is the collection of its coordinate
  vectors, and every collection of the tropical part of the atlas arises.
-/

namespace Checks

open FockGoncharov

variable {E : Type*}

/-- The expressions that are formed without subtraction from variables indexed by `E` and the
constant `1`. -/
inductive PositiveExpression (E : Type*) : Type _
  /-- A variable. -/
  | var (e : E)
  /-- The constant `1`. -/
  | one
  /-- A sum. -/
  | add (s t : PositiveExpression E)
  /-- A product. -/
  | mul (s t : PositiveExpression E)
  /-- An inverse. -/
  | inv (s : PositiveExpression E)

namespace PositiveExpression

/-- The value of an expression in a field. -/
def value {K : Type*} [Field K] (x : E → K) : PositiveExpression E → K
  | var e => x e
  | one => 1
  | add s t => s.value x + t.value x
  | mul s t => s.value x * t.value x
  | inv s => (s.value x)⁻¹

/-- The value of an expression in the tropical semifield of the integers: the sum is `max`, the
product is `+`, the inverse is `-` and the constant `1` is `0`. -/
def tropicalValue (n : E → ℤ) : PositiveExpression E → ℤ
  | var e => n e
  | one => 0
  | add s t => max (s.tropicalValue n) (t.tropicalValue n)
  | mul s t => s.tropicalValue n + t.tropicalValue n
  | inv s => -s.tropicalValue n

end PositiveExpression

/-- An element of a field is a positive rational function of the coordinates `x` exactly when it
is the value at `x` of an expression without subtraction. -/
theorem isPositiveIn_iff_exists_value {K : Type*} [Field K] {x : E → K} {f : K} :
    IsPositiveIn x f ↔ ∃ s : PositiveExpression E, s.value x = f := by
  constructor
  · intro hf
    refine hf {g | ∃ s : PositiveExpression E, s.value x = g} (fun e => ⟨.var e, rfl⟩)
      ⟨.one, rfl⟩ ?_ ?_ ?_
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact ⟨.add s t, rfl⟩
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact ⟨.mul s t, rfl⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨.inv s, rfl⟩
  · rintro ⟨s, rfl⟩
    induction s with
    | var e => exact .coord e
    | one => exact .one
    | add s t hs ht => exact hs.add ht
    | mul s t hs ht => exact hs.mul ht
    | inv s hs => exact hs.inv

/-- The part of the space with the charts `T` in the tropical semifield of the integers: the
collections of integer vectors `p i`, one for each chart, such that the transition map from any
chart `i` to any chart `j` carries `p i` to `p j`.  The transition map is given by expressions
without subtraction for the coordinates of `j` in those of `i`, and acts on integer vectors by
the values of these expressions in the tropical semifield. -/
def tropicalPart {ι K : Type*} [Field K] (T : ι → E → K) : Set (ι → E → ℤ) :=
  {p | ∀ i j e, ∀ s : PositiveExpression E, s.value (T i) = T j e → s.tropicalValue (p i) = p j e}

/-- On a positive atlas the transition map between any two charts is given by expressions without
subtraction, so that the condition on a point of the tropical part is one on every pair of
charts. -/
theorem exists_transition {ι K : Type*} [Field K] {T : ι → E → K} (hT : IsPositiveAtlas T)
    (i j : ι) (e : E) : ∃ s : PositiveExpression E, s.value (T i) = T j e :=
  isPositiveIn_iff_exists_value.1 (hT.2.2 i j e)

/-- If the rational functions `x e` have the tropical values `m e` at a point, then the value of
an expression at `x` has there the tropical value of the expression at `m`. -/
theorem hasTropicalValue_value {n m : E → ℤ} {x : E → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ e, HasTropicalValue n (x e) (m e)) (s : PositiveExpression E) :
    HasTropicalValue n (s.value x) (s.tropicalValue m) := by
  induction s with
  | var e => exact h e
  | one => exact hasTropicalValue_one
  | add s t hs ht => exact hs.add ht
  | mul s t hs ht => exact hs.mul ht
  | inv s hs => exact hs.inv

/-- The integral tropical points of the `X`-space of a surface are the points of its part in the
tropical semifield of the integers: sending a point to the collection of its coordinate vectors
is a bijection to the collections that the transition maps between any two charts of the atlas
carry into one another. -/
theorem bijOn_chart_tropicalPart [DecidableEq E] (Γ : TrivalentRibbonGraph E) :
    Set.BijOn (XTropicalPoint.chart : XTropicalPoint Γ → _) Set.univ (tropicalPart (xAtlas Γ)) := by
  refine ⟨fun l _ w w' e s hs => ?_, fun l _ l' _ h => ?_, fun p hp => ?_⟩
  · have h := hasTropicalValue_value (l.chart_hasTropicalValue w) s
    rw [hs] at h
    exact h.unique (l.chart_hasTropicalValue w' e)
  · have hc : ∀ l : XTropicalPoint Γ, l.coord = l.chart [] := fun l =>
      funext fun e => (hasTropicalValue_X e).unique (l.chart_hasTropicalValue [] e)
    have hl := hc l
    have hl' := hc l'
    cases l
    cases l'
    simp_all
  · refine ⟨⟨p [], p, fun w e => ?_⟩, trivial, rfl⟩
    obtain ⟨s, hs⟩ := isPositiveIn_iff_exists_value.1
      (isPositiveIn_xChart Γ (y := coord) (fun e => IsPositiveIn.coord e) w e)
    have h := hasTropicalValue_value (n := p []) (x := coord) (fun e => hasTropicalValue_X e) s
    rwa [hp [] w e s hs, hs] at h

end Checks

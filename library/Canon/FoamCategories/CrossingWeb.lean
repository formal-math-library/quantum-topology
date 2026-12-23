import Canon.FoamCategories.MarkedWeb
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# The complex of factorizations of a coloured crossing

A crossing of two upward strands with the colour `a` at the bottom left and `b` at the bottom
right is resolved into the webs `Γ_t` for `max (0, b - a) ≤ t ≤ b`: a rung of colour `t` runs from
the right strand to the left one, which then has the colour `a + t`, and a rung of colour
`a + t - b` runs back to the right.  Wu's complex of a positive crossing is
`Γ_b → Γ_{b-1} → ⋯` and that of a negative one runs the other way; each differential is the
morphism of degree `1`, up to homotopy and scalars the only one that is not null-homotopic.

## Main definitions

* `FoamCat.crossingWeb`: the web `Γ_t`.
* `FoamCat.CrossingMaps`: the complexes of a crossing, whose steps are the morphisms of degree
  `1` that are not null-homotopic.
* `FoamCat.IsCrossingDifferential`: the conditions that single out the differentials.
-/

open MvPolynomial

namespace FoamCat

/-- The states of a crossing with the colours `a` at the bottom left and `b` at the bottom
right: the colours `t` of the lower rung, with `t ≤ b` and `b ≤ a + t`. -/
abbrev CrossingState (a b : ℕ) : Type :=
  {t : Fin (b + 1) // b ≤ a + t}

/-- The colours at the four corners of a crossing, numbered bottom left, bottom right, top left,
top right. -/
def cornerColour (a b : ℕ) : Fin 4 → ℕ :=
  ![a, b, b, a]

/-- The resolution `Γ_t` of a crossing with the colours `a` at the bottom left and `b` at the
bottom right, both strands directed upwards.  The inner segments are, in this order, the lower
rung of colour `t`, the middle of the left side of colour `a + t`, the middle of the right side of
colour `b - t` and the upper rung of colour `a + t - b`.  The four vertices are: bottom left and
lower rung merge into the left middle; bottom right splits into lower rung and right middle; the
left middle splits into top left and upper rung; upper rung and right middle merge into top right.
At each vertex the segments on either side are listed from left to right.  This is the rotation
system of the web, so it fixes its embedding in the plane, in which the lower rung crosses from
the right to the left and the upper one back.

See more: queffelec-rose-athfraksl-n-foam p.195
See more: Hao Wu, A colored sl(N) homology for links in S³, the resolutions of a coloured crossing
Convention: Wu's resolutions `Γ^L`, one family of webs for every pair of colours, `a < b` included; the planar embedding is given by the orders at the vertices, the factorization reading only incidences; rungs of colour `0` have no variables and their ends are marks. -/
def crossingWeb (a b : ℕ) (t : CrossingState a b) : MarkedWeb (Fin 4) (cornerColour a b) where
  Inner := Fin 4
  colInner := ![(t.1 : ℕ), a + t.1, b - t.1, a + t.1 - b]
  numVertices := 4
  outs := ![[Sum.inr 1], [Sum.inr 0, Sum.inr 2], [Sum.inl 2, Sum.inr 3], [Sum.inl 3]]
  ins := ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1], [Sum.inr 1], [Sum.inr 3, Sum.inr 2]]
  outs_ne_nil v := by fin_cases v <;> simp
  ins_ne_nil v := by fin_cases v <;> simp
  balanced v := by
    have h₁ : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.mp t.1.isLt
    have h₂ := t.2
    fin_cases v <;> simp [cornerColour] <;> omega
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by fin_cases s <;> simp
  boundary_mem b := by fin_cases b <;> simp

/-- The differential of a crossing goes from the state `t` to the state `t'`: downwards by one at
a positive crossing and upwards by one at a negative one. -/
def CrossingStep {a b : ℕ} (positive : Bool) (t t' : CrossingState a b) : Prop :=
  if positive then (t'.1 : ℕ) + 1 = t.1 else (t.1 : ℕ) + 1 = t'.1

instance {a b : ℕ} (positive : Bool) (t t' : CrossingState a b) :
    Decidable (CrossingStep positive t t') := by
  unfold CrossingStep; infer_instance

/-- The maps of the complex of a positive or negative crossing with the colours `a`, `b` for
`sl_N`, in the homotopy category of the factorizations over the ring of the four corners.  From
each state to the next it has a morphism of degree `1`, linear over that ring, of parity `0` and
commuting with the differentials of the factorizations, and this morphism is not null-homotopic
if no segment of the two webs has a colour above `N`; between all other pairs of states it is
`0`; and the composite of two steps is null-homotopic.  Wu defines the differential by this
property: it determines each step up to homotopy and a non-zero scalar, as is proved in
`exists_unit_sub_smul_isNullHomotopic_of_isMorphism`, so all these complexes are the complex of
the crossing.  That one exists is proved in `exists_isCrossingDifferential`.

See more: Hao Wu, A colored sl(N) homology for links in S³, the chain complex of a coloured crossing
Convention: maps only at steps, downwards at a positive crossing, all other components `0`; the shifts of the states are in `colouredKRHomology`, not here; a segment of colour `c` has the free ring on `e_1, …, e_c`, of degrees `2, …, 2c`, that is the symmetric polynomials in its alphabet. -/
@[nolint unusedArguments]
structure CrossingMaps (k : Type) [Field k] [CharZero k] (N a b : ℕ) (positive : Bool) where
  /-- The map from one resolution to another. -/
  map : ∀ t t' : CrossingState a b,
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k
  /-- A step is a morphism of degree `1`. -/
  isMorphism : ∀ t t', CrossingStep positive t t' → MarkedWeb.IsMorphism N (map t t') 1
  /-- There is no map except at a step. -/
  map_eq_zero : ∀ t t', ¬ CrossingStep positive t t' → map t t' = 0
  /-- A step is not null-homotopic, unless a segment of one of its two webs has a colour above
  `N`: it is then the differential of the crossing, up to homotopy and a non-zero scalar. -/
  not_isNullHomotopic : ∀ t t', CrossingStep positive t t' → a + t.1 ≤ N → a + t'.1 ≤ N →
    ¬ MarkedWeb.IsNullHomotopic N (map t t') 1
  /-- Two steps in a row make a complex up to homotopy. -/
  isNullHomotopic_comp : ∀ t t' t'', CrossingStep positive t t' → CrossingStep positive t' t'' →
    MarkedWeb.IsNullHomotopic N (map t' t'' ∘ₗ map t t') 2

/-- The family `χ` is the differential of the complex of a positive or negative crossing with the
colours `a`, `b` for `sl_N`: from each state to the next it is a morphism of degree `1` over the
ring of the four corners, it is not null-homotopic if no segment of the two webs has a colour
above `N`, and the composite of two steps is null-homotopic.  These conditions determine each
step up to homotopy and a non-zero scalar, as the source states: this is proved in
`exists_unit_sub_smul_isNullHomotopic_of_isMorphism`, and existence in
`exists_isCrossingDifferential`; neither is assumed.
This is the reason for asking that `k` is a field of characteristic `0`: over `ℤ` twice such a
family would still satisfy the conditions.

See more: queffelec-rose-athfraksl-n-foam p.195
See more: Hao Wu, A colored sl(N) homology for links in S³, the chain complex of a coloured crossing
Convention: positive is right-handed and runs `Γ_b → Γ_{b-1}`, as in Wu and the dual `∨` of the foam complex, which runs the other way; values of `χ` off single steps are not read; a web with a segment of colour above `N` is contractible, so no more is asked of maps to and from it. -/
@[nolint unusedArguments]
def IsCrossingDifferential (k : Type) [Field k] [CharZero k] (N a b : ℕ) (positive : Bool)
    (χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k) : Prop :=
  (∀ t t', CrossingStep positive t t' →
    MarkedWeb.IsMorphism N (χ t t') 1 ∧
      (a + t.1 ≤ N → a + t'.1 ≤ N → ¬ MarkedWeb.IsNullHomotopic N (χ t t') 1)) ∧
    ∀ t t' t'', CrossingStep positive t t' → CrossingStep positive t' t'' →
      MarkedWeb.IsNullHomotopic N (χ t' t'' ∘ₗ χ t t') 2

end FoamCat

import Canon.Topology.Homotopy.HomotopyGroup.Action
import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing

universe u

namespace HomotopyGroup

open scoped Topology

/-- Every element `c` of `πₙ(Y, y)` is moved by every loop class `α` to some `d`: the graph
`HomotopyGroup.SMulRel α` is total.
Original citation: May, Ponto, More Concise Algebraic Topology, §1.4.
See more: Miller, Lectures on Algebraic Topology, Lecture 46, Change of basepoint (before Definition
46.2). -/
def SMulRelTotal (Y : Type u) [TopologicalSpace Y] (y : Y) (n : ℕ) : Prop :=
  ∀ (α : FundamentalGroup.Concat Y y) (c : π_ n Y y), ∃ d, HomotopyGroup.SMulRel α c d

/-- The graph `HomotopyGroup.SMulRel α` is functional: `α · c` has at most one value.
Original citation: May, Ponto, More Concise Algebraic Topology, §1.4.
See more: Miller, Lectures on Algebraic Topology, Lecture 46, Change of basepoint (before Definition
46.2). -/
def SMulRelUnique (Y : Type u) [TopologicalSpace Y] (y : Y) (n : ℕ) : Prop :=
  ∀ (α : FundamentalGroup.Concat Y y) (c d d' : π_ n Y y),
    HomotopyGroup.SMulRel α c d → HomotopyGroup.SMulRel α c d' → d = d'

/-- Totality of the graph of the `π₁`-action on `πₙ`, for every based space and every `n`. -/
def SMulRelTotalStatement : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (y : Y) (n : ℕ), SMulRelTotal Y y n

/-- Functionality of the graph of the `π₁`-action on `πₙ`, for every based space and every
`n`. -/
def SMulRelUniqueStatement : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (y : Y) (n : ℕ), SMulRelUnique Y y n

/-- The action of `π₁(Y, y)` on `π_(n+1)(Y, y)` as a function: a homomorphism into the group
automorphisms of `π_(n+1)`, whose graph lies in the relation `HomotopyGroup.SMulRel`; it equals
that graph by `SMulRelUnique`.
Declared: `a 0` sits on `∂Iⁿ` and `a 1` at the seam; a left action of `Concat`, the opposite of
Mathlib's `π₁`; the usual definition fixes neither; direction and
side are this library's.
Original citation: May, Ponto, More Concise Algebraic Topology, §1.4.
See more: Miller, Lectures on Algebraic Topology, Lecture 46, Change of basepoint (before Definition
46.2); Ranicki, Algebraic and Geometric Surgery, Remark 3.3. -/
structure PiOneAction (Y : Type u) [TopologicalSpace Y] (y : Y) (n : ℕ) where
  /-- The action, by group automorphisms. -/
  act : FundamentalGroup.Concat Y y →* MulAut (π_ (n + 1) Y y)
  /-- Its graph lies in the relation. -/
  smulRel : ∀ α c, HomotopyGroup.SMulRel α c (act α c)

/-- The statement that, for every pointed space `(Y, y)` and every `n`, there is an action of
`π₁` on `π_(n+1)` (a term of `PiOneAction Y y n`). -/
def PiOneActionStatement : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (y : Y) (n : ℕ), Nonempty (PiOneAction Y y n)

end HomotopyGroup

universe w

namespace GroupoidRing

open scoped Topology

/-- The action of `π₁(X, x)` on the 1-algebra `R_{m+2}(B²Ω²_x X)`, the `K[π_{m+2}]`-valued
functions on `π₂ × ⋯ × π_{m+1}`, induced by a family `ρ` of actions on the homotopy groups:
`(g · f)(v) = (ρ m g)_* (f (ρ g⁻¹ v))`, by `K`-algebra automorphisms. The actions `ρ` of `π₁`
on the `πᵢ` are taken as input data.
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie groups,
Remark 8.4. -/
structure AlgebraAction (K : Type w) [CommRing K] (m : ℕ) (X : Type u) [TopologicalSpace X]
    (x : X) (ρ : ∀ n : ℕ, HomotopyGroup.PiOneAction X x (n + 1)) where
  /-- The action, by `K`-algebra automorphisms. -/
  act : FundamentalGroup.Concat X x →*
    (GroupoidRing.SimplyConnectedAlgebra K m X x ≃ₐ[K]
      GroupoidRing.SimplyConnectedAlgebra K m X x)
  /-- Its value: pull back along `ρ g⁻¹` on the arguments, push forward along `ρ g` on the
  values. -/
  act_apply : ∀ g f v, act g f v =
    MonoidAlgebra.mapDomain ((ρ m).act g) (f fun i => ((ρ i).act g)⁻¹ (v i))

/-- For every family of actions on the homotopy groups, the induced action on the 1-algebra
`R_{m+2}(B²Ω²_x X)` exists. -/
def AlgebraActionStatement : Prop :=
  ∀ (K : Type w) [CommRing K] (m : ℕ) (X : Type u) [TopologicalSpace X] (x : X)
    (ρ : ∀ n : ℕ, HomotopyGroup.PiOneAction X x (n + 1)), Nonempty (AlgebraAction K m X x ρ)

end GroupoidRing

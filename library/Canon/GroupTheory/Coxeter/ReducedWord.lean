import Canon.GroupTheory.Coxeter.Graph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- `ω'` is obtained from `ω` by the braid move of colour `(i, i')`: some factor
`braidWord M i i'` of `ω` (alternating in `i`, `i'`, of length `m_{ii'}`, ending in `i'`) is
replaced by the alternating factor `braidWord M i' i` of the same length.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.8, p. 13.
Catalogue: rt-con-braid-moves-reduced-words. -/
def IsBraidMove (i i' : B) (ω ω' : List B) : Prop :=
  ∃ a b : List B, ω = a ++ CoxeterSystem.braidWord M i i' ++ b ∧
    ω' = a ++ CoxeterSystem.braidWord M i' i ++ b

/-- The braid-move graph on all words in `B`: `ω ≠ ω'` are joined when one is obtained from the
other by a single braid move.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.8, p. 13.
Catalogue: rt-con-braid-moves-reduced-words. -/
def braidMoveGraph : SimpleGraph (List B) :=
  SimpleGraph.fromRel fun ω ω' ↦ ∃ i i', M.IsBraidMove i i' ω ω'

/-- The distant-move graph on all words: `ω ≠ ω'` are joined when they differ by a single braid
move of a colour `{i, i'}` with `m_{ii'} = 2` (a commutation).
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-contracted-rex-graph. -/
def distantMoveGraph : SimpleGraph (List B) :=
  SimpleGraph.fromRel fun ω ω' ↦ ∃ i i', M i i' = 2 ∧ M.IsBraidMove i i' ω ω'

/-- The Coxeter group is tame: the symmetric bilinear form on `E = ⊕_{s ∈ S} ℝ e_s` with
`(e_s, e_{s'}) = -cos(π / m_{ss'})` (`= -1` when `m_{ss'} = ∞`) is positive semidefinite,
`(e, e) ≥ 0` for every `e ∈ E`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.11, p. 15.
Catalogue: rt-def-tame-coxeter-group. -/
def IsTame : Prop :=
  ∀ e : B →₀ ℝ, 0 ≤ e.sum fun s a ↦ e.sum fun s' b ↦
    -(a * b * if M s s' = 0 then 1 else Real.cos (Real.pi / M s s'))

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Lusztig's graph `X`: the vertices are the reduced words `(s₁, …, s_q)` (for all elements of
`W` at once), two joined when they differ by a single braid move.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.8, p. 13.
Catalogue: rt-con-braid-moves-reduced-words. -/
def reducedWordGraph : SimpleGraph {ω : List B | cs.IsReduced ω} :=
  M.braidMoveGraph.induce {ω | cs.IsReduced ω}

/-- Lusztig's relation `ω ~ ω'`: both words are reduced and lie in the same connected component
of the graph `X` of reduced words.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.8, p. 13.
Catalogue: rt-con-braid-moves-reduced-words. -/
def IsBraidEquivalent (ω ω' : List B) : Prop :=
  ∃ (h : cs.IsReduced ω) (h' : cs.IsReduced ω'), cs.reducedWordGraph.Reachable ⟨ω, h⟩ ⟨ω', h'⟩

/-- The set of reduced expressions of `w`: the reduced words `ω` with `π(ω) = w`, the vertex set
of `Rex(w)`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Definition 4, p. 40.
See more: Elias–Williamson, *Soergel calculus*, p. 34-35, prose (§4.2).
See more: Elias–Williamson, *Soergel calculus*, §1.4.3, unnumbered, p. 9.
Catalogue: rt-def-graph-reduced-words. -/
def reducedExpressions (w : W) : Set (List B) := {ω | cs.IsReduced ω ∧ cs.wordProd ω = w}

/-- The reduced expressions graph `Rex(w)` (`Γ_w`): the vertices are the reduced expressions of
`w`, two joined when they differ by a single braid relation.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Definition 4, p. 40.
See more: Elias–Williamson, *Soergel calculus*, p. 34-35, prose (§4.2).
See more: Elias–Williamson, *Soergel calculus*, §1.4.3, unnumbered, p. 9.
Catalogue: rt-def-graph-reduced-words. -/
def rexGraph (w : W) : SimpleGraph (cs.reducedExpressions w) :=
  M.braidMoveGraph.induce (cs.reducedExpressions w)

/-- The distant edges of `Rex(w)`: those labelled by `{s, t}` with `m_{st} = 2`.
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-contracted-rex-graph. -/
def rexDistantGraph (w : W) : SimpleGraph (cs.reducedExpressions w) :=
  M.distantMoveGraph.induce (cs.reducedExpressions w)

/-- The contracted rex graph `Γ̄_w`: `Rex(w)` with all distant edges contracted. Its vertices are
the connected components of the distant edges; distinct components are joined when an edge of
`Rex(w)` joins a member of one to a member of the other.
See more: Elias–Williamson, *Soergel calculus*, p. 35, prose (§4.2).
Catalogue: rt-def-contracted-rex-graph. -/
def contractedRexGraph (w : W) : SimpleGraph (cs.rexDistantGraph w).ConnectedComponent :=
  SimpleGraph.fromRel fun c d ↦ ∃ x y, (cs.rexDistantGraph w).connectedComponentMk x = c ∧
    (cs.rexDistantGraph w).connectedComponentMk y = d ∧ (cs.rexGraph w).Adj x y

/-- `(ω₀, ω₁, ω₂, ω₃)` is a disjoint square of `Rex(w)`: `ω₀ = a u b v c`, and two braid moves
`u ↦ u'` (colour `(i, j)`) and `v ↦ v'` (colour `(k, l)`), both genuine (`u ≠ u'`, `v ≠ v'`:
this excludes `i = j` and `m = ∞`), on the disjoint factors `u`, `v` give `ω₁ = a u' b v c`,
`ω₂ = a u' b v' c`, `ω₃ = a u b v' c`. The colours `{i, j}` and `{k, l}` may coincide.
See more: Elias–Williamson, *Soergel calculus*, p. 36, prose (§4.2).
Catalogue: rt-def-disjoint-square. -/
def IsDisjointSquare (w : W) (ω₀ ω₁ ω₂ ω₃ : cs.reducedExpressions w) : Prop :=
  ∃ (a b c : List B) (i j k l : B), braidWord M i j ≠ braidWord M j i ∧
    braidWord M k l ≠ braidWord M l k ∧
    ω₀.1 = a ++ braidWord M i j ++ b ++ braidWord M k l ++ c ∧
    ω₁.1 = a ++ braidWord M j i ++ b ++ braidWord M k l ++ c ∧
    ω₂.1 = a ++ braidWord M j i ++ b ++ braidWord M l k ++ c ∧
    ω₃.1 = a ++ braidWord M i j ++ b ++ braidWord M l k ++ c

open scoped Classical in
/-- Lusztig's map `U_s : R → R` on `R = {1, -1} × T` for `s = s_i`:
`U_s(ε, t) = (ε (-1)^{δ_{s,t}}, s t s)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, Proposition 1.5, setup, p. 12.
Catalogue: rt-con-sign-cocycle-permutation-us-r-1-1-t. -/
noncomputable def reflectionCocycleMap (i : B) (r : ℤˣ × cs.reflections) : ℤˣ × cs.reflections :=
  (if r.2.1 = cs.simple i then -r.1 else r.1,
    ⟨cs.simple i * r.2.1 * cs.simple i, by
      simpa only [reflections, Set.mem_ofPred_eq, cs.inv_simple] using
        (show cs.IsReflection r.2.1 from r.2.2).conj (cs.simple i)⟩)

end CoxeterSystem

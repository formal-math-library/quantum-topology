/-
The product of the spaces of diagrams on two slices of a knot that follow each other.
-/
import Canon.Kontsevich.SliceSpace
import Canon.Jacobi.Stack
import Canon.Lemmas.Kontsevich.Slice.OneTerm
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The product of two slices of a knot

For a knot `K` in `ℝ³` and heights `a < b < c`, a diagram on the slice `K^{[a,b]}` and a diagram
on the slice `K^{[b,c]}`, put together along the level `b`, form a diagram on `K^{[a,c]}`: an arc
of `K^{[a,c]}` is cut by the level `b` into arcs of the two smaller slices, which it meets one
after the other, and it carries their legs in this order. This is the product
`A_ℂ^{K,[a,b]} ⊗ A_ℂ^{K,[b,c]} → A_ℂ^{K,[a,c]}`.

## Main definitions

* `Kontsevich.SliceSpace.stack K a b c`: the product of the spaces of two slices that follow each
  other.

## Auxiliary definitions

* `Kontsevich.SliceSpace.stack.pieceStarts`, `Kontsevich.SliceSpace.stack.piece`,
  `Kontsevich.SliceSpace.stack.pieces`: the arcs of `K^{[a,b]}` and `K^{[b,c]}` of which an arc of
  `K^{[a,c]}` is made, in their order along the knot.
* `Kontsevich.SliceSpace.stack.onTangles`: the product before the isolated chords of the factors
  are set to zero.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open Jacobi

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

namespace SliceSpace

/-- The parameters, from `s` on and within one turn of the knot, at which an arc of `K^{[a,b]}`
or an arc of `K^{[b,c]}` starts, the knot having stayed in the slice `K^{[a,c]}` from `s` up to
that parameter. For the start `s` of an arc of `K^{[a,c]}` these are the starts of the arcs of
the two smaller slices that make up this arc. -/
def stack.pieceStarts (a b c s : ℝ) : Set ℝ :=
  {u | u ∈ Set.Ico s (s + 2 * Real.pi) ∧ Set.Icc s u ⊆ sliceSet K a c ∧
    (IsStart K a b u ∨ IsStart K b c u)}

open Classical in
/-- The arc of `K^{[a,b]}` or of `K^{[b,c]}` that starts at the parameter `u`, named by the
parameter in `[0, 2π)` of the same point of the knot; there is none if no such arc starts
at `u`. -/
def stack.piece (a b c u : ℝ) : Option (Site K a b ⊕ Site K b c) :=
  if h₁ : IsStart K a b (toIcoMod Real.two_pi_pos 0 u) then
    some (Sum.inl ⟨toIcoMod Real.two_pi_pos 0 u, Or.inl ⟨toIcoMod_mem_Ico' _ u, h₁⟩⟩)
  else if h₂ : IsStart K b c (toIcoMod Real.two_pi_pos 0 u) then
    some (Sum.inr ⟨toIcoMod Real.two_pi_pos 0 u, Or.inl ⟨toIcoMod_mem_Ico' _ u, h₂⟩⟩)
  else none

open Classical in
/-- The pieces of a component of the slice `K^{[a,c]}`, for `a < b < c`: the arcs of `K^{[a,b]}`
and of `K^{[b,c]}` of which the component is made, listed in the order in which the knot runs
through them, starting from the parameter that names the component. A Morse knot has finitely
many of them; the list is empty when the arcs of the two slices start at infinitely many
parameters of the component, which does not happen for a Morse knot. -/
def stack.pieces (a b c : ℝ) (s : Site K a c) : List (Site K a b ⊕ Site K b c) :=
  if h : (stack.pieceStarts K a b c s.1).Finite then
    h.toFinset.sort.filterMap (stack.piece K a b c)
  else []

open Classical in
/-- The product of two slices that follow each other, on the diagrams modulo the STU relations
and with values in the space of the slice `K^{[a,c]}`: a diagram on `K^{[a,b]}` and a diagram on
`K^{[b,c]}` go to the class of the two put together along the level `b`, each arc of `K^{[a,c]}`
carrying the legs of its pieces, piece after piece. It is zero when the pieces do not present
`K^{[a,c]}` as a concatenation of the two smaller slices. -/
def stack.onTangles (a b c : ℝ) :
    TangleSpace ℂ (kind K a b) →ₗ[ℂ] TangleSpace ℂ (kind K b c) →ₗ[ℂ] SliceSpace K a c :=
  if h : IsConcatenation (kind K a b) (kind K b c) (kind K a c) (stack.pieces K a b c) then
    (TangleSpace.compose ℂ (kind K a b) (kind K b c) (kind K a c) (stack.pieces K a b c)
      h).compr₂ (mk K a c)
  else 0

/-- The product of two slices vanishes on the diagrams of the lower slice with an isolated
chord. -/
theorem stack.oneTerm_le_ker_onTangles (a b c : ℝ) :
    oneTerm (kind K a b) ≤ LinearMap.ker (stack.onTangles K a b c) := by
  intro x hx
  rw [LinearMap.mem_ker]
  unfold stack.onTangles
  split_ifs with h
  · ext y
    exact (Submodule.Quotient.mk_eq_zero _).2 (compose_mem_oneTerm_left h hx y)
  · rfl

/-- The product of two slices vanishes on the diagrams of the upper slice with an isolated
chord. -/
theorem stack.oneTerm_le_ker_flip_onTangles (a b c : ℝ) :
    oneTerm (kind K b c) ≤ LinearMap.ker (stack.onTangles K a b c).flip := by
  intro y hy
  rw [LinearMap.mem_ker]
  unfold stack.onTangles
  split_ifs with h
  · ext x
    exact (Submodule.Quotient.mk_eq_zero _).2 (compose_mem_oneTerm_right h x hy)
  · rfl

/-- The product `A_ℂ^{K,[a,b]} ⊗ A_ℂ^{K,[b,c]} → A_ℂ^{K,[a,c]}` of the spaces of diagrams on two
slices of a knot `K` that follow each other: the bilinear map that sends the classes of a diagram
`D` on `K^{[a,b]}` and a diagram `E` on `K^{[b,c]}` to the class of the diagram on `K^{[a,c]}`
obtained by putting the two together along the level `b`. Its graph is the disjoint union of the
two graphs, and its legs on an arc of `K^{[a,c]}` are the legs of `D` and of `E` on the arcs of
the two smaller slices of which this arc is made, taken arc after arc in the order in which the
knot runs through them. For a Morse knot and heights `a < b < c` between the least and the
greatest height of the knot every arc of `K^{[a,c]}` is made of finitely many arcs of the two
smaller slices, which come in turn from the one and from the other.

See more: bar-natan-vassiliev-invariants p.24

Convention: the product is given as a bilinear map, for every knot and all heights; it is zero when the arcs of the two slices do not make up the part of `K` between the heights `a` and `c` as a concatenation; for a Morse knot and `t_min ≤ a < b < c ≤ t_max` they do, and neither slice holds the whole knot. -/
def stack (a b c : ℝ) : SliceSpace K a b →ₗ[ℂ] SliceSpace K b c →ₗ[ℂ] SliceSpace K a c :=
  (stack.onTangles K a b c).liftQ₂ _ _ (stack.oneTerm_le_ker_onTangles K a b c)
    (stack.oneTerm_le_ker_flip_onTangles K a b c)

end SliceSpace

end Kontsevich

end

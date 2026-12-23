/-
The coloured bracket of a framed code and the Kirby bracket of a diagram of the framed link.
-/
import Canon.Bridge.Proofs.WRT.DrawnBracket
import Canon.Other.Proofs.Lemmas.Skein.Slide.FramingChange
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Components
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour
import Canon.Bridge.Proofs.KnotPolynomial.LinkColours
import Canon.Lemmas.WRT.BracketTools
import Canon.WRT.Bracket

/-!
# The coloured bracket of a framed code as a Kirby bracket

A diagram drawn on a link `L` in space has, after the change of the framings to prescribed
numbers, the coloured brackets of any blackboard diagram of the link with these framing numbers:
each colour `n` on a component contributes the factor `((-1)^n A^(n² + 2n))` to the power of the
change of the framing number.

So the coloured sum `WRT.colouredSum` of a framed code with the cables of such a diagram is the
Kirby bracket of the blackboard diagram.

## Main results

* `Canon.LinkDiagram.Drawing.exists_coloredBracket_eq`: the change of framings for coloured
  brackets of diagrams.
* `WRT.colouredSum_eq_evalAt_kirbyBracket`: the coloured sum of a framed code.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Canon.LinkDiagram

open Skein.SpaceBracket

variable {E : LinkDiagram} {L : Link}

/-- The self-writhe of a component of a drawn diagram is the blackboard framing number of the
component of the link on which it is drawn. -/
theorem Drawing.selfWrithe_eq_framingNumber (W : E.Drawing L) (x : E.Component) :
    E.selfWrithe x =
      (L.blackboard W.generic.immersed).framingNumber (W.componentEquiv x) := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [← doubledLinkingMatrix_self, W.toVisits.doubledLinkingMatrix_eq W.componentEquiv
    W.componentEquiv_componentAt]
  exact congrArg (2 * ·) (dif_pos rfl)

/-- A drawn diagram has the coloured brackets of every blackboard diagram of the link with other
framings, up to the twists of the colours to the changes of the framing numbers. -/
theorem Drawing.exists_coloredBracket_eq (W : E.Drawing L)
    {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ j, IsFraming (L.curve j) (g j)} {D' : LinkDiagram}
    (hD' : D'.RepresentsFramed (⟨L, g, hg⟩ : SpatialFramedLink)) :
    ∃ σ : D'.Component ≃ E.Component, ∀ c : E.Component → ℤ,
      D'.coloredBracket (c ∘ σ) =
        (∏ x, (((((-1 : ℤ[T;T⁻¹]ˣ) ^ c x) *
          (isUnit_T (R := ℤ) 1).unit ^ (c x * c x + 2 * c x)) ^
          ((⟨L, g, hg⟩ : SpatialFramedLink).framingNumber (W.componentEquiv x) -
            E.selfWrithe x) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) * E.coloredBracket c := by
  classical
  set A : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hA
  let F₀ : SpatialFramedLink := L.blackboard W.generic.immersed
  obtain ⟨κ', -, h₁⟩ := hD'.exists_evalAt_coloredBracket_eq A
  refine ⟨κ'.trans W.componentEquiv.symm, fun c => ?_⟩
  let m : Fin L.numComponents → ℤ := fun i => c (W.componentEquiv.symm i)
  have e₀ : evalAt A (E.coloredBracket c) = threadValue A F₀.toFramedLink
      fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i) :=
    W.evalAt_coloredBracket_eq_threadValue A c
  have e₁ : evalAt A (D'.coloredBracket (c ∘ κ'.trans W.componentEquiv.symm)) =
      threadValue A (⟨L, g, hg⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i) := h₁ m
  have key := threadValue_colour_of_framing L (f := F₀.framing) (g := g) F₀.isFraming hg m
  rw [evalAt, LinkPoly.eval₂_T_one_eq_self] at e₀ e₁
  refine e₁.trans (key.trans ?_)
  refine congrArg₂ (· * ·) ?_ e₀.symm
  refine (Fintype.prod_equiv W.componentEquiv _ _ fun x => ?_).symm
  rw [W.selfWrithe_eq_framingNumber]
  simp only [m, F₀, Equiv.symm_apply_apply]
  rfl

end Canon.LinkDiagram

namespace WRT

open Canon Canon.LinkDiagram Canon.Skein.SpaceBracket

/-- The coloured sum of a framed code whose cables have the brackets of those of a diagram `E`
drawn on a link `L` is, at the same unit, the Kirby bracket of every blackboard diagram of `L`
with the framing numbers of the code. -/
theorem colouredSum_eq_evalAt_kirbyBracket {R : Type*} [CommRing R] (A : Rˣ) (N : ℕ)
    {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ} {E : LinkDiagram} {L : Canon.Link}
    (W : E.Drawing L) {κ : P.Component ≃ E.Component} (h : LinkPoly.CableBracketsAgree P E κ)
    (hlk : ∀ a, P.linking o a a = E.selfWrithe (κ a))
    {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ j, IsFraming (L.curve j) (g j)}
    (hf : ∀ a, (⟨L, g, hg⟩ : SpatialFramedLink).framingNumber (W.componentEquiv (κ a)) = f a)
    {D' : LinkDiagram} (hD' : D'.RepresentsFramed (⟨L, g, hg⟩ : SpatialFramedLink)) :
    colouredSum A (Finset.range N) P o f = evalAt A (D'.kirbyBracket N) := by
  classical
  obtain ⟨σ, hσ⟩ := W.exists_coloredBracket_eq hD'
  have hexp : ∀ a : P.Component, twistedColor A (Finset.range N) (f a - P.linking o a a) =
      ∑ i : Fin N, Polynomial.C (evalAt A (unknotColourValue i) *
        ((twistFactor A i ^ (f a - P.linking o a a) : Rˣ) : R)) *
          Polynomial.Chebyshev.S R ((i : ℕ) : ℤ) := fun a => by
    simp only [twistedColor, Finset.sum_range, evalAt, LinkPoly.eval₂_unknotColourValue]
  rw [colouredSum]
  simp only [hexp]
  rw [LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ, kirbyBracket, map_sum]
  refine Fintype.sum_equiv ((κ.trans σ.symm).arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  let ν : E.Component → ℕ := fun x => (c (κ.symm x) : ℕ)
  have hτ : ∀ y, ((((κ.trans σ.symm).arrowCongr (Equiv.refl _)) c y : Fin N) : ℕ) = ν (σ y) :=
    fun y => rfl
  simp only [hτ]
  rw [map_mul, map_prod, show (fun y => ((ν (σ y) : ℕ) : ℤ)) = (fun x => (ν x : ℤ)) ∘ σ from rfl,
    hσ, map_mul, map_prod, σ.prod_comp (fun x => evalAt A (unknotColourValue (ν x))),
    show evalAt A (E.coloredBracket fun x => (ν x : ℤ)) = _ from
      (h.multiBracketAt_chebyshev A fun x => (ν x : ℤ)).symm,
    ← mul_assoc, ← Finset.prod_mul_distrib, ← κ.prod_comp]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [evalAt_twist, hf, ← hlk]
    simp [ν]
  · simp [ν]

end WRT

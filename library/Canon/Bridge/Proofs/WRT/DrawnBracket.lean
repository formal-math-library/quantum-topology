/-
Coloured brackets of drawn diagrams and the twists of colours, at a unit.
-/
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Components
import Canon.WRT.Bracket

/-!
# Drawn diagrams as threaded brackets

## Main results

* `Canon.LinkDiagram.Drawing.evalAt_coloredBracket_eq_threadValue`: coloured brackets as threaded
  brackets of the link with its blackboard framing.
* `WRT.evalAt_twist`: the value of the twist of a colour.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Canon.LinkDiagram

open Skein.SpaceBracket

variable {E : LinkDiagram} {L : Link}

/-- The coloured bracket of a drawn diagram is, at every unit, the bracket of the link with its
blackboard framing threaded with the Chebyshev polynomials of the colours. -/
theorem Drawing.evalAt_coloredBracket_eq_threadValue (W : E.Drawing L) {R : Type*} [CommRing R]
    (A : Rˣ) (c : E.Component → ℤ) :
    evalAt A (E.coloredBracket c) =
      threadValue A (L.blackboard W.generic.immersed).toFramedLink fun i : Fin L.numComponents =>
        Polynomial.Chebyshev.S R (c (W.componentEquiv.symm i)) := by
  classical
  let F₀ : SpatialFramedLink := L.blackboard W.generic.immersed
  have hE : E.RepresentsFramed F₀ :=
    ⟨L, W.toVisits.isProjectionOf, SpatialFramedLink.isIsotopic_refl _⟩
  have hvia : F₀.IsIsotopicVia F₀ (Equiv.refl (Fin L.numComponents)) :=
    ⟨.refl, fun _ => .id, fun _ _ => rfl, fun i => by
      simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
        ContinuousLinearMap.coe_id', id_eq]
      exact (F₀.isFraming i).homotopic_refl⟩
  have hcable : ∀ j : Fin F₀.numComponents → ℕ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ N, F₀.IsParallelLink j ε N → (E.cable (j ∘ W.componentEquiv)).Represents N := by
    intro j
    have h := W.eventually_cable_represents (F := F₀) (e := Equiv.refl (Fin L.numComponents))
      hvia j
    have he : j ∘ ⇑(W.componentEquiv.trans (Equiv.refl (Fin L.numComponents))) =
        j ∘ ⇑W.componentEquiv := rfl
    exact he ▸ h
  have hlk₀ : ∀ x y, E.doubledLinkingMatrix x y =
      2 * F₀.linkingMatrix (W.componentEquiv x) (W.componentEquiv y) :=
    W.toVisits.doubledLinkingMatrix_eq W.componentEquiv W.componentEquiv_componentAt
  have h₀ : ∀ (j : Fin L.numComponents → ℕ) (P : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      F₀.toFramedLink.IsParallelCopies j P →
        evalAt A (E.cable (j ∘ W.componentEquiv)).kauffmanBracket = linkValue A P := by
    intro j P hP
    exact hE.evalAt_cable_eq (F := F₀) A W.componentEquiv hlk₀ hcable j hP
  have h := evalAt_decoratedBracket_eq_threadValue (F := F₀) A W.componentEquiv h₀
    fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℤ (c (W.componentEquiv.symm i))
  simp only [Polynomial.Chebyshev.map_S] at h
  refine Eq.trans ?_ h
  rw [coloredBracket]
  refine congrArg (fun q => evalAt A (E.decoratedBracket q)) (funext fun i => ?_)
  exact congrArg (fun j => Polynomial.Chebyshev.S ℤ (c j))
    (W.componentEquiv.symm_apply_apply i).symm

end Canon.LinkDiagram

namespace WRT

open Canon Canon.LinkDiagram Canon.Skein.SpaceBracket

/-- The value at a unit of the twist of a colour is the factor `WRT.twistFactor` to the same
power. -/
theorem evalAt_twist {R : Type*} [CommRing R] (A : Rˣ) (n : ℕ) (d : ℤ) :
    evalAt A (((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n : ℤ)) *
        (isUnit_T (R := ℤ) 1).unit ^ ((n : ℤ) * n + 2 * n)) ^ d : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((twistFactor A n ^ d : Rˣ) : R) := by
  rw [← MonoidHom.coe_coe, ← Units.coe_map]
  congr 1
  rw [map_zpow, map_mul, map_zpow, map_zpow, twistFactor]
  have h1 : Units.map (evalAt A : ℤ[T;T⁻¹] →* R) (-1) = -1 := Units.ext (by simp)
  have h2 : Units.map (evalAt A : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit = A :=
    Units.ext (by simp [evalAt_T])
  rw [h1, h2, ← zpow_natCast A, ← zpow_natCast (-1 : Rˣ) n]
  congr 3
  push_cast
  ring

end WRT

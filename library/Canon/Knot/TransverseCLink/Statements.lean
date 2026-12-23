import Canon.Braid.Closure
import Canon.Braid.Quasipositive
import Canon.Knot.Sphere
import Canon.Knot.TransverseCLink

/-!
# Quasipositive braids and transverse ℂ-links

Rudolph's theorem that the closures of quasipositive braids are transverse ℂ-links, the theorem of
Boileau and Orevkov that transverse ℂ-links are closures of quasipositive braids, and the
characterisation that the two give together.

A closure of a braid is a link of `ℝ³`, seen in `S³ = ∂B⁴` through the inverse stereographic
projection, which preserves orientations; links are compared by isotopy of oriented links.
-/

open scoped Manifold
open Metric MvPolynomial

namespace Knot

/-- **Rudolph's theorem.** For `n ≥ 1`, the closure of a quasipositive braid on `n` strands is,
up to an isotopy of oriented links in `S³`, the transverse ℂ-link of some nonconstant polynomial
in two complex variables.

Catalogue: qt-thm-w-rudolph-s-theorem-closures-of-quasipositive-brai
First proved or stated (we believe): Rudolph (1983), Algebraic functions and closed braids.
See more: rudolph-algebraic-functions-closed p.3
Convention: the closure lies in `ℝ³`, placed in `S³` by the inverse stereographic projection, so that a generator closes to a positive crossing for the boundary orientation of `S³`; smooth isotopy of links stands for ambient isotopy. -/
theorem exists_isTransverseCLinkOf_of_isQuasipositive {n : ℕ} (hn : 1 ≤ n)
    (β : Braid.BraidGroup n) (hβ : Braid.IsQuasipositive β) {m : ℕ}
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hK : Braid.IsClosure β K) :
    ∃ (f : MvPolynomial (Fin 2) ℂ)
      (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsTransverseCLinkOf f L ∧ K.toSphere.Equivalent L := sorry

/-- **The theorem of Boileau and Orevkov.** Let `f` be a nonconstant polynomial in two complex
variables whose zero set meets `S³`, and meets it transversely.  Then the zero set cuts out a
nonempty oriented link `L` of `S³`, the boundary of the part of the curve in the ball, and every
such `L` is isotopic, as an oriented link, to the closure of a quasipositive braid on `n ≥ 1`
strands.

Catalogue: qt-thm-w-boileauorevkov-transverse-c-links-are-quasiposit
First proved or stated (we believe): Boileau, Orevkov (2001), Quasi-positivité d'une courbe analytique dans une boule pseudo-convexe.
See more: rudolph-algebraic-functions-closed p.15
Convention: the closure lies in `ℝ³`, placed in `S³` by the inverse stereographic projection, so that `σ₁²` closes to the positive Hopf link; smooth isotopy of links stands for ambient isotopy. -/
theorem exists_isQuasipositive_of_isTransverseToSphere (f : MvPolynomial (Fin 2) ℂ)
    (hf : ∀ c : ℂ, f ≠ C c) (htrans : IsTransverseToSphere f)
    (hmeet : ∃ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 ∧ eval ![z, w] f = 0) :
    (∃ (m : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        0 < m ∧ IsTransverseCLinkOf f L) ∧
      ∀ (m : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        IsTransverseCLinkOf f L →
          ∃ (n : ℕ) (β : Braid.BraidGroup n) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
            1 ≤ n ∧ Braid.IsQuasipositive β ∧ Braid.IsClosure β K ∧
              K.toSphere.Equivalent L := sorry

/-- **Characterisation of transverse ℂ-links.** A nonempty oriented link of `S³` is isotopic, as
an oriented link, to a transverse ℂ-link if and only if it is isotopic to the closure of a
quasipositive braid on some number `n ≥ 1` of strands.

Catalogue: qt-thm-w-characterisation-of-transverse-c-links-by-quasip
First proved or stated (we believe): Rudolph (1983), Algebraic functions and closed braids; Boileau, Orevkov (2001), Quasi-positivité d'une courbe analytique dans une boule pseudo-convexe.
See more: rudolph-algebraic-functions-closed p.15
Convention: the closure lies in `ℝ³`, placed in `S³` by the inverse stereographic projection, so that `σ₁²` closes to a Hopf link of linking number `+1`; smooth isotopy of links stands for ambient isotopy. -/
theorem equivalent_isTransverseCLink_iff_equivalent_closure {m : ℕ} (hm : 0 < m)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
        IsTransverseCLink L' ∧ L.Equivalent L') ↔
      ∃ (n : ℕ) (β : Braid.BraidGroup n) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        1 ≤ n ∧ Braid.IsQuasipositive β ∧ Braid.IsClosure β K ∧
          L.Equivalent K.toSphere := sorry

end Knot

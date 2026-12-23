/-
Invariance of Ng's framed knot DGA: statement.
-/
import Canon.Braid.Closure
import Canon.KnotContact.StableTameIsomorphism
import Canon.FurtherTheorems.FramedKnotDGA
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Invariance of the framed knot DGA

* `KnotContact.isStableTameIsomorphic_of_isClosure`: braids that close to the same oriented knot
  have stable tame isomorphic framed knot DGAs, up to a power of `μ` that multiplies `λ`.
-/

noncomputable section

namespace KnotContact

open FurtherTheorems.FramedKnotDGA
open scoped Manifold

/-- **Invariance of Ng's framed knot DGA under change of braid representative.** Let
`R = ℤ[λ^±1, μ^±1]`. Let the braid words `w` and `w'`, on `n` and `n'` strands and with the exponent
sums `f` and `f'`, close to one oriented knot.

* The framed knot DGA of `w'` over `R` is stable tame isomorphic to that of `w` with
  `λ μ ^ (f' - f)` in place of `λ`.
* The framed knot DGA of `w` with `λ μ ^ (-f)` in place of `λ` is stable tame isomorphic to that of
  `w'` with `λ μ ^ (-f')` in place of `λ`, and their homologies are isomorphic as graded
  `R`-algebras. So the stable tame isomorphism class and the homology depend on the knot only.

Catalogue: qt-thm-w-invariance-of-ng-s-framed-knot-dga-under-change
Convention: "isotopic closures" is said as closures of one oriented knot; a generator closes to a positive crossing here, to a negative one in Ng, so that all closures are mirrored; the coordinates of `Fin 2 →₀ ℤ` are the exponents of `λ` and `μ`.
First proved or stated (we believe): Ng (2003), Knot and braid invariants from contact homology I [case λ=μ=1]; Ng (2004), Framed knot contact homology. -/
theorem isStableTameIsomorphic_of_isClosure {n n' : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hw' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K) :
    let R := AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)
    let t : Fin 2 → Rˣ := fun i => Units.map (AddMonoidAlgebra.of ℤ (Fin 2 →₀ ℤ))
      (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))
    let f : ℤ := Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    let f' : ℤ := Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n' (Braid.BraidGroup.mk n' (FreeGroup.mk w')))
    let d : ℤ → FramedGenerator (Fin n) → FreeAlgebra R (FramedGenerator (Fin n)) := fun k g =>
      framedDifferential n (t 0 * t 1 ^ k) (t 1) w (FreeAlgebra.ι R g)
    let d' : ℤ → FramedGenerator (Fin n') → FreeAlgebra R (FramedGenerator (Fin n')) := fun k g =>
      framedDifferential n' (t 0 * t 1 ^ k) (t 1) w' (FreeAlgebra.ι R g)
    IsStableTameIsomorphic FramedGenerator.degree (d' 0) FramedGenerator.degree (d (f' - f)) ∧
      IsStableTameIsomorphic FramedGenerator.degree (d (-f)) FramedGenerator.degree (d' (-f')) ∧
      ∃ φ : Homology FramedGenerator.degree (d (-f)) ≃ₐ[R]
          Homology FramedGenerator.degree (d' (-f')),
        ∀ k, (homologyDegree FramedGenerator.degree (d (-f)) k).map φ.toLinearMap =
          homologyDegree FramedGenerator.degree (d' (-f')) k := sorry

end KnotContact

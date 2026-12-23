/-
The filtered hat complex of a doubly pointed Heegaard diagram of a knot.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.HeegaardFloer.Holomorphic.KnotFiltered

/-!
# The filtered hat complex of a Heegaard diagram of a knot

For a doubly pointed Heegaard diagram of a knot and a generic path of almost complex structures,
the complex `ĈF` of the three-sphere is spanned over the field with two elements by the points of
`T_α ∩ T_β`; the second basepoint filters it by the Alexander grading.

## Main definitions

* `GridConcordance.IsHolomorphicHatComplex a b w z J K C`: the filtered complex `C` is this
  complex.
-/

open scoped Manifold ContDiff

namespace GridConcordance

open HeegaardFloer

/-- The filtered complex `C` is a copy of the quotient by `U` of the free module over `F₂[U]` on a
set `G` with the gradings `M`, `A` and the endomorphism `δ`: a bijection of its generators with
`G` carries the Maslov grading to `M`, the level to `A` and the differential to `δ` at `U = 0`. -/
def IsHolomorphicHatComplex.IsCopy {G : Type*} (M A : G → ℤ)
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) (C : FilteredComplex) : Prop :=
  ∃ e : C.Generator ≃ G, (∀ x, C.maslov x = M (e x)) ∧ (∀ x, C.level x = A (e x)) ∧
    ∀ x y, C.d (Finsupp.single x 1) y =
      MvPolynomial.constantCoeff (δ (Finsupp.single (e x) 1) (e y))

/-- The finitely generated filtered complex `C` is the *hat complex `ĈF(S³)` with the knot
filtration* of the oriented knot `K`, read on the doubly pointed Heegaard diagram formed by the
curves `a`, `b` and the points `w`, `z` of the Riemann surface `S`, for the path `J` of almost
complex structures: gradings `M`, `A` make up the knot-filtered complex `CF⁻` of these data, and
a bijection of the generators of `C` with the points of `T_α ∩ T_β` carries the Maslov grading to
`M`, the level to `A` and the differential to that of `CF⁻` with `U = 0`, which counts the disks
of Maslov index one with multiplicity zero at `w`.

See more: manolescu-ozsvath-sarkar-combinatorial p.18
See more: manolescu-ozsvath-sarkar-combinatorial p.8
Convention: coefficients in F₂; the gradings are normalised as in `HeegaardFloer.IsKnotFilteredComplex`, the Alexander grading by the symmetrised Alexander polynomial; that they exist is not built in. -/
def IsHolomorphicHatComplex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (C : FilteredComplex) : Prop :=
  ∃ (M A : ↥(torus a ∩ torus b) → ℤ)
    (δ : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
        (ZMod 2)]
      (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (P : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (F : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))),
    IsKnotFilteredComplex a b w z J K M A δ P F ∧ IsHolomorphicHatComplex.IsCopy M A δ C

end GridConcordance

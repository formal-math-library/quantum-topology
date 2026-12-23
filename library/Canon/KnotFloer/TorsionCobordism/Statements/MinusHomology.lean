/-
Minus knot Floer homology of a knot in the three-sphere, counted by holomorphic disks.
-/
import Canon.Grid.MinusHomology
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Minus knot Floer homology

Let a Heegaard diagram with two basepoints `w`, `z` of a knot `K` in the three-sphere be given,
with a complex structure on its surface and a generic path of almost complex structures on the
symmetric product.  The full knot Floer complex is the free module over `F₂[U, V]` on the points
of `T_α ∩ T_β`, in which a disk `φ` of Maslov index one has the weight `U^{n_w(φ)} V^{n_z(φ)}`.
Setting `U = 0` and writing `v` for `V` leaves the complex `CFK⁻(K)` over `F₂[v]`, which counts the
disks that avoid `w`, with the weight `v^{n_z(φ)}`.  Its homology is `HFK⁻(K)`.

## Main definitions

* `MixedLemmas.KnotFloer.IsMinusHomology.differential a b w z J`: the differential of `CFK⁻`.
* `MixedLemmas.KnotFloer.IsMinusHomology.OfPath a b w z J H`: the module `H` is the homology of
  `CFK⁻` for one doubly pointed diagram and one path of almost complex structures.
* `MixedLemmas.KnotFloer.IsMinusHomology K H`: the module `H` over `F₂[v]` is `HFK⁻(K)`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace MixedLemmas.KnotFloer

section Path

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b : Fin d → Set S) (w z : S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The differential of the complex `CFK⁻` over `F₂[v]` of the curves `a`, `b` and the basepoints
`w`, `z` on the surface `S`, for the path `J` of almost complex structures on its symmetric
product.  It is the differential of the full complex over `F₂[U, V]`, where a disk `φ` has the
weight `U^{n_w(φ)} V^{n_z(φ)}`, with `U = 0` and `V = v`: a generator `x` goes to the sum of the
`v^{n_z(φ)} · y` over the holomorphic disks `φ` of Maslov index one from `x` to `y` with
`n_w(φ) = 0`. -/
noncomputable def IsMinusHomology.differential :
    (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) :=
  Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2)) fun x =>
    (minusDifferential a b ![w, z] J (Finsupp.single x 1)).mapRange
      (MvPolynomial.aeval ![0, MvPolynomial.X 0]) (map_zero _)

/-- The module `H` over `F₂[v]` is isomorphic to the homology of the complex `CFK⁻` of the curves
`a`, `b` and the basepoints `w`, `z`, for the path `J` of almost complex structures. -/
def IsMinusHomology.OfPath (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) : Prop :=
  Nonempty (H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    Grid.endHomology (IsMinusHomology.differential a b w z J))

end Path

/-- The module `H` over `F₂[v]` is the *minus knot Floer homology* `HFK⁻(K)` of the oriented knot
`K` in the three-sphere.

There are a Heegaard diagram of the sphere with two basepoints `w`, `z` compatible with `K`, a
complex structure on its surface `S`, and data `(j, η, V)` for nearly symmetric almost complex
structures on the symmetric product of `S`, with a marked point in every region and the closure of
`V` away from the two tori, such that for a generic path of these structures `H` is isomorphic to
the homology of `CFK⁻`.  This complex is the free module over `F₂[v]` on the points of
`T_α ∩ T_β`, and its differential counts the holomorphic disks `φ` of Maslov index one that avoid
`w`, with the power `v^{n_z(φ)}`.

This is a relation between `K` and `H`: that a diagram exists, and that the homology depends only
on `K`, are theorems of the sources, which the definition does not use.

See more: jmz-knot-cobordisms-bridge p.13 ; jmz-knot-cobordisms-bridge p.14
Convention: sphere oriented as boundary of the ball, Heegaard surface as boundary of the α handlebody, which `K` leaves at `w`; a relation, read on some diagram, complex structure and triple, for a generic path; the module up to isomorphism, without its grading. -/
def IsMinusHomology (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
    (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
    IsKnotFilteredComplex.IsDiagramOf a b w z K ∧ MeetsEveryRegion a b B ∧
      Disjoint (closure V) (torus a ∪ torus b) ∧
      ∃ hT : ∃ J₀, IsNearlySymmetric a b B V η J₀,
        HoldsForGenericPath hT fun J => IsMinusHomology.OfPath a b w z J H

end MixedLemmas.KnotFloer

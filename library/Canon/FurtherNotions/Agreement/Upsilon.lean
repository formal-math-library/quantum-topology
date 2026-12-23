/-
The invariant Υ of a knot from its modified knot Floer homology.
-/
import Canon.KnotFloer.Upsilon
import Canon.FurtherNotions.Agreement.ModifiedComplex

/-!
# Υ of a knot

Ozsváth, Stipsicz and Szabó define `Υ_K(t)`, for `t` in `[0, 2]`, as the greatest degree of a
homogeneous non-torsion class of the `t`-modified knot Floer homology of the knot `K`.  This
homology counts the holomorphic disks of a Heegaard diagram with two basepoints `w` and `z` with the
weights `v ^ (t n_z + (2 - t) n_w)`.

By `FurtherNotions.isUpsilonOfKnot_iff` this is the invariant `KnotFloer.IsUpsilon`, which is given by
the levels of the complex `CFK^∞`.

## Main definitions

* `FurtherNotions.IsUpsilonOfKnot K f`: the function `f` on `[0, 2]` is `Υ_K`.
-/

open HeegaardFloer

open scoped Manifold ContDiff

namespace FurtherNotions

/-- For the curves `a`, `b`, the basepoints `w`, `z` and the path `J` of almost complex structures,
`f` is `Υ` of the complex that counts the disks with `U ^ n_w V ^ n_z`, with the Maslov and the
Alexander grading of the knot. -/
def IsUpsilonOfKnot.OfPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) : Prop :=
  ∃ M A, IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A ∧
    IsUpsilonOfComplex (minusDifferential a b ![w, z] J) M (fun x => A x 0) f

/-- The function `f` on `[0, 2]` is the invariant `Υ_K`, *upsilon of* `K`, of the oriented knot `K`
in the three-sphere: `f t` is the greatest degree of a homogeneous non-torsion class of the
`t`-modified knot Floer homology of `K`.

That homology is read on a Heegaard diagram of `K` with two basepoints, for a generic path of almost
complex structures.  A diagram exists, and every diagram, complex structure on its surface and
triple for nearly symmetric almost complex structures must give `f`: that they all agree is a
theorem of the source, which the definition does not use.

See more: oss-concordance-homomorphisms-knot p.21 ; oss-concordance-homomorphisms-knot p.20 ; oss-concordance-homomorphisms-knot p.9
Convention: the function on `[0, 2]` with the value of the source at every real `t`, over the long power series in `v`; every choice of diagram, complex structure and triple must give it, for a generic path. -/
def IsUpsilonOfKnot (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) : Prop :=
  (∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      KnotFloer.IsUpsilon.IsData a b w z B V η K) ∧
    ∀ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
      (h : KnotFloer.IsUpsilon.IsData a b w z B V η K),
      HoldsForGenericPath h.2.2.2 fun J => IsUpsilonOfKnot.OfPath a b w z J f

end FurtherNotions

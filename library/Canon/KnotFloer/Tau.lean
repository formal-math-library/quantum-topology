/-
The Ozsváth–Szabó τ-invariant of a knot in the three-sphere.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Homology.Filtration
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The τ-invariant of a knot

Let a Heegaard diagram with two basepoints `w`, `z` of a knot `K` in the three-sphere be given,
with a complex structure on its surface and a generic path of almost complex structures on the
symmetric product.  The Heegaard Floer complex `CF⁻` is the free module over `F₂[U]` on the
points of `T_α ∩ T_β`, and the Alexander grading filters it.  Its quotient by `U` is the hat
complex `ĈF` of the sphere with the filtration of the knot, and `τ(K)` is the least level of
this filtration whose inclusion is non-zero on homology.

## Main definitions

* `KnotFloer.IsTau.uMultiples G`, `KnotFloer.IsTau.hatMap δ`, `KnotFloer.IsTau.level A m`: the
  multiples of `U` in a free module on a set `G` of generators, the endomorphism that `δ`
  induces on the quotient by them, and the image there of the level `m` of the filtration by `A`.
* `KnotFloer.IsTau.IsLeastLevel δ A n`: the integer `n` is the least level of the quotient whose
  inclusion is non-zero on homology.
* `KnotFloer.IsTau.OfPath a b w z J n`: the integer `n` is that least level for the complex of
  one doubly pointed diagram and one path of almost complex structures.
* `KnotFloer.IsTau K n`: the integer `n` is the invariant `τ` of the knot `K`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace KnotFloer

section Complex

variable {G : Type*}

/-- The multiples of the variable `U` in the free module over `F₂[U]` on the set `G`. -/
noncomputable def IsTau.uMultiples (G : Type*) :
    Submodule (MvPolynomial (Fin 1) (ZMod 2)) (G →₀ MvPolynomial (Fin 1) (ZMod 2)) :=
  LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin 1) (ZMod 2))
    (G →₀ MvPolynomial (Fin 1) (ZMod 2)) (MvPolynomial.X 0))

/-- The endomorphism that an endomorphism `δ` of the free module over `F₂[U]` on `G` induces on
the quotient by the multiples of `U`.  For the differential of `CF⁻` it is the differential of
`ĈF = CF⁻ / U · CF⁻`. -/
noncomputable def IsTau.hatMap
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    ((G →₀ MvPolynomial (Fin 1) (ZMod 2)) ⧸ IsTau.uMultiples G) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      ((G →₀ MvPolynomial (Fin 1) (ZMod 2)) ⧸ IsTau.uMultiples G) :=
  (IsTau.uMultiples G).mapQ (IsTau.uMultiples G) δ (by
    rintro _ ⟨c, rfl⟩
    exact ⟨δ c, by simp⟩)

/-- The level `m` of the filtration of the quotient by the multiples of `U`: the image of the
level `m` of the Alexander filtration of the free module, in which `U^i · x` has the level
`A(x) - i`.  It is spanned by the classes of the generators `x` with `A(x) ≤ m`. -/
noncomputable def IsTau.level (A : G → Fin 1 → ℚ) (m : ℤ) :
    Submodule (MvPolynomial (Fin 1) (ZMod 2))
      ((G →₀ MvPolynomial (Fin 1) (ZMod 2)) ⧸ IsTau.uMultiples G) :=
  (alexanderLevel id A fun _ => (m : ℚ)).map (IsTau.uMultiples G).mkQ

/-- The integer `n` is the least `k` such that the map from the homology of the level `k` to
the homology of the quotient by the multiples of `U`, induced by the inclusion, is non-zero:
such that some cycle of the level `k` is not a boundary of the quotient complex. -/
def IsTau.IsLeastLevel
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) (A : G → Fin 1 → ℚ) (n : ℤ) : Prop :=
  IsLeast {k : ℤ | FilteredComplex.inducedFiltration (IsTau.hatMap δ) (IsTau.level A) k ≠ ⊥} n

end Complex

/-- For the curves `a`, `b` and the basepoints `w`, `z` of a surface and the path `J` of almost
complex structures on its symmetric product, the integer `n` is the least level of
`ĈF = CF⁻ / U · CF⁻`, filtered by the Alexander grading, whose inclusion is non-zero on
homology.  The variable `U` counts the multiplicity at `w`; the second basepoint `z` enters
through the Alexander grading only, `A(x) - A(y) = n_z(φ) - n_w(φ)`, normalised by the symmetry
of the knot Floer homology. -/
def IsTau.OfPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (n : ℤ) : Prop :=
  ∃ (M : ↥(torus a ∩ torus b) → ℤ) (A : ↥(torus a ∩ torus b) → Fin 1 → ℚ),
    IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A ∧
      IsTau.IsLeastLevel (minusDifferential a b (fun _ : Fin 1 => w) J) A n

/-- The integer `n` is the Ozsváth–Szabó invariant `τ` of the oriented knot `K` in the
three-sphere.

There are a Heegaard diagram of the sphere with two basepoints `w`, `z` compatible with `K`, a
complex structure on its surface `S`, and data `(j, η, V)` for nearly symmetric almost complex
structures on the symmetric product of `S`, with a marked point in every region and the closure
of `V` away from the two tori, such that for a generic path of these structures the following
holds.  Let `CF⁻` be the complex over `F₂[U]` on the points of `T_α ∩ T_β` whose differential
counts the holomorphic disks `φ` of Maslov index one with the power `U^{n_w(φ)}`, filtered by
the Alexander grading of the knot.  Setting `U = 0` gives `ĈF` of the sphere with the filtration
`F_m` of the knot, and `n` is the least `m` for which `H_*(F_m) → H_*(ĈF)` is not zero.

The knot passes from the lower handlebody to the upper one at `w`, the surface being oriented
as the boundary of the lower handlebody and the sphere as the boundary of the ball.  This is a
relation between `K` and `n`: that a diagram exists, and that the least level depends only on
`K`, are theorems of the sources, which the definition does not use.

See more: manolescu-ozsvath-sarkar-combinatorial p.18
See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; manolescu-ozsvath-sarkar-combinatorial p.8
Convention: sphere oriented as boundary of the ball, Heegaard surface as boundary of the α handlebody; a relation, read on some diagram, complex structure and triple, for a generic path; Alexander grading normalised by the symmetry of knot Floer homology, as for knots in the source. -/
def IsTau (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℤ) :
    Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
    (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
    IsKnotFilteredComplex.IsDiagramOf a b w z K ∧ MeetsEveryRegion a b B ∧
      Disjoint (closure V) (torus a ∪ torus b) ∧
      ∃ hT : ∃ J₀, IsNearlySymmetric a b B V η J₀,
        HoldsForGenericPath hT fun J => IsTau.OfPath a b w z J n

end KnotFloer

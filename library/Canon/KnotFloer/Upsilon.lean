/-
The Ozsváth–Stipsicz–Szabó invariant Υ of a knot in the three-sphere.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple

/-!
# The invariant Υ

Let a Heegaard diagram with two basepoints `w`, `z` of a knot `K` in the three-sphere be given,
with a generic path of almost complex structures on the symmetric product.  The complex
`CFK^∞(K)` has as basis over `F₂` the triples `[x, i, j]` of a generator and two integers with
`j - i = A(x)`; it is graded by the Maslov grading and filtered by `i` and `j`.  For `t` in
`[0, 2]` give `[x, i, j]` the level `(t / 2) j + (1 - t / 2) i`; let `ν(t)` be the least level
whose subcomplex carries the generator of the homology in Maslov grading `0`, and put
`Υ(t) = -2 ν(t)`.

## Main definitions

* `KnotFloer.IsUpsilon.infDifferential δ`, `KnotFloer.IsUpsilon.degree M`,
  `KnotFloer.IsUpsilon.level A t`: the differential of `CFK^∞`, the Maslov grading and the level
  of its basis elements, a triple being written as the pair of `x` and `i`.
* `KnotFloer.IsUpsilon.HasClassBelow δ M A t s`: the subcomplex of level at most `s` has a cycle
  of grading `0` that is not a boundary of `CFK^∞`.
* `KnotFloer.IsUpsilon.IsFunctionOfComplex δ M A f`: `f = -2 ν` for this complex.
* `KnotFloer.IsUpsilon K f`: the function `f` on `[0, 2]` is the invariant `Υ` of the knot `K`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace KnotFloer

section Complex

variable {G : Type*}

/-- The differential of `CFK^∞` obtained from an endomorphism `δ` of the free module over `F₂[U]`
on `G`: on the basis element `[x, i]`, which is `U^{-i} · x`, it is the sum of the `[y, i - k]`
over the terms `U^k · y` of `δ x`. -/
noncomputable def IsUpsilon.infDifferential
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun e =>
    (δ (Finsupp.single e.1 1)).sum fun y p =>
      ∑ k ∈ p.support, Finsupp.single (y, e.2 - (k 0 : ℤ)) (p.coeff k)

/-- The Maslov grading `M(x) + 2 i` of the basis element `[x, i]` of `CFK^∞`. -/
def IsUpsilon.degree (M : G → ℤ) (e : G × ℤ) : ℤ :=
  M e.1 + 2 * e.2

/-- The level `(t / 2) j + (1 - t / 2) i` of the basis element `[x, i, j]` of `CFK^∞`, where
`j = i + A(x)`. -/
noncomputable def IsUpsilon.level (A : G → Fin 1 → ℚ) (t : ℝ) (e : G × ℤ) : ℝ :=
  t / 2 * ((e.2 : ℝ) + (A e.1 0 : ℝ)) + (1 - t / 2) * (e.2 : ℝ)

/-- The map from the homology in grading `0` of the subcomplex spanned by the basis elements of
level at most `s` to that of `CFK^∞` is non-zero: some cycle of grading `0` made of basis
elements of level at most `s` is not a boundary of `CFK^∞`. -/
def IsUpsilon.HasClassBelow
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) (M : G → ℤ) (A : G → Fin 1 → ℚ) (t s : ℝ) : Prop :=
  ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ IsUpsilon.level A t e ≤ s},
    IsUpsilon.infDifferential δ c = 0 ∧ c ∉ LinearMap.range (IsUpsilon.infDifferential δ)

/-- The function `f` is `-2 ν` for the complex of `δ`, `M` and `A`: at every `t` of `[0, 2]` the
number `-f(t) / 2` is the least level with a class. -/
def IsUpsilon.IsFunctionOfComplex
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) (M : G → ℤ) (A : G → Fin 1 → ℚ)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) 2, IsLeast {s | IsUpsilon.HasClassBelow δ M A t s} (-(f t) / 2)

end Complex

/-- For the curves `a`, `b` and the basepoints `w`, `z` of a surface and the path `J` of almost
complex structures on its symmetric product, the function `f` is `-2 ν` for `CFK^∞`: the
differential counts the disks of Maslov index one with the power `U^{n_w}`, and the gradings are
the Maslov grading and the Alexander grading of the knot. -/
def IsUpsilon.OfPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) : Prop :=
  ∃ (M : ↥(torus a ∩ torus b) → ℤ) (A : ↥(torus a ∩ torus b) → Fin 1 → ℚ),
    IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A ∧
      IsUpsilon.IsFunctionOfComplex (minusDifferential a b (fun _ : Fin 1 => w) J) M A f

/-- The curves, basepoints, marked points `B`, open set `V` and Kähler form `η` are data from
which `CFK^∞(K)` is computed: a Heegaard diagram with two basepoints of `K` with a complex
structure, and a triple for nearly symmetric almost complex structures with a marked point in
every region and the closure of `V` off the two tori. -/
def IsUpsilon.IsData {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  IsKnotFilteredComplex.IsDiagramOf a b w z K ∧ MeetsEveryRegion a b B ∧
    Disjoint (closure V) (torus a ∪ torus b) ∧ ∃ J₀, IsNearlySymmetric a b B V η J₀

/-- The function `f` on `[0, 2]` is the Ozsváth–Stipsicz–Szabó invariant `Υ` of the oriented knot
`K` in the three-sphere: the knot has a doubly pointed Heegaard diagram, and for every such
diagram, complex structure on its surface and triple for nearly symmetric almost complex
structures, a generic path gives a complex `CFK^∞(K)` with `f = -2 ν`.

Here `CFK^∞(K)` has the basis `[x, i, j]`, `j - i = A(x)`, over `F₂`; for `t` in `[0, 2]` the
subcomplex `C_{t, s}` is spanned by the basis elements with `(t / 2) j + (1 - t / 2) i ≤ s`; and
`ν(t)` is the least `s` for which `H_0(C_{t, s}) → H_0(CFK^∞(K))` is not zero.  So the function
is asked to be computed by every choice: that one exists, and so that `Υ` depends on the knot
alone, is a theorem of the source, which the definition does not use.

See more: oss-concordance-homomorphisms-knot p.16 ; oss-concordance-homomorphisms-knot p.9
Convention: `Υ = -2 ν` through the sublevel subcomplexes of `CFK^∞` (Livingston's form of the source's largest grading of a non-torsion class of the `t`-modified complex, with `v^(2 - t)` at `w` and `v^t` at `z`); every choice of diagram, complex structure and triple must give it, for a generic path. -/
def IsUpsilon (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) : Prop :=
  (∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      IsUpsilon.IsData a b w z B V η K) ∧
    ∀ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
      (h : IsUpsilon.IsData a b w z B V η K),
      HoldsForGenericPath h.2.2.2 fun J => IsUpsilon.OfPath a b w z J f

end KnotFloer

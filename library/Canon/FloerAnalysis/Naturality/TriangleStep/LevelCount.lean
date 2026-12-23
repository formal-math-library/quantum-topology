/-
Spin^c-equivalence classes of Whitney triangles and the counts of rigid triangles.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Triangle

/-!
# Counts of triangles by `Spin^c` structure and multiplicity

The `Spin^c` structures of a triple-diagram that triangles represent are the equivalence classes of
homotopy classes of Whitney triangles under the addition of Whitney disks at the corners.  The
coefficients of the triangle maps are numbers of rigid holomorphic triangles with given corners,
structure and multiplicity at the basepoint.

## Main definitions

* `FloerAnalysis.TriangleSpinClass a b c`: the equivalence classes of triangles.
* `FloerAnalysis.triangleLevelCount`: the counts of rigid triangles.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The class `ψ'` of Whitney triangles is the sum `ψ + φ₁ + φ₂ + φ₃` of the class `ψ` and of
classes of Whitney disks that end at the first two of its corners and start at the third: at every
point off the curves the multiplicity of `ψ'` is the sum of theirs. -/
def IsTriangleSum {a b c : Fin d → Set S} {x y v x' y' v' : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)
    (φ₁ : WhitneyClass (torus a) (torus b) x' x) (φ₂ : WhitneyClass (torus b) (torus c) y' y)
    (φ₃ : WhitneyClass (torus a) (torus c) v v')
    (ψ' : TriangleClass (torus a) (torus b) (torus c) x' y' v') : Prop :=
  ∀ p ∉ ⋃ i, a i ∪ b i ∪ c i, ∃ n n₁ n₂ n₃ : ℤ, IsTriangleMultiplicity p ψ n ∧
    IsClassMultiplicity a b p φ₁ n₁ ∧ IsClassMultiplicity b c p φ₂ n₂ ∧
    IsClassMultiplicity a c p φ₃ n₃ ∧ IsTriangleMultiplicity p ψ' (n + n₁ + n₂ + n₃)

/-- The set `S_{αβγ}` of the `Spin^c`-*equivalence classes of triangles* for the families `a`, `b`,
`c` of curves: the homotopy classes of Whitney triangles with any corners, two of them being
equivalent when one is the sum of the other and of classes of Whitney disks at its corners.  These
are the `Spin^c` structures over the four-manifold of the triple that triangles represent.

See more: ozsvath-szabo-holomorphic-disks p.64
Convention: the sum of classes is read from the multiplicities off the curves, which determine a class in the source's sense; the disks run in the directions in which they are glued to the triangle; stated for any families of curves. -/
def TriangleSpinClass (a b c : Fin d → Set S) : Type _ :=
  Quot fun t t' : Σ x y v : SymmetricProductSpace S d,
      TriangleClass (torus a) (torus b) (torus c) x y v =>
    ∃ φ₁ φ₂ φ₃, IsTriangleSum t.2.2.2 φ₁ φ₂ φ₃ t'.2.2.2

/-- The `Spin^c`-equivalence class of a homotopy class of Whitney triangles. -/
def TriangleSpinClass.mk {a b c : Fin d → Set S} {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) : TriangleSpinClass a b c :=
  Quot.mk _ ⟨x, y, v, ψ⟩

/-- The number modulo two of the `J`-holomorphic triangles connecting `x`, `y`, `v` in the homotopy
classes `ψ` with `Spin^c` structure `s`, Maslov index zero and multiplicity `n` at `z`: the
coefficient of `[v, i + j - n]` in the value of the triangle map of `s` on `[x, i] ⊗ [y, j]`, and
for `n = 0` that of the map of hat complexes.  When no `s` is given the structure is arbitrary: this
is the coefficient of the sum of these maps.

See more: ozsvath-szabo-holomorphic-disks p.68 ; ozsvath-szabo-holomorphic-disks p.66 ; jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.84
Convention: the count `#M(ψ)` of (21) is the one modulo two (p. 66), as for JTZ's groups over F₂; (21) for `s`, by default summed over all `s` (one `s` for equivalent families, torsion corner, p.84); classes with one index, 0, and one multiplicity `n` at `z`; infinite is 0; any `J`, meant nearly symmetric, generic, triple admissible; at n = 0 branched-double-covers p.21. -/
noncomputable def triangleLevelCount (a b c : Fin d → Set S) (z : S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y v : SymmetricProductSpace S d) (n : ℤ)
    (s : Option (TriangleSpinClass a b c) := none) : ZMod 2 :=
  match s with
  | some s => ({u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      TriangleSpinClass.mk ψ = s ∧
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ} :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).ncard
  | none => ({u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ} :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).ncard

end FloerAnalysis

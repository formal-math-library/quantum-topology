import Canon.GukovManolescu.Zhat

/-!
# The series of a plumbed knot complement

A plumbing tree with a distinguished vertex `v₀` presents a knot `K` in the plumbed manifold of the
other vertices.  The q-series of plumbed manifolds has a version for the complement of `K`: a series
in `z` and `q` for every relative spinᶜ structure and every integer `n`.  If the plumbed manifold of
the other vertices is an integral homology sphere, all of these can be read from one series
`F_K(x, q)`.  A chain glued to `v₀` presents a surgery on `K`; its spinᶜ structures are numbered
modulo the numerator of the surgery coefficient.

## Main definitions

* `FurtherTheorems.PlumbedSurgery.complementSeries Γ v₀ a n`: the series `Ẑ_a(Y; z, n, q)` of the
  complement `Y` of `K`.
* `FurtherTheorems.PlumbedSurgery.knotSeries Γ v₀`: the two-variable series `F_K(x, q)`.
* `FurtherTheorems.PlumbedSurgery.surgeryLabel Γ v p a`: the number of a spinᶜ structure of a surgery.
-/

open Matrix Plumbing

namespace FurtherTheorems.PlumbedSurgery

/-- The labels `a` and `a'` of the tree `Γ` stand for the same relative spinᶜ structure of the
complement of the knot of `v₀`: they differ by twice the image under the linking matrix of an
integer vector with entry `0` at `v₀`. -/
def SameRelativeLabel {s : ℕ} (Γ : Graph s) (v₀ : Fin s) (a a' : Fin s → ℤ) : Prop :=
  ∃ w : Fin s → ℤ, w v₀ = 0 ∧ a' - a = 2 • Γ.linkingMatrix *ᵥ w

/-- The number `e` is the exponent `(3σ - ∑ m_v - (ℓ, M⁻¹ ℓ)) / 4` of `q` at the vector `ℓ`, where
`M` is the linking matrix, `σ` its signature and `m_v` the weight of `v`.  Here `(ℓ, M⁻¹ ℓ)` is
`(y, ℓ)` for a solution `y` of `M y = ℓ`, which need not be the only one: all of them give one
number, as `M` is symmetric. -/
def IsExponent {s : ℕ} (Γ : Graph s) (l : Fin s → ℤ) (e : ℚ) : Prop :=
  ∃ y : Fin s → ℚ, Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y = (fun v => (l v : ℚ)) ∧
    e = (3 * ((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℚ) - ∑ v, (Γ.weight v : ℚ) -
      y ⬝ᵥ fun v => (l v : ℚ)) / 4

/-- The coefficient of `z^k q^e` in the series `Ẑ_a(Y; z, n, q)`. -/
noncomputable def complementCoeff {s : ℕ} (Γ : Graph s) (v₀ : Fin s) (a : Fin s → ℤ) (n k : ℤ)
    (e : ℚ) : ℚ :=
  (-1) ^ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
    ∑ᶠ l ∈ {l : Fin s → ℤ | (∃ w : Fin s → ℤ, w v₀ = n ∧ l = a + 2 • Γ.linkingMatrix *ᵥ w) ∧
        IsExponent Γ l e},
      vertexCoeff (Γ.degree v₀ + 1) (k - l v₀) *
        ∏ v ∈ Finset.univ.erase v₀, vertexCoeff (Γ.degree v) (-l v)

open Classical in
/-- The **series `Ẑ_a(Y; z, n, q)` of a plumbed knot complement** `Y`, by its coefficient at `z^k`,
which is a series in rational powers of `q`.  The complement is given by the tree `Γ` with the
distinguished vertex `v₀`, and the relative spinᶜ structure by a vector `a` with the parities of the
degrees.  In full, let `M` be the linking matrix, with `π` positive eigenvalues and signature `σ`.
The series is `(-1)^π` times a sum over the vectors `ℓ = a + 2 M w`, where the integer vector `w`
has the entry `n` at `v₀`.  The term of `ℓ` is `q^{(3σ - ∑ m_v - (ℓ, M⁻¹ ℓ)) / 4}` times
`z^{ℓ_{v₀}} (z - 1/z)^{1 - deg v₀}` times, for each vertex `v ≠ v₀`, the constant term of
`z_v^{ℓ_v} (z_v - 1/z_v)^{2 - deg v}`.

See more: gukov-manolescu-two-variable-series p.33
Convention: negative powers of `z - 1/z` are principal values, as for closed manifolds. If `M` is singular, `(ℓ, M⁻¹ ℓ)` is `(y, ℓ)` with `M y = ℓ`, as the source takes it on p.40. Outside the source's domain an infinite sum, or a coefficient that is no series, is `0`. -/
noncomputable def complementSeries {s : ℕ} (Γ : Graph s) (v₀ : Fin s) (a : Fin s → ℤ) (n k : ℤ) :
    HahnSeries ℚ ℚ :=
  if h : (Function.support (complementCoeff Γ v₀ a n k)).IsPWO then
    ⟨complementCoeff Γ v₀ a n k, h⟩ else 0

open Classical in
/-- The **two-variable series `F_K(x, q)`** of a plumbed knot, by its coefficient at `x^{k/2}`.  It
is the series `Ẑ_0(Y; x^{1/2}, n, q)` of the complement `Y` of `K`, where `0` is the relative spinᶜ
structure that is its own conjugate; it does not depend on `n`, which is taken to be `0`.  The knot
`K` is the one that the vertex `v₀` of the tree `Γ` presents in the plumbed manifold of the other
vertices, an integral homology sphere, and `v₀` has the weight at which the graph longitude is the
Seifert longitude.

See more: gukov-manolescu-two-variable-series p.41; gukov-manolescu-two-variable-series p.40
See more: gukov-manolescu-two-variable-series p.33
Convention: negative powers of `z - 1/z` are principal values, as for closed manifolds; `v₀` may have any degree, the source takes `0` or `1`. The structure `0` is given by a label `a` that stands for the same structure as `-a`; all such labels give one series. Meant for a negative definite graph of the other vertices; elsewhere an infinite sum, or a coefficient that is no series, is `0`, and so is the series if there is no such label. -/
noncomputable def knotSeries {s : ℕ} (Γ : Graph s) (v₀ : Fin s) (k : ℤ) : HahnSeries ℚ ℚ :=
  if h : ∃ a, Γ.IsSpinCLabel a ∧ SameRelativeLabel Γ v₀ a (-a) then
    complementSeries Γ v₀ h.choose 0 k else 0

/-- The **number of a spinᶜ structure of the surgery** `Y_{p/r}` on a knot in an integral homology
sphere: an element of `ℤ + (r + 1)/2`, which counts modulo `p`.  The surgery is the plumbed manifold
of `Γ`, in which the vertex `v` is common to the tree of the knot complement `Y` and to the chain of
the solid torus, and the structure is given by the label `a`.  The number is `p / 2` times the entry
of `M⁻¹ a` at `v`, where `M` is the linking matrix.  On the solid torus alone this numbers the
relative spinᶜ structures so that conjugation is negation; a structure that is glued from one of
these and the self-conjugate relative structure of `Y` keeps its number.

See more: gukov-manolescu-two-variable-series p.42; gukov-manolescu-two-variable-series p.35
Convention: the number is that of the chosen label; another label of the same spinᶜ structure has a number that differs by a multiple of `p`. Meant for an invertible linking matrix, that of a surgery with `p ≠ 0`; for a singular one the value is `0`. -/
noncomputable def surgeryLabel {s : ℕ} (Γ : Graph s) (v : Fin s) (p : ℤ) (a : Fin s → ℤ) : ℚ :=
  p / 2 * ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun u => (a u : ℚ)) v

end FurtherTheorems.PlumbedSurgery

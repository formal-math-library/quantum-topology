/-
The spectral flow invariant of a flat connection on a closed three-manifold.
-/
import Canon.Gauge.SpectralFlow

/-!
# The spectral flow invariant of a flat connection

Let `M` be a closed oriented Riemannian three-manifold, `G` a compact Lie group and `A` a flat
connection on the trivial principal `G`-bundle over `M`, a one-form with values in the Lie
algebra of `G`.  Along a path of connections `A_t` from the trivial connection to `A`, the
operators `L_t (a, b) = (⋆d_{A_t} a - d_{A_t} ⋆b, d_{A_t} ⋆a)`, on pairs of a one-form `a` and a
three-form `b` with values in the Lie algebra, have a spectral flow: the net number of their
eigenvalues that pass through zero.  Its class modulo eight is the invariant `I_A` of the flat
connection, which enters the semiclassical approximation of the Chern–Simons path integral
through the factor `exp(-2πi I_A / 4)`.

The manifold `M` is a compact Hausdorff smooth manifold modelled on `ℝ³`.  The group `G` is
given, as for `Gauge.Connection`, inside a real algebra `𝔸` of matrices, here of finite
dimension: it is a compact set of elements of `𝔸` that is closed under products and holds an
inverse of each of its elements.  The Lie algebra of `G` carries an inner product `κ` that is
invariant under the adjoint action, given as a bilinear form on `𝔸`.

## Main definitions

* `Gauge.IsSpectralFlowInvariant.IsInvariantInnerProduct G κ`: on the Lie algebra of `G` the
  form `κ` is an inner product, invariant under conjugation by the elements of `G`.
* `Gauge.IsSpectralFlowInvariant g o κ A i`: the group is a compact group, `κ` is an invariant
  inner product on its Lie algebra, the connection `A` is flat, and the class `i` modulo eight
  is its spectral flow invariant `I_A` for the metric `g` and the orientation `o`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The bilinear form `κ` on the algebra `𝔸` is, on the Lie algebra of the group `G`, an inner
product that is invariant under the adjoint action.  The Lie algebra is the real span of
`Gauge.lieAlgebra G`: on it `κ` is symmetric, `κ (X, Y) = κ (Y, X)`, and positive definite,
`0 < κ (X, X)` for `X ≠ 0`, and `κ (a X a⁻¹, a Y a⁻¹) = κ (X, Y)` for `X`, `Y` in the Lie
algebra and every `a` in `G` whose inverse `a⁻¹` lies in `G`. -/
def IsSpectralFlowInvariant.IsInvariantInnerProduct (G : Submonoid 𝔸)
    (κ : LinearMap.BilinForm ℝ 𝔸) : Prop :=
  (∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
    κ X Y = κ Y X) ∧
  (∀ X ∈ Submodule.span ℝ (lieAlgebra G), X ≠ 0 → 0 < κ X X) ∧
  ∀ a ∈ G, ∀ b ∈ G, a * b = 1 → b * a = 1 →
    ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
      κ (a * X * b) (a * Y * b) = κ X Y

/-- The class `i` modulo eight is the spectral flow invariant `I_A` of the flat connection `A`
on the trivial principal `G`-bundle over the closed three-manifold `M`, for the Riemannian
metric `g`, the orientation `o` and the invariant inner product `κ` on the Lie algebra of `G`.

Here `M` is a compact Hausdorff smooth manifold modelled on `ℝ³`, so a three-manifold without
boundary, and `G` is a compact Lie group, given inside a finite-dimensional real algebra `𝔸` of
matrices: the statement asks that `G`, a set of elements of `𝔸` closed under products, holds an
inverse of each of its elements and is compact.  It asks that the bilinear form `κ` on `𝔸` is,
on the Lie algebra of `G`, an inner product invariant under the adjoint action
(`Gauge.IsSpectralFlowInvariant.IsInvariantInnerProduct`).  It asks further that the
connection `A` is flat, and that `i` is the spectral flow modulo eight (`Gauge.IsSpectralFlow`)
of the operators `L_t (a, b) = (⋆d_{A_t} a - d_{A_t} ⋆b, d_{A_t} ⋆a)`, on pairs of a smooth
one-form `a` and a smooth three-form `b` with values in the Lie algebra, along the path of
connections `A_t = t • A` from the trivial connection (`t = 0`) to `A` (`t = 1`).  An
eigenvalue that passes from negative to positive counts `+1`, one that passes from positive to
negative counts `-1`, and an eigenvalue zero counts as non-negative at the trivial connection
and as negative at `A`.

The operators involve the metric and the orientation through the Hodge star `⋆`, and the Lie
algebra through the bracket in `d_A f = df + [A, f]`.  The inner product `κ` belongs to the
pairing of forms for which the source calls the operators self-adjoint; the operators, their
eigenvalues and the count do not involve it, so the class `i` is the same for every invariant
inner product.

See more: ohtsuki-problems-invariants p.103; ohtsuki-problems-invariants p.103
Convention: `M` is compact Hausdorff, modelled on `ℝ³`; `G` is a compact group of invertible elements of a finite-dimensional real algebra `𝔸`; `κ` is a bilinear form on `𝔸`, read on the Lie algebra only; straight path `t ↦ t • A`; eigenvalue zero is non-negative at the trivial connection, negative at `A`. -/
def IsSpectralFlowInvariant [T2Space M] [CompactSpace M] [FiniteDimensional ℝ 𝔸]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) (κ : LinearMap.BilinForm ℝ 𝔸)
    (A : Connection (𝓡 3) M G) (i : ZMod 8) : Prop :=
  ((∀ x ∈ G, ∃ y ∈ G, x * y = 1 ∧ y * x = 1) ∧ IsCompact (G : Set 𝔸)) ∧
    IsSpectralFlowInvariant.IsInvariantInnerProduct G κ ∧ A.IsFlat ∧ IsSpectralFlow g o A i

end Gauge

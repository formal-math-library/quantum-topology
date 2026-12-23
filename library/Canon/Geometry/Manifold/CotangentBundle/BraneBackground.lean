/-
The canonical trivialization of the bicanonical bundle of a cotangent bundle and the background
class of its branes.
-/
import Canon.Geometry.Manifold.CotangentBundle.SymplecticForm
import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The background of the branes in a cotangent bundle

## Main definitions

* `ComplementaryLemmas.BraneBackground I M n`: the canonical trivialization of the bicanonical bundle of
  `T*M` and a cocycle of the class `w₂(M)`. The gradings and the pin structures of branes refer to
  them.
* `ComplementaryLemmas.BraneBackground.cocycle`: the cocycle of the background class on `T*M`.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The canonical trivialization `η²` of the bicanonical bundle of the cotangent bundle `T*M` of a
manifold `M` of dimension `n`, and the background class `π*(w₂(M))`.

The trivialization belongs to an almost complex structure that is compatible with the canonical
symplectic form, and it is positive on the tangent spaces of the zero section. This determines it up
to homotopy. The class `w₂(M)` is the obstruction to a pin structure on `M`. It is given by a
cocycle `w` and a pin structure on `M` relative to `w`.

See more: nadler-zaslow-constructible-fukaya p.33 ; nadler-zaslow-constructible-fukaya p.31
Convention: every compatible almost complex structure is allowed, not only that of a metric. -/
structure BraneBackground (n : ℕ) where
  /-- Coordinates on the model space of `M`. -/
  coordinates : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- The trivialization `η²` of the bicanonical bundle. -/
  η : QuadraticVolumeForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) n
  /-- The almost complex structure is compatible with the canonical symplectic form. -/
  compatible : ∀ p u v, (cotangentSymplecticForm I M).toFun p
      ![η.complexStructure p u, η.complexStructure p v] =
        (cotangentSymplecticForm I M).toFun p ![u, v] ∧
      (u ≠ 0 → 0 < (cotangentSymplecticForm I M).toFun p ![u, η.complexStructure p u])
  /-- The zero section has the constant squared phase `1`. -/
  squaredPhase_zeroSection : ∀ x, squaredPhaseFunction (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    (I.transContinuousLinearEquiv coordinates) η (fun y => (⟨y, 0⟩ : CotangentBundle I M)) x = 1
  /-- A cocycle of the class `w₂(M)`. -/
  w : CechTwoCocycle M
  /-- The pin structure on `M` relative to the cocycle. -/
  pin : RelativePinStructure (I.transContinuousLinearEquiv coordinates) w (id : M → M)

variable {I M}

/-- The cocycle of the background class `π*(w₂(M))`: the pull-back of the cocycle of `w₂(M)` to the
cotangent bundle. -/
def BraneBackground.cocycle {n : ℕ} (b : BraneBackground I M n) :
    CechTwoCocycle (CotangentBundle I M) where
  V p := Bundle.TotalSpace.proj ⁻¹' b.w.V p.proj
  isOpen_V p := (b.w.isOpen_V p.proj).preimage (FiberBundle.continuous_proj _ _)
  mem_V p := b.w.mem_V p.proj
  toFun p q r y := b.w.toFun p.proj q.proj r.proj y.proj
  continuousOn p q r := (b.w.continuousOn p.proj q.proj r.proj).comp
    (FiberBundle.continuous_proj _ _).continuousOn fun _ hy => hy
  cocycle p q r s y := b.w.cocycle p.proj q.proj r.proj s.proj y.proj

end ComplementaryLemmas

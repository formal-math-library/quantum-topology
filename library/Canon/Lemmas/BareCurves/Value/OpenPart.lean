/-
Open parts of a symplectic manifold with a threefold, and bare maps to them.
-/
import Canon.Lemmas.BareCurves.Area
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.Manifold.FramePush

/-!
# Open parts of a manifold

A symplectic manifold with an almost complex structure and an oriented threefold is embedded as an
open part of another one.  Bare maps to the open part are bare maps to the whole manifold.

## Main definitions

* `BareCurves.IsOpenPart`: the open parts.
* `BareCurves.IsOpenPart.push`: a bare map to an open part, as a map to the whole manifold.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}

/-- The maps `φ` and `ψ` embed the manifold `X'`, with its symplectic form `σ'`, its almost complex
structure `J'`, its oriented threefold `i'` and the test `closes'` of loops of frames, as **an open
part** of `X`. -/
structure IsOpenPart (closes' : C(Circle, OrientedFrameBundle o') → Prop)
    (σ' : SymplecticForm 𝓘(ℝ, E') X') (J' : EndoField E' X') (i' : M' → X')
    (closes : C(Circle, OrientedFrameBundle o) → Prop) (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : EndoField E X) (i : M → X) (φ : X' → X) (ψ : M' → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ
  injective : Injective φ
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ
  isEmbedding : IsEmbedding ψ
  preserves : o'.Preserves o ψ
  closes_iff : ∀ c, closes' c ↔
    closes ((OrientedFrameBundle.pushMap preserves (contMDiff.of_le (by simp)) rfl).comp c)
  form_eq : ∀ x, ∀ v w : TangentSpace 𝓘(ℝ, E') x, σ'.toFun x ![v, w] =
    σ.toFun (φ x) ![mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x w]
  structure_eq : ∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J' x v) =
    J (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)
  comm : ∀ m, φ (i' m) = i (ψ m)
  exists_eq : ∀ x m, φ x = i m → ∃ m', i' m' = x ∧ ψ m' = m

variable {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

/-- A bare map to an open part, as a bare map to the whole manifold. -/
def IsOpenPart.push (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ) (u : BareMap (range i')) :
    BareMap (range i) where
  carrier := u.carrier
  toFun := φ ∘ u.toFun
  continuous_toFun := h.isLocalDiffeomorph.contMDiff.continuous.comp u.continuous_toFun
  mapsTo_boundary p hp := by
    obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
    exact ⟨ψ m, (h.comm m).symm.trans (congrArg φ hm)⟩
  isBare p := by
    obtain ⟨q, hq, hne⟩ := u.isBare p
    exact ⟨q, hq, h.injective.ne hne⟩

end BareCurves

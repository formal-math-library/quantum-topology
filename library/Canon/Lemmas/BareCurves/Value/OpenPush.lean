/-
Bare maps to open parts of a manifold.
-/
import Canon.Lemmas.BareCurves.NearStructure
import Canon.Lemmas.BareCurves.Value.OpenPart

/-!
# Bare maps to open parts

A bare map to an open part of a symplectic manifold has the same area as the map to the whole
manifold. If it is holomorphic for structures near the given one, then so is the map to the whole
manifold.

## Main results

* `BareCurves.IsOpenPart.area_push`: the areas.
* `BareCurves.IsOpenPart.exists_isHolomorphic_push`: holomorphic maps.
-/

open Manifold Set SkeinCount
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
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

namespace IsOpenPart

variable (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ) {u : BareMap (range i')}

/-- The differential of a bare map to an open part. -/
theorem mfderiv_push (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun) (p : u.carrier)
    (v : TangentSpace (𝓡∂ 2) p) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (h.push u).toFun p v =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p v) :=
  DFunLike.congr_fun (mfderiv_comp p (h.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp))) v

/-- The area of a bare map to an open part. -/
theorem area_push (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun) : area (h.push u) σ = area u σ' := by
  refine congrArg (integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier))
    (funext fun p => ContinuousAlternatingMap.ext fun v => ?_)
  refine Eq.trans (congrArg (σ.toFun (φ (u.toFun p))) (funext fun i => ?_)) ((h.form_eq (u.toFun p)
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p (v 0)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p (v 1))).symm.trans
      (congrArg (σ'.toFun (u.toFun p)) (funext fun i => ?_)))
  · fin_cases i
    · exact h.mfderiv_push hu p (v 0)
    · exact h.mfderiv_push hu p (v 1)
  · fin_cases i <;> rfl

/-- The class of a bare map to an open part. -/
theorem exists_hasClass_push {A} (hA : HasClass (range i') u.toFun A) :
    ∃ A, HasClass (range i) (h.push u).toFun A := by
  obtain ⟨-, -, z, hz, -⟩ := hA
  exact ⟨_, (h.push u).continuous_toFun, fun _ hp => (h.push u).mapsTo_boundary hp, z, hz, rfl⟩

/-- **Curves in an open part** are holomorphic for structures of the whole manifold. -/
theorem exists_isHolomorphic_push (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {ε : ℝ}
    (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) {J₁ : u.carrier → EndoField E' X'}
    (hJ₁ : ∀ p, IsWithin σ' J' ε (u.toFun p) (J₁ p (u.toFun p)) (J' (u.toFun p)))
    (hu : u.IsHolomorphic J₁) : ∃ J₂ : u.carrier → EndoField E X,
      (∀ p x, (J₂ p x).comp (J₂ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) ∧
      (∀ p, IsWithin σ J (4 * ε) (φ (u.toFun p)) (J₂ p (φ (u.toFun p))) (J (φ (u.toFun p)))) ∧
      (h.push u).IsHolomorphic J₂ := by
  refine exists_isHolomorphic_of_le hJ hσ h0 hε (u := h.push u)
    (h.isLocalDiffeomorph.contMDiff.comp hu.1) fun p => ?_
  have h1 (v : TangentSpace 𝓘(ℝ, E') (u.toFun p)) : σ.toFun (φ (u.toFun p))
      ![mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) v,
        J (φ (u.toFun p)) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) v)] =
          σ'.toFun (u.toFun p) ![v, J' (u.toFun p) v] := by
    rw [← h.structure_eq, ← h.form_eq]
  have key (a b : TangentSpace 𝓘(ℝ, E) (φ (u.toFun p)))
      (ha : a = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p (EuclideanSpace.single 1 (1 : ℝ))))
      (hb : b = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p (EuclideanSpace.single 0 (1 : ℝ)))) :
      σ.toFun (φ (u.toFun p)) ![b - J _ a, J _ (b - J _ a)] ≤
        ε ^ 2 * σ.toFun (φ (u.toFun p)) ![a, J _ a] := by
    rw [ha, hb, ← h.structure_eq, ← map_sub, h1, h.structure_eq, h1, hu.2 p]
    exact hJ₁ p _
  exact key _ _ (h.mfderiv_push hu.1 p _) (h.mfderiv_push hu.1 p _)

include h in
/-- The distance of structures in an open part is that in the whole manifold. -/
theorem isWithin_iff {x : X'}
    {A : TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x}
    {B : TangentSpace 𝓘(ℝ, E) (φ x) →L[ℝ] TangentSpace 𝓘(ℝ, E) (φ x)}
    (hB : ∀ v, B (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v) = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (A v)) {ε : ℝ} :
    IsWithin σ J ε (φ x) B (J (φ x)) ↔ IsWithin σ' J' ε x A (J' x) := by
  have h1 (v) : σ.toFun (φ x) ![mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v,
      J (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)] = σ'.toFun x ![v, J' x v] := by
    rw [← h.structure_eq, ← h.form_eq]
  have h2 (v) : (B - J (φ x)) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x ((A - J' x) v) := by
    rw [sub_apply, hB, ← h.structure_eq, ← map_sub, sub_apply]
  refine ((h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
    (by simp)).surjective.forall.trans (forall_congr' fun v => ?_)
  change σ.toFun (φ x) ![(B - J (φ x)) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v),
    J (φ x) ((B - J (φ x)) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v))] ≤ _ * σ.toFun (φ x)
      ![mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v, J (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)] ↔ _
  rw [h2, h1, h1]

end IsOpenPart

end BareCurves

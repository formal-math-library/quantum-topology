/-
The bicollar of a compact regular level of a function on a manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# The bicollar of a compact regular level

Let a smooth function on an oriented manifold take the values near a number on a compact set of
interior points.  If this number is a regular value, its level is a closed oriented manifold with
a bicollar on which the function is the level plus the first coordinate.

## Main results

* `BordismB.exists_bicollar_of_isCompact`
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **The bicollar of a compact regular level.** -/
theorem exists_bicollar_of_isCompact (o : Manifold.Orientation (𝓡∂ (m + 1)) X) {f : X → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | |f x - c| ≤ δ₀})
    (hint : ∀ x, |f x - c| ≤ δ₀ → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hreg : ∀ x, f x = c → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ (L : ClosedOrientedManifold m) (δ : ℝ) (β : ℝ × L.carrier → X), 0 < δ ∧ δ < δ₀ ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        (Manifold.lineOrientation.prod L.orientation).PreservesAt o β p) ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1) ∧
      ∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ} := by
  let g : Fin 1 → X → ℝ := fun _ x => f x - c
  have hgs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun x => f x - c := hf.sub contMDiff_const
  have hz : ∀ x, x ∈ Manifold.zeroSet g → f x = c := fun x hx => sub_eq_zero.1 (hx 0)
  have hsurj : ∀ x, f x = c → ∀ r : ℝ, ∃ v : TangentSpace (𝓡∂ (m + 1)) x,
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun x => f x - c) x v = r := fun x hx r => by
    have h2 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun x => f x - c) x =
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x :=
      ((((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const c x)).congr_mfderiv (sub_zero _)).mfderiv
    let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x
    have hD : D ≠ 0 := hreg x hx
    obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := not_forall.1 fun hall => hD (ContinuousLinearMap.ext hall)
    refine ⟨(r / D u) • u, ?_⟩
    rw [h2]
    show D ((r / D u) • u) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hu]
  have hreg' : Manifold.IsRegularZeroSet (𝓡∂ (m + 1)) m g := by
    refine ⟨fun _ => hgs, fun x hx => hint x (by rw [hz x hx, sub_self, abs_zero]; exact hδ₀.le),
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hsurj x (hz x hx) (w 0)
    exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
  have hsets : {x | ∀ l, |g l x| ≤ δ₀} = {x | |f x - c| ≤ δ₀} :=
    Set.ext fun x => ⟨fun h => h 0, fun h _ => h⟩
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  obtain ⟨η, T, hη, hηδ₀, -, -, hTd, hTi, hTim, hTg⟩ :=
    hreg'.exists_tube hδ₀ (hsets ▸ hK) fun x hx => hint x (hx 0)
  have : CompactSpace (Manifold.zeroSet g) := isCompact_iff_compactSpace.1
    (hK.of_isClosed_subset hreg'.isClosed fun x hx => by
      rw [mem_ofPred_eq, hz x hx, sub_self, abs_zero]
      exact hδ₀.le)
  have : LocallyConnectedSpace (Manifold.zeroSet g) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) (Manifold.zeroSet g)
  have : IsManifold (𝓡∂ (m + 1)) 1 X := IsManifold.of_le (n := ∞) (by simp)
  -- the line as the cube of dimension one, with the orientation of the line
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod o w₁ hη hTd
  let L : ClosedOrientedManifold m := { carrier := Manifold.zeroSet g, orientation := R }
  let Φ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 m)⟯
      ((Fin 1 → ℝ) × L.carrier) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hcube : ∀ p : ℝ × L.carrier, |p.1| < η → ∀ l, |(Φ p).1 l| < η := fun p hp l => hp
  have hΦo : ∀ p : ℝ × L.carrier,
      (Manifold.lineOrientation.prod R).PreservesAt (w₁.prod R) Φ p := fun p =>
    (hw₁ p.1).prodMap (Manifold.Orientation.preservesAt_id R p.2)
      ((e.toDiffeomorph.mdifferentiable (by simp)) p.1) mdifferentiableAt_id
  refine ⟨L, η, fun p => T (Φ p), hη, hηδ₀, fun p hp =>
      IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X (Φ.isLocalDiffeomorph p) (hTd _ (hcube p hp)),
    fun p hp q hq hpq => Φ.injective (hTi (hcube p hp) (hcube q hq) hpq), fun p hp =>
      Manifold.Orientation.PreservesAt.comp (g := T) (f := Φ) (hR _ (hcube p hp)) (hΦo p)
        ((hTd _ (hcube p hp)).mdifferentiableAt (by simp)) ((Φ.mdifferentiable (by simp)) p),
    fun p hp => ?_, fun x hx => ?_⟩
  · have h1 : f (T (Φ p)) - c = p.1 := hTg (Φ p) (hcube p hp) 0
    linarith
  · have h1 : x ∈ {x | ∀ l, |g l x| < η} := fun _ => hx
    rw [← hTim] at h1
    obtain ⟨q, hq, hqx⟩ := h1
    exact ⟨Φ.symm q, hq 0, (congrArg T (Φ.apply_symm_apply q)).trans hqx⟩

end BordismB

end

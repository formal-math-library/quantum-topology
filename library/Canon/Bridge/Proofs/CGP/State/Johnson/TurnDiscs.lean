import Canon.Bridge.Proofs.CGP.State.Johnson.Turns
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistedPair

/-!
# Composite twists of the sublevel

Twists of the sublevel of a split triple compose, so the twists along finitely many discs are a
twist of the sublevel that is on the level the composite of the twists along the bands.

## Main results

* `Canon.ColouredTriple.IsSublevelTwist.comp`
* `Canon.ColouredTriple.exists_isSublevelTwist_composeMaps`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {S : DecoratedSurface r}
  {f : X.manifold.carrier → ℝ} {e : S.surface.carrier → X.manifold.carrier}

/-- The composite of two twists of the sublevel is one. -/
theorem IsSublevelTwist.comp {φ₁ φ₂ : S.surface.carrier → S.surface.carrier}
    {t₁ t₂ : X.manifold.carrier → X.manifold.carrier} {V₁ V₂ : Set X.manifold.carrier}
    (h₂ : X.IsSublevelTwist f e φ₂ t₂ V₂) (h₁ : X.IsSublevelTwist f e φ₁ t₁ V₁) :
    X.IsSublevelTwist f e (φ₂ ∘ φ₁) (t₂ ∘ t₁) (V₁ ∩ t₁ ⁻¹' V₂) where
  isOpen := ContinuousOn.isOpen_inter_preimage
    (fun _ hx ↦ (h₁.continuousAt hx).continuousWithinAt) h₁.isOpen h₂.isOpen
  sublevel_subset x hx :=
    ⟨h₁.sublevel_subset hx, h₂.sublevel_subset ((h₁.nonpos_iff (h₁.sublevel_subset hx)).2 hx)⟩
  image_subset x hx := ⟨h₁.image_subset hx, by
    rw [mem_preimage, h₁.apply_of_mem_image x hx]
    exact h₂.image_subset hx⟩
  injOn x hx y hy h := h₁.injOn hx.1 hy.1 (h₂.injOn hx.2 hy.2 h)
  isLocalDiffeomorphAt x hx := (h₁.isLocalDiffeomorphAt x hx.1).comp (K := 𝓡 3)
    (P := X.manifold.carrier) (h₂.isLocalDiffeomorphAt _ hx.2)
  preservesOrientationAt x hx := (h₂.preservesOrientationAt _ hx.2).comp
    (h₁.preservesOrientationAt x hx.1)
    ((h₂.isLocalDiffeomorphAt _ hx.2).mdifferentiableAt (by simp))
    ((h₁.isLocalDiffeomorphAt x hx.1).mdifferentiableAt (by simp))
  image_sublevel := by rw [image_comp, h₁.image_sublevel, h₂.image_sublevel]
  apply_param y := by rw [comp_apply, h₁.apply_param, h₂.apply_param, comp_apply]
  apply_of_mem_image x hx := by
    rw [comp_apply, h₁.apply_of_mem_image x hx, h₂.apply_of_mem_image x hx]
  eventuallyEq_id x hx hf := by
    filter_upwards [h₁.eventuallyEq_id x hx hf, h₂.eventuallyEq_id x hx hf] with y e₁ e₂
    rw [comp_apply, e₁]
    exact e₂

/-- The twist along one disc is a twist of the sublevel. -/
theorem IsTwistDisc.exists_isSublevelTwist {a : ℝ × ℝ → S.surface.carrier}
    {φ : E3 → X.manifold.carrier} {ρ : ℝ} (h : X.IsTwistDisc f e a φ ρ) (hs : X.IsSplit S f e)
    (k : ℤ) : ∃ V, X.IsSublevelTwist f e (Band.twist a k) (cylinderTwist φ k) V := by
  have h' := IsTwistDisc.isSublevelTwist h h hs k 0
  rw [show cylinderTwist φ 0 = id from funext (cylinderTwist_zero h.injective)] at h'
  simp only [Band.twist_zero h.isBand] at h'
  exact ⟨_, h'⟩

/-- **The twists along finitely many discs are a twist of the sublevel.** -/
theorem exists_isSublevelTwist_composeMaps (hs : X.IsSplit S f e) : ∀ {N : ℕ}
    {a : Fin N → ℝ × ℝ → S.surface.carrier} {φ : Fin N → E3 → X.manifold.carrier} {ρ : Fin N → ℝ}
    (k : Fin N → ℤ), (∀ i, X.IsTwistDisc f e (a i) (φ i) (ρ i)) →
      ∃ V, X.IsSublevelTwist f e (composeMaps fun i ↦ Band.twist (a i) (k i))
        (composeMaps fun i ↦ cylinderTwist (φ i) (k i)) V
  | 0, _, _, _, _, _ => ⟨univ,
    { isOpen := isOpen_univ
      sublevel_subset := subset_univ _
      image_subset := subset_univ _
      injOn := injective_id.injOn
      isLocalDiffeomorphAt := fun x _ ↦
        (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞).isLocalDiffeomorph x
      preservesOrientationAt := fun x _ ↦ by
        show PreservesOrientation (mfderiv (𝓡 3) (𝓡 3) id x).toLinearMap _ _
        rw [mfderiv_id]
        exact preservesOrientation_id _
      image_sublevel := image_id _
      apply_param := fun _ ↦ rfl
      apply_of_mem_image := fun _ _ ↦ rfl
      eventuallyEq_id := fun _ _ _ ↦ .rfl }⟩
  | _ + 1, a, φ, ρ, k, h => by
    obtain ⟨V, hV⟩ := exists_isSublevelTwist_composeMaps hs (fun i ↦ k i.succ) fun i ↦ h i.succ
    obtain ⟨W, hW⟩ := (h 0).exists_isSublevelTwist hs (k 0)
    exact ⟨_, hV.comp hW⟩

end Canon.ColouredTriple

end

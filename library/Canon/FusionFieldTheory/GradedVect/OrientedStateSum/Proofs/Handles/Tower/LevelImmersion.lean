/-
A handlebody in space as the part below a level of the height.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SeamComparison
import Canon.Lemmas.FusionFieldTheory.Closed.HandlebodyImage

/-!
# A handlebody as the part below the level zero of the height

A bordism out of the empty surface which is a region realising a smooth handlebody lies in space
onto the points at which the height is at most zero, its end onto the level zero, preserving
orientation; the two homeomorphisms with the standard handlebody and surface are those of this
one immersion.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_levelImmersion`: **the immersion.**
-/

open Function Set Manifold3 BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ} {D : ClosedOrientedManifold 3} {H : Set D.carrier} {L : ClosedOrientedManifold 2}
  {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → D.toBordism.carrier}
  {lam : Fin g → ℝ}

/-- **The immersion.** See the module's doc. -/
theorem exists_levelImmersion (hlam : ∀ i, 0 ≤ lam i)
    (hreg : ∀ q, height g lam q = 0 → fderiv ℝ (height g lam) q ≠ 0)
    (hH : IsSmoothHandlebody g H)
    (hW : IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 D.orientation) H W j) :
    ∃ (Φ : W.carrier → EuclideanSpace ℝ (Fin 3)) (e : smoothHandlebody g ≃ₜ W.carrier)
      (s : Surface.StandardModel.carrier g ≃ₜ L.carrier),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ ∧ Injective Φ ∧
      (∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w)) ∧
      (∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w) ∧
      range Φ = {q | height g lam q ≤ 0} ∧ (∀ y, height g lam (Φ (W.outEnd y)) = 0) ∧
      (∀ q, Φ (e q) = q) ∧
      ∀ q : Surface.StandardModel.carrier g, W.outEnd (s q) = e ⟨q, le_of_eq q.2⟩ := by
  obtain ⟨Φ, hΦ, hi, hr, hd, ho, hend⟩ := exists_immersion_of_isSmoothHandlebody hH hW
  have hr' : range Φ = {q | height g lam q ≤ 0} := by
    ext q
    rw [hr]
    exact (height_le_zero_iff hlam q).symm
  have hend' : ∀ y, height g lam (Φ (W.outEnd y)) = 0 := fun y =>
    (height_eq_zero_iff hlam _).2 (hend y)
  have hmem : ∀ w, Φ w ∈ smoothHandlebody g := fun w => hr ▸ mem_range_self w
  have hsur : Surjective fun w => (⟨Φ w, hmem w⟩ : smoothHandlebody g) := fun q => by
    obtain ⟨w, hw⟩ := hr.ge q.2
    exact ⟨w, Subtype.ext hw⟩
  let e' : W.carrier ≃ₜ smoothHandlebody g :=
    (hΦ.continuous.subtype_mk hmem).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun w => (⟨Φ w, hmem w⟩ : smoothHandlebody g))
        ⟨fun _ _ h => hi (congrArg Subtype.val h), hsur⟩)
  let σ : L.carrier → Surface.StandardModel.carrier g := fun y => ⟨Φ (W.outEnd y), hend y⟩
  have hc : Continuous σ :=
    (hΦ.continuous.comp W.outEnd.continuous).subtype_mk _
  have hσ : Bijective σ := by
    refine ⟨fun y y' h => (Prod.ext_iff.1 (W.injective_outCollar (hi (congrArg Subtype.val h)))).2,
      fun q => ?_⟩
    obtain ⟨y, hy⟩ := exists_eq_outEnd hreg hΦ hd hr' ((height_eq_zero_iff hlam q).2 q.2)
    exact ⟨y, Subtype.ext hy⟩
  let s' : L.carrier ≃ₜ Surface.StandardModel.carrier g :=
    hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective σ hσ)
  have he : ∀ q, Φ (e'.symm q) = q := fun q => congrArg Subtype.val (e'.apply_symm_apply q)
  refine ⟨Φ, e'.symm, s'.symm, hΦ, hi, hd, ho, hr', hend', he, fun q => hi ?_⟩
  rw [he]
  exact congrArg Subtype.val (s'.apply_symm_apply q)

end FusionFieldTheory.Handles.Tower

/-
Bounding manifolds as the compact oriented manifolds with a given boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Checks.UncollaredBordism
import Canon.Lemmas.Links3.Bordism.BoundingOfBordism
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves

/-!
# Manifolds with a given boundary

A bounding manifold of a closed oriented manifold `Y` carries a collar of its boundary.  Every
compact oriented manifold with oriented boundary `Y` has such a collar, so these are the bounding
manifolds of `Y`.

## Main result

* `BordismB.isBoundary_iff_exists_bounding`
-/

open scoped Manifold ContDiff
open Function Manifold Set

noncomputable section

namespace BordismB

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {oY : Orientation (𝓡 m) Y} {o : Orientation (𝓡∂ (m + 1)) X} {j : Y → X}

/-- The bottom of a collar that reverses orientation is the oriented boundary. -/
theorem isBoundary_of_collar {c : EuclideanHalfSpace 1 × Y → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hc0 : ∀ y, c (halfLineMk 0, y) = j y) (hjb : range j = (𝓡∂ (m + 1)).boundary X)
    (hrev : (halfLine.prod oY).Reverses o c) :
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j ∧ oY.IsBoundary j o := by
  let W := bordismOfCollar hc hci hc0 hjb hrev
  obtain ⟨h1, h2⟩ := Checks.isOrientedCobordism_ends W
  have hj : Sum.elim W.inEnd W.outEnd ∘ Sum.inr = j := funext hc0
  exact ⟨hj ▸ h1.comp ContMDiff.inr, hj ▸ h2.comp_of_preserves ContMDiff.inr .inr
    (Sum.rec isEmptyElim fun y => ⟨y, rfl⟩) (Orientation.preserves_inr _ _)⟩

/-- **Bounding manifolds.**  A closed oriented manifold `Y` is, by a smooth map, the oriented
boundary of a compact oriented manifold `X` exactly when `X` is, by a diffeomorphism that preserves
orientation, a bounding manifold of `Y` whose collar starts with this map. -/
theorem isBoundary_iff_exists_bounding :
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j ∧ oY.IsBoundary j o ↔
      ∃ (B : Bounding (𝓡 m) Y oY) (d : X ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ B.carrier),
        o.Preserves B.orientation d ∧ ∀ y, d (j y) = B.collar (halfLineMk 0, y) := by
  constructor
  · rintro ⟨hj, h⟩
    obtain ⟨c, hc, hci, hc0, hrev⟩ := h.exists_collar_reverses hj
    let W := bordismOfCollar hc hci hc0 h.2.2.1 hrev
    exact ⟨Published3.Links.boundingOfBordism W, Published3.Links.boundingOfBordismDiffeomorph W,
      Published3.Links.preserves_boundingOfBordismDiffeomorph W,
      fun y => congrArg (Published3.Links.boundingOfBordismDiffeomorph W) (hc0 y).symm⟩
  · rintro ⟨B, d, hd, h0⟩
    have h1 (y) : d.symm (B.collar (halfLineMk 0, y)) = j y :=
      (congrArg d.symm (h0 y)).symm.trans (d.symm_apply_apply _)
    refine isBoundary_of_collar (c := d.symm ∘ B.collar)
      (fun p => (B.isLocalDiffeomorph_collar p).comp _ _ (d.symm.isLocalDiffeomorph _))
      (d.symm.injective.comp B.injective_collar) h1 ?_ fun p =>
        Orientation.PreservesAt.comp (hd.diffeomorph_symm _).neg (B.reverses_collar p)
          (d.symm.mdifferentiable (by simp) _)
          ((B.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))
    rw [← d.symm.isLocalDiffeomorph.image_boundary (by simp) d.symm.surjective, B.boundary_eq,
      image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨(halfLineMk 0, y), by simp [halfLineMk], h1 y⟩
    · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
      obtain rfl : t = halfLineMk 0 := halfLine_ext (by simpa [halfLineCoord, halfLineMk] using ht)
      exact ⟨y, (h1 y).symm⟩

end BordismB

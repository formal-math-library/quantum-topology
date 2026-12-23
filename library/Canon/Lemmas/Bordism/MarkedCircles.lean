/-
Closed oriented one-manifolds with one marked point on every circle.
-/
import Canon.Lemmas.Bordism.PuncturedPieceDiffeo
import Canon.Lemmas.Manifold.MoveMarked

/-!
# Closed oriented one-manifolds with a marked point on every circle

Two closed oriented one-manifolds with equally many circles, each with a set of marked points
that has exactly one point on every circle, are diffeomorphic by an orientation-preserving
diffeomorphism which carries the marked points to the marked points: any orientation-preserving
diffeomorphism (`BordismB.ClosedOrientedManifold.exists_diffeomorph_preserves_of_card_eq`) is
corrected on every circle by a diffeomorphism that moves one point to another
(`Manifold.exists_diffeomorph_image_eq_of_existsUnique_mk`).

## Main results

* `BordismB.ClosedOrientedManifold.exists_diffeomorph_preserves_image_eq`: the statement above.
-/

open scoped Manifold ContDiff
open Set Function

namespace BordismB

namespace ClosedOrientedManifold

/-- **Circles with marked points.**  Let `L` and `L'` be closed oriented one-manifolds with the
same number of circles, and let `Y` and `Y'` be sets of points of `L` and of `L'` with exactly
one point on every circle.  There is an orientation-preserving diffeomorphism from `L` onto `L'`
which maps `Y` onto `Y'`. -/
theorem exists_diffeomorph_preserves_image_eq (L L' : ClosedOrientedManifold 1)
    (h : Fintype.card (ConnectedComponents L.carrier) =
      Fintype.card (ConnectedComponents L'.carrier))
    {Y : Set L.carrier} {Y' : Set L'.carrier}
    (hY : ∀ c : ConnectedComponents L.carrier, ∃! x, x ∈ Y ∧ ConnectedComponents.mk x = c)
    (hY' : ∀ c : ConnectedComponents L'.carrier, ∃! x, x ∈ Y' ∧ ConnectedComponents.mk x = c) :
    ∃ g : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier,
      L.orientation.Preserves L'.orientation g ∧ g '' Y = Y' := by
  obtain ⟨g₀, hg₀⟩ := exists_diffeomorph_preserves_of_card_eq L L' h
  have hmap : ∀ {x y : L.carrier}, ConnectedComponents.mk x = ConnectedComponents.mk y →
      ConnectedComponents.mk (g₀ x) = ConnectedComponents.mk (g₀ y) := fun {x y} hxy =>
    congrArg g₀.continuous.connectedComponentsMap hxy
  have hmap' : ∀ {x y : L'.carrier}, ConnectedComponents.mk x = ConnectedComponents.mk y →
      ConnectedComponents.mk (g₀.symm x) = ConnectedComponents.mk (g₀.symm y) := fun {x y} hxy =>
    congrArg g₀.symm.continuous.connectedComponentsMap hxy
  have hY₁ : ∀ c : ConnectedComponents L'.carrier,
      ∃! x, x ∈ g₀ '' Y ∧ ConnectedComponents.mk x = c := by
    intro c
    obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, ⟨hx, hxc⟩, hxu⟩ := hY (ConnectedComponents.mk (g₀.symm y'))
    refine ⟨g₀ x, ⟨mem_image_of_mem _ hx, ?_⟩, ?_⟩
    · have := hmap hxc
      rwa [g₀.apply_symm_apply] at this
    · rintro z ⟨⟨x', hx', rfl⟩, hz⟩
      have := hmap' hz
      rw [g₀.symm_apply_apply] at this
      rw [hxu x' ⟨hx', this⟩]
  have : LocallyConnectedSpace L'.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) L'.carrier
  obtain ⟨φ, hφ, -, hφo⟩ := Manifold.exists_diffeomorph_image_eq_of_existsUnique_mk
    (I := 𝓡 1) (M := L'.carrier) (fun x => BoundarylessManifold.isInteriorPoint) hY₁ hY'
  refine ⟨g₀.trans φ, hg₀.diffeomorph_trans (hφo L'.orientation), ?_⟩
  rw [Diffeomorph.coe_trans, image_comp, hφ]

end ClosedOrientedManifold

end BordismB

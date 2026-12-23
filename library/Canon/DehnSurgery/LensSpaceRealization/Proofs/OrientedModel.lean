/-
Manifolds homeomorphic to lens spaces are oriented lens spaces.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Manifold3.OrientedLensSpace
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Oriented lens spaces from homeomorphisms

## Main results

* `FarFloer.LensSpace.exists_isOrientedLensSpace_of_homeomorph`: an oriented manifold
  homeomorphic to `L(n, q)` is an oriented lens space `L(n, q')`.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- Either orientation of a smooth manifold homeomorphic to `L(n, q)` makes it an oriented lens
space `L(n, q')`.

Route: the homeomorphism is homotopic to a diffeomorphism by the uniqueness of smooth structures,
which carries the projection of the sphere over; the opposite orientation has `q' = -q`. -/
theorem exists_isOrientedLensSpace_of_homeomorph {n : ℕ} {q : ℤ} (hn : 1 ≤ n)
    (hq : IsCoprime (n : ℤ) q) {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    (oL : Manifold.Orientation (𝓡 3) L) (g : L ≃ₜ Manifold3.LensSpace n q) :
    ∃ q' : ℤ, Manifold3.IsOrientedLensSpace n q' oL := by
  obtain ⟨cs, hs, hloc⟩ := Manifold3.LensSpace.exists_chartedSpace_isManifold_smooth n hn q hq
  let _ := cs
  have := hs
  have hmk : Manifold3.IsLensSpaceProjection (𝓡 3) n q (Manifold3.LensSpace.mk n q) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  have := hmk.compactSpace
  have := hmk.t2Space (by omega)
  have := hmk.connectedSpace
  have : ConnectedSpace L := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Φ, -, -⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic g.symm
    isClosed_empty (Set.empty_subset _)
  have hπ := hmk.comp_diffeomorph Φ
  obtain ⟨o, ho⟩ := hπ.exists_orientation
  have ec : Manifold3.complexCoordinates = Manifold3.coordSphere :=
    funext fun x => Subtype.ext rfl
  have hπ' : Manifold3.IsLensSpaceProjection (𝓡 3) n q
      ((((Φ : _ → L) ∘ Manifold3.LensSpace.mk n q) ∘ Manifold3.coordSphere.symm) ∘
        Manifold3.coordSphere) := by
    rwa [Function.comp_assoc, show
      (Manifold3.coordSphere.symm : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ∘ Manifold3.coordSphere = id from
      funext Manifold3.coordSphere.symm_apply_apply, Function.comp_id]
  rcases Manifold.Orientation.eq_or_eq_neg oL o with rfl | rfl
  · exact ⟨q, hn, _, by rwa [ec], ho⟩
  · obtain ⟨π', hπ'', ho'⟩ := Manifold3.exists_projection_neg hπ' ho (Int.ModEq.refl (-q))
    exact ⟨-q, hn, π', by rwa [ec], ho'⟩

end FarFloer.LensSpace

end

/-
Every bordism with corners between slabs is the square of a 2-cell.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedTwoSlab
import Canon.Bridge.Proofs.Bord2.Geometry.Equivalence

/-!
# Squares reach every class

The classes of oriented bordisms with corners between the slabs of two Moore bordisms are all
classes of squares of 2-cells between the Moore bordisms.

## Main results

* `Bridge.Bord2.orientedSquareClass_surjective`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

/-- Every class of bordisms with corners between slabs is that of a 2-cell. -/
theorem orientedSquareClass_surjective {X Y : BordismPoints ℤˣ} (M N : MooreBordism X Y) :
    Surjective (orientedSquareClass (M := M) (N := N)) := fun a => by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨R, Φ, hΦ, η, hη, hs, ht, hi, ho⟩ := exists_twoBordism (M := orientedPoints X)
    (N := orientedPoints Y) (Diffeomorph.refl (𝓡 0) X.toSubmanifold.Space ∞)
    (Diffeomorph.refl (𝓡 0) Y.toSubmanifold.Space ∞) W
    (Diffeomorph.refl (𝓡∂ 1) (Slab M) ∞)
    (Manifold.Orientation.preserves_comap _ _ (contMDiff_slabPoint.of_le (by simp))
      bijective_mfderiv_slabPoint)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (Diffeomorph.refl (𝓡∂ 1) (Slab N) ∞)
    (Manifold.Orientation.preserves_comap _ _ (contMDiff_slabPoint.of_le (by simp))
      bijective_mfderiv_slabPoint)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  refine ⟨TwoCell.mk R, (BordismB.TwoBordism.Class.mk_eq_mk_iff.2
    ⟨Φ, hΦ, η, hη, hs, ht, fun p hp => ?_, fun p hp => ?_⟩).symm⟩
  · exact (hi p hp).trans (congrArg (squareInCollar R)
      (Prod.ext rfl (sideDiffeomorph_refl X p.2)))
  · exact (ho p hp).trans (congrArg (squareOutCollar R)
      (Prod.ext rfl (sideDiffeomorph_refl Y p.2)))

end Bridge.Bord2

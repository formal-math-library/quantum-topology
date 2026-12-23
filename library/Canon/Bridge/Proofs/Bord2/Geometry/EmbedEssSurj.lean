/-
Every bordism between signed points is isomorphic to a slab.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedBordism
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedSlab
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus

/-!
# Bordisms between signed points as slabs

Every collared oriented bordism from one set of signed points of `ℓ²` to another is isomorphic,
by an orientation-preserving diffeomorphism which respects the collars, to the slab of a Moore
bordism.  This is the essential surjectivity on 1-morphisms of the comparison of the Moore model
with collared bordisms.

## Main results

* `Bridge.Bord2.nonempty_collarDiffeo_orientedSlab`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

/-- Every oriented bordism between signed points is isomorphic to the slab of a Moore bordism. -/
theorem nonempty_collarDiffeo_orientedSlab {X Y : BordismPoints ℤˣ}
    (W : BordismB (orientedPoints X) (orientedPoints Y)) :
    ∃ Mo : MooreBordism X Y, Nonempty (CollarDiffeo W (orientedSlab Mo)) := by
  obtain ⟨Mo, ψ, hψ, ⟨η, hη, hi⟩, η', hη', ho⟩ := exists_moore W
    (Diffeomorph.refl (𝓡 0) X.toSubmanifold.Space ∞) (Manifold.Orientation.Preserves.id _)
    (Diffeomorph.refl (𝓡 0) Y.toSubmanifold.Space ∞) (Manifold.Orientation.Preserves.id _)
  exact ⟨Mo, ⟨ψ, fun x => preservesAt_slab (ψ.mdifferentiable (by simp) x) (hψ x),
    ⟨η, hη, hi⟩, ⟨η', hη', ho⟩⟩⟩

end Bridge.Bord2

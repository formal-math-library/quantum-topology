/-
Forgetting the orientation of a bordism: further compatibilities.
-/
import Canon.Bordism.Unoriented.Forget

/-!
# Forgetting orientations: further compatibilities

Complements to the forgetful map `BordismB.Hom.forget` from classes of oriented bordisms to
classes of unoriented bordisms: forgetting the orientations is compatible with the composition
relation, the disjoint union of classes and the classes of the bordisms attached to
diffeomorphisms.

## Main results

* `BordismB.Hom.IsComp.forget`, `BordismB.Hom.forget_tensor`, `BordismB.Hom.forget_ofDiffeo`:
  composites, disjoint unions and the classes of the bordisms attached to diffeomorphisms are
  kept.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

namespace Hom

/-- Forgetting the orientations carries a composite of classes to a composite of classes. -/
theorem IsComp.forget {f : Hom M N} {g : Hom N P} {h : Hom M P} (H : IsComp f g h) :
    Unoriented.BordismB.Hom.IsComp f.forget g.forget h.forget := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, hX⟩ := H
  exact ⟨W₁.forget, W₂.forget, X.forget, j₁, j₂, rfl, rfl, rfl, hX.forget⟩

/-- The class underlying the disjoint union of two classes of oriented bordisms is the disjoint
union of the underlying classes. -/
theorem forget_tensor (f : Hom M N) (g : Hom M' N') :
    (Hom.tensor f g).forget = Unoriented.BordismB.Hom.tensor f.forget g.forget := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  rfl

/-- The class underlying the class of the bordism of an orientation-preserving diffeomorphism
`f` is the class of the bordism of `f`. -/
theorem forget_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (Hom.ofDiffeo f hf).forget =
      Unoriented.BordismB.Hom.ofDiffeo (M := M.forget) (N := N.forget) f :=
  rfl

end Hom

end BordismB

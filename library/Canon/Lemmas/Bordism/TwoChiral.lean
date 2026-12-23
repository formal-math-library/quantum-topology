/-
A closed bordism between empty bordisms that is not equivalent to itself with the opposite
orientation.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SignatureQuadricModel
import Canon.Lemmas.Bordism.TwoOfClosed
import Canon.Lemmas.Manifold.Nilmanifold.Chiral
import Canon.Manifold.Orientation.ModelChange

/-!
# Equivalence of bordisms between bordisms is oriented

The Heisenberg nilmanifold has no diffeomorphism that reverses its orientation.  With its two
orientations it gives two bordisms from the empty surface to itself that are diffeomorphic, and the
diffeomorphisms respect all collars because the four faces have no points, but that are not
equivalent.

## Main result

* `BordismB.TwoBordism.exists_diffeomorph_not_equiv`: diffeomorphic bordisms that are not
  equivalent.
-/

open scoped Manifold ContDiff

namespace BordismB.TwoBordism

open Manifold (Nilmanifold ModelChange)
open ClosedOrientedManifold (empty)
open SignatureQuadric

/-- **Equivalence of bordisms between bordisms is oriented.**  There are two bordisms from the empty
surface to itself that are diffeomorphic and not equivalent. -/
theorem exists_diffeomorph_not_equiv :
    ∃ W W' : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)),
      Nonempty (W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier) ∧
        ¬ W.Equiv W' := by
  let X := ModelChange threeModel Nilmanifold fun _ => mem_source_threeModel _
  have : IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X :=
    ModelChange.isManifold _ _ contMDiffOn_threeModel contMDiffOn_threeModel_symm Nilmanifold _
  let D : Nilmanifold ≃ₘ^∞⟮𝓡 3, (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ X :=
    ModelChange.diffeomorph _ _ contMDiffOn_threeModel contMDiffOn_threeModel_symm Nilmanifold _
  have : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X :=
    ⟨fun x => ((D.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      (BoundarylessManifold.isInteriorPoint (x := D.symm x))⟩
  let o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X := ModelChange.orientation
    (contMDiffOn_threeModel.of_le (by simp)) (contMDiffOn_threeModel_symm.of_le (by simp))
    Nilmanifold.orientation
  have hD : Nilmanifold.orientation.Preserves o D := ModelChange.preserves_equiv _ _ _
  refine ⟨ofClosed _ _ X o, ofClosed _ _ X (-o), ⟨Diffeomorph.refl _ _ _⟩, ?_⟩
  rintro ⟨ψ, hψ, -⟩
  exact Nilmanifold.not_reverses ((D.trans ψ).trans D.symm).contMDiff
    ((hD.diffeomorph_trans hψ).diffeomorph_trans
      (Manifold.Orientation.preserves_neg_neg_iff.2 hD.diffeomorph_symm))

end BordismB.TwoBordism

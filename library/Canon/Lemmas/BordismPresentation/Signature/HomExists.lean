/-
1-morphisms of the componentwise-signature bordism bicategory over every surface.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.BordismPresentation.Signature.TwoBound

/-!
# 1-morphisms over every surface

The bounding surfaces of the two ends close up every oriented surface between two objects, and
the closed-up surface bounds componentwise, so the surface underlies a 1-morphism.

## Main results

* `BordismB.CSig.exists_hom`: every surface is the surface of a 1-morphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB.CSig

/-- Every oriented surface between the 1-manifolds of two objects has a closed-up surface. -/
theorem exists_isClosedUpSurface {A B : Obj} (S : BordismB A.manifold B.manifold) :
    ∃ (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (iIn : A.bounding.carrier → C.carrier) (iS : S.carrier → C.carrier)
      (iOut : B.bounding.reverse.carrier → C.carrier),
      IsClosedUpSurface A.bounding S B.bounding C iIn iS iOut := by
  obtain ⟨G, a₁, a₂, hG⟩ := exists_isGluing A.bounding S
  obtain ⟨C, c, iOut, hC⟩ := exists_isGluing G B.bounding.reverse
  exact ⟨C, c ∘ a₁, c ∘ a₂, iOut, G, a₁, a₂, c, hG, hC, rfl, rfl⟩

/-- **A 1-morphism over every surface.** -/
theorem exists_hom (A B : Obj) (S : BordismB A.manifold B.manifold) :
    ∃ f : Hom A B, f.bordism = S := by
  obtain ⟨C, iIn, iS, iOut, h⟩ := exists_isClosedUpSurface S
  obtain ⟨V, hV⟩ := exists_componentwise_twoBordism C
  exact ⟨⟨S, C, iIn, iS, iOut, h, V, hV⟩, rfl⟩

end BordismB.CSig

end

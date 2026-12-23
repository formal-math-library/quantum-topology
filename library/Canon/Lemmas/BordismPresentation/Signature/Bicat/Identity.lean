/-
Bounding data over the cylinders of objects.
-/
import Canon.Lemmas.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Operations
import Canon.Lemmas.BordismPresentation.Signature.Product.HomProduct

/-!
# Identity 1-morphisms

Over the cylinder of the 1-manifold of an object there are bounding data which make it a
product over the identity of the bounding surface.

## Main results

* `BordismPresentation.Signature.exists_idData`: the bounding data of an identity.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- A 1-morphism over a given surface gives bounding data over it. -/
theorem exists_homOver {A B : Obj} {S : BordismB A.manifold B.manifold} {P : CSig.Hom A B → Prop}
    (h : ∃ h : CSig.Hom A B, h.bordism = S ∧ P h) : ∃ d : HomOver A B S, P d.toHom := by
  obtain ⟨⟨T, K, i, j, o, hK, V, hV⟩, rfl, hP⟩ := h
  exact ⟨⟨K, i, j, o, hK, V, hV⟩, hP⟩

/-- **Identities**: over the cylinder there are bounding data of a product over the identity. -/
theorem exists_idData (A : Obj) :
    ∃ d : HomOver A A (BordismB.cylinder A.manifold), d.toHom.IsProductOver id :=
  exists_homOver (exists_hom_isProductOver (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.preserves_diffeomorph_refl _) ⟨1, one_pos, fun _ _ _ => rfl⟩
    (isProduct_cylinderChart A.manifold))

end BordismPresentation.Signature

end

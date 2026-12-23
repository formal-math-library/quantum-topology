/-
Bounding data on the cylinders of diffeomorphisms of objects.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Identity
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Companions

/-!
# Bounding data of companions

The cylinder read through a diffeomorphism of objects is the surface of a product over the
diffeomorphism of the bounding surfaces, which carries collar to collar near the boundary.

## Main results

* `BordismPresentation.Signature.nonempty_companionData`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- Bounding data on the cylinders of diffeomorphisms of objects exist. -/
theorem nonempty_companionData (O : Operations) : Nonempty (CompanionData O) := by
  have h : ∀ {A B : Obj} (φ : TightMap A B),
      ∃ d : HomOver A B (BordismB.ofDiffeo φ.under.1 φ.under.2),
        d.toHom.IsProductOver φ.bound := fun {A B} φ => by
    obtain ⟨hφ, ε, hε, -, hb⟩ := φ.isOver
    exact exists_homOver (exists_hom_isProductOver φ.bound hφ
      ⟨ε, hε, fun t y ht => hb (t, y) ht⟩ (isProduct_ofDiffeoChart φ.under.1 φ.under.2))
  choose d hd using @h
  exact ⟨⟨fun φ => d φ, fun φ => hd φ⟩⟩

end BordismPresentation.Signature

end

/-
The morphisms of the bordism category which are classes of diffeomorphisms.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.Dagger
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Classes of diffeomorphisms

The classes attached to orientation-preserving diffeomorphisms, as a property of morphisms of the
bordism category: it contains the identities, is closed under composition and is kept by the
reversal of bordisms.

## Main definitions

* `BordismPresentation.Generation.diffeoClasses m`: the morphisms attached to diffeomorphisms.

## Main results

* `diffeoClasses.reverse`: reversal keeps the property.
* `diffeoClasses.exists_eq_relabel`: a translate of the class of a bordism by such morphisms is
  the class of the relabelled bordism.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Generation

/-- The morphisms of the bordism category which are attached to orientation-preserving
diffeomorphisms. -/
def diffeoClasses (m : ℕ) : MorphismProperty (ClosedOrientedManifold m) :=
  fun M N x => ∃ (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f), x = Hom.ofDiffeo f hf

variable {m : ℕ}

instance : (diffeoClasses m).IsMultiplicative where
  id_mem M := ⟨Diffeomorph.refl (𝓡 m) M.carrier ∞, preserves_refl M, rfl⟩
  comp_mem := by
    rintro M N P _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f.trans g, _, Hom.ofDiffeo_comp_ofDiffeo f hf g hg⟩

variable {M N M' N' : ClosedOrientedManifold m}

namespace diffeoClasses

/-- The class attached to a diffeomorphism is one. -/
theorem ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    diffeoClasses m (Hom.ofDiffeo f hf : M ⟶ N) :=
  ⟨f, hf, rfl⟩

/-- The reverse of the class attached to a diffeomorphism is one. -/
theorem reverse {x : M ⟶ N} (hx : diffeoClasses m x) :
    diffeoClasses m (Hom.reverse x : N ⟶ M) := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨f.symm, _, Hom.reverse_ofDiffeo f hf⟩

/-- A translate of the class of a bordism by classes attached to diffeomorphisms is the class of
the bordism relabelled at both ends by these diffeomorphisms. -/
theorem exists_eq_relabel (W : BordismB M N) {a : M' ⟶ M} {b : N ⟶ N'} (ha : diffeoClasses m a)
    (hb : diffeoClasses m b) :
    ∃ (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) (hf : M'.orientation.Preserves M.orientation f)
      (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (hg : N.orientation.Preserves N'.orientation g),
      a ≫ (Hom.mk W : M ⟶ N) ≫ b = Hom.mk ((W.relabelOut g hg).relabelIn f hf) := by
  obtain ⟨f, hf, rfl⟩ := ha
  obtain ⟨g, hg, rfl⟩ := hb
  refine ⟨f, hf, g, hg, ?_⟩
  rw [← Hom.ofDiffeo_comp_mk, ← Hom.mk_comp_ofDiffeo]
  rfl

end diffeoClasses

end BordismPresentation.Generation

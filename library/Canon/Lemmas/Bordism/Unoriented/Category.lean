/-
First properties of the unoriented bordism category.
-/
import Canon.Bordism.Unoriented.Category

/-!
# Morphisms and composition in the bordism category

The morphisms of the bordism category are classes of bordisms.  This file says when two
bordisms have the same class, and computes composites on representatives: the composite of the
classes of `W₁` and `W₂` is the class of `X` exactly when `X` is a gluing of `W₁` and `W₂`.
Composing with the class of the bordism attached to a diffeomorphism relabels an end, and that
class is an isomorphism.
-/

namespace Unoriented

open CategoryTheory

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N P : ClosedManifold m}

namespace Hom

/-- Two bordisms have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff {W W' : BordismB M N} : mk W = mk W' ↔ W.Equiv W' :=
  Quotient.eq

/-- Equivalent bordisms have the same class. -/
theorem mk_eq_mk {W W' : BordismB M N} (h : W.Equiv W') : mk W = mk W' :=
  mk_eq_mk_iff.2 h

/-- The class of `X` is a composite of the classes of `W₁` and `W₂` exactly when `X` is a gluing
of `W₁` and `W₂`. -/
theorem isComp_mk_iff {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} :
    IsComp (mk W₁) (mk W₂) (mk X) ↔
      ∃ (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier), IsGluing W₁ W₂ X j₁ j₂ := by
  constructor
  · rintro ⟨W₁', W₂', X', j₁, j₂, h₁, h₂, h₃, h⟩
    exact h.congr (mk_eq_mk_iff.1 h₁) (mk_eq_mk_iff.1 h₂) (mk_eq_mk_iff.1 h₃)
  · rintro ⟨j₁, j₂, h⟩
    exact ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, h⟩

/-- The composite of the classes of two bordisms is the class of any gluing of them. -/
theorem mk_comp_mk_eq_of_isGluing {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    (mk W₁).comp (mk W₂) = mk X :=
  comp_eq_of_isComp (isComp_mk_iff.2 ⟨j₁, j₂, h⟩)

/-- The composite of the classes of two bordisms is the class of the glued bordism. -/
theorem mk_comp_mk (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (mk W₁).comp (mk W₂) = mk (glue W₁ W₂) :=
  mk_comp_mk_eq_of_isGluing (isGluing_glue W₁ W₂)

/-- The composite of the classes of `W₁` and `W₂` is the class of `X` exactly when `X` is a
gluing of `W₁` and `W₂`. -/
theorem mk_comp_mk_eq_mk_iff {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} :
    (mk W₁).comp (mk W₂) = mk X ↔
      ∃ (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier), IsGluing W₁ W₂ X j₁ j₂ := by
  rw [← isComp_mk_iff]
  exact ⟨fun h => h ▸ isComp_comp _ _, comp_eq_of_isComp⟩

section OfDiffeo

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)

/-- Composing the class of a bordism with the class of the bordism attached to a diffeomorphism
of its target relabels the outgoing end. -/
theorem mk_comp_mk_ofDiffeo (W : BordismB P M) :
    (mk W).comp (mk (ofDiffeo f)) = mk (W.relabelOut f) := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W (ofDiffeo f)
  rw [mk_comp_mk_eq_of_isGluing h]
  exact mk_eq_mk h.equiv_relabelOut_of_ofDiffeo

/-- Composing the class of the bordism attached to a diffeomorphism of the source of a bordism
with the class of that bordism relabels the incoming end. -/
theorem mk_ofDiffeo_comp_mk (W : BordismB N P) :
    (mk (ofDiffeo f)).comp (mk W) = mk (W.relabelIn f) := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing (ofDiffeo f) W
  rw [mk_comp_mk_eq_of_isGluing h]
  exact mk_eq_mk h.equiv_relabelIn_of_ofDiffeo

/-- The class of the bordism attached to a composite of diffeomorphisms is the composite of the
classes of the bordisms attached to them. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo_eq (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) :
    (mk (ofDiffeo f)).comp (mk (ofDiffeo g)) = mk (ofDiffeo (f.trans g)) := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_ofDiffeo f g
  exact mk_comp_mk_eq_of_isGluing hj

/-- The class of the bordism attached to a diffeomorphism, followed by the class of the bordism
attached to its inverse, is the class of the cylinder. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo_symm :
    (mk (ofDiffeo f)).comp (mk (ofDiffeo f.symm)) = id M := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_ofDiffeo_symm f
  exact mk_comp_mk_eq_of_isGluing hj

end OfDiffeo

end Hom

/-- The class of the bordism attached to a diffeomorphism is an isomorphism of the bordism
category; its inverse is the class of the bordism attached to the inverse diffeomorphism. -/
theorem isIso_mk_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    IsIso (X := M) (Y := N) (Hom.mk (ofDiffeo f)) :=
  ⟨⟨Hom.mk (ofDiffeo f.symm), Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f,
    Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f.symm⟩⟩

end BordismB

end Unoriented

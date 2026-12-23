/-
First properties of the oriented bordism category.
-/
import Canon.Bordism.Category

/-!
# Morphisms and composition in the bordism category

The morphisms of the bordism category are classes of bordisms.  This file says when two
bordisms have the same class, and computes composites on representatives: the composite of the
classes of `W₁` and `W₂` is the class of `X` exactly when `X` is a gluing of `W₁` and `W₂`.
Composing with the class of the bordism attached to a diffeomorphism relabels an end, and that
class is an isomorphism.
-/

open CategoryTheory

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

namespace Hom

/-- Two bordisms have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff {W W' : BordismB M N} : mk W = mk W' ↔ W.Equiv W' :=
  Quotient.eq

/-- Equivalent bordisms have the same class. -/
theorem mk_eq_mk {W W' : BordismB M N} (h : W.Equiv W') : mk W = mk W' :=
  mk_eq_mk_iff.2 h

/-- A property of classes of bordisms holds for all of them if it holds for the class of every
bordism. -/
theorem induction_on {p : Hom M N → Prop} (f : Hom M N) (h : ∀ W : BordismB M N, p (mk W)) :
    p f := by
  obtain ⟨W, rfl⟩ := exists_rep f
  exact h W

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

/-- The composite of the classes of `W₁` and `W₂` is the class of `X` exactly when `X` is
equivalent to the glued bordism. -/
theorem mk_comp_mk_eq_mk_iff_equiv {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} :
    (mk W₁).comp (mk W₂) = mk X ↔ (glue W₁ W₂).Equiv X := by
  rw [mk_comp_mk, mk_eq_mk_iff]

section OfDiffeo

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)

/-- Composing the class of a bordism with the class of the bordism attached to a diffeomorphism
of its target relabels the outgoing end. -/
theorem mk_comp_mk_ofDiffeo (W : BordismB P M) :
    (mk W).comp (mk (ofDiffeo f hf)) = mk (W.relabelOut f hf) := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W (ofDiffeo f hf)
  rw [mk_comp_mk_eq_of_isGluing h]
  exact mk_eq_mk h.equiv_relabelOut_of_ofDiffeo

/-- Composing the class of the bordism attached to a diffeomorphism of the source of a bordism
with the class of that bordism relabels the incoming end. -/
theorem mk_ofDiffeo_comp_mk (W : BordismB N P) :
    (mk (ofDiffeo f hf)).comp (mk W) = mk (W.relabelIn f hf) := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing (ofDiffeo f hf) W
  rw [mk_comp_mk_eq_of_isGluing h]
  exact mk_eq_mk h.equiv_relabelIn_of_ofDiffeo

/-- The class of the bordism attached to a composite of diffeomorphisms is the composite of the
classes of the bordisms attached to them. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo_eq (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g)
    (h : M.orientation.Preserves P.orientation (f.trans g)) :
    (mk (ofDiffeo f hf)).comp (mk (ofDiffeo g hg)) = mk (ofDiffeo (f.trans g) h) := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_ofDiffeo f hf g hg h
  exact mk_comp_mk_eq_of_isGluing hj

/-- The class of the bordism attached to a diffeomorphism, followed by the class of the bordism
attached to its inverse, is the class of the cylinder. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo_symm
    (hf' : N.orientation.Preserves M.orientation f.symm) :
    (mk (ofDiffeo f hf)).comp (mk (ofDiffeo f.symm hf')) = id M := by
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_ofDiffeo_symm f hf hf'
  exact mk_comp_mk_eq_of_isGluing hj

end OfDiffeo

end Hom

/-- A morphism of the bordism category is a class of bordisms. -/
theorem hom_def (M N : ClosedOrientedManifold m) : (M ⟶ N) = Hom M N :=
  rfl

/-- Composition in the bordism category is composition of classes of bordisms. -/
theorem comp_def (f : M ⟶ N) (g : N ⟶ P) : f ≫ g = Hom.comp f g :=
  rfl

/-- The identity of `M` in the bordism category is the class of the cylinder over `M`. -/
theorem id_def (M : ClosedOrientedManifold m) : 𝟙 M = Hom.mk (cylinder M) :=
  rfl

/-- The class of the bordism attached to an orientation-preserving diffeomorphism is an
isomorphism of the bordism category; its inverse is the class of the bordism attached to the
inverse diffeomorphism. -/
theorem isIso_mk_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    IsIso (X := M) (Y := N) (Hom.mk (ofDiffeo f hf)) := by
  have hf' : N.orientation.Preserves M.orientation f.symm :=
    preserves_symm f hf
  have hf'' : M.orientation.Preserves N.orientation f.symm.symm := hf
  exact ⟨⟨Hom.mk (ofDiffeo f.symm hf'), Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f hf hf',
    Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f.symm hf' hf''⟩⟩

end BordismB

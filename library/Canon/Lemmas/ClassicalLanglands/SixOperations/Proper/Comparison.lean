import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Comparing two direct images

Formal steps in comparing `f_!` with `f_*` for a proper map. A natural map `M ⟶ f^! f_* M`
transposes to a natural map `f_! M ⟶ f_* M` which vanishes exactly where the first does; and
whether a natural map between two functors is invertible over an open set of the target can be
checked on the objects extended from the preimage of that open set.

## Main results

* `CategoryTheory.Adjunction.transposeUnit`, `CategoryTheory.Adjunction.transposeUnit_app_eq_zero_iff`
* `CategoryTheory.Adjunction.restrictTransformation`,
  `CategoryTheory.Adjunction.isIso_map_app_of_isIso_restrictTransformation`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

open Category Limits

section Transpose

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
  {R : D ⥤ C} (adj : F ⊣ R) (η : 𝟭 C ⟶ G ⋙ R)

/-- A natural map `X ⟶ R (G X)` as a natural map `F X ⟶ G X`. -/
def transposeUnit : F ⟶ G where
  app X := (adj.homEquiv X (G.obj X)).symm (η.app X)
  naturality X Y f := by
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
    exact congrArg _ (η.naturality f)

/-- The transpose vanishes exactly where the map does. -/
theorem transposeUnit_app_eq_zero_iff [HasZeroMorphisms C] [HasZeroMorphisms D]
    [R.PreservesZeroMorphisms] (X : C) : (transposeUnit adj η).app X = 0 ↔ η.app X = 0 := by
  have h0 : (adj.homEquiv X (G.obj X)) 0 = 0 := by simp [homEquiv_unit]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (adj.homEquiv X (G.obj X)) h
    rw [h0] at h'
    exact ((adj.homEquiv X (G.obj X)).apply_symm_apply (η.app X)).symm.trans h'
  · change (adj.homEquiv X (G.obj X)).symm (η.app X) = 0
    rw [h, ← h0, Equiv.symm_apply_apply]

end Transpose

section Restrict

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {C' : Type u₃}
  [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D'] {r : C ⥤ C'} {s : C' ⥤ C} (adj : r ⊣ s)
  [IsIso adj.counit] {r' : D ⥤ D'} {F G : C ⥤ D} {F' G' : C' ⥤ D'}
  (eF : F ⋙ r' ≅ r ⋙ F') (eG : G ⋙ r' ≅ r ⋙ G') (θ : F ⟶ G)

/-- The natural map induced over an open set, on objects extended from it. -/
noncomputable def restrictTransformation : F' ⟶ G' where
  app L := F'.map (inv (adj.counit.app L)) ≫ eF.inv.app (s.obj L) ≫ r'.map (θ.app (s.obj L)) ≫
    eG.hom.app (s.obj L) ≫ G'.map (adj.counit.app L)
  naturality L M f := by
    have h₁ : f ≫ inv (adj.counit.app M) = inv (adj.counit.app L) ≫ r.map (s.map f) := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
      exact (adj.counit_naturality f).symm
    have h₂ : F'.map (r.map (s.map f)) ≫ eF.inv.app (s.obj M) =
        eF.inv.app (s.obj L) ≫ r'.map (F.map (s.map f)) := eF.inv.naturality (s.map f)
    have h₃ : r'.map (G.map (s.map f)) ≫ eG.hom.app (s.obj M) =
        eG.hom.app (s.obj L) ≫ G'.map (r.map (s.map f)) := eG.hom.naturality (s.map f)
    rw [← F'.map_comp_assoc, h₁, F'.map_comp_assoc, reassoc_of% h₂, ← r'.map_comp_assoc,
      θ.naturality, r'.map_comp_assoc, reassoc_of% h₃, ← G'.map_comp, adj.counit_naturality,
      G'.map_comp]
    simp only [Category.assoc]

/-- If the induced map is invertible, the map is invertible over the open set. -/
theorem isIso_map_app_of_isIso_restrictTransformation
    [IsIso (restrictTransformation adj eF eG θ)] (X : C) : IsIso (r'.map (θ.app X)) := by
  have hs : IsIso (r'.map (θ.app (s.obj (r.obj X)))) := by
    have h : IsIso (F'.map (inv (adj.counit.app (r.obj X))) ≫ eF.inv.app (s.obj (r.obj X)) ≫
        r'.map (θ.app (s.obj (r.obj X))) ≫ eG.hom.app (s.obj (r.obj X)) ≫
          G'.map (adj.counit.app (r.obj X))) :=
      inferInstanceAs (IsIso ((restrictTransformation adj eF eG θ).app (r.obj X)))
    simpa using h
  have hr : IsIso (r.map (adj.unit.app X)) := by
    have e : r.map (adj.unit.app X) ≫ adj.counit.app (r.obj X) = 𝟙 (r.obj X) :=
      adj.left_triangle_components X
    have : IsIso (r.map (adj.unit.app X) ≫ adj.counit.app (r.obj X)) := by
      rw [e]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (adj.counit.app (r.obj X))
  have hF : IsIso (r'.map (F.map (adj.unit.app X))) :=
    (NatIso.isIso_map_iff eF (adj.unit.app X)).2 (inferInstanceAs (IsIso (F'.map _)))
  have hG : IsIso (r'.map (G.map (adj.unit.app X))) :=
    (NatIso.isIso_map_iff eG (adj.unit.app X)).2 (inferInstanceAs (IsIso (G'.map _)))
  have : IsIso (r'.map (θ.app X) ≫ r'.map (G.map (adj.unit.app X))) := by
    rw [← r'.map_comp, ← θ.naturality, r'.map_comp]
    exact IsIso.comp_isIso' hF hs
  exact IsIso.of_isIso_comp_right _ (r'.map (G.map (adj.unit.app X)))

end Restrict

end CategoryTheory.Adjunction

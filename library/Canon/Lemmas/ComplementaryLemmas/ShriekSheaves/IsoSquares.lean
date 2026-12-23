import Canon.InfinityCat.AdjointableSquare

/-!
# Squares with two parallel isomorphisms

An isomorphism has its inverse as left adjoint, so a commutative square in which two parallel maps
are isomorphisms is left adjointable.

## Main results

* `ComplementaryLemmas.isIso_mate_of_isIso_unit`: mates of invertible transformations.
* `ComplementaryLemmas.nonempty_comp_iso_id`
* `ComplementaryLemmas.isLeftAdjointable_of_isIso`
-/

universe w v u

open CategoryTheory Bicategory InfinityCat

namespace ComplementaryLemmas

/-- The mate of an invertible transformation is invertible if a unit and a counit are. -/
theorem isIso_mate_of_isIso_unit {B : Type u} [Bicategory.{w, v} B] {a b c d : B} {l₁ : a ⟶ b}
    {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} {adj₁ : l₁ ⊣ r₁} {adj₂ : l₂ ⊣ r₂} {g : a ⟶ c}
    {h : b ⟶ d} (h₁ : IsIso adj₁.unit) (h₂ : IsIso adj₂.counit) {β : r₁ ≫ g ⟶ h ≫ r₂}
    (hβ : IsIso β) : IsIso ((mateEquiv adj₁ adj₂).symm β) := by
  rw [mateEquiv_symm_apply']
  simp only [bicategoricalComp]
  infer_instance

/-- If the square of two copies of `r` and two identities has an invertible mate, then `l ≫ r ≅ 𝟙`
for a left adjoint `l` of `r`. -/
theorem nonempty_comp_iso_id {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    {adj : l ⊣ r} {l' r' : a ⟶ a} {adj' : l' ⊣ r'} (h : r' = 𝟙 a) {β : r ≫ r' ⟶ r ≫ r'}
    (hβ : IsIso ((mateEquiv adj adj').symm β)) : Nonempty (l ≫ r ≅ 𝟙 a) := by
  subst h
  exact ⟨(@asIso _ _ _ _ _ hβ).symm ≪≫ λ_ l' ≪≫
    (conjugateIsoEquiv (Adjunction.id a) adj').symm (Iso.refl _)⟩

attribute [local instance] Bicategory.homCategory

/-- A square of infinity-categories with two parallel isomorphisms is left adjointable. -/
theorem isLeftAdjointable_of_isIso {C D C' D' : SSet.QCat.{u}} {G : C ⟶ D} {U : C ⟶ C'}
    {V : D ⟶ D'} {G' : C' ⟶ D'} [IsIso G] [IsIso G'] (α : G ≫ V ≅ U ≫ G') :
    IsLeftAdjointable α := by
  let a {C D : SSet.QCat.{u}} (G : C ⟶ D) [IsIso G] := Equivalence.mkOfAdjointifyCounit
    (eqToIso (IsIso.inv_hom_id G).symm : 𝟙 D ≅ inv G ≫ G) (eqToIso (IsIso.hom_inv_id G))
  let b {C D : SSet.QCat.{u}} (G : C ⟶ D) [IsIso G] : Bicategory.Adjunction (inv G) G :=
    { unit := (a G).unit.hom
      counit := (a G).counit.hom
      left_triangle := (a G).left_triangle_hom
      right_triangle := (a G).right_triangle_hom }
  exact ⟨_, _, b G, b G', isIso_mate_of_isIso_unit (a G).unit.isIso_hom (a G').counit.isIso_hom
    α.isIso_hom⟩

end ComplementaryLemmas

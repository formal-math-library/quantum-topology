import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.HomRows

/-!
# Triangle composites with copies of the adjoints

An adjunction presented with copies of the two adjoints gives one without copies: when the copies
are identified by invertible 2-morphisms and both triangle composites are invertible, moving the
unit along the identification makes both triangle composites of one pair invertible.

## Main definitions

* `HigherFusion.zigzag`, `HigherFusion.zagzig`: the two triangle composites.

## Main results

* `HigherFusion.isIso_zigzag_of_copy`, `HigherFusion.isIso_zagzig_of_copy`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} 1) C]
  {hS : ∀ a b : C, IsSegalSpace (homRow a b)} {a b : C}

variable (hS) in
/-- The identity morphism of an object. -/
def idObj (a : C) : HomCat hS a a :=
  ⟨((rowId a).app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit⟩

variable {l l' : HomCat hS a b} {r r' : HomCat hS b a}

/-- The first triangle composite. -/
noncomputable def zigzag (η : idObj hS a ⟶ compObj l r) (ε : compObj r l' ⟶ idObj hS b) :
    compObj (idObj hS a) l' ⟶ compObj l (idObj hS b) :=
  hcomp η (𝟙 l') ≫ eqToHom (compObj_assoc l r l') ≫ hcomp (𝟙 l) ε

/-- The second triangle composite. -/
noncomputable def zagzig (η : idObj hS a ⟶ compObj l r) (ε : compObj r' l ⟶ idObj hS b) :
    compObj r' (idObj hS a) ⟶ compObj (idObj hS b) r :=
  hcomp (𝟙 r') η ≫ eqToHom (compObj_assoc r' l r).symm ≫ hcomp ε (𝟙 r)

variable (α : r ⟶ r') (β : l' ⟶ l) [IsIso α] [IsIso β]

omit [IsIso α] in
/-- The first triangle composite of the moved unit is invertible. -/
theorem isIso_zigzag_of_copy (η : idObj hS a ⟶ compObj l r) (ε : compObj r' l ⟶ idObj hS b)
    (h : IsIso (zigzag η (hcomp α β ≫ ε))) : IsIso (zigzag (η ≫ hcomp (𝟙 l) α) ε) := by
  have e₁ : hcomp (η ≫ hcomp (𝟙 l) α) β =
      hcomp (𝟙 (idObj hS a)) β ≫ hcomp (η ≫ hcomp (𝟙 l) α) (𝟙 l) := by
    rw [← hcomp_comp, Category.id_comp, Category.comp_id]
  have e₂ : hcomp η (𝟙 l') ≫ hcomp (hcomp (𝟙 l) α) β = hcomp (η ≫ hcomp (𝟙 l) α) β := by
    rw [← hcomp_comp, Category.id_comp]
  have e₃ : hcomp (𝟙 l) (hcomp α β ≫ ε) = hcomp (𝟙 l) (hcomp α β) ≫ hcomp (𝟙 l) ε := by
    rw [← hcomp_comp, Category.id_comp]
  have key : zigzag η (hcomp α β ≫ ε) =
      hcomp (𝟙 (idObj hS a)) β ≫ zigzag (η ≫ hcomp (𝟙 l) α) ε := by
    rw [zigzag, zigzag, e₃, ← reassoc_of% (hcomp_assoc (𝟙 l) α β), reassoc_of% e₂,
      reassoc_of% e₁]
  rw [key] at h
  exact IsIso.of_isIso_comp_left (hcomp (𝟙 (idObj hS a)) β) _

/-- The second triangle composite of the moved unit is invertible. -/
theorem isIso_zagzig_of_copy (η : idObj hS a ⟶ compObj l r) (ε : compObj r' l ⟶ idObj hS b)
    (h : IsIso (zagzig η ε)) : IsIso (zagzig (η ≫ hcomp (𝟙 l) α) ε) := by
  have e₁ : hcomp (𝟙 (compObj r' l)) α ≫ hcomp ε (𝟙 r') =
      hcomp ε (𝟙 r) ≫ hcomp (𝟙 (idObj hS b)) α := by
    rw [← hcomp_comp, ← hcomp_comp, Category.id_comp, Category.comp_id, Category.comp_id,
      Category.id_comp]
  have e₂ : hcomp (𝟙 r') (η ≫ hcomp (𝟙 l) α) =
      hcomp (𝟙 r') η ≫ hcomp (𝟙 r') (hcomp (𝟙 l) α) := by
    rw [← hcomp_comp, Category.id_comp]
  have e₃ : hcomp (𝟙 r') (hcomp (𝟙 l) α) ≫ eqToHom (compObj_assoc r' l r').symm =
      eqToHom (compObj_assoc r' l r).symm ≫ hcomp (𝟙 (compObj r' l)) α := by
    have := hcomp_assoc (𝟙 r') (𝟙 l) α
    rw [hcomp_id] at this
    rw [comp_eqToHom_iff, Category.assoc, this]
    simp
  have key : zagzig (η ≫ hcomp (𝟙 l) α) ε = zagzig η ε ≫ hcomp (𝟙 (idObj hS b)) α := by
    rw [zagzig, zagzig, e₂, Category.assoc, reassoc_of% e₃, e₁]
    simp only [Category.assoc]
  rw [key]
  infer_instance

end HigherFusion

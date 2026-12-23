/-
The categories of 1-morphisms of a finite semisimple bicategory as finite semisimple categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Categories of 1-morphisms in a larger universe

The theorem that a finite semisimple 2-category is a 2-category of module categories asks for
module categories whose objects live in one universe large enough for the 1-morphisms and the
2-morphisms. `HomCat a b` is the category `a ⟶ b` with its objects placed there.

* `CategoryTheory.Linear.IsFiniteSemisimple.isIso_of_ne_zero`: Schur's lemma in a finite
  semisimple category.
* `CategoryTheory.Bicategory.HomCat.isFiniteAbelian`,
  `CategoryTheory.Bicategory.HomCat.isSemisimple`: `HomCat a b` is a finite semisimple abelian
  category when `a ⟶ b` is finite semisimple.
-/

universe w w' v u v₁ u₁

namespace CategoryTheory

open Limits

namespace Linear.IsFiniteSemisimple

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- In a finite semisimple category a non-zero morphism between simple objects is invertible. -/
theorem isIso_of_ne_zero (h : IsFiniteSemisimple k C) {S T : C} [Simple S] [Simple T]
    {t : S ⟶ T} (ht : t ≠ 0) : IsIso t := by
  have := h.1
  have hm : Mono t := Preadditive.mono_of_cancel_zero t fun {X} u hu => by
    obtain ⟨n, A, b, hA, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    have h0 : e.hom ≫ u = 0 := by
      refine SemisimpleAbelian.eq_zero_of_forall_ι_comp b.ι b.π (IsBilimit.total hb) _ fun j => ?_
      have := hA j
      by_contra hne
      exact IsPresemisimple.comp_ne_zero hne ht
        (by rw [Category.assoc, Category.assoc, hu, comp_zero, comp_zero])
    rwa [← cancel_epi e.hom, comp_zero]
  exact isIso_of_mono_of_nonzero ht

end Linear.IsFiniteSemisimple

namespace Bicategory

variable {B : Type u} [Bicategory.{w', v} B]

/-- The category of 1-morphisms `a ⟶ b`, with its objects in the universe of 1-morphisms joined
with that of 2-morphisms. -/
structure HomCat (a b : B) : Type (max v w') where
  /-- The object of `HomCat a b` of a 1-morphism. -/
  of ::
  /-- The 1-morphism. -/
  hom : a ⟶ b

namespace HomCat

variable {a b : B}

instance : Category.{w'} (HomCat a b) where
  Hom X Y := X.hom ⟶ Y.hom
  id X := 𝟙 X.hom
  comp f g := f ≫ g

variable [∀ a b : B, Preadditive (a ⟶ b)]

instance : Preadditive (HomCat a b) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.hom ⟶ Y.hom))
  add_comp _ _ _ _ _ _ := Preadditive.add_comp (C := (a ⟶ b)) _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := Preadditive.comp_add (C := (a ⟶ b)) _ _ _ _ _ _

/-- The functor to the category of 1-morphisms. -/
@[simps]
def forget : HomCat a b ⥤ (a ⟶ b) where
  obj X := X.hom
  map f := f

instance : (forget : HomCat a b ⥤ (a ⟶ b)).Additive where

variable {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

instance : Linear k (HomCat a b) where
  homModule X Y := inferInstanceAs (Module k (X.hom ⟶ Y.hom))
  smul_comp _ _ _ _ _ _ := Linear.smul_comp (C := (a ⟶ b)) _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := Linear.comp_smul (C := (a ⟶ b)) _ _ _ _ _ _

omit [∀ a b : B, Linear k (a ⟶ b)] in
/-- A bilimit bicone of 1-morphisms is one of objects of `HomCat a b`. -/
theorem exists_bicone {n : ℕ} {S : Fin n → HomCat a b} (c : Bicone fun i => (S i).hom)
    (hc : c.IsBilimit) :
    ∃ d : Bicone S, d.pt = ⟨c.pt⟩ ∧ Nonempty d.IsBilimit := by
  let d : Bicone S :=
    { pt := ⟨c.pt⟩, π := fun i => c.π i, ι := fun i => c.ι i, ι_π := fun i j => ?_ }
  · exact ⟨d, rfl, ⟨isBilimitOfTotal _
      (((forget (a := a) (b := b)).map_sum (fun i => d.π i ≫ d.ι i) Finset.univ).trans
        (IsBilimit.total (C := (a ⟶ b)) hc))⟩⟩
  by_cases hij : i = j
  · subst hij
    rw [dif_pos rfl, eqToHom_refl]
    exact bicone_ι_π_self c i
  · rw [dif_neg hij]
    exact bicone_ι_π_ne c hij

omit [∀ a b : B, Linear k (a ⟶ b)] in
/-- `HomCat a b` has finite biproducts when `a ⟶ b` has. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts (a ⟶ b)] :
    HasFiniteBiproducts (HomCat a b) :=
  ⟨fun n => ⟨fun S => by
    obtain ⟨d, -, ⟨hd⟩⟩ := exists_bicone (S := S) (biproduct.bicone fun i => (S i).hom)
      (biproduct.isBilimit _)
    exact HasBiproduct.mk ⟨d, hd⟩⟩⟩

variable (h : Linear.IsFiniteSemisimple k (a ⟶ b))
include h

/-- Schur's lemma in `HomCat a b`. -/
theorem isIso_of_ne_zero {S T : HomCat a b} (hS : Simple S.hom) (hT : Simple T.hom) {t : S ⟶ T}
    (ht : t ≠ 0) : IsIso t := by
  have : IsIso (C := (a ⟶ b)) t := h.isIso_of_ne_zero ht
  exact ⟨⟨inv (C := (a ⟶ b)) t, IsIso.hom_inv_id (C := (a ⟶ b)) t,
    IsIso.inv_hom_id (C := (a ⟶ b)) t⟩⟩

/-- Every object of `HomCat a b` is a direct sum of simple 1-morphisms. -/
theorem exists_decomposition (X : HomCat a b) : ∃ (n : ℕ) (S : Fin n → HomCat a b) (c : Bicone S),
    (∀ i, Simple (S i).hom) ∧ Nonempty c.IsBilimit ∧ Nonempty (X ≅ c.pt) := by
  have := h.1
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X.hom
  obtain ⟨d, hd, hd'⟩ := exists_bicone (S := fun i => HomCat.of (S i)) c hc
  refine ⟨n, fun i => ⟨S i⟩, d, hS, hd', ⟨?_ ≪≫ eqToIso hd.symm⟩⟩
  exact { hom := e.inv, inv := e.hom, hom_inv_id := e.inv_hom_id, inv_hom_id := e.hom_inv_id }

/-- `HomCat a b` is a finite abelian category. -/
theorem isFiniteAbelian : TensorCat.IsFiniteAbelian k (HomCat a b) := by
  have := h.1
  have := hasFiniteBiproducts (a := a) (b := b)
  obtain ⟨s, hs⟩ := h.2.2
  refine SemisimpleAbelian.isFiniteAbelian_of_schur k (fun X : HomCat a b => Simple X.hom)
    (fun hS hT t ht => isIso_of_ne_zero h hS hT ht) (fun S T _ _ => h.2.1 S.hom T.hom)
    (exists_decomposition h) (fun j => ⟨(s.equivFin.symm j).1⟩) fun A hA => Or.inr ?_
  obtain ⟨S, hS, ⟨e⟩⟩ := hs A.hom hA
  refine ⟨s.equivFin ⟨S, hS⟩, ⟨?_ ≪≫ eqToIso (by rw [Equiv.symm_apply_apply] :
    (⟨S⟩ : HomCat a b) = _)⟩⟩
  exact { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }

/-- `HomCat a b` is semisimple. -/
theorem isSemisimple : TensorCat.IsSemisimple (HomCat a b) :=
  SemisimpleAbelian.isSemisimple_of_schur (HomCat a b) (fun X => Simple X.hom)
    (fun hS hT _ ht => isIso_of_ne_zero h hS hT ht) (exists_decomposition h)

end HomCat

end Bicategory

end CategoryTheory

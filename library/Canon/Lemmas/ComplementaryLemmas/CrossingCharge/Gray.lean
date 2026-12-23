/-
The Gray monoid of a commutative monoid and an abelian group of 2-cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.Bicategory.DiscDeloopPairing

/-!
# `DiscDeloop G A` as a Gray monoid

The bicategory `DiscDeloop G A` is strict, and with zero cells it is a Gray monoid.
-/

universe u w

open CategoryTheory Bicategory CategoryTheory.Bicategory.DiscDeloop
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.CrossingCharge

section Plain

variable {G : Type u} {A : Type w} [AddCommGroup A]

instance (a b : DiscDeloop G A) : Subsingleton (a ⟶ b) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- `DiscDeloop G A` is a strict bicategory. -/
instance strict : Bicategory.Strict (DiscDeloop G A) where
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  leftUnitor_eqToIso _ := Iso.ext (val_injective (by simp))
  rightUnitor_eqToIso _ := Iso.ext (val_injective (by simp))
  associator_eqToIso _ _ _ := Iso.ext (val_injective (by simp))

/-- 1-cells with the same source and the same target are the same. -/
theorem heq_hom {a b c d : DiscDeloop G A} (h : a = c) (h' : b = d) (f : a ⟶ b) (g : c ⟶ d) :
    f ≍ g := by
  subst h h'
  exact heq_of_eq (Subsingleton.elim f g)

/-- 2-cells with the same value are the same. -/
theorem heq_of_val {a b c d : DiscDeloop G A} {f g : a ⟶ b} {f' g' : c ⟶ d} {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : val A η = val A θ) : η ≍ θ :=
  heq_of_eq (show (η : A) = θ from h)

/-- 2-cells that are the same have the same value. -/
theorem val_eq_of_heq {a b c d : DiscDeloop G A} {f g : a ⟶ b} {f' g' : c ⟶ d} {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : η ≍ θ) : val A η = val A θ :=
  eq_of_heq (show (η : A) ≍ (θ : A) from h)

theorem exists_eqToIso {a b : DiscDeloop G A} {f g : a ⟶ b} (e : f ≅ g) (h : val A e.hom = 0) :
    ∃ p, e = eqToIso p :=
  ⟨Subsingleton.elim f g, Iso.ext (val_injective (h.trans (by simp)))⟩

theorem exists_eqToHom {a b : DiscDeloop G A} {f g : a ⟶ b} (e : f ⟶ g) (h : val A e = 0) :
    ∃ p, e = eqToHom p :=
  ⟨Subsingleton.elim f g, val_injective (h.trans (by simp))⟩

end Plain

variable (G : Type u) (A : Type w) [AddCommMonoid G] [AddCommGroup A]

variable {G A} in
theorem val_lCounit (X : DiscDeloop G A) :
    val A ((tensorUnit G A).leftUnitor.counit.hom.as.app X) = 0 := by
  simp [tensorUnit, equivOfEq, Equivalence.mkOfAdjointifyCounit,
    adjointifyCounit, bicategoricalIsoComp]

variable {G A} in
theorem val_rCounit (X : DiscDeloop G A) :
    val A ((tensorUnit G A).rightUnitor.counit.hom.as.app X) = 0 := by
  simp [tensorUnit, equivOfEq, Equivalence.mkOfAdjointifyCounit,
    adjointifyCounit, bicategoricalIsoComp]

/-- With zero cells `DiscDeloop G A` is a Gray monoid. -/
theorem isGrayMonoid : IsGrayMonoid (tensorAssociator G A) (strictMonoidal G A).pentagonator
    (strictMonoidal G A).twoUnitors where
  tensorObj_assoc _ _ _ := DiscDeloop.ext (add_assoc _ _ _)
  tensorObj_unit_left _ := DiscDeloop.ext (zero_add _)
  tensorObj_unit_right _ := DiscDeloop.ext (add_zero _)
  assocApp _ _ _ := Subsingleton.elim _ _
  assocInvApp _ _ _ := Subsingleton.elim _ _
  assocNat _ _ _ := exists_eqToIso _ rfl
  assocInvNat _ _ _ := exists_eqToIso _ rfl
  assocUnit _ _ _ := exists_eqToHom _ rfl
  assocCounit X Y Z := exists_eqToHom _ (val_assocCounitIso_hom X Y Z)
  lApp _ := Subsingleton.elim _ _
  rApp _ := Subsingleton.elim _ _
  lInvApp _ := Subsingleton.elim _ _
  rInvApp _ := Subsingleton.elim _ _
  lNat _ := exists_eqToIso _ rfl
  rNat _ := exists_eqToIso _ rfl
  lUnit _ := exists_eqToHom _ rfl
  lCounit X := exists_eqToHom _ (val_lCounit X)
  rUnit _ := exists_eqToHom _ rfl
  rCounit X := exists_eqToHom _ (val_rCounit X)
  pentagonator _ _ _ _ := exists_eqToIso _ rfl
  leftApp _ _ := exists_eqToIso _ rfl
  middleApp _ _ := exists_eqToIso _ rfl
  rightApp _ _ := exists_eqToIso _ rfl
  isCubical := by
    unfold Pseudofunctor.IsCubical
    exact ⟨fun _ => exists_eqToIso _ rfl, fun _ _ _ => exists_eqToIso _ rfl,
      fun _ _ _ => exists_eqToIso _ rfl⟩

end ComplementaryLemmas.CrossingCharge

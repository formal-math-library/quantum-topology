/-
1-morphisms out of and between direct sums, by their components.
-/
import Canon.Lemmas.Bicategory.DirectSum.Adjoint
import Canon.Lemmas.Bicategory.DirectSum.Inclusion
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Adjoints

/-!
# Components of 1-morphisms between direct sums

* `CategoryTheory.Bicategory.FamilyDirectSum.isoBiproduct`: a 1-morphism out of a sum is the
  biproduct of its parts.
* `CategoryTheory.Bicategory.FamilyDirectSum.nonempty_iso_of_incl`: 1-morphisms out of a sum are
  isomorphic if their composites with the inclusions are.
* `CategoryTheory.Bicategory.FamilyDirectSum.hasAdjoints`: a 1-morphism between sums has adjoints if
  its components have them.
* `CategoryTheory.Bicategory.FamilyDirectSum.exists_retract_id`: the objects which the summands
  generate are retracts of the sum.
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Bicategory.FamilyDirectSum

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [IsLocallyAdditive B] {J : Type} [Fintype J] {x : J → B} (S : FamilyDirectSum x)

/-- A 1-morphism out of a sum is the biproduct of its parts on the summands. -/
noncomputable def isoBiproduct {W : B} (g : S.pt ⟶ W) : g ≅ ⨁ fun j => S.π j ≫ S.incl j ≫ g where
  hom := (λ_ g).inv ≫ biproduct.lift fun j => S.split j ▷ g ≫ (α_ _ _ _).hom
  inv := biproduct.desc (fun j => (α_ _ _ _).inv ≫ S.merge j ▷ g) ≫ (λ_ g).hom
  hom_inv_id := by
    have h (j : J) : (S.split j ▷ g ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ S.merge j ▷ g =
        (S.split j ≫ S.merge j) ▷ g := by simp
    rw [Category.assoc, biproduct.lift_desc_assoc, Finset.sum_congr rfl fun j _ => h j,
      ← sum_whiskerRight, S.total, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    classical
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
      Category.comp_id]
    rw [← comp_whiskerRight_assoc]
    by_cases h : i = j
    · subst h
      rw [S.merge_split, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, biproduct.ι_π_self]
    · rw [S.merge_comp_split h, zero_whiskerRight', zero_comp, comp_zero, biproduct.ι_π_ne _ h]

/-- 1-morphisms out of a sum are isomorphic if their composites with the inclusions are. -/
theorem nonempty_iso_of_incl {W : B} {g g' : S.pt ⟶ W}
    (h : ∀ j, Nonempty (S.incl j ≫ g ≅ S.incl j ≫ g')) : Nonempty (g ≅ g') :=
  ⟨S.isoBiproduct g ≪≫ biproduct.mapIso (fun j => whiskerLeftIso _ (h j).some) ≪≫
    (S.isoBiproduct g').symm⟩

/-- A 1-morphism out of a sum has adjoints if its composites with the inclusions have them. -/
theorem hasAdjoints_of_incl {W : B} (g : S.pt ⟶ W) (h : ∀ j, HasAdjoints (S.incl j ≫ g)) :
    HasAdjoints g := by
  choose h₁ h₂ using h
  choose g₁ a₁ using h₁
  choose g₂ a₂ using h₂
  obtain ⟨r₁, e₁⟩ := exists_comp_iso_of_orthogonal S.π S.incl (fun j => ⟨S.unit j⟩) S.orth g₁
  obtain ⟨r₂, e₂⟩ := exists_comp_iso_of_orthogonal S.π S.incl (fun j => ⟨S.unit j⟩) S.orth g₂
  exact ⟨⟨r₁, ⟨(S.leftAdjunctionOfProjections r₁ fun j =>
      adjOfIsoRight (a₁ j).some (e₁ j).some.symm).ofIsoLeft (S.isoBiproduct g).symm⟩⟩,
    r₂, ⟨adjOfIsoRight (S.rightAdjunctionOfProjections r₂ fun j =>
      (a₂ j).some.ofIsoLeft (e₂ j).some.symm) (S.isoBiproduct g).symm⟩⟩

/-- **A 1-morphism between sums has adjoints if its components have them.** -/
theorem hasAdjoints {I : Type} [Fintype I] {y : I → B} (T : FamilyDirectSum y) (g : S.pt ⟶ T.pt)
    (h : ∀ j i, HasAdjoints (S.incl j ≫ g ≫ T.π i)) : HasAdjoints g := by
  have h' (i : I) := S.hasAdjoints_of_incl (g ≫ T.π i) fun j => h j i
  choose h₁ h₂ using h'
  choose g₁ a₁ using h₁
  choose g₂ a₂ using h₂
  exact ⟨⟨_, ⟨T.rightAdjunctionOfProjections g fun i => (a₁ i).some⟩⟩,
    _, ⟨T.leftAdjunctionOfProjections g fun i => (a₂ i).some⟩⟩

/-- An object whose identity is a retract of a sum of composites through summands is a retract of
the sum. -/
theorem exists_retract_id {y : B} {T : Type*} [Fintype T] {a : T → J} {f : ∀ t, y ⟶ x (a t)}
    {g : ∀ t, x (a t) ⟶ y} {s : ∀ t, 𝟙 y ⟶ f t ≫ g t} {r : ∀ t, f t ≫ g t ⟶ 𝟙 y}
    (h : ∑ t, s t ≫ r t = 𝟙 (𝟙 y)) :
    ∃ (l : y ⟶ S.pt) (m : S.pt ⟶ y), Nonempty (Retract (𝟙 y) (l ≫ m)) := by
  classical
  let F (t : T) := f t ≫ S.incl (a t)
  let G (t : T) := S.π (a t) ≫ g t
  let e (t : T) : F t ≫ G t ≅ f t ≫ g t :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (S.unit (a t)) _ ≪≫ λ_ _)
  have h' (t t' : T) : (s t ≫ (e t).inv ≫ biproduct.ι F t ▷ G t ≫ (⨁ F) ◁ biproduct.ι G t) ≫
      (⨁ F) ◁ biproduct.π G t' ≫ biproduct.π F t' ▷ G t' ≫ (e t').hom ≫ r t' =
        if t = t' then s t ≫ r t else 0 := by
    simp only [Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc]
    split_ifs with ht
    · subst ht
      rw [biproduct.ι_π_self, Bicategory.whiskerLeft_id, Category.id_comp,
        ← comp_whiskerRight_assoc, biproduct.ι_π_self, id_whiskerRight, Category.id_comp,
        Iso.inv_hom_id_assoc]
    · rw [biproduct.ι_π_ne _ ht, whiskerLeft_zero', zero_comp, comp_zero, comp_zero, comp_zero]
  refine ⟨⨁ F, ⨁ G, ⟨⟨∑ t, s t ≫ (e t).inv ≫ biproduct.ι F t ▷ G t ≫ (⨁ F) ◁ biproduct.ι G t,
    ∑ t, (⨁ F) ◁ biproduct.π G t ≫ biproduct.π F t ▷ G t ≫ (e t).hom ≫ r t, ?_⟩⟩⟩
  rw [Preadditive.sum_comp, ← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_congr rfl fun t' _ => h' t t']
  simp

end CategoryTheory.Bicategory.FamilyDirectSum

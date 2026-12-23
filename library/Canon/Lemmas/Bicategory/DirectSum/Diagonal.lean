/-
Endomorphisms of a direct sum that respect the summands.
-/
import Canon.Lemmas.Bicategory.DirectSum.Family

/-!
# Diagonal endomorphisms of direct sums

* `CategoryTheory.Bicategory.FamilyDirectSum.nonempty_iso_comp`: a 1-morphism out of a sum that
  is zero on all summands but one factors through the projection onto that one.
* `CategoryTheory.Bicategory.FamilyDirectSum.isEquivalence_of_diagonal`: an endomorphism of a sum
  with equivalences on the diagonal and zeros elsewhere is an equivalence.
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Bicategory.FamilyDirectSum

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [IsLocallyAdditive B] {J : Type} [Fintype J] {x : J → B}

/-- A 1-morphism out of a sum that is zero on all summands but one factors through the projection
onto that one. -/
theorem nonempty_iso_comp (S : FamilyDirectSum x) {Y : B} (f : S.pt ⟶ Y) (j : J)
    (h : ∀ i, i ≠ j → IsZero (S.incl i ≫ f)) : Nonempty (f ≅ S.π j ≫ S.incl j ≫ f) := by
  have hz (i : J) (hi : i ≠ j) : IsZero ((S.π i ≫ S.incl i) ≫ f) :=
    (isZero_comp_of_right (S.π i) (h i hi)).of_iso (α_ _ _ _)
  let e : 𝟙 S.pt ≫ f ≅ (S.π j ≫ S.incl j) ≫ f :=
    { hom := S.split j ▷ f
      inv := S.merge j ▷ f
      hom_inv_id := by
        rw [← comp_whiskerRight, ← id_whiskerRight, ← S.total, sum_whiskerRight,
          Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
        rw [comp_whiskerRight, (hz i hi).eq_of_tgt (S.split i ▷ f) 0, zero_comp]
      inv_hom_id := by rw [← comp_whiskerRight, S.merge_split, id_whiskerRight] }
  exact ⟨(λ_ f).symm ≪≫ e ≪≫ α_ _ _ _⟩

/-- **An endomorphism of a sum with equivalences on the diagonal and zeros elsewhere is an
equivalence.** -/
theorem isEquivalence_of_diagonal (S : FamilyDirectSum x) (z : S.pt ⟶ S.pt)
    (hd : ∀ j, IsEquivalence (S.incl j ≫ z ≫ S.π j))
    (ho : ∀ {i j}, i ≠ j → IsZero (S.incl i ≫ z ≫ S.π j)) : IsEquivalence z := by
  choose g hg using hd
  have e (j : J) := (S.nonempty_iso_comp (z ≫ S.π j) j fun i hi => ho hi).some
  obtain ⟨r, hr⟩ := exists_comp_iso_of_orthogonal S.π S.incl (fun j => ⟨S.unit j⟩) S.orth
    fun j => S.π j ≫ g j
  have c (j : J) := (hg j).1.some
  have c' (j : J) := (hg j).2.some
  obtain ⟨η, -⟩ := S.exists_whiskerRightIso (a := z ≫ r) (b := 𝟙 S.pt) fun j =>
    α_ _ _ _ ≪≫ whiskerLeftIso z (hr j).some ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (e j) (g j) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (S.π j) (c j).symm ≪≫ ρ_ _ ≪≫
        (λ_ _).symm
  obtain ⟨ε, -⟩ := S.exists_whiskerRightIso (a := r ≫ z) (b := 𝟙 S.pt) fun j =>
    α_ _ _ _ ≪≫ whiskerLeftIso r (e j) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (hr j).some _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (S.π j) (c' j) ≪≫ ρ_ _ ≪≫
        (λ_ _).symm
  exact ⟨r, ⟨η.symm⟩, ⟨ε⟩⟩

end CategoryTheory.Bicategory.FamilyDirectSum

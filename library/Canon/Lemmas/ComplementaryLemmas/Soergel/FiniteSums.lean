import Canon.RepresentationTheory.Soergel.Classical.Basic

/-!
# Finite sums of a Hom-orthonormal family

Criteria for an object to be a finite direct sum of members of a family, and the maps from a member
of a Hom-orthonormal family to such a sum: a finite free module, zero for almost all members.
-/

universe u v

open CategoryTheory Limits CategoryTheory.Soergel

namespace ComplementaryLemmas.FiniteSums

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] {W : Type*}
  (b : W → C)

/-- An object with inclusions and projections of finitely many members of a family is a finite
direct sum, if maps out of it are determined on these members. -/
theorem finiteSums_of_bicone {X : Set W} {J : Type*} [Finite J] (x : J → W) (hx : ∀ j, x j ∈ X)
    (B : Bicone fun j ↦ b (x j))
    (h : ∀ f g : B.pt ⟶ B.pt, (∀ j, B.ι j ≫ f = B.ι j ≫ g) → f = g) : finiteSums b X B.pt := by
  classical
  have := Fintype.ofFinite J
  have total : ∑ j, B.π j ≫ B.ι j = 𝟙 B.pt := h _ _ fun j ↦ by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j fun i _ hi ↦ by
      rw [bicone_ι_π_ne_assoc B hi.symm, zero_comp], bicone_ι_π_self_assoc, Category.comp_id]
    simp
  let e := Fintype.equivFin J
  exact ⟨Fintype.card J, fun a ↦ x (e.symm a), fun a ↦ hx _,
    ⟨biproduct.uniqueUpToIso _ ((B.whiskerIsBilimitIff e.symm).symm (isBilimitOfTotal B total))⟩⟩

variable (k : Type*) [CommRing k] [Linear k C] [IsHomOrthonormal b k]

omit [HasFiniteBiproducts C] in
/-- The maps between two members of a Hom-orthonormal family form a finite free module. -/
theorem free_finite_hom (z y : W) : Module.Free k (b z ⟶ b y) ∧ Module.Finite k (b z ⟶ b y) := by
  by_cases h : z = y
  · subst h
    let e : k ≃ₗ[k] (b z ⟶ b z) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (b z)))
      (IsHomOrthonormal.bijective_smul_id z)
    exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩
  · have := IsHomOrthonormal.subsingleton_hom (b := b) k z y h
    exact ⟨inferInstance, inferInstance⟩

variable {b} {X : Set W} {M : C}

/-- The maps from a member of a Hom-orthonormal family to a finite sum form a finite free module. -/
theorem free_finite_hom_of_finiteSums (hM : finiteSums b X M) (z : W) :
    Module.Free k (b z ⟶ M) ∧ Module.Finite k (b z ⟶ M) := by
  obtain ⟨n, x, hx, ⟨e⟩⟩ := hM
  let f : (b z ⟶ M) ≃ₗ[k] ∀ a, b z ⟶ b (x a) :=
    { toFun := fun g a ↦ g ≫ e.hom ≫ biproduct.π _ a
      invFun := fun g ↦ biproduct.lift g ≫ e.inv
      map_add' := fun g g' ↦ by ext a; simp
      map_smul' := fun c g ↦ by ext a; simp
      left_inv := fun g ↦ by
        rw [Iso.comp_inv_eq]
        refine biproduct.hom_ext _ _ fun a ↦ ?_
        simp
      right_inv := fun g ↦ by ext a; simp }
  have h (a : Fin n) := free_finite_hom b k z (x a)
  have h₁ (a : Fin n) := (h a).1
  have h₂ (a : Fin n) := (h a).2
  exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm⟩

include k in
/-- Almost all members of a Hom-orthonormal family have no map but zero to a given finite sum. -/
theorem finite_nontrivial_hom (hM : finiteSums b X M) : {z | Nontrivial (b z ⟶ M)}.Finite := by
  obtain ⟨n, x, hx, ⟨e⟩⟩ := hM
  refine (Set.finite_range x).subset fun z (hz : Nontrivial (b z ⟶ M)) ↦ ?_
  by_contra h
  refine not_subsingleton (b z ⟶ M) ⟨fun g g' ↦ ?_⟩
  rw [← cancel_mono e.hom]
  refine biproduct.hom_ext _ _ fun a ↦ ?_
  have := IsHomOrthonormal.subsingleton_hom (b := b) k z (x a) fun ha ↦ h ⟨a, ha.symm⟩
  exact Subsingleton.elim _ _

end ComplementaryLemmas.FiniteSums

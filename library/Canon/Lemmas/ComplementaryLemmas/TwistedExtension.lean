import Canon.Topology.MappingClassGroup.CentralExtension

/-!
# Central powers and isomorphisms in a twisted central extension of the oriented nets
-/

universe u v w u₁ u₂ v₁ v₂

open CategoryTheory

namespace ComplementaryLemmas

section Central

variable {E : Type u₁} {N : Type u₂} [Category.{v₁} E] [Category.{v₂} N] {j : E ⥤ N}
  (c : j.CentralExtension)

/-- The powers of the central generator commute with all morphisms. -/
theorem center_zpow_comm {X Y : E} (f : X ⟶ Y) (n : ℤ) :
    (c.center X ^ n).hom ≫ f = f ≫ (c.center Y ^ n).hom := by
  let H : Subgroup (Aut X × Aut Y) :=
    { carrier := {p | p.1.hom ≫ f = f ≫ p.2.hom}
      mul_mem' := fun {p q} (hp : p.1.hom ≫ f = f ≫ p.2.hom) (hq : q.1.hom ≫ f = f ≫ q.2.hom) =>
        show (q.1.hom ≫ p.1.hom) ≫ f = f ≫ q.2.hom ≫ p.2.hom by
          rw [Category.assoc, hp, ← Category.assoc, hq, Category.assoc]
      one_mem' := (Category.id_comp f).trans (Category.comp_id f).symm
      inv_mem' := fun {p} (hp : p.1.hom ≫ f = f ≫ p.2.hom) =>
        (Iso.inv_comp_eq p.1).2 (((Iso.eq_comp_inv p.2).2 hp.symm).trans (Category.assoc _ _ _)) }
  exact H.zpow_mem (x := (c.center X, c.center Y)) (c.center_comm f) n

/-- Powers of the central generator add up in a composite. -/
theorem center_zpow_comp_comp {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) (m n : ℤ) :
    ((c.center X ^ m).hom ≫ f) ≫ (c.center Y ^ n).hom ≫ g =
      (c.center X ^ (m + n)).hom ≫ f ≫ g := by
  have h : (c.center X ^ (m + n)).hom = (c.center X ^ m).hom ≫ (c.center X ^ n).hom := by
    rw [add_comm, zpow_add]
    rfl
  rw [h, Category.assoc, Category.assoc, ← Category.assoc f, ← center_zpow_comm, Category.assoc]

/-- Two powers of the central generator with the same composite are equal. -/
theorem center_zpow_comp_injective {X Y : E} {f : X ⟶ Y} {m n : ℤ}
    (h : (c.center X ^ m).hom ≫ f = (c.center X ^ n).hom ≫ f) : m = n := by
  have key : ∀ k : ℤ, (c.center X ^ (-n)).hom ≫ (c.center X ^ k).hom ≫ f =
      (c.center X ^ (-n + k)).hom ≫ f := fun k => by
    simpa using center_zpow_comp_comp c (𝟙 X) f (-n) k
  have h1 := (key m).symm.trans ((congrArg _ h).trans (key n))
  rw [neg_add_cancel] at h1
  have := c.zpow_comp f _ (h1.trans (Category.id_comp f))
  omega

include c in
/-- A morphism over the identity is invertible. -/
theorem isIso_of_map_eq_id {X : E} {f : X ⟶ X} (h : j.map f = 𝟙 _) : IsIso f := by
  obtain ⟨n, rfl⟩ := c.exists_zpow (𝟙 X) f ((j.map_id X).trans h.symm)
  rw [Category.comp_id]
  exact Iso.isIso_hom _

include c in
/-- A morphism over an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_map {X Y : E} (f : X ⟶ Y) [IsIso (j.map f)] : IsIso f := by
  obtain ⟨g, hg⟩ := c.map_surjective (inv (j.map f))
  have h1 : IsIso (f ≫ g) := isIso_of_map_eq_id c (by rw [j.map_comp, hg, IsIso.hom_inv_id])
  have h2 : IsIso (g ≫ f) := isIso_of_map_eq_id c (by rw [j.map_comp, hg, IsIso.inv_hom_id])
  have := epi_of_epi g f
  refine ⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩
  rw [← cancel_epi f, ← Category.assoc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
    Category.comp_id]

end Central

end ComplementaryLemmas

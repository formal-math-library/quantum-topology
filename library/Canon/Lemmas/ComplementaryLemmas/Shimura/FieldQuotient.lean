/-
The spectrum of a field of invariants as a quotient.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The spectrum of a field of invariants

The spectrum of the field of invariants of a set of endomorphisms of a field is the quotient of the
spectrum of the field, in the category of schemes.

* `ComplementaryLemmas.FieldQuotient.existsUnique_map_comp_eq`
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace ComplementaryLemmas.FieldQuotient

/-- If a set of endomorphisms of a field has a field of invariants, then each morphism from the
spectrum of the field to a scheme that is invariant under these endomorphisms factors in one way
through the spectrum of the field of invariants. -/
theorem existsUnique_map_comp_eq {L F : Type u} [Field L] [Field F] (i : F →+* L)
    {Γ : Set (L →+* L)} (hΓ : ∀ x, (∀ γ ∈ Γ, γ x = x) → x ∈ i.range) {Y : Scheme.{u}}
    (f : Spec (.of L) ⟶ Y) (hf : ∀ γ ∈ Γ, Spec.map (CommRingCat.ofHom γ) ≫ f = f) :
    ∃! f' : Spec (.of F) ⟶ Y, Spec.map (CommRingCat.ofHom i) ≫ f' = f := by
  obtain ⟨⟨y, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField L Y).symm.surjective f
  have : Flat (Spec.map (CommRingCat.ofHom i)) := by
    let _ := i.toAlgebra
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).2 (inferInstanceAs (Module.Flat F L))
  have : Surjective (Spec.map (CommRingCat.ofHom i)) := ⟨fun x => ⟨default, Subsingleton.elim _ _⟩⟩
  have : Epi (Spec.map (CommRingCat.ofHom i)) := Flat.epi_of_flat_of_surjective _
  have hφ (x) : φ.hom x ∈ i.range := hΓ _ fun γ hγ => by
    have h1 := hf γ hγ
    rw [Scheme.SpecToEquivOfField_symm_apply, ← Category.assoc, cancel_mono, ← Spec.map_comp,
      Spec.map_inj] at h1
    exact congrArg (fun g => g.hom x) h1
  let e : F ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun a b h => i.injective (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  have h : Spec.map (CommRingCat.ofHom i) ≫
      Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp (φ.hom.codRestrict i.range hφ))) ≫
        Y.fromSpecResidueField y = Spec.map φ ≫ Y.fromSpecResidueField y := by
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact congrArg Subtype.val (e.apply_symm_apply (φ.hom.codRestrict i.range hφ x))
  exact ⟨_, h, fun f' hf' => (cancel_epi (Spec.map (CommRingCat.ofHom i))).1 (hf'.trans h.symm)⟩

end ComplementaryLemmas.FieldQuotient

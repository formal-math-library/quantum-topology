import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Natural isomorphisms from complexes bounded above

A family of isomorphisms `F (Q K) ≅ G (Q K)` over the complexes bounded above, natural in the
morphisms of complexes, is natural in all morphisms of the derived category, since these are
fractions with denominators bounded above. So it gives a natural isomorphism on the objects
bounded above.

## Main results

* `DerivedCategory.minusIsoOfStrictlyLE`
* `DerivedCategory.minusIsoOfQuasiIso`
-/

noncomputable section

open CategoryTheory Limits Category

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {E : Type*}
  [Category* E] {F G : DerivedCategory C ⥤ E}
  (e : ∀ (K : CochainComplex C ℤ), (∃ n, K.IsStrictlyLE n) → (F.obj (Q.obj K) ≅ G.obj (Q.obj K)))
  (he : ∀ {K L : CochainComplex C ℤ} (hK : ∃ n, K.IsStrictlyLE n) (hL : ∃ n, L.IsStrictlyLE n)
    (φ : K ⟶ L), F.map (Q.map φ) ≫ (e L hL).hom = (e K hK).hom ≫ G.map (Q.map φ))

include he in
/-- Naturality in morphisms of the derived category. -/
theorem naturality_of_isStrictlyLE {K L : CochainComplex C ℤ} (hK : ∃ n, K.IsStrictlyLE n)
    (hL : ∃ n, L.IsStrictlyLE n) (f : Q.obj K ⟶ Q.obj L) :
    F.map f ≫ (e L hL).hom = (e K hK).hom ≫ G.map f := by
  obtain ⟨n, hn⟩ := hK
  obtain ⟨K', hK', s, hs, g, rfl⟩ := right_fac_of_isStrictlyLE f n
  rw [← cancel_epi (F.map (Q.map s)), ← F.map_comp_assoc, IsIso.hom_inv_id_assoc,
    he ⟨n, hK'⟩ hL g, ← assoc, he ⟨n, hK'⟩ ⟨n, hn⟩ s, assoc, ← G.map_comp, IsIso.hom_inv_id_assoc]

/-- A complex bounded above representing an object bounded above. -/
theorem exists_isStrictlyLE_iso (X : (TStructure.t (C := C)).minus.FullSubcategory) :
    ∃ K : CochainComplex C ℤ, (∃ n, K.IsStrictlyLE n) ∧ Nonempty (Q.obj K ≅ X.obj) := by
  obtain ⟨n, hn⟩ := X.property
  have : X.obj.IsLE n := hn
  obtain ⟨K, hK, ⟨i⟩⟩ := exists_iso_Q_obj_of_isLE X.obj n
  exact ⟨K, ⟨n, hK⟩, ⟨i.symm⟩⟩

include he in
/-- The natural isomorphism on objects bounded above given by one on complexes bounded above. -/
def minusIsoOfStrictlyLE :
    (TStructure.t (C := C)).minus.ι ⋙ F ≅ (TStructure.t (C := C)).minus.ι ⋙ G :=
  let K X := Classical.choose (exists_isStrictlyLE_iso (C := C) X)
  let hK X : ∃ n, (K X).IsStrictlyLE n := (Classical.choose_spec (exists_isStrictlyLE_iso X)).1
  let i X : Q.obj (K X) ≅ X.obj := (Classical.choose_spec (exists_isStrictlyLE_iso X)).2.some
  NatIso.ofComponents (fun X => F.mapIso (i X).symm ≪≫ e (K X) (hK X) ≪≫ G.mapIso (i X))
    fun {X Y} f => by
      have h := naturality_of_isStrictlyLE e he (hK X) (hK Y) ((i X).hom ≫ f.hom ≫ (i Y).inv)
      simp only [Functor.map_comp, assoc] at h
      simp only [Functor.comp_map, ObjectProperty.ι_map, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, assoc]
      rw [← cancel_epi (F.map (i X).hom), reassoc_of% h, ← G.map_comp, Iso.inv_hom_id,
        G.map_id, comp_id, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, id_comp]

/-- Two functors of complexes with a natural map that is a quasi-isomorphism on complexes bounded
above induce the same functor on the objects bounded above. -/
def minusIsoOfQuasiIso {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    {F G : DerivedCategory C ⥤ DerivedCategory D}
    {P P' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} (a : Q ⋙ F ≅ P ⋙ Q) (b : Q ⋙ G ≅ P' ⋙ Q)
    (τ : P ⟶ P') (h : ∀ K : CochainComplex C ℤ, (∃ n, K.IsStrictlyLE n) → QuasiIso (τ.app K)) :
    (TStructure.t (C := C)).minus.ι ⋙ F ≅ (TStructure.t (C := C)).minus.ι ⋙ G :=
  minusIsoOfStrictlyLE (fun K hK => a.app K ≪≫ (haveI := h K hK; asIso (Q.map (τ.app K))) ≪≫
      (b.app K).symm) fun {K L} _ _ φ => by
    have h₁ := a.hom.naturality φ
    have h₂ := congr(Q.map $(τ.naturality φ))
    have h₃ := b.inv.naturality φ
    simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃
    simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

end DerivedCategory

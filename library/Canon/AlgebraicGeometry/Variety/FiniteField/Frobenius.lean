import Canon.AlgebraicGeometry.Variety.Basic
import Canon.AlgebraicGeometry.Variety.Quotient


universe u

open CategoryTheory Limits

namespace FiniteField

variable (K : Type*) [Field K] [Fintype K] (Ω : Type*) [Field Ω] [Algebra K Ω]

def intermediateFieldOfDegree (m : ℕ) : IntermediateField K Ω :=
  have key (c : Ω) : (frobeniusAlgHom K Ω ^ m) c = c ^ Fintype.card K ^ m := by
    rw [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]
  { carrier := {c | c ^ Fintype.card K ^ m = c}
    mul_mem' := fun {a b} ha hb ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [mul_pow, ha, hb]
    one_mem' := one_pow _
    add_mem' := fun {a b} ha hb ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [← key, map_add, key, key, ha, hb]
    zero_mem' := zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
    algebraMap_mem' := fun r ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [← key, AlgHom.commutes]
    inv_mem' := fun c hc ↦ by
      simp only [Set.mem_ofPred_eq] at hc ⊢
      rw [inv_pow, hc] }

@[simp] theorem mem_intermediateFieldOfDegree (m : ℕ) (c : Ω) :
    c ∈ intermediateFieldOfDegree K Ω m ↔ c ^ Fintype.card K ^ m = c :=
  Iff.rfl

end FiniteField

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] [Fintype K] {X : Scheme.{u}}

noncomputable def frobeniusBaseChange (f : X ⟶ Spec (.of K)) (Ω : Type u) [CommRing Ω]
    [Algebra K Ω] :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  have h : Scheme.frobenius f ≫ f = f := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop]
    ext s
    obtain ⟨a, rfl⟩ : ∃ a, (Scheme.ΓSpecIso (.of K)).inv.hom a = s :=
      ⟨(Scheme.ΓSpecIso (.of K)).hom.hom s, by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
          RingHom.id_apply]⟩
    change (f.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a)) ^ Fintype.card K = _
    rw [← map_pow, ← map_pow, FiniteField.pow_card]
  pullback.map _ _ _ _ (Scheme.frobenius f) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, h])
    (by rw [Category.comp_id, Category.id_comp])

def IsFrobeniusRoot {Ω : Type u} [CommRing Ω] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of Ω))
    (F : Y ⟶ Y) : Prop :=
  F ≫ g = g ∧ ∃ m : ℕ, 0 < m ∧ ∃ (k : Type u) (_ : Field k) (_ : Fintype k) (_ : Algebra k Ω)
    (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k))
    (e : Y ≅ pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))),
    e.hom ≫ pullback.snd _ _ = g ∧
      (End.of F ^ m : Y ⟶ Y) = e.hom ≫ frobeniusBaseChange f₀ Ω ≫ e.inv

end AlgebraicGeometry.Scheme

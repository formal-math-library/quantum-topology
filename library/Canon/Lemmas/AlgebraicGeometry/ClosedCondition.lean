import Canon.Lemmas.AlgebraicGeometry.ClosedOfPointIdeals

/-!
# Closed subschemes cut out by conditions on affine points

A condition on morphisms `Spec A ⟶ Y` is closed when at every such morphism an ideal of `A`
decides it after every change of ring.  A closed condition is factorisation through a closed
subscheme of `Y`.

## Main result

* `AlgebraicGeometry.exists_isClosedImmersion_forall_factors_iff`
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} (C : ∀ A : CommRingCat.{u}, (Spec A ⟶ Y) → Prop)

/-- **A closed condition on affine points is factorisation through a closed subscheme.** -/
theorem exists_isClosedImmersion_forall_factors_iff
    (hC : ∀ (A : CommRingCat.{u}) (g : Spec A ⟶ Y), ∃ I : Ideal A,
      ∀ (B : CommRingCat.{u}) (f : A ⟶ B), C B (Spec.map f ≫ g) ↔ I ≤ RingHom.ker f.hom) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), IsClosedImmersion i ∧
      ∀ (A : CommRingCat.{u}) (g : Spec A ⟶ Y), (∃ h, h ≫ i = g) ↔ C A g := by
  choose I hI using hC
  have key : ∀ (A : CommRingCat.{u}) (g : Spec A ⟶ Y), C A g ↔ I A g = ⊥ := fun A g => by
    have h := hI A g A (𝟙 A)
    rw [Spec.map_id, Category.id_comp] at h
    exact h.trans ⟨fun h => eq_bot_iff.2 fun a ha => h ha, fun h => h ▸ bot_le⟩
  have hmap : ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (g : Spec A ⟶ Y),
      I B (Spec.map f ≫ g) = (I A g).map f.hom := by
    intro A B f g
    refine eq_of_forall_ge_iff fun K => ?_
    let π : B ⟶ CommRingCat.of (B ⧸ K) := CommRingCat.ofHom (Ideal.Quotient.mk K)
    have h1 := hI B (Spec.map f ≫ g) _ π
    have h2 := hI A g _ (f ≫ π)
    rw [Spec.map_comp, Category.assoc, h1, show RingHom.ker π.hom = K from Ideal.mk_ker,
      show RingHom.ker (f ≫ π).hom = K.comap f.hom from
        Ideal.ext fun x => Ideal.Quotient.eq_zero_iff_mem] at h2
    rw [h2, Ideal.map_le_iff_le_comap]
  obtain ⟨Z, i, hi, hZ⟩ := exists_isClosedImmersion_of_pointIdeals (fun {A} g => I A g) hmap
  exact ⟨Z, i, hi, fun A g => (hZ A g).trans (key A g).symm⟩

end AlgebraicGeometry

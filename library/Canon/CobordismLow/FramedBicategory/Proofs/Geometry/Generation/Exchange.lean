import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Induction

/-!
# Cells over the exchange of two circles

A cell over the exchange of two circles is a fixed invertible cell over the exchange followed by a
cell over an equality, and the latter splits at the empty seam into two tubes. So if for every
pair of circles some invertible cell over the exchange has a property kept by vertical
composition, every cell over the exchange has it.

## Main results

* `CobordismLow.generated_exchange`: the exchange from one invertible cell and the tubes.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SymmetricMonoidalBicategory SymmetricMonoidalBicategoryData

noncomputable section

namespace CobordismLow

variable {X : FramedPoints} {ι : Type*} {F : FramedBordism X X ⥤ ((unit : BordismPoints ℤˣ) ⟶ unit)}
  {c : ι → FramedBordism X X} {A : (unit : BordismPoints ℤˣ) ⟶ unit}

/-- Every cell over the exchange of two circles has a property kept by composition if, for each
pair of circles, one invertible cell over the exchange and all tubes have it, and it passes from
the factors of a horizontal splitting to the whole. -/
theorem generated_exchange (hF : IsShadow F c A) (G : ∀ {P Q : FramedBordism X X}, (P ⟶ Q) → Prop)
    (comp : ∀ {P Q R : FramedBordism X X} (θ : P ⟶ Q) (θ' : Q ⟶ R), G θ → G θ' → G (θ ≫ θ'))
    (factor : ∀ {P P' Q Q' : FramedBordism X X} (θ : P.comp Q ⟶ P'.comp Q')
      (f : F.obj P ⟶ F.obj P') (g : F.obj Q ⟶ F.obj Q'),
      F.map θ = eqToHom (hF.obj_comp P Q) ≫ (f ⊗ₘ g) ≫ eqToHom (hF.obj_comp P' Q').symm →
        (∀ θ₁ : P ⟶ P', F.map θ₁ = f → G θ₁) → (∀ θ₂ : Q ⟶ Q', F.map θ₂ = g → G θ₂) → G θ)
    (tube : ∀ x y (θ : c x ⟶ c y),
      F.map θ = eqToHom ((hF.obj_circle x).trans (hF.obj_circle y).symm) → G θ)
    (hb : ∀ x y, ∃ v : (c x).comp (c y) ≅ (c y).comp (c x), G v.hom ∧
      F.map v.hom = eqToHom (hF.obj_pair x y) ≫ (β_ A A).hom ≫ eqToHom (hF.obj_pair y x).symm)
    (x y z u : ι) (θ : (c x).comp (c y) ⟶ (c z).comp (c u))
    (hθ : F.map θ =
      eqToHom (hF.obj_pair x y) ≫ (β_ A A).hom ≫ eqToHom (hF.obj_pair z u).symm) : G θ := by
  obtain ⟨v, hv, hFv⟩ := hb x y
  rw [← v.hom_inv_id_assoc θ]
  refine comp _ _ hv (factor _ (eqToHom ((hF.obj_circle y).trans (hF.obj_circle z).symm))
    (eqToHom ((hF.obj_circle x).trans (hF.obj_circle u).symm)) ?_ (tube y z) (tube x u))
  rw [← cancel_epi (F.map v.hom), ← F.map_comp, v.hom_inv_id_assoc, hθ, hFv]
  have hT : ∀ {P P' Q Q' : (unit : BordismPoints ℤˣ) ⟶ unit} (h : P = P') (h' : Q = Q'),
      (eqToHom h ⊗ₘ eqToHom h') = eqToHom (by rw [h, h']) := by
    rintro _ _ _ _ rfl rfl
    simp
  rw [hT]
  simp

end CobordismLow

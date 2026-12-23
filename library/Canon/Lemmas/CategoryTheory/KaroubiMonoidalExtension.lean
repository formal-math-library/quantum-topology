/-
The extension of a monoidal functor to the Karoubi envelopes is monoidal.
-/
import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The extension of a monoidal functor to the Karoubi envelopes

A monoidal functor `G : C ⥤ D` extends to a functor `(functorExtension₂ C D).obj G` between
the Karoubi envelopes.  With the tensor product of idempotents on the envelopes the extension
is monoidal, the tensorators being those of `G` cut down by the idempotents:
`CategoryTheory.Idempotents.Karoubi.functorExtensionMonoidal`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Idempotents.Karoubi

attribute [local instance] monoidalCategory

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (G : C ⥤ D) [G.Monoidal]

/-- The tensorator of the extension of a monoidal functor to the Karoubi envelopes. -/
@[simps]
def extensionTensorIso (P Q : Karoubi C) :
    ((functorExtension₂ C D).obj G).obj P ⊗ ((functorExtension₂ C D).obj G).obj Q ≅
      ((functorExtension₂ C D).obj G).obj (P ⊗ Q) where
  hom := ⟨(G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X, by
    change (G.map P.p ⊗ₘ G.map Q.p) ≫ ((G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X) ≫
      G.map (P.p ⊗ₘ Q.p) = (G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X
    simp only [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, ← G.map_comp,
      idem]⟩
  inv := ⟨δ G P.X Q.X ≫ (G.map P.p ⊗ₘ G.map Q.p), by
    change G.map (P.p ⊗ₘ Q.p) ≫ (δ G P.X Q.X ≫ (G.map P.p ⊗ₘ G.map Q.p)) ≫
      (G.map P.p ⊗ₘ G.map Q.p) = δ G P.X Q.X ≫ (G.map P.p ⊗ₘ G.map Q.p)
    simp only [Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, ← G.map_comp,
      idem]⟩
  hom_inv_id := by
    apply Hom.ext
    change ((G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X) ≫ δ G P.X Q.X ≫
      (G.map P.p ⊗ₘ G.map Q.p) = G.map P.p ⊗ₘ G.map Q.p
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom,
      ← G.map_comp, idem]
  inv_hom_id := by
    apply Hom.ext
    change (δ G P.X Q.X ≫ (G.map P.p ⊗ₘ G.map Q.p)) ≫ (G.map P.p ⊗ₘ G.map Q.p) ≫
      μ G P.X Q.X = G.map (P.p ⊗ₘ Q.p)
    simp only [Category.assoc, μ_natural, μ_natural_assoc, ← G.map_comp, tensorHom_comp_tensorHom,
      idem, Functor.Monoidal.δ_μ_assoc]

/-- The unit comparison of the extension of a monoidal functor to the Karoubi envelopes. -/
@[simps]
def extensionUnitIso :
    𝟙_ (Karoubi D) ≅ ((functorExtension₂ C D).obj G).obj (𝟙_ (Karoubi C)) where
  hom := ⟨ε G, by
    change 𝟙 _ ≫ ε G ≫ G.map (𝟙 (𝟙_ C)) = ε G
    simp⟩
  inv := ⟨η G, by
    change G.map (𝟙 (𝟙_ C)) ≫ η G ≫ 𝟙 _ = η G
    simp⟩
  hom_inv_id := Hom.ext (Functor.Monoidal.ε_η G)
  inv_hom_id := by
    apply Hom.ext
    change η G ≫ ε G = G.map (𝟙 (𝟙_ C))
    simp

/-- The extension of a monoidal functor to the Karoubi envelopes is monoidal. It is a
definition and not an instance, as the monoidal structure of the envelopes. -/
@[instance_reducible]
def functorExtensionMonoidal : ((functorExtension₂ C D).obj G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := extensionUnitIso G
      μIso := extensionTensorIso G
      μIso_hom_natural_left := fun {P P'} f Q => by
        apply Hom.ext
        change (G.map f.f ⊗ₘ G.map Q.p) ≫ (G.map P'.p ⊗ₘ G.map Q.p) ≫ μ G P'.X Q.X =
          ((G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X) ≫ G.map (f.f ⊗ₘ Q.p)
        simp only [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, ← G.map_comp,
          idem, comp_p, p_comp]
      μIso_hom_natural_right := fun {Q Q'} P g => by
        apply Hom.ext
        change (G.map P.p ⊗ₘ G.map g.f) ≫ (G.map P.p ⊗ₘ G.map Q'.p) ≫ μ G P.X Q'.X =
          ((G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X) ≫ G.map (P.p ⊗ₘ g.f)
        simp only [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, ← G.map_comp,
          idem, comp_p, p_comp]
      associativity := fun P Q R => by
        apply Hom.ext
        change (((G.map P.p ⊗ₘ G.map Q.p) ≫ μ G P.X Q.X) ⊗ₘ G.map R.p) ≫
            ((G.map (P.p ⊗ₘ Q.p) ⊗ₘ G.map R.p) ≫ μ G (P.X ⊗ Q.X) R.X) ≫
              G.map (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom) =
          (((G.map P.p ⊗ₘ G.map Q.p) ⊗ₘ G.map R.p) ≫ (α_ _ _ _).hom) ≫
            (G.map P.p ⊗ₘ ((G.map Q.p ⊗ₘ G.map R.p) ≫ μ G Q.X R.X)) ≫
              (G.map P.p ⊗ₘ G.map (Q.p ⊗ₘ R.p)) ≫ μ G P.X (Q.X ⊗ R.X)
        rw [μ_natural G P.p Q.p, μ_natural G Q.p R.p, μ_natural G (P.p ⊗ₘ Q.p) R.p,
          μ_natural G P.p (Q.p ⊗ₘ R.p), ← whiskerRight_comp_tensorHom (μ G P.X Q.X),
          ← whiskerLeft_comp_tensorHom (G.map P.p) (μ G Q.X R.X)]
        simp only [Category.assoc, associator_naturality_assoc, μ_natural_assoc,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, idem, ← G.map_comp]
        rw [← Category.assoc (G.map P.p ⊗ₘ G.map Q.p ⊗ₘ G.map R.p), tensorHom_comp_whiskerLeft,
          μ_natural G Q.p R.p, ← whiskerLeft_comp_tensorHom (G.map P.p) (μ G Q.X R.X),
          Category.assoc, μ_natural_assoc, ← G.map_comp, tensorHom_comp_tensorHom, idem,
          tensorHom_comp_tensorHom, idem, idem, ← Functor.LaxMonoidal.associativity_assoc, ← G.map_comp,
          associator_naturality]
      left_unitality := fun P => by
        apply Hom.ext
        change (𝟙_ D ◁ G.map P.p) ≫ (λ_ (G.obj P.X)).hom =
          (ε G ⊗ₘ G.map P.p) ≫ ((G.map (𝟙 (𝟙_ C)) ⊗ₘ G.map P.p) ≫ μ G (𝟙_ C) P.X) ≫
            G.map ((𝟙_ C ◁ P.p) ≫ (λ_ P.X).hom)
        rw [leftUnitor_naturality, Functor.LaxMonoidal.left_unitality, G.map_id, id_tensorHom,
          MonoidalCategory.tensorHom_def]
        simp only [Category.assoc, μ_natural_right_assoc, ← G.map_comp, leftUnitor_naturality,
          leftUnitor_naturality_assoc, idem]
      right_unitality := fun P => by
        apply Hom.ext
        change (G.map P.p ▷ 𝟙_ D) ≫ (ρ_ (G.obj P.X)).hom =
          (G.map P.p ⊗ₘ ε G) ≫ ((G.map P.p ⊗ₘ G.map (𝟙 (𝟙_ C))) ≫ μ G P.X (𝟙_ C)) ≫
            G.map ((P.p ▷ 𝟙_ C) ≫ (ρ_ P.X).hom)
        rw [rightUnitor_naturality, Functor.LaxMonoidal.right_unitality, G.map_id, tensorHom_id,
          MonoidalCategory.tensorHom_def']
        simp only [Category.assoc, μ_natural_left_assoc, ← G.map_comp, rightUnitor_naturality,
          rightUnitor_naturality_assoc, idem] }

end CategoryTheory.Idempotents.Karoubi

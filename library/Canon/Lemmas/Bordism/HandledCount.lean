/-
Connected handled forests of two-dimensional bordisms.
-/
import Canon.Lemmas.Bordism.ComponentCount
import Canon.Lemmas.Bordism.HandledForest

/-!
# Connected handled forests

## Main results

* `BordismB.IsHandledForest.eq_of_compCount`: a connected handled forest is a handled
  spider with relabelled legs, or a closed surface, of genus the sum of its genera.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The tensor product of two morphisms out of the unit object is the second one followed by
the first one next to its target, up to the unitors. -/
theorem rightUnitor_inv_comp_tensorHom_eq {Y T : C} (a : 𝟙_ C ⟶ Y) (s : 𝟙_ C ⟶ T) :
    (ρ_ (𝟙_ C)).inv ≫ (a ⊗ₘ s) = s ≫ (λ_ T).inv ≫ (a ▷ T) := by
  rw [tensorHom_def', ← unitors_inv_equal, ← Category.assoc, ← leftUnitor_inv_naturality,
    Category.assoc]

/-- An endomorphism of the unit object followed by a morphism out of the unit object is their
tensor product, up to the unitors. -/
theorem comp_eq_leftUnitor_inv_comp_tensorHom {X : C} (z : 𝟙_ C ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X) :
    z ≫ g = (λ_ (𝟙_ C)).inv ≫ (z ⊗ₘ g) ≫ (λ_ X).hom := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

end Unit

/-- The components of an endomorphism of the empty manifold followed by a class out of the
empty manifold. -/
theorem Hom.compCount_endo_comp {X : ClosedOrientedManifold 1}
    (z : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1))
    (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ X) :
    Hom.compCount (z ≫ g) = Hom.compCount z + Hom.compCount g := by
  rw [comp_eq_leftUnitor_inv_comp_tensorHom z g]
  exact ((isGeometric_leftUnitor _).symm.compCount_hom_comp _).trans
    (((isGeometric_leftUnitor X).compCount_comp_hom _).trans (Hom.compCount_tensorHom z g))

/-- The genera of an endomorphism of the empty manifold followed by a class out of the empty
manifold. -/
theorem Hom.genusSum_endo_comp {X : ClosedOrientedManifold 1}
    (z : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1))
    (g : 𝟙_ (ClosedOrientedManifold 1) ⟶ X) :
    Hom.genusSum (z ≫ g) = Hom.genusSum z + Hom.genusSum g := by
  rw [comp_eq_leftUnitor_inv_comp_tensorHom z g]
  exact ((isGeometric_leftUnitor _).symm.genusSum_hom_comp _).trans
    (((isGeometric_leftUnitor X).genusSum_comp_hom _).trans (Hom.genusSum_tensorHom z g))

/-- **Connected handled forests.**  A handled forest without components is a relabelling of the
empty class; a connected handled forest is a handled spider with relabelled legs or a closed
surface, with as many handles as the sum of its genera. -/
theorem IsHandledForest.eq_of_compCount {X : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X} (hf : IsHandledForest f) :
    (Hom.compCount f = 0 →
      ∃ ψ : 𝟙_ (ClosedOrientedManifold 1) ≅ X, IsGeometric ψ ∧ f = ψ.hom) ∧
    (Hom.compCount f = 1 →
      (∃ (k : ℕ) (φ : BraidRep.tensorPow circle (k + 1) ≅ X), IsGeometric φ ∧
        f = hspider (Hom.genusSum f) k ≫ φ.hom) ∨
      ∃ ψ : 𝟙_ (ClosedOrientedManifold 1) ≅ X, IsGeometric ψ ∧
        f = closedSurface (Hom.genusSum f) ≫ ψ.hom) := by
  induction hf with
  | unit =>
    refine ⟨fun _ => ⟨Iso.refl _, isGeometric_refl _, rfl⟩, fun h => ?_⟩
    rw [Hom.compCount_id, card_circles_unit] at h
    exact absurd h zero_ne_one
  | @tree Y g h k hg ih =>
    have hc : Hom.compCount ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ hspider h k)) =
        Hom.compCount g + 1 :=
      ((isGeometric_rightUnitor _).symm.compCount_hom_comp _).trans
        ((Hom.compCount_tensorHom g (hspider h k)).trans (by rw [compCount_hspider]))
    have hs : Hom.genusSum ((ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫ (g ⊗ₘ hspider h k)) =
        Hom.genusSum g + h :=
      ((isGeometric_rightUnitor _).symm.genusSum_hom_comp _).trans
        ((Hom.genusSum_tensorHom g (hspider h k)).trans (by rw [genusSum_hspider]))
    refine ⟨fun h0 => ?_, fun h1 => Or.inl ?_⟩
    · rw [hc] at h0
      exact absurd h0 (Nat.succ_ne_zero _)
    · rw [hc] at h1
      obtain ⟨ψ, hψ, rfl⟩ := ih.1 (Nat.succ_injective h1)
      refine ⟨k, (λ_ (BraidRep.tensorPow circle (k + 1))).symm ≪≫
        whiskerRightIso ψ (BraidRep.tensorPow circle (k + 1)),
        (isGeometric_leftUnitor _).symm.trans (hψ.whiskerRight _), ?_⟩
      rw [hs, hψ.genusSum_hom, Nat.zero_add]
      exact rightUnitor_inv_comp_tensorHom_eq ψ.hom (hspider h k)
  | @closed Y g h hg ih =>
    refine ⟨fun h0 => ?_, fun h1 => Or.inr ?_⟩
    · rw [Hom.compCount_endo_comp, compCount_closedSurface] at h0
      omega
    · rw [Hom.compCount_endo_comp, compCount_closedSurface] at h1
      obtain ⟨ψ, hψ, rfl⟩ := ih.1 (by omega)
      refine ⟨ψ, hψ, ?_⟩
      rw [Hom.genusSum_endo_comp, genusSum_closedSurface, hψ.genusSum_hom, Nat.add_zero]
  | @iso X X' f φ hφ hf ih =>
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · rw [hφ.compCount_comp_hom] at h0
      obtain ⟨ψ, hψ, rfl⟩ := ih.1 h0
      exact ⟨ψ ≪≫ φ, hψ.trans hφ, rfl⟩
    · rw [hφ.compCount_comp_hom] at h1
      rw [hφ.genusSum_comp_hom]
      rcases ih.2 h1 with ⟨k, φ₀, hφ₀, e⟩ | ⟨ψ, hψ, e⟩
      · refine Or.inl ⟨k, φ₀ ≪≫ φ, hφ₀.trans hφ, ?_⟩
        rw [Iso.trans_hom, ← Category.assoc, ← e]
      · refine Or.inr ⟨ψ ≪≫ φ, hψ.trans hφ, ?_⟩
        rw [Iso.trans_hom, ← Category.assoc, ← e]

end BordismB

import Canon.ClassicalLanglands.Bun

/-!
# Morphisms between trivial families of torsors

A morphism of trivial families on `C` over `g : S' ⟶ S` is left multiplication by a unique map
`σ : C × S' ⟶ G`, and composition multiplies these maps. So the automorphisms of the trivial
family over the identity of `S` are the points of `G` on `C × S`.

## Main definitions

* `ClassicalLanglands.Bun.translation`: the morphism given by `g` and `σ`.

## Main results

* `ClassicalLanglands.Bun.translation_comp`, `ClassicalLanglands.Bun.existsUnique_translation`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open scoped MonObj

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The morphism of trivial families over `g` that multiplies on the left by `σ`. -/
def translation {S' S : Over B} (g : S' ⟶ S) (σ : C ⊗ S' ⟶ G) :
    (⟨S', SchemeTorsor.trivial G (C ⊗ S')⟩ : Bun C G) ⟶ ⟨S, SchemeTorsor.trivial G (C ⊗ S)⟩ where
  base := g
  map :=
    { hom := lift (fst (C ⊗ S') G ≫ (C ◁ g)) ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G)
      isPullback := by
        let e : (C ⊗ S') ⊗ G ≅ (C ⊗ S') ⊗ G :=
          { hom := lift (fst (C ⊗ S') G) ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G)
            inv := lift (fst (C ⊗ S') G) ((fst (C ⊗ S') G ≫ σ⁻¹) * snd (C ⊗ S') G)
            hom_inv_id := by
              apply CartesianMonoidalCategory.hom_ext <;>
                simp [MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc]
            inv_hom_id := by
              apply CartesianMonoidalCategory.hom_ext <;>
                simp [MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc] }
        have : IsIso e.hom := e.isIso_hom
        have h := (IsPullback.of_horiz_isIso (fst := e.hom) (snd := fst (C ⊗ S') G)
          (f := fst (C ⊗ S') G) (g := 𝟙 (C ⊗ S')) ⟨by simp [e]⟩).paste_horiz
          (isPullback_map_fst (C ◁ g) G)
        rw [Category.id_comp] at h
        have he : e.hom ≫ lift (fst (C ⊗ S') G ≫ (C ◁ g)) (snd (C ⊗ S') G) =
            lift (fst (C ⊗ S') G ≫ (C ◁ g)) ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [e]
        exact he ▸ h
      act_hom := by
        change lift (fst ((C ⊗ S') ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
            lift (fst (C ⊗ S') G ≫ (C ◁ g)) ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G) =
          lift (fst ((C ⊗ S') ⊗ G) G ≫
              lift (fst (C ⊗ S') G ≫ (C ◁ g)) ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G))
              (snd _ _) ≫
            lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
        apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc] }

@[simp]
theorem translation_base {S' S : Over B} (g : S' ⟶ S) (σ : C ⊗ S' ⟶ G) :
    (translation g σ).base = g :=
  rfl

theorem translation_hom {S' S : Over B} (g : S' ⟶ S) (σ : C ⊗ S' ⟶ G) :
    (translation g σ).map.hom =
      lift (fst (C ⊗ S') G ≫ (C ◁ g)) ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G) :=
  rfl

/-- The translation by the unit over the identity is the identity. -/
theorem translation_one (S : Over B) :
    translation (𝟙 S) (1 : C ⊗ S ⟶ G) = 𝟙 _ :=
  Hom.ext' rfl (by
    rw [translation_hom]
    apply CartesianMonoidalCategory.hom_ext <;> simp [SchemeTorsor.trivial, MonObj.comp_one])

/-- Translations compose by multiplying, the second one pulled back along the first map. -/
theorem translation_comp {S'' S' S : Over B} (g : S'' ⟶ S') (σ : C ⊗ S'' ⟶ G) (h : S' ⟶ S)
    (τ : C ⊗ S' ⟶ G) :
    translation g σ ≫ translation h τ = translation (g ≫ h) (((C ◁ g) ≫ τ) * σ) :=
  Hom.ext' rfl (by
    change lift (fst (C ⊗ S'') G ≫ (C ◁ g)) ((fst (C ⊗ S'') G ≫ σ) * snd (C ⊗ S'') G) ≫
        lift (fst (C ⊗ S') G ≫ (C ◁ h)) ((fst (C ⊗ S') G ≫ τ) * snd (C ⊗ S') G) =
      lift (fst (C ⊗ S'') G ≫ (C ◁ (g ≫ h)))
        ((fst (C ⊗ S'') G ≫ (((C ◁ g) ≫ τ) * σ)) * snd (C ⊗ S'') G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc])

/-- Every morphism of trivial families is the translation by exactly one map to the group. -/
theorem existsUnique_translation {S' S : Over B}
    (f : (⟨S', SchemeTorsor.trivial G (C ⊗ S')⟩ : Bun C G) ⟶
      ⟨S, SchemeTorsor.trivial G (C ⊗ S)⟩) :
    ∃! σ : C ⊗ S' ⟶ G, f = translation f.base σ := by
  let m : (C ⊗ S') ⊗ G ⟶ (C ⊗ S) ⊗ G := f.map.hom
  let s : C ⊗ S' ⟶ (C ⊗ S') ⊗ G := lift (𝟙 _) 1
  refine ⟨s ≫ m ≫ snd (C ⊗ S) G, Hom.ext' rfl ?_, fun σ hσ => ?_⟩
  · have w : m ≫ fst (C ⊗ S) G = fst (C ⊗ S') G ≫ (C ◁ f.base) := f.map.isPullback.w
    have a : lift (fst ((C ⊗ S') ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ m =
        lift (fst ((C ⊗ S') ⊗ G) G ≫ m) (snd _ _) ≫
          lift (fst ((C ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) :=
      f.map.act_hom
    have k : lift (fst (C ⊗ S') G ≫ s) (snd (C ⊗ S') G) ≫
        lift (fst ((C ⊗ S') ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s, MonObj.comp_mul]
    have b := lift (fst (C ⊗ S') G ≫ s) (snd (C ⊗ S') G) ≫= a =≫ snd (C ⊗ S) G
    rw [Category.assoc, reassoc_of% k] at b
    simp [s, MonObj.comp_mul, MonObj.comp_one] at b
    change m = lift (fst (C ⊗ S') G ≫ (C ◁ f.base))
      ((fst (C ⊗ S') G ≫ s ≫ m ≫ snd (C ⊗ S) G) * snd (C ⊗ S') G)
    apply CartesianMonoidalCategory.hom_ext
    · simpa using w
    · simp only [lift_snd, s, comp_lift_assoc, Category.comp_id, MonObj.comp_one]
      exact b
  · have hm : m = lift (fst (C ⊗ S') G ≫ (C ◁ f.base))
        ((fst (C ⊗ S') G ≫ σ) * snd (C ⊗ S') G) := congrArg (fun x => (Hom.map x).hom) hσ
    simp [s, hm, MonObj.comp_mul]

end ClassicalLanglands.Bun

end

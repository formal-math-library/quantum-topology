import Canon.HigherFusion.Condensation.Proofs.Presheaves.Enrichment

/-!
# Composition with a morphism over the base

A morphism over the base induces maps of the n-uple spaces of morphisms over it by composition on
either side, functorially and compatibly with the composition of the enriched category.

## Main definitions

* `HigherFusion.Condensation.mapsAlongLevels.precomp f z`, `postcomp x g`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)}

namespace mapsAlongLevels

/-- Composition with a morphism over the base before. -/
def precomp {x x' : Over B} (f : x ⟶ x') (z : Over B) :
    mapsAlongLevels x' z ⟶ mapsAlongLevels x z where
  app k :=
    { app := fun l => ↾fun g => ⟨(f.left ▷ _) ≫ g.1, by
        rw [Category.assoc, g.2, CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.w]⟩
      naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun g => Subtype.ext (by
        change (f.left ▷ _) ≫ (x'.left ◁ _) ≫ g.1 = (x.left ◁ _) ≫ (f.left ▷ _) ≫ g.1
        rw [← whisker_exchange_assoc]) }
  naturality k k' φ := by
    ext l g
    refine Subtype.ext ?_
    change (f.left ▷ _) ≫ (x'.left ◁ _) ≫ g.1 = (x.left ◁ _) ≫ (f.left ▷ _) ≫ g.1
    rw [← whisker_exchange_assoc]

/-- Composition with a morphism over the base after. -/
def postcomp (x : Over B) {z z' : Over B} (g : z ⟶ z') :
    mapsAlongLevels x z ⟶ mapsAlongLevels x z' where
  app k :=
    { app := fun l => ↾fun h => ⟨h.1 ≫ g.left, by rw [Category.assoc, Over.w, h.2]⟩
      naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun h => Subtype.ext
        (Category.assoc _ _ _) }
  naturality k k' φ := by
    ext l h
    exact Subtype.ext (Category.assoc _ _ _)

/-- Composition with the identity before changes nothing. -/
theorem precomp_id (x z : Over B) : precomp (𝟙 x) z = 𝟙 _ := by
  ext k l g
  refine Subtype.ext ?_
  change ((𝟙 x.left) ▷ _) ≫ g.1 = g.1
  rw [id_whiskerRight, Category.id_comp]

/-- Composition before with a composite. -/
theorem precomp_comp {x x' x'' : Over B} (f : x ⟶ x') (f' : x' ⟶ x'') (z : Over B) :
    precomp (f ≫ f') z = precomp f' z ≫ precomp f z := by
  ext k l g
  refine Subtype.ext ?_
  change ((f.left ≫ f'.left) ▷ _) ≫ g.1 = (f.left ▷ _) ≫ (f'.left ▷ _) ≫ g.1
  rw [comp_whiskerRight, Category.assoc]

/-- Composition before commutes with the enriched composition. -/
theorem precomp_whiskerRight_comp {x x' : Over B} (f : x ⟶ x') (y z : Over B) :
    precomp f y ▷ mapsAlongLevels y z ≫ comp x y z = comp x' y z ≫ precomp f z := by
  ext k l ⟨g, h⟩
  refine Subtype.ext ?_
  change lift ((f.left ▷ _) ≫ g.1) (snd _ _) ≫ h.1 = (f.left ▷ _) ≫ lift g.1 (snd _ _) ≫ h.1
  rw [← Category.assoc (f.left ▷ _), CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.whiskerRight_snd]

/-- Composition in the middle may be performed on either side. -/
theorem postcomp_whiskerRight_comp (x : Over B) {y y' : Over B} (g : y ⟶ y') (z : Over B) :
    postcomp x g ▷ mapsAlongLevels y' z ≫ comp x y' z =
      mapsAlongLevels x y ◁ precomp g z ≫ comp x y z := by
  ext k l ⟨h, h'⟩
  refine Subtype.ext ?_
  change lift (h.1 ≫ g.left) (snd _ _) ≫ h'.1 = lift h.1 (snd _ _) ≫ (g.left ▷ _) ≫ h'.1
  rw [← Category.assoc (lift h.1 (snd _ _)), CartesianMonoidalCategory.lift_whiskerRight]

/-- Composition after commutes with the enriched composition. -/
theorem whiskerLeft_postcomp_comp (x y : Over B) {z z' : Over B} (g : z ⟶ z') :
    mapsAlongLevels x y ◁ postcomp y g ≫ comp x y z' = comp x y z ≫ postcomp x g := by
  ext k l ⟨h, h'⟩
  exact Subtype.ext (Category.assoc _ _ _).symm

/-- The identity composed after is the morphism. -/
theorem id_postcomp {x y : Over B} (f : x ⟶ y) :
    id x ≫ postcomp x f = id y ≫ precomp f y := by
  ext k l p
  refine Subtype.ext ?_
  change fst _ _ ≫ f.left = (f.left ▷ _) ≫ fst _ _
  rw [CartesianMonoidalCategory.whiskerRight_fst]

end mapsAlongLevels

end HigherFusion.Condensation

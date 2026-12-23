/-
Walls are isomorphic in the defect theory exactly when their labels are equivalent.
-/
import Canon.Lemmas.FurtherNotions.WallStates.Proofs.SphereStates
import Canon.TensorCat.SurfaceDefects.DomainWalls

/-!
# Isomorphic walls and equivalent labels

In the defect theory made of a Reshetikhin–Turaev theory the points at which one line on walls
becomes another are the states of a sphere.  These states are the maps of bimodules.  So two lines
are joined by points that cancel each other exactly when their bimodules are isomorphic, and two
walls are isomorphic exactly when their labels are equivalent in the bicategory of bimodules.

* `RefinedNotions.areIsomorphicLines_sphereStates_iff`: isomorphic lines.
* `RefinedNotions.areIsomorphicWalls_iff`: **isomorphic walls.**
-/

universe v u

open CategoryTheory CategoryTheory.Limits DefectTQFT MonoidalCategory

namespace RefinedNotions

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r) [PivotalCategoryB C] {A B : C} [MonObj A] [MonObj B]

/-- Two lines between walls are joined by points that cancel each other exactly when their
bimodules are isomorphic. -/
theorem areIsomorphicLines_sphereStates_iff {F G : WallLabel A B} (X Y : Bimod F.mon G.mon) :
    AreIsomorphicLines (fun X Y => (WallLabel.sphereStates Z X Y : Set (X.X ⟶ Y.X))) X Y ↔
      Nonempty (X ≅ Y) := by
  have h (X Y : Bimod F.mon G.mon) (f : X.X ⟶ Y.X) :
      f ∈ (WallLabel.sphereStates Z X Y : Set (X.X ⟶ Y.X)) ↔ ∃ g : X ⟶ Y, g.hom = f :=
    Set.ext_iff.1 (FurtherNotions.WallStates.coe_sphereStates Z X Y) f
  constructor
  · rintro ⟨p, hp, hp'⟩
    obtain ⟨f, hf⟩ := (h _ _ _).1 hp
    obtain ⟨g, hg⟩ := (h _ _ _).1 hp'
    exact ⟨⟨f, g, Bimod.hom_ext _ _ (by simp [hf, hg]), Bimod.hom_ext _ _ (by simp [hf, hg])⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.hom.hom, e.inv.hom, congrArg Bimod.Hom.hom e.hom_inv_id,
      congrArg Bimod.Hom.hom e.inv_hom_id⟩, (h _ _ _).2 ⟨e.hom, rfl⟩, (h _ _ _).2 ⟨e.inv, rfl⟩⟩

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Two walls are isomorphic** in the defect theory made of a Reshetikhin–Turaev theory exactly
when their labels are equivalent in the bicategory of labels. -/
theorem areIsomorphicWalls_iff (F G : WallLabel A B) :
    AreIsomorphicWalls Z F G ↔ Nonempty (Bicategory.Equivalence F G) := by
  constructor
  · rintro ⟨X, Y, h, h'⟩
    obtain ⟨e⟩ := (areIsomorphicLines_sphereStates_iff Z _ _).1 h
    obtain ⟨e'⟩ := (areIsomorphicLines_sphereStates_iff Z _ _).1 h'
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (ObjectProperty.isoMk _ e).symm
      (ObjectProperty.isoMk _ e')⟩
  · rintro ⟨e⟩
    exact ⟨e.hom, e.inv,
      (areIsomorphicLines_sphereStates_iff Z _ _).2 ⟨(ObjectProperty.ι _).mapIso e.unit.symm⟩,
      (areIsomorphicLines_sphereStates_iff Z _ _).2 ⟨(ObjectProperty.ι _).mapIso e.counit⟩⟩

end RefinedNotions

/-
Braided crossed categories for the trivial group.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GCrossed.OfBraided
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent

/-!
# Braided crossed categories for the trivial group

A braided `G`-crossed category, `TensorCat.BraidedGCrossed`, is for the trivial group `G` the same
as a braided category.

* `Checks.TrivialGroupCrossed.braidedCategory`: the braiding of a braided crossed category for the
  trivial group.
* `Checks.TrivialGroupCrossed.isEquivalent_ofBraided`: the braided crossed category is equivalent to
  the one made from this braiding.
* `Checks.TrivialGroupCrossed.braiding_ofBraided`: every braiding arises in this way.
-/

universe w w' v u

namespace Checks.TrivialGroupCrossed

open CategoryTheory MonoidalCategory TensorCat BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Subsingleton G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

omit [Linear k C] in
/-- For the trivial group every object is homogeneous. -/
theorem component_of_subsingleton (γ : Grading G C) (g : G) (X : C) : γ.component g X := by
  obtain ⟨n, h, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have := γ.isClosedUnderIsomorphisms g
  exact (γ.component g).prop_of_iso e.symm
    (γ.biproduct_mem g b hb fun i ↦ Subsingleton.elim (h i) g ▸ hY i)

/-- The braiding of a braided crossed category for the trivial group. -/
@[instance_reducible]
noncomputable def braidedCategory (S : BraidedGCrossed k G C) : BraidedCategory C where
  braiding X Y := S.trivialBraiding X (component_of_subsingleton _ _ _) Y
  braiding_naturality_right X _ _ f := S.trivialBraiding_naturality_right X _ f
  braiding_naturality_left f Z := S.trivialBraiding_naturality_left _ _ f Z
  hexagon_forward X Y Z := S.trivialBraiding_hexagon_forward X _ Y Z
  hexagon_reverse X Y Z := S.trivialBraiding_hexagon_reverse X Y _ _ _ Z

/-- A braided crossed category for the trivial group is equivalent to the one made from its
braiding. -/
theorem isEquivalent_ofBraided (S : BraidedGCrossed k G C) :
    letI := braidedCategory S
    S.IsEquivalent (ofBraided k S.grading fun _ _ _ _ ↦ component_of_subsingleton _ _ _) := by
  let := braidedCategory S
  let η (g : G) : S.action.F g ⋙ 𝟭 C ≅ 𝟭 C ⋙ 𝟭 C :=
    (S.action.F g).rightUnitor ≪≫ S.action.congrIso (Subsingleton.elim g 1) ≪≫ S.action.unitIso ≪≫
      (𝟭 C).leftUnitor.symm
  have hη (g : G) (X : C) : (η g).hom.app X =
      eqToHom (congrArg (fun m ↦ (S.action.F m).obj X) (Subsingleton.elim g 1)) ≫
        S.action.unitIso.hom.app X := by
    simp [η, GroupAction.congrIso_hom_app]
  refine ⟨𝟭 C, inferInstance, fun g X h ↦ h, η, IsTensorFunctor.id k C, inferInstance,
    fun g ↦ inferInstanceAs (NatTrans.IsMonoidal ((S.action.F g).rightUnitor.hom ≫
      (S.action.congrIso (Subsingleton.elim g 1)).hom ≫ S.action.unitIso.hom ≫
        (𝟭 C).leftUnitor.inv)), fun g h X ↦ ?_, fun g X hX Y ↦ ?_⟩
  · obtain rfl := Subsingleton.elim g 1
    obtain rfl := Subsingleton.elim h 1
    change (η 1).hom.app ((S.action.F 1).obj X) ≫ (η 1).hom.app X ≫ 𝟙 X =
      (S.action.γ 1 1).hom.app X ≫ (η (1 * 1)).hom.app X
    rw [hη, hη, hη, S.action.unitIso_hom_app_F 1 X]
    simp
  · obtain rfl := Subsingleton.elim g 1
    change (S.braiding 1 X hX Y).hom ≫ 𝟙 _ ≫ (η 1).hom.app Y ▷ X =
      𝟙 _ ≫ (S.trivialBraiding X _ Y).hom
    rw [hη, trivialBraiding_hom]
    simp

/-- Every braiding is the braiding of a braided crossed category for the trivial group. -/
theorem braiding_ofBraided [BraidedCategory C] (γ : Grading G C) (X Y : C) :
    (braidedCategory (ofBraided k γ fun _ _ _ _ ↦ component_of_subsingleton _ _ _)).braiding X Y =
      β_ X Y := by
  have h : (GroupAction.trivial G C).unitIso.hom.app Y = 𝟙 Y := by
    have h1 := (GroupAction.trivial G C).map_unitIso_hom_app Y
    rw [NatTrans.comp_app, GroupAction.congrIso_hom_app] at h1
    simpa [GroupAction.trivial] using h1
  ext
  change (β_ X Y).hom ≫ (GroupAction.trivial G C).unitIso.hom.app Y ▷ X = (β_ X Y).hom
  rw [h]
  exact (congrArg _ (id_whiskerRight Y X)).trans (Category.comp_id _)

end Checks.TrivialGroupCrossed

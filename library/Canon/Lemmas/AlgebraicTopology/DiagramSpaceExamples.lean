import Canon.AlgebraicTopology.Spectrum.Diagram.DSpace
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# A point and a discrete `D`-space over abelian groups

Over the category of abelian groups with discrete morphism sets, the constant point and the
underlying set based at zero are `D`-spaces, with maps between them in both directions.
-/

open CategoryTheory Limits Topology TopologicalSpace

namespace HomotopicalAlgebra.DiagramSpace

/-- Over abelian groups there are a `D`-space `P` with one-point values and a `D`-space `Y` with a
discrete value that is no point, and maps both ways between them. -/
theorem exists_dSpace_point_discrete :
    letI : ∀ a b : AddCommGrpCat.{0}, TopologicalSpace (a ⟶ b) := fun _ _ => ⊥
    ∃ (P Y : DSpace AddCommGrpCat.{0}) (d : AddCommGrpCat.{0}) (y : (Y.obj.obj d).right),
      Nonempty (P ⟶ Y) ∧ Nonempty (Y ⟶ P) ∧ (∀ e, Subsingleton (P.obj.obj e).right) ∧
        DiscreteTopology (Y.obj.obj d).right ∧ y ≠ (Y.obj.obj d).pt := by
  let : ∀ a b : AddCommGrpCat.{0}, TopologicalSpace (a ⟶ b) := fun _ _ => ⊥
  let : ∀ A : AddCommGrpCat.{0}, TopologicalSpace A := fun _ => ⊥
  let F : AddCommGrpCat.{0} ⥤ PointedTopCat.{0} :=
    { obj := fun A => PointedTopCat.of A 0
      map := fun {A B} φ => Under.homMk
        (TopCat.ofHom ⟨φ, continuous_bot⟩) (by ext ⟨⟩; exact map_zero φ.hom)
      map_id := fun A => by ext a; rfl
      map_comp := fun φ ψ => by ext a; rfl }
  have hd (A : AddCommGrpCat.{0}) : DiscreteTopology (F.obj A).right := ⟨rfl⟩
  have hF : IsDSpace F :=
    ⟨⟨fun a b x => rfl, fun a => inferInstance, fun a b =>
      continuous_from_compactlyGenerated _ fun S g => Continuous.comp (by
        have : DiscreteTopology (a ⟶ b) := ⟨rfl⟩
        exact continuous_of_discreteTopology) g.continuous⟩,
      fun a => ⟨fun _ _ => isClosed_discrete _⟩⟩
  let pnt : PointedTopCat.{0} := PointedTopCat.of PUnit.{1} PUnit.unit
  let P : AddCommGrpCat.{0} ⥤ PointedTopCat.{0} := (Functor.const _).obj pnt
  have hP : IsDSpace P :=
    ⟨⟨fun _ _ _ => rfl, fun _ => inferInstanceAs (UCompactlyGeneratedSpace.{0} PUnit.{1}),
      fun _ _ => continuous_from_compactlyGenerated _ fun _ _ =>
        continuous_of_const fun _ _ => rfl⟩,
      fun _ => ⟨fun _ _ => Set.subsingleton_of_subsingleton (α := PUnit.{1}) |>.isClosed⟩⟩
  let i : P ⟶ F :=
    { app := fun A => Under.homMk (TopCat.ofHom (ContinuousMap.const _ (F.obj A).pt))
        (by ext ⟨⟩; rfl)
      naturality := fun A B φ => by ext x; exact (map_zero φ.hom).symm }
  let p : F ⟶ P :=
    { app := fun A => Under.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
        (by ext ⟨⟩; rfl)
      naturality := fun A B φ => by ext x; rfl }
  exact ⟨⟨P, hP⟩, ⟨F, hF⟩, AddCommGrpCat.of ℤ, (1 : ℤ), ⟨⟨i⟩⟩, ⟨⟨p⟩⟩,
    fun _ => inferInstanceAs (Subsingleton PUnit.{1}), hd _,
    fun h => one_ne_zero (α := ℤ) h⟩

end HomotopicalAlgebra.DiagramSpace

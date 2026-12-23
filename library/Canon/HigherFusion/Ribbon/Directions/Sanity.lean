import Canon.HigherFusion.Ribbon.Directions

/-!
# Tests of the directions of a triple simplicial space

The value of the first direction at `a` is the simplicial space `k ↦ Y_{a, b, k}`, and an
operator of it, face or degeneracy, acts as itself on the first index, in that variance, and as the
identity on the others.
-/

namespace HigherFusion.Directions.Sanity

open CategoryTheory Simplicial Opposite HigherCat

universe u

variable (Y : NUpleSimplicialSpace.{u} (2 + 1))

/-- The first index is the variable, the second the parameter, the third that of the category. -/
theorem firstDirection_value (a b k : SimplexCategory) :
    Nonempty (((firstDirection Y b).obj (op a)).obj (op fun _ => k) ≅
      Y.obj (op ![a, b, k])) :=
  ⟨eqToIso (congrArg (fun m => Y.obj (op m)) (funext fun i => by fin_cases i <;> rfl))⟩

/-- In the diagram that remembers only the first index, the value over `a` is that of `a`. -/
theorem firstDirection_first_only (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (a b k : SimplexCategory) :
    ((firstDirection ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ F) b).obj (op a)).obj
      (op fun _ => k) = F.obj (op a) :=
  rfl

/-- In the diagram that remembers only the first index, an operator, a face for instance, acts as
that of the diagram, so the direction is not reversed. -/
theorem firstDirection_map_first_only (F : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (b k : SimplexCategory) {a a' : SimplexCategory} (f : a' ⟶ a) :
    ((firstDirection ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ F) b).map f.op).app
      (op fun _ => k) = F.map f.op :=
  rfl

/-- In the diagram that remembers only the second index, the operators of the first direction
act as identities. -/
theorem firstDirection_map_second_only (F : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (b k : SimplexCategory) {a a' : SimplexCategory} (f : a' ⟶ a) :
    ((firstDirection ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 1).op ⋙ F) b).map f.op).app
      (op fun _ => k) = 𝟙 (F.obj (op b)) :=
  F.map_id _

/-- In the diagram that remembers only the third index, each value of the first direction is that
diagram, its operators acting in their own variance. -/
theorem firstDirection_map_third_only (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (a b : SimplexCategory)
    {k k' : SimplexCategory} (f : k' ⟶ k) :
    ((firstDirection ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙ F) b).obj (op a)).map
      (Quiver.Hom.op (X := fun _ : Fin 1 => k') (Y := fun _ => k) fun _ => f) = F.map f.op :=
  rfl

/-- In the second direction the first two indices change places: in the diagram that remembers only
the second index an operator acts as that of the diagram. -/
theorem secondDirection_map_second_only (F : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (a k : SimplexCategory) {b b' : SimplexCategory} (f : b' ⟶ b) :
    ((secondDirection ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 1).op ⋙ F) a).map f.op).app
      (op fun _ => k) = F.map f.op :=
  rfl

/-- In the diagram that remembers only the first index, the operators of the second direction act as
identities. -/
theorem secondDirection_map_first_only (F : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (a k : SimplexCategory) {b b' : SimplexCategory} (f : b' ⟶ b) :
    ((secondDirection ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ F) a).map f.op).app
      (op fun _ => k) = 𝟙 (F.obj (op a)) :=
  F.map_id _

end HigherFusion.Directions.Sanity

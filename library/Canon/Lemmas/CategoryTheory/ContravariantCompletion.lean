/-
Contravariant endofunctors on completed categories and split Grothendieck groups.
-/
import Canon.Lemmas.KTheory.SplitK0
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Contravariant endofunctors on completions

An additive functor `F : Cᵒᵖ ⥤ C` extends to the category of matrices by transposing and to the
idempotent completion by applying it to the idempotents. An additive contravariant endofunctor
of a category with biproducts acts on the split Grothendieck group by `[X] ↦ [F X]`.

* `CategoryTheory.Mat_.mapTranspose`, `CategoryTheory.Idempotents.Karoubi.mapOp`: the extensions.
* `KTheory.SplitK0.mapOp`: the map on the split Grothendieck group.
-/

universe v u

open CategoryTheory Limits Idempotents Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The extension of a contravariant endofunctor to the idempotent completion. -/
@[simps]
def Idempotents.Karoubi.mapOp (F : Cᵒᵖ ⥤ C) : (Karoubi C)ᵒᵖ ⥤ Karoubi C where
  obj P := ⟨F.obj (op P.unop.X), F.map P.unop.p.op, by
    rw [← F.map_comp, ← op_comp, P.unop.idem]⟩
  map {P Q} φ := ⟨F.map φ.unop.f.op, by
    show F.map P.unop.p.op ≫ F.map φ.unop.f.op ≫ F.map Q.unop.p.op = _
    simp only [← F.map_comp, ← op_comp, Category.assoc, φ.unop.comm]⟩
  map_id P := by ext; simp
  map_comp φ ψ := by ext; simp

instance Idempotents.Karoubi.mapOp_additive [Preadditive C] (F : Cᵒᵖ ⥤ C) [F.Additive] :
    (Karoubi.mapOp F).Additive where
  map_add {P Q φ ψ} := by ext; simp; rfl

variable [Preadditive C]

/-- The extension of an additive contravariant endofunctor to matrices: entries go to their
images and the matrix is transposed. -/
noncomputable def Mat_.mapTranspose (F : Cᵒᵖ ⥤ C) [F.Additive] : (Mat_ C)ᵒᵖ ⥤ Mat_ C where
  obj M := ⟨M.unop.ι, fun i => F.obj (op (M.unop.X i))⟩
  map φ := fun i j => F.map (φ.unop j i).op
  map_id M := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · refine Eq.trans ?_ (Mat_.id_apply_of_ne _ i j hij).symm
      exact (congrArg (fun x => F.map (Quiver.Hom.op x))
        (Mat_.id_apply_of_ne M.unop j i hij.symm)).trans (F.map_zero _ _)
  map_comp φ ψ := by
    ext i j
    show F.map ((ψ.unop ≫ φ.unop) j i).op = _
    simp [Mat_.comp_apply, op_sum, Functor.map_sum]
    rfl

instance Mat_.mapTranspose_additive (F : Cᵒᵖ ⥤ C) [F.Additive] :
    (Mat_.mapTranspose F).Additive where
  map_add {M N φ ψ} := by
    ext i j
    exact (congrArg F.map (op_add _ _ _)).trans F.map_add

end CategoryTheory

namespace KTheory.SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- An additive contravariant endofunctor takes a decomposition of an object to one of its
image. -/
theorem of_obj_op_eq_add (F : Cᵒᵖ ⥤ C) [F.Additive] {X Y Z : C} (e : X ≅ Y ⊞ Z) :
    of (F.obj (op X)) = of (F.obj (op Y)) + of (F.obj (op Z)) := by
  have h : ∀ {A B D : C} (x : A ⟶ B) (y : B ⟶ D),
      F.map y.op ≫ F.map x.op = F.map (x ≫ y).op := fun x y => by
    rw [← F.map_comp, ← op_comp]
  refine of_eq_add_of_isBilimit
    { pt := F.obj (op X)
      fst := F.map (biprod.inl ≫ e.inv).op
      snd := F.map (biprod.inr ≫ e.inv).op
      inl := F.map (e.hom ≫ biprod.fst).op
      inr := F.map (e.hom ≫ biprod.snd).op
      inl_fst := by rw [h]; simp
      inl_snd := by rw [h]; simp
      inr_fst := by rw [h]; simp
      inr_snd := by rw [h]; simp } (isBinaryBilimitOfTotal _ ?_)
  show F.map _ ≫ F.map _ + F.map _ ≫ F.map _ = _
  refine (congrArg₂ (· + ·) (h _ _) (h _ _)).trans ?_
  rw [← F.map_add, ← op_add]
  have h1 : (e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv + (e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv =
      e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  rw [h1, biprod.total]
  simp

/-- The map on the split Grothendieck group of an additive contravariant endofunctor. -/
noncomputable def mapOp (F : Cᵒᵖ ⥤ C) [F.Additive] : SplitK0 C →+ SplitK0 C :=
  lift (fun X => of (F.obj (op X))) fun _ _ _ ⟨e⟩ => of_obj_op_eq_add F e

@[simp]
theorem mapOp_of (F : Cᵒᵖ ⥤ C) [F.Additive] (X : C) : mapOp F (of X) = of (F.obj (op X)) :=
  lift_of _ _ X

end KTheory.SplitK0

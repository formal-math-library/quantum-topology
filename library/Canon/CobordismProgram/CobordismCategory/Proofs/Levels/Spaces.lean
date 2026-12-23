import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Simplices
import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The simplicial spaces of long manifolds with cuts

Long manifolds with `p + 1` cuts form a simplicial space in `p`, and those that are cylinders near
their cuts form a simplicial subspace. Flattening deforms each level into the straight ones and
keeps these straight, so the inclusion is a weak homotopy equivalence in each degree.

## Main definitions

* `CobordismProgram.LongManifold.longCuts F E d`: the simplicial space of long manifolds with
  cuts.
* `CobordismProgram.LongManifold.straightCuts F E d`: its subspace of straight ones.

## Main results

* `CobordismProgram.LongManifold.isWeakEquivalence_straightInclusion`: the inclusion is a weak
  homotopy equivalence in each degree.
-/

namespace CobordismProgram.LongManifold

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] (d : ℕ)

/-- The space of long manifolds with `p + 1` cuts. -/
def longCutsLevel (p : ℕ) : SSet.{0} where
  obj L := LongCuts F E d p L.unop.len
  map f := TypeCat.ofHom fun A => A.spatial f.unop.toOrderHom
  map_id L := by
    ext A : 3
    exact LongCuts.spatial_id A
  map_comp f g := by
    ext A : 3
    exact LongCuts.spatial_comp (⇑g.unop.toOrderHom) (⇑f.unop.toOrderHom) A

/-- The space of straight long manifolds with `p + 1` cuts. -/
def straightCutsLevel (p : ℕ) : SSet.{0} where
  obj L := {A : LongCuts F E d p L.unop.len // A.IsStraight}
  map f := TypeCat.ofHom fun A => ⟨A.1.spatial f.unop.toOrderHom, A.2.spatial _⟩
  map_id L := by
    ext A : 3
    exact Subtype.ext (LongCuts.spatial_id A.1)
  map_comp f g := by
    ext A : 3
    exact Subtype.ext (LongCuts.spatial_comp (⇑g.unop.toOrderHom) (⇑f.unop.toOrderHom) A.1)

/-- The simplicial space of long manifolds with cuts: simplicial operators select cuts. -/
def longCuts : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj P := longCutsLevel F E d P.unop.len
  map g :=
    { app := fun _ => TypeCat.ofHom fun A => LongCuts.reindex g.unop.toOrderHom A
      naturality := fun _ _ _ => rfl }

/-- The simplicial space of straight long manifolds with cuts. -/
def straightCuts : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj P := straightCutsLevel F E d P.unop.len
  map g :=
    { app := fun _ => TypeCat.ofHom fun A =>
        ⟨A.1.reindex g.unop.toOrderHom, A.2.reindex _⟩
      naturality := fun _ _ _ => rfl }

/-- The inclusion of the straight long manifolds with cuts. -/
def straightInclusion : straightCuts F E d ⟶ longCuts F E d where
  app _ :=
    { app := fun _ => TypeCat.ofHom Subtype.val
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Flattening a level completely. -/
def flattenLevel (p : ℕ) : longCutsLevel F E d p ⟶ straightCutsLevel F E d p where
  app _ := TypeCat.ofHom fun A => ⟨A.flatten fun _ => 1, A.isStraight_flatten_one⟩
  naturality _ _ f := by
    ext A : 3
    exact Subtype.ext (LongCuts.flatten_spatial f.unop.toOrderHom (fun _ => 1) A).symm

/-- The flattening homotopy on a level. -/
def flattenHomotopy (p : ℕ) :
    SSet.Homotopy (𝟙 (longCutsLevel F E d p))
      (flattenLevel F E d p ≫ (straightInclusion F E d).app (op ⦋p⦌)) where
  h :=
    { app := fun L => TypeCat.ofHom fun x : LongCuts F E d p L.unop.len × _ =>
        x.1.flatten fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)
      naturality := fun L L' f => by
        ext x : 3
        exact (LongCuts.flatten_spatial f.unop.toOrderHom
          (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1).symm }
  h₀ := by
    ext L A
    refine (congrArg (LongCuts.flatten · A) ?_).trans A.flatten_zero
    exact funext fun _ => Nat.cast_zero
  h₁ := by
    ext L A
    exact congrArg (LongCuts.flatten · A) (funext fun _ => Nat.cast_one)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The flattening homotopy on a level, inside the straight long manifolds. -/
def straightFlattenHomotopy (p : ℕ) :
    SSet.Homotopy (𝟙 (straightCutsLevel F E d p))
      ((straightInclusion F E d).app (op ⦋p⦌) ≫ flattenLevel F E d p) where
  h :=
    { app := fun L => TypeCat.ofHom fun x : {A : LongCuts F E d p L.unop.len // A.IsStraight} × _ =>
        ⟨x.1.1.flatten fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ),
          x.1.1.isStraight_flatten _ (Or.inl x.1.2)⟩
      naturality := fun L L' f => by
        ext x : 3
        exact Subtype.ext (LongCuts.flatten_spatial f.unop.toOrderHom
          (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1.1).symm }
  h₀ := by
    ext L A
    refine Subtype.ext ((congrArg (LongCuts.flatten · A.1) ?_).trans A.1.flatten_zero)
    exact funext fun _ => Nat.cast_zero
  h₁ := by
    ext L A
    exact Subtype.ext (congrArg (LongCuts.flatten · A.1) (funext fun _ => Nat.cast_one))
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The inclusion of the straight long manifolds with cuts is a weak homotopy equivalence in
each degree. -/
theorem isWeakEquivalence_straightInclusion (P : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((straightInclusion F E d).app P) :=
  isWeakEquivalence_of_homotopyInverse _ (flattenLevel F E d P.unop.len)
    (HomotopyClass.mk_eq_of_homotopy (straightFlattenHomotopy F E d P.unop.len)).symm
    (HomotopyClass.mk_eq_of_homotopy (flattenHomotopy F E d P.unop.len)).symm

end

end CobordismProgram.LongManifold

import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.FibrantTransfer

/-!
# Constant maps and spaces of morphisms

A map to the space of arrows of a multi-simplicial space lies in the space of arrows between two
objects if this holds for some of its values and its source and its target are constant.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.IsConstantMap`
* `ComparisonTheorems.TCPresentation.range_le_homSubcomplex`
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open Canon Canon.MultiSimplicialSpace

namespace ComparisonTheorems.TCPresentation

/-- A map takes one value in every dimension. -/
def IsConstantMap {P Y : SSet.{u}} (a : P ⟶ Y) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (s t : P.obj m), a.app m s = a.app m t

variable {P Y Z : SSet.{u}}

/-- A constant map stays constant after a further map. -/
theorem IsConstantMap.comp {a : P ⟶ Y} (h : IsConstantMap a) (b : Y ⟶ Z) :
    IsConstantMap (a ≫ b) := fun m s t => congrArg (b.app m) (h m s t)

/-- A map is constant if it is so after a monomorphism. -/
theorem IsConstantMap.of_comp_mono {a : P ⟶ Y} {b : Y ⟶ Z} [Mono b] (h : IsConstantMap (a ≫ b)) :
    IsConstantMap a := fun m s t => (mono_iff_injective (b.app m)).1 inferInstance (h m s t)

section Hom

variable {n : ℕ} {W : MultiSimplicialSpace.{u} (n + 1)} {x y : W.Object} {k : MultiSimplex n}

/-- A map all of whose values are degenerate on one vertex is constant. -/
theorem isConstantMap_of_range_le_ofSimplex {a : P ⟶ Y} {y : Y _⦋0⦌}
    (h : Subcomplex.range a ≤ Subcomplex.ofSimplex y) : IsConstantMap a := by
  have key : ∀ (m) (s : P.obj m), a.app m s = Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op y :=
    fun m s => by
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h m ⟨s, rfl⟩)
      exact hf.symm.trans (congrArg (fun g : m.unop ⟶ ⦋0⦌ => Y.map g.op y)
        (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact fun m s t => (key m s).trans (key m t).symm

/-- The arrows between two objects have constant sources. -/
theorem isConstantMap_homι_sourceMap :
    IsConstantMap ((homSubcomplex x y k).ι ≫ W.sourceMap.app (op k)) :=
  isConstantMap_of_range_le_ofSimplex (y := objectSimplex x k) (by
    rintro m _ ⟨s, rfl⟩
    exact s.2.1)

/-- The arrows between two objects have constant targets. -/
theorem isConstantMap_homι_targetMap :
    IsConstantMap ((homSubcomplex x y k).ι ≫ W.targetMap.app (op k)) :=
  isConstantMap_of_range_le_ofSimplex (y := objectSimplex y k) (by
    rintro m _ ⟨s, rfl⟩
    exact s.2.2)

/-- A family of arrows with constant source and target is a family of arrows between two objects if
this holds for one of its vertices. -/
theorem range_le_homSubcomplex {a : P ⟶ (W.slice.obj (op ⦋1⦌)).obj (op k)} (v : P _⦋0⦌)
    (hv : a.app _ v ∈ (homSubcomplex x y k).obj _) (hs : IsConstantMap (a ≫ W.sourceMap.app (op k)))
    (ht : IsConstantMap (a ≫ W.targetMap.app (op k))) :
    Subcomplex.range a ≤ homSubcomplex x y k := by
  rintro m _ ⟨s, rfl⟩
  have h := (homSubcomplex x y k).map (SimplexCategory.const m.unop ⦋0⦌ 0).op hv
  have e : (a.app m (P.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v)) ∈
      (homSubcomplex x y k).obj m := by
    rwa [NatTrans.naturality_apply]
  exact ⟨show (W.sourceMap.app (op k)).app m (a.app m s) ∈
      (Subcomplex.ofSimplex (objectSimplex x k)).obj m from Set.mem_of_eq_of_mem (hs m s _) e.1,
    show (W.targetMap.app (op k)).app m (a.app m s) ∈
      (Subcomplex.ofSimplex (objectSimplex y k)).obj m from Set.mem_of_eq_of_mem (ht m s _) e.2⟩

end Hom

end ComparisonTheorems.TCPresentation

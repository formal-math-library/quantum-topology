import Canon.DerivedGeometry.FamilyComparison
import Canon.Lemmas.InfinityCat.MappingSimplexPairs

/-!
# The pairs over one object

Simplices of a category over `Cᵒᵖ × Fin_*` over one object `c`, with simplices of the value at `c`
of a diagram of simplicial sets, give pairs; for the dg points of a diagram of prestacks these are
the pairs over `c` of its families.

## Main definitions and results

* `DerivedGeometry.pairsAt`, with `pairsAt_pairsMap`;
* `DerivedGeometry.pairsAt_dgPointsFunctor`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex

noncomputable section

namespace DerivedGeometry

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]
  (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ SSet.{u + 1})

/-- The simplices over `c` with simplices of `G c` give pairs. -/
theorem range_pairsAt_le (c : C) :
    Subcomplex.range (lift (snd (G.obj c) (operatorFibre pr c : SSet.{u + 1}) ≫
        (operatorFibre pr c).ι) (fst _ _ ≫ inclusion G c)) ≤ pairs (operatorToBase pr) G := by
  rintro d _ ⟨⟨σ, t, ht⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
  exact hφ.symm.trans rfl

/-- The pairs over one object. -/
def pairsAt (c : C) :
    G.obj c ⊗ (operatorFibre pr c : SSet.{u + 1}) ⟶ pairs (operatorToBase pr) G :=
  Subcomplex.lift _ (range_pairsAt_le pr G c)

/-- Their simplices. -/
theorem pairsAt_app (c : C) {d : SimplexCategoryᵒᵖ}
    (z : (G.obj c).obj d) (σ : (operatorFibre pr c : SSet.{u + 1}).obj d) :
    ((pairsAt pr G c).app d (z, σ)).1 = (σ.1, (inclusion G c).app d z) :=
  rfl

variable {G} {G' : C ⥤ SSet.{u + 1}}

/-- The pairs over one object are natural in the diagram. -/
theorem pairsAt_pairsMap (j : G' ⟶ G) (c : C) :
    pairsAt pr G' c ≫ pairsMap j = j.app c ▷ _ ≫ pairsAt pr G c := by
  rw [← cancel_mono (pairs (operatorToBase pr) G).ι]
  simp only [Category.assoc, pairsAt, pairsMap, Subcomplex.lift_ι]
  ext d ⟨z, σ⟩
  · rfl
  · rfl

variable {k : Type u} [CommRing k]

/-- For dg points they are the pairs of families. -/
theorem pairsAt_dgPointsFunctor (G : C ⥤ Prestack k) (c : C) :
    pairsAt pr (G ⋙ Prestack.dgPointsFunctor k) c = pairsOver pr G c :=
  rfl

end DerivedGeometry

end

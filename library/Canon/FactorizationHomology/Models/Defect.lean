import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.Excision.Sanity
import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.InfinityCat.Models.DeloopFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.Invariant

/-!
# Functors on manifolds with values in the symmetric monoidal groupoid of an abelian group

The nerve of the category of operators of the symmetric monoidal groupoid of an abelian group
is a symmetric monoidal ∞-category in which every edge is coCartesian and in which every
cocone on a diagram with an initial object is a colimit cocone.  So every map from `MfldOp n`
to it over the nerve of pointed finite sets is a symmetric monoidal functor that satisfies
⊗-excision (`FactorizationHomology.isExcisive_of_comp_proj_deloop`, among the tests of
⊗-excision).  An integer-valued function `E` on manifolds gives such a map, which sends an
embedding of `M` in `N` to the integer `E N - E M`.

## Main definitions and results

* `FactorizationHomology.MfldOp.Fam.defectFunctor E`, `FactorizationHomology.MfldOp.defect E`:
  the functor on finite families of manifolds, and the map out of `MfldOp n`, given by an
  integer-valued function `E` on manifolds.
* `FactorizationHomology.MfldOp.defect_app_ofNerve_app_mk₁`: its value at the edge of an
  embedding.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

namespace MfldOp.Fam

/-- The functor from finite families of manifolds to the category of operators of the
symmetric monoidal groupoid of the integers given by an integer-valued function `E` on
manifolds: a family goes to its number of members, and a morphism `(α, φ)` from `(M_i)` to
`(N_j)` goes to `α` with the integers `E (N j) - ∑_{α i = j} E (M i)`. -/
def defectFunctor (E : Mfld.{0} n → ℤ) : MfldOp.Fam.{0} n ⥤ DeloopFam ℤ where
  obj X := ⟨X.1⟩
  map {X Y} f := ((f.1.1, fun j => E (Y.2 j) - ∑ i, if f.1.1 i = some j then E (X.2 i) else 0) :
    DeloopFam.Hom (⟨X.1⟩ : DeloopFam ℤ) ⟨Y.1⟩)
  map_id X := Prod.ext rfl (funext fun j => by
    change E (X.2 j) - ∑ i, (if some i = some j then E (X.2 i) else 0) = 0
    simp)
  map_comp {X Y Z} f g := Prod.ext rfl (funext fun l => by
    change E (Z.2 l) - ∑ i, (if (f.1.1 i).bind g.1.1 = some l then E (X.2 i) else 0) =
      (E (Z.2 l) - ∑ j, if g.1.1 j = some l then E (Y.2 j) else 0) +
        ∑ j, if g.1.1 j = some l then
          E (Y.2 j) - ∑ i, (if f.1.1 i = some j then E (X.2 i) else 0) else 0
    rw [← DeloopFam.sum_bind f.1.1 g.1.1 l fun i => E (X.2 i), sub_add_eq_add_sub,
      sub_eq_sub_iff_add_eq_add, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp)

/-- The functor of an integer-valued function on manifolds takes the same value on the two
ends of a path of morphisms of families: it only depends on the index map, which is locally
constant. -/
theorem isConstantOnEdges_defectFunctor (E : Mfld.{0} n → ℤ) :
    CoherentNerve.IsConstantOnEdges (defectFunctor E) := by
  intro X Y e
  have hidx := isConstantOnEdges_indexFunctor n e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq] at hidx ⊢
  exact congrArg (fun α : Fin X.1 → Option (Fin Y.1) =>
    ((α, fun j => E (Y.2 j) - ∑ i, if α i = some j then E (X.2 i) else 0) :
      DeloopFam.Hom (⟨X.1⟩ : DeloopFam ℤ) ⟨Y.1⟩)) hidx

/-- The functor of an integer-valued function `E` sends the morphism of one-member families
given by an embedding of `M` in `N` to the integer `E N - E M`. -/
theorem defectFunctor_map_single (E : Mfld.{0} n → ℤ) {M N : Mfld.{0} n} (g : M ⟶ N) :
    (defectFunctor E).map ((single n).map g) =
      ((some, fun _ => E N - E M) : DeloopFam.Hom (⟨1⟩ : DeloopFam ℤ) ⟨1⟩) :=
  Prod.ext rfl (funext fun (j : Fin 1) => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change E N - ∑ i : Fin 1, (if some i = some (0 : Fin 1) then E M else 0) = E N - E M
    simp)

end MfldOp.Fam

namespace MfldOp

/-- The map from `MfldOp n` to the nerve of the category of operators of the symmetric
monoidal groupoid of the integers given by an integer-valued function `E` on manifolds: the
edge of a morphism `(α, φ)` from `(M_i)` to `(N_j)` goes to the edge of `α` with the integers
`E (N j) - ∑_{α i = j} E (M i)`. -/
noncomputable def defect (E : Mfld.{0} n → ℤ) : MfldOp.{0} n ⟶ nerve (DeloopFam ℤ) :=
  MfldOp.toNerve (MfldOp.Fam.isConstantOnEdges_defectFunctor E)

/-- The map of an integer-valued function lies over the nerve of pointed finite sets. -/
theorem defect_comp_proj (E : Mfld.{0} n → ℤ) : defect E ≫ DeloopFam.proj = MfldOp.proj n :=
  rfl

/-- The map of an integer-valued function `E` sends the edge of an embedding of `M` in `N` to
the edge of the integer `E N - E M`. -/
theorem defect_app_ofNerve_app_mk₁ (E : Mfld.{0} n → ℤ) {M N : Mfld.{0} n} (g : M ⟶ N) :
    (defect E).app (op ⦋1⦌) ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ (X₀ := (⟨1⟩ : DeloopFam ℤ)) (X₁ := ⟨1⟩)
        ((some, fun _ => E N - E M) : DeloopFam.Hom (⟨1⟩ : DeloopFam ℤ) ⟨1⟩) := by
  rw [MfldOp.ofNerve_app_edge, ← MfldOp.Fam.defectFunctor_map_single E g]
  exact (CoherentNerve.toNerveApp_ofOrderFunctor
    (MfldOp.Fam.isConstantOnEdges_defectFunctor E) 1 _).trans
      (CoherentNerve.mk₁_comp _ (MfldOp.Fam.defectFunctor E))

end MfldOp

end FactorizationHomology

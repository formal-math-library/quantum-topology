import Canon.Lemmas.ComplementaryLemmas.FactorizationSheaf.Tensor
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection

/-!
# The unit factorization algebra

The factorization algebra whose module at every finite set of points over an affine scheme is the
structure sheaf.

## Main definitions and results

* `ComplementaryLemmas.factorizationAlgebras.unit X`: the unit factorization algebra;
* `ComplementaryLemmas.factorizationAlgebras.toRan_unit`: its D-module is the structure sheaf;
* `ComplementaryLemmas.factorizationAlgebras.unit_mem_connective`: it is connective.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace ComplementaryLemmas.factorizationAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- The unit factorization algebra: every dg algebra `R`, as a module over itself. -/
def unit : (factorizationAlgebras X : SSet.{u + 1}) _⦋0⦌ :=
  coCartesianSectionVertex (disjointPoints.proj X ≫ LanglandsSpectral.UnitPower.section_ k)
    (by rw [Category.assoc, LanglandsSpectral.UnitPower.section_comp_proj, Category.comp_id])
    fun _ => LanglandsSpectral.UnitPower.isCoCartesianEdge_section _

/-- The tuples of modules of the unit. -/
theorem family_unit : family (unit X) =
    disjointPoints.proj X ≫ LanglandsSpectral.UnitPower.section_ k :=
  homVertexEquiv_symm_coCartesianSectionVertex _ _ _

omit [Algebra ℚ k] in
/-- A semifree algebra has no homology in negative degrees, as a module over itself. -/
theorem homologyVanishes_unit_of_neg (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {n : ℤ}
    (hn : n < 0) : (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n :=
  (SemifreeModule.homologyVanishes_unit_iff n).2 fun _ hb _ => ⟨0, zero_mem _,
    (_root_.map_zero _).trans ((Submodule.mem_bot k).1 (R.2.deg_eq_bot n hn ▸ hb)).symm⟩

/-- The unit is connective. -/
theorem unit_mem_connective : unit X ∈ connectiveFactorizationAlgebras X :=
  fun _ _ _ hn => homologyVanishes_unit_of_neg _ hn

open LanglandsSpectral.UnitPower Koszul in
omit [Algebra ℚ k] in
/-- The map of the algebras as modules is the product of one factor. -/
theorem unitLevelHom_eq_levelHom {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {n n' : SimplexCategoryᵒᵖ} (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    unitLevelHom σ = levelHom σ (𝟙 (FinPtd.of.{u} 1)) := by
  refine eq_levelHom (R := R) (S := S) σ (𝟙 (FinPtd.of.{u} 1)) rfl rfl fun j i => ?_
  have hj : j ∈ fibre (unitLevelHom σ).indexHom j := mem_fibre.2 rfl
  refine (unitLevelHom_toFun σ j _).trans ?_
  erw [genTuple_of_mem _ hj]
  exact unitMap_gen _ _ _ _

open LanglandsSpectral.UnitPower in
omit [Algebra ℚ k] in
/-- At one position the powers of the algebras are the algebras. -/
theorem lift_const_comp_section :
    lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) ≫ section_ k = unitSection k := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e p
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact (unitLevelHom_eq_levelHom _).symm

/-- The D-module on the Ran space of the unit is the structure sheaf. -/
theorem toRan_unit : (toRan X).app _ (unit X) = Prestack.structureSheaf (Prestack.ranSpace X) := by
  refine Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective ?_) ?_))
  · refine (show _ = disjointPoints.single X ≫ family (unit X) from rfl).trans ?_
    refine Eq.trans ?_ ((homVertexEquiv _ _).symm_apply_apply
      (Prestack.dgPoints.algebra _ ≫ unitSection k)).symm
    rw [family_unit, ← Category.assoc, disjointPoints.single_proj, ← lift_const_comp_section,
      ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  · exact (vertex_mem_fibre_iff _ _ _).1 ((toRan X).app _ (unit X)).2

end ComplementaryLemmas.factorizationAlgebras

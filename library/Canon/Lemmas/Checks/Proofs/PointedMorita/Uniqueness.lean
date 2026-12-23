import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.CubeUniqueness
import Canon.Lemmas.Checks.PointedMorita.Cells
import Canon.Lemmas.Checks.PointedMorita.FlagConstructible
import Canon.Lemmas.Checks.Proofs.PointedMorita.AlgebraOfFactorization

/-!
# Locally constant factorization algebras are determined on grids

For `n ≥ 1` two locally constant factorization algebras on `ℝⁿ` with the same values on all grids of
boxes are equivalent.  So the factorization algebra of an algebra with `n` compatible
multiplications is unique.

## Main results

* `Checks.PointedMorita.areNaturallyEquivalentOver_of_gridOpens`
* `Checks.PointedMorita.areNaturallyEquivalentOver_of_flagGrids`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial InfinityCat
open FactorizationHomology FactorizationHomology.Iterated FieldTheoryResults.DefectTriple

noncomputable section

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace Checks.PointedMorita

variable {n : ℕ} {C : SymmetricMonoidalInfinityCategory.{u + 1}}

/-- A locally constant factorization algebra is, on boxes, a symmetric monoidal functor on the
families of unions of cubes. -/
theorem exists_symMonFunctor_of_factorizationAlgebra (hC : IsGood C.proj)
    {F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}
    (hF : IsLocallyConstantFactorizationAlgebra n C F) :
    ∃ 𝔸, IsSymMonFunctor (cubeFamilies.proj n) C.proj 𝔸 ∧ AreNaturallyEquivalentOver C.proj
      (boxTupleToCubes n ≫ littleToFamilies n ≫ 𝔸) (boxTupleToOpens n ≫ F) := by
  have := quasicategory_total C
  obtain ⟨𝔞, h𝔞, e⟩ := exists_littleCubes_of_factorizationAlgebra hC hF
  obtain ⟨𝔸, h𝔸, e'⟩ := exists_symMonFunctor_of_littleCubes
    hC h𝔞
  exact ⟨𝔸, h𝔸, (e'.precomp_of_quasicategory (boxTupleToCubes n)).trans_of_nerve e⟩

/-- **Locally constant factorization algebras are determined on grids of boxes.** -/
theorem areNaturallyEquivalentOver_of_gridOpens (hn : 0 < n) (hC : IsGood C.proj)
    {F F' : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}
    (hF : IsLocallyConstantFactorizationAlgebra n C F)
    (hF' : IsLocallyConstantFactorizationAlgebra n C F')
    (h : AreNaturallyEquivalentOver C.proj (gridOpens n ≫ F) (gridOpens n ≫ F')) :
    AreNaturallyEquivalentOver C.proj F F' := by
  have := quasicategory_total C
  obtain ⟨𝔸, h𝔸, e⟩ := exists_symMonFunctor_of_factorizationAlgebra hC hF
  obtain ⟨𝔸', h𝔸', e'⟩ := exists_symMonFunctor_of_factorizationAlgebra hC hF'
  have key : ∀ {G : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ C.total}
      {E : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total},
      AreNaturallyEquivalentOver C.proj (boxTupleToCubes n ≫ littleToFamilies n ≫ G)
        (boxTupleToOpens n ≫ E) →
      AreNaturallyEquivalentOver C.proj (CubeGrid.toCubeFamilies n ≫ G) (gridOpens n ≫ E) :=
    fun {G E} h => by
      have := h.precomp_of_quasicategory (gridTuples.{u + 1} n)
      rwa [← Category.assoc (boxTupleToCubes n), ← Category.assoc (gridTuples n),
        gridTuples_comp_cubes] at this
  have h𝔸𝔸' := areNaturallyEquivalentOver_of_toCubeFamilies hn C.isSymmetricMonoidal h𝔸 h𝔸'
    ((key e).trans_of_nerve (h.trans_of_nerve (key e').symm_of_nerve))
  have hb := e.symm_of_nerve.trans_of_nerve
    ((h𝔸𝔸'.precomp_of_quasicategory (boxTupleToCubes n ≫ littleToFamilies n)).trans_of_nerve
      e')
  exact areNaturallyEquivalentOver_of_boxes hF hC hF'.1 hb

/-- Grids in the standard cube as flag grids. -/
def toFlagGrid (n : ℕ) : CubeGrid.{u} n ⥤ CubeFlagGrid.{u} n 0 where
  obj g := ⟨(toGlobular _).obj (op g.over), g.lo, g.hi, g.lo_lt_hi, fun d _ _ => g.hi_lt_lo d,
    g.over.hom, rfl, fun d _ l => by
      have h (j : Fin ((flagIndex n 0 d).len + 1)) : ((j : ℕ) : ℝ) - 1 = -1 := by
        rw [Nat.lt_one_iff.1 j.2, Nat.cast_zero, zero_sub]
      have h' (j) : flagUpper n 0 d j = 1 := if_neg (Nat.not_lt_zero _)
      obtain ⟨h₁, h₂, h₃, h₄, -⟩ := g.2.1 d l
      exact ⟨(h _).trans_lt h₁, h₂.trans_eq (h' _).symm, (h _).trans_lt h₃,
        h₄.trans_eq (h' _).symm⟩⟩
  map f := ⟨(toGlobular _).map f.1.op, f.2⟩

/-- The boxes of a grid in the standard cube are those of the flag grid. -/
theorem toFlagGrid_comp_toFam (n : ℕ) :
    toFlagGrid.{u} n ⋙ FlagGrid.toFam = gridTuple n ⋙ BoxTuple.toOpenFam n := by
  have : (OpenFam.index (ULift.{u} (Fin n → ℝ))).Faithful := ⟨fun h => Subtype.ext h⟩
  refine functor_eq_of_comp_eq (OpenFam.index _) (fun g => ?_) rfl
  refine congrArg (OpenFam.mk _) (funext fun i => TopologicalSpace.Opens.ext ?_)
  have h : (Set.univ.pi fun d => Set.Ioo (g.cellLo i d) (g.cellHi i d)) = (gridBox g i).set :=
    (Set.ext fun y => Set.mem_univ_pi).trans (set_gridBox g i).symm
  exact congrArg (fun s => (ULift.down ⁻¹' s : Set (ULift.{u} (Fin n → ℝ)))) h

/-- **Locally constant factorization algebras are determined on flag grids.** -/
theorem areNaturallyEquivalentOver_of_flagGrids (hn : 0 < n) (hC : IsGood C.proj)
    {F F' : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}
    (hF : IsLocallyConstantFactorizationAlgebra n C F)
    (hF' : IsLocallyConstantFactorizationAlgebra n C F')
    (h : AreNaturallyEquivalentOver C.proj
      (nerveMap (FlagGrid.toFam : CubeFlagGrid.{u + 1} n 0 ⥤ _) ≫ F)
      (nerveMap FlagGrid.toFam ≫ F')) :
    AreNaturallyEquivalentOver C.proj F F' := by
  have := quasicategory_total C
  refine areNaturallyEquivalentOver_of_gridOpens hn hC hF hF' ?_
  have e : gridOpens.{u + 1} n = nerveMap (toFlagGrid n) ≫ nerveMap FlagGrid.toFam :=
    (congrArg nerveMap (toFlagGrid_comp_toFam n)).symm
  rw [e]
  exact h.precomp_of_quasicategory (nerveMap (toFlagGrid n))

end Checks.PointedMorita

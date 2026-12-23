/-
The Drinfeld centre of a spherical fusion category has trivial anomaly.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.ReshetikhinTuraev.ExtendedTheory
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.GlobalDimension

/-!
# The anomaly of a Drinfeld centre

For a spherical fusion category `C` with a square root `D ≠ 0` of its dimension, the centre with
the twist of its induced pivotal structure is modular and both its Gauss sums are `D²`, so it has
trivial anomaly for the root `D²` of its dimension (Müger).

* `BordismPresentation.Comparison.isModular_center`: the centre is modular.
* `BordismPresentation.Comparison.hasTrivialAnomaly_center`: it has trivial anomaly.
* `BordismPresentation.Comparison.isAnomalyFree_center`: its Gauss sums agree.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace BordismPresentation.Comparison

variable {k : Type} [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {D : k}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The sum of the squares of the dimensions of the simple objects is the square of a global
dimension. -/
theorem categoryDim_eq_sq_of_isGlobalDimension (hD : IsGlobalDimension k C D) :
    PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) = D ^ 2 :=
  hD.symm

/-- **The Drinfeld centre of a spherical fusion category of nonzero dimension is modular.** -/
theorem isModular_center (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
    IsModular k (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
      PivotalCategoryB.pivotalIso_naturality) :=
  DrinfeldCenter.isModular_pivotalTwist k inferInstance
    (by rw [categoryDim_eq_sq_of_isGlobalDimension C hD]; exact pow_ne_zero 2 hD₀)

/-- **The Drinfeld centre has trivial anomaly** for the root `D²` of its dimension `D⁴`: both its
Gauss sums are the dimension of `C`. -/
theorem hasTrivialAnomaly_center (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
    ReshetikhinTuraev.HasTrivialAnomaly k (pivotalTwist (C := DrinfeldCenter C)
      PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) (D ^ 2) := by
  have hC : IsFusion k C := inferInstance
  have hdim := categoryDim_eq_sq_of_isGlobalDimension C hD
  have hd : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    hdim ▸ pow_ne_zero 2 hD₀
  have hm := DrinfeldCenter.isModular_pivotalTwist k hC hd
  have hp := DrinfeldCenter.gaussSum_pivotalTwist_one k hC hd
  have hn := DrinfeldCenter.gaussSum_pivotalTwist_neg_one k hC hd
  refine ⟨hm, ?_, fun s => (Int.units_eq_one_or s).elim (· ▸ hp.trans hdim) (· ▸ hn.trans hdim)⟩
  rw [premodularDim, if_pos hm.1, premodularDimAux_pivotalTwist_eq_categoryDim,
    DrinfeldCenter.categoryDim_eq_sq k hC hd, hdim]

/-- The two Gauss sums of the Drinfeld centre agree. -/
theorem isAnomalyFree_center (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
    IsAnomalyFree k (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
      PivotalCategoryB.pivotalIso_naturality) := by
  obtain ⟨hm, -, hs⟩ := hasTrivialAnomaly_center C hD hD₀
  have := hm.1.1
  have := IsFusion.simple_unit k (DrinfeldCenter C)
  exact (isAnomalyFree_iff_isModular_and_gaussSum_eq k _).2 ⟨hm, (hs 1).trans (hs (-1)).symm⟩

end BordismPresentation.Comparison

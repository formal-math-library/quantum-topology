/-
The trivial net as a conformal net.
-/
import Canon.ConformalNet.Axioms
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.EmbeddingOrientation
import Canon.Lemmas.VonNeumann.DiagonalTensor
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Canon.Lemmas.ConformalNet.EmbeddingEnds
import Canon.Lemmas.VonNeumann.SpatialTensor.Multiplication

/-!
# The trivial net is conformal

All axioms of a conformal net are immediate for the constant net of scalars.

## Main results

* `ConformalNet.Net.isConformal_trivial`: the trivial net is conformal.
-/

open Filter VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open SmallNets

/-- The trivial net is a conformal net. -/
theorem Net.isConformal_trivial : Net.trivial.IsConformal where
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)
  continuous _ _ _ _ _ _ hε := Eventually.of_forall fun _ _ _ =>
    (norm_eq_zero.2 (sub_eq_zero.2 rfl)).le.trans hε.le
  locality _ _ _ x y := scalarAlgebra_mul_comm x y
  strongAdditivity f g _ := isGeneratedBy_of_surjective (fun x => x) (fun y => ⟨y, rfl⟩)
    (Set.union_subset (Set.range_subset_iff.2 fun x => x.2) (Set.range_subset_iff.2 fun x => x.2))
    Set.subset_union_left
  split _ _ _ _ _ := exists_productHom_scalar scalarAlgebra.alg
  innerCovariance _ _ _ := ⟨1, one_mem _, fun x => by
    show x = 1 * x * star 1
    rw [star_one, one_mul, mul_one]⟩
  vacuumSectorLo _ _ _ _ := ⟨ScalarBimodule.standard, ScalarBimodule.act ℂ,
    ScalarBimodule.isNormalMap_act ℂ, fun _ => rfl, fun _ => rfl⟩
  vacuumSectorHi _ _ _ _ := ⟨ScalarBimodule.standard, ScalarBimodule.act ℂ,
    ScalarBimodule.isNormalMap_act ℂ, fun _ => rfl, fun _ => rfl⟩

end ConformalNet

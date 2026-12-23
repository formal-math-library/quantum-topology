import Canon.Algebra.Homology.MatrixFactorization.Duality
import Canon.Algebra.Homology.MatrixFactorization.Duality.Widening.Agreement
import Canon.Algebra.Homology.MatrixFactorization.Duality.Widening.FurtherChecks2
import Canon.Lemmas.Algebra.MatrixFactorization.ReducedCohomology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Tests of the cohomology and the dimension of a matrix factorization

Throughout `R` is a local ring with maximal ideal `m` and residue field `k`, and `w ∈ m`.

* the rank-one Koszul factorization `{a, b}` of `w = a b` has cohomology of dimension `2` when
  `a` and `b` lie in `m`, and cohomology `0` when `a` is a unit; over `ℚ⟦X⟧` this gives
  `dim {X, X} = 2` for `w = X²` and `dim {1, X} = 0` for `w = X`;
* the dimension is the sum of the dimensions of `H⁰` and `H¹`;
* the factorization of `0` with free modules `X`, `Y` and zero differentials has dimension
  `rank X + rank Y`; the grading: with `R` in degree `0` and nothing in degree `1` it has
  `H¹ = 0` and `H⁰ ≠ 0`;
* the cohomology is functorial, and homotopic homomorphisms induce the same map on it;
* a Koszul factorization `{a, b}` with `a, b ∈ m` is an object of `MF_w`, and so is every
  factorization of finite rank; the contractible factorization on a free module of infinite rank
  is an object of `MF_w` although it is not of finite rank; the factorization of `0` with `R^(ℕ)`
  in degree `0` and zero differentials is not an object of `MF_w`;
* the morphisms of `MF_w` are all the homomorphisms of factorizations;
* `HMF_w` has the objects of `MF_w` and is its quotient by the homotopy relation.
-/

namespace MatrixFactorization.DualitySanity

universe u

open IsLocalRing TensorProduct CategoryTheory

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Over the residue field the differentials of `{a, b}` vanish when `a, b ∈ m`. -/
theorem rank_cohomology_rankOneKoszul_of_mem {a b : R} (ha : a ∈ maximalIdeal R)
    (hb : b ∈ maximalIdeal R) (hw : a * b ∈ maximalIdeal R) :
    Module.rank (ResidueField R) ((rankOneKoszul a b).cohomology hw) = 2 := by
  have h := TwoPeriodicComplex.rank_cohomology_of_zero ((reduction hw).obj (rankOneKoszul a b))
    (baseChange_smul_id_eq_zero R ha) (baseChange_smul_id_eq_zero R hb)
  refine h.trans ?_
  have h1 : Module.rank (ResidueField R) (ResidueField R ⊗[R] R) = 1 :=
    rank_residueField_tensor_self
  change Module.rank (ResidueField R) (ResidueField R ⊗[R] R) +
    Module.rank (ResidueField R) (ResidueField R ⊗[R] R) = 2
  rw [h1]
  norm_num

/-- Value. The Koszul factorization `{a, b}` with `a` and `b` in the maximal ideal has
dimension `2`. -/
theorem dim_rankOneKoszul_of_mem {a b : R} (ha : a ∈ maximalIdeal R) (hb : b ∈ maximalIdeal R)
    (hw : a * b ∈ maximalIdeal R) : dim hw (rankOneKoszul a b) = 2 :=
  rank_cohomology_rankOneKoszul_of_mem ha hb hw

/-- Value. The Koszul factorization `{a, b}` with `a` a unit has dimension `0`: its cohomology
vanishes. -/
theorem dim_rankOneKoszul_of_isUnit {a b : R} (ha : IsUnit a) (hw : a * b ∈ maximalIdeal R) :
    dim hw (rankOneKoszul a b) = 0 := by
  have : Subsingleton ((rankOneKoszul a b).cohomology hw) :=
    TwoPeriodicComplex.subsingleton_cohomology_of_bijective ((reduction hw).obj (rankOneKoszul a b))
      (bijective_baseChange_smul_id R ha)
  exact rank_subsingleton' _ _

/-- Value (the ring `ℚ⟦X⟧`, `w = X²`). The factorization `{X, X}` of `X²` has dimension `2`. -/
theorem dim_rankOneKoszul_X_X
    (hw : (PowerSeries.X * PowerSeries.X : PowerSeries ℚ) ∈ maximalIdeal (PowerSeries ℚ)) :
    dim hw (rankOneKoszul PowerSeries.X PowerSeries.X) = 2 := by
  have hX : (PowerSeries.X : PowerSeries ℚ) ∈ maximalIdeal (PowerSeries ℚ) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  exact dim_rankOneKoszul_of_mem hX hX hw

/-- Value (the ring `ℚ⟦X⟧`, `w = X`). The factorization `{1, X}` of `X` has dimension `0`. -/
theorem dim_rankOneKoszul_one_X
    (hw : (1 * PowerSeries.X : PowerSeries ℚ) ∈ maximalIdeal (PowerSeries ℚ)) :
    dim hw (rankOneKoszul 1 PowerSeries.X) = 0 :=
  dim_rankOneKoszul_of_isUnit isUnit_one hw

/-- Property. The dimension of a factorization is the sum of the dimensions of its cohomology
in degree `0` and in degree `1`. -/
theorem dim_eq_rank_add_rank {w : R} (hw : w ∈ maximalIdeal R) (M : MatrixFactorization.{u} R w) :
    dim hw M = Module.rank (ResidueField R) ((reduction hw).obj M).cohomologyZero +
      Module.rank (ResidueField R) ((reduction hw).obj M).cohomologyOne :=
  rank_prod'

/-- Value. The factorization of `0` with free modules `X`, `Y` and zero differentials has for
dimension the sum of the ranks of `X` and of `Y`. -/
theorem dim_zeroOn (hw : (0 : R) ∈ maximalIdeal R) (X Y : Type u) [AddCommGroup X] [Module R X]
    [Module.Free R X] [AddCommGroup Y] [Module R Y] [Module.Free R Y] :
    dim hw (zeroOn X Y : MatrixFactorization R 0) = Module.rank R X + Module.rank R Y := by
  have h := TwoPeriodicComplex.rank_cohomology_of_zero ((reduction hw).obj (zeroOn (R := R) X Y))
    LinearMap.baseChange_zero LinearMap.baseChange_zero
  refine h.trans ?_
  change Module.rank (ResidueField R) (ResidueField R ⊗[R] X) +
    Module.rank (ResidueField R) (ResidueField R ⊗[R] Y) = _
  rw [rank_residueField_tensor, rank_residueField_tensor]

/-- Value (the grading). For the factorization of `0` with `R` in degree `0`, the zero module
in degree `1` and zero differentials, the cohomology in degree `1` vanishes and the cohomology
in degree `0` does not. -/
theorem cohomology_zeroOn_self_punit (hw : (0 : R) ∈ maximalIdeal R) :
    (∀ x : (zeroOn R PUnit.{u + 1} : MatrixFactorization R 0).cohomology hw, x.2 = 0) ∧
      ∃ x : (zeroOn R PUnit.{u + 1} : MatrixFactorization R 0).cohomology hw, x.1 ≠ 0 := by
  have e₀ := TwoPeriodicComplex.cohomologyZeroEquivOfEqZero
    ((reduction hw).obj (zeroOn (R := R) R PUnit.{u + 1}))
    LinearMap.baseChange_zero LinearMap.baseChange_zero
  have e₁ := TwoPeriodicComplex.cohomologyOneEquivOfEqZero
    ((reduction hw).obj (zeroOn (R := R) R PUnit.{u + 1}))
    LinearMap.baseChange_zero LinearMap.baseChange_zero
  have hsub : Subsingleton (ResidueField R ⊗[R] PUnit.{u + 1}) :=
    subsingleton_residueField_tensor_punit
  refine ⟨fun x => e₁.injective (hsub.elim _ _), ?_⟩
  have hrank : Module.rank (ResidueField R) (ResidueField R ⊗[R] R) = 1 :=
    rank_residueField_tensor_self
  obtain ⟨y, hy⟩ := rank_pos_iff_exists_ne_zero.1 (hrank ▸ one_pos)
  exact ⟨(e₀.symm y, 0), fun h => hy (e₀.symm.map_eq_zero_iff.1 h)⟩

/-- Property (functoriality). The identity of a factorization induces the identity on
cohomology. -/
theorem cohomologyMap_id {w : R} (hw : w ∈ maximalIdeal R) (M : MatrixFactorization.{u} R w)
    (x : M.cohomology hw) :
    TwoPeriodicComplex.cohomologyMap ((reduction hw).map (𝟙 M)) x = x := by
  rw [(reduction hw).map_id]
  obtain ⟨x₀, x₁⟩ := x
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x₀
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
  rfl

/-- Property (functoriality). A composite of homomorphisms of factorizations induces the
composite of the induced maps on cohomology. -/
theorem cohomologyMap_comp {w : R} (hw : w ∈ maximalIdeal R) {L M N : MatrixFactorization.{u} R w}
    (f : L ⟶ M) (g : M ⟶ N) (x : L.cohomology hw) :
    TwoPeriodicComplex.cohomologyMap ((reduction hw).map (f ≫ g)) x =
      TwoPeriodicComplex.cohomologyMap ((reduction hw).map g)
        (TwoPeriodicComplex.cohomologyMap ((reduction hw).map f) x) := by
  rw [(reduction hw).map_comp]
  obtain ⟨x₀, x₁⟩ := x
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x₀
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
  rfl

/-- Property. Homotopic homomorphisms of factorizations induce the same map on cohomology. -/
theorem cohomologyMap_eq_of_homotopic {w : R} (hw : w ∈ maximalIdeal R)
    {M N : MatrixFactorization.{u} R w} {f g : M ⟶ N} (h : homotopic f g)
    (x : M.cohomology hw) :
    TwoPeriodicComplex.cohomologyMap ((reduction hw).map f) x =
      TwoPeriodicComplex.cohomologyMap ((reduction hw).map g) x := by
  rw [cohomologyMap_reduction_eq_of_homotopic hw h]

/-- Example. A Koszul factorization `{a, b}` with `a` and `b` in the maximal ideal is an object
of `MF_w`. -/
theorem exists_finiteCohomologyCategory_rankOneKoszul {a b : R} (ha : a ∈ maximalIdeal R)
    (hb : b ∈ maximalIdeal R) (hw : a * b ∈ maximalIdeal R) :
    ∃ M : FiniteCohomologyCategory.{u} hw, M.obj = rankOneKoszul a b :=
  ⟨⟨rankOneKoszul a b, Module.finite_of_rank_eq_nat (n := 2)
    (by exact_mod_cast rank_cohomology_rankOneKoszul_of_mem ha hb hw)⟩, rfl⟩

/-- Example. The contractible factorization on the free module `R^(ℕ)` is an object of `MF_w`
for `w = 0`, although its modules are not finitely generated. -/
theorem exists_finiteCohomologyCategory_contractible (hw : (0 : R) ∈ maximalIdeal R) :
    (∃ M : FiniteCohomologyCategory.{u} hw, M.obj = contractibleOn (ℕ →₀ R)) ∧
      ¬ IsFiniteRank (contractibleOn (ℕ →₀ R) : MatrixFactorization R 0) := by
  refine ⟨⟨⟨contractibleOn (ℕ →₀ R), ?_⟩, rfl⟩, fun h => not_finite_finsupp_nat h.1⟩
  have : Subsingleton ((contractibleOn (ℕ →₀ R) : MatrixFactorization R 0).cohomology hw) :=
    TwoPeriodicComplex.subsingleton_cohomology_of_bijective
      ((reduction hw).obj (contractibleOn (ℕ →₀ R)))
      (by
        change Function.Bijective
          ((LinearMap.id : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R)).baseChange (ResidueField R))
        rw [LinearMap.baseChange_id]
        exact Function.bijective_id)
  exact Module.Finite.of_finite

/-- Non-example. The factorization of `0` with `R^(ℕ)` in degree `0`, the zero module in degree
`1` and zero differentials is not an object of `MF_w`: its cohomology has dimension `ℵ₀`. -/
theorem not_exists_finiteCohomologyCategory_zeroOn_finsupp (hw : (0 : R) ∈ maximalIdeal R) :
    ¬ ∃ M : FiniteCohomologyCategory.{u} hw, M.obj = zeroOn (ℕ →₀ R) PUnit.{u + 1} := by
  rintro ⟨M, hM⟩
  have hfin : Module.Finite (ResidueField R)
      ((zeroOn (ℕ →₀ R) PUnit.{u + 1} : MatrixFactorization R 0).cohomology hw) :=
    hM ▸ M.property
  have hlt := Module.rank_lt_aleph0 (ResidueField R)
    ((zeroOn (ℕ →₀ R) PUnit.{u + 1} : MatrixFactorization R 0).cohomology hw)
  have hdim := dim_zeroOn hw (ℕ →₀ R) PUnit.{u + 1}
  rw [dim] at hdim
  rw [hdim, rank_finsupp_self, rank_subsingleton', add_zero, Cardinal.mk_nat,
    Cardinal.lift_aleph0] at hlt
  exact lt_irrefl _ hlt

/-- Property. A factorization of finite rank has finite-dimensional cohomology, so it is an
object of `MF_w`. -/
theorem exists_finiteCohomologyCategory_of_isFiniteRank {w : R} (hw : w ∈ maximalIdeal R)
    (M : MatrixFactorization.{u} R w) (hM : M.IsFiniteRank) :
    ∃ N : FiniteCohomologyCategory.{u} hw, N.obj = M := by
  have := hM.1
  have := hM.2
  have h₀ : Module.Finite (ResidueField R) (ResidueField R ⊗[R] M.obj.X₀) := inferInstance
  have h₁ : Module.Finite (ResidueField R) (ResidueField R ⊗[R] M.obj.X₁) := inferInstance
  have k₀ : Module.Finite (ResidueField R) (LinearMap.ker ((reduction hw).obj M).d₀) :=
    @FiniteDimensional.finiteDimensional_submodule _ _ _ _ _ h₀ _
  have k₁ : Module.Finite (ResidueField R) (LinearMap.ker ((reduction hw).obj M).d₁) :=
    @FiniteDimensional.finiteDimensional_submodule _ _ _ _ _ h₁ _
  have c₀ : Module.Finite (ResidueField R) ((reduction hw).obj M).cohomologyZero :=
    Module.Finite.quotient _ _
  have c₁ : Module.Finite (ResidueField R) ((reduction hw).obj M).cohomologyOne :=
    Module.Finite.quotient _ _
  exact ⟨⟨M, (inferInstance : Module.Finite (ResidueField R)
    (((reduction hw).obj M).cohomologyZero × ((reduction hw).obj M).cohomologyOne))⟩, rfl⟩

/-- Property. The morphisms of `MF_w` are all the homomorphisms of factorizations. -/
theorem finiteCohomologyCategory_hom_bijective {w : R} (hw : w ∈ maximalIdeal R)
    (M N : FiniteCohomologyCategory.{u} hw) :
    Function.Bijective (fun f : M ⟶ N => f.hom) :=
  ⟨fun _ _ h => InducedCategory.Hom.ext h, fun g => ⟨⟨g⟩, rfl⟩⟩

/-- Example. The objects of `HMF_w` are those of `MF_w`: the contractible factorization on
`R^(ℕ)` is one, for `w = 0`. -/
theorem exists_finiteCohomologyHomotopyCategory_contractible (hw : (0 : R) ∈ maximalIdeal R) :
    ∃ X : FiniteCohomologyHomotopyCategory.{u} hw, X.obj.as = contractibleOn (ℕ →₀ R) := by
  obtain ⟨M, hM⟩ := (exists_finiteCohomologyCategory_contractible (R := R) hw).1
  exact ⟨⟨⟨M.obj⟩, M.property⟩, hM⟩

/-- Non-example. The factorization of `0` with `R^(ℕ)` in degree `0`, the zero module in degree
`1` and zero differentials is not an object of `HMF_w`. -/
theorem not_exists_finiteCohomologyHomotopyCategory_zeroOn_finsupp
    (hw : (0 : R) ∈ maximalIdeal R) :
    ¬ ∃ X : FiniteCohomologyHomotopyCategory.{u} hw,
      X.obj.as = zeroOn (ℕ →₀ R) PUnit.{u + 1} := by
  rintro ⟨X, hX⟩
  exact not_exists_finiteCohomologyCategory_zeroOn_finsupp hw ⟨⟨X.obj.as, X.property⟩, hX⟩

/-- Property. `HMF_w` is the quotient of `MF_w` by the homotopy relation: the functor that is
the identity on objects and sends a homomorphism to its homotopy class induces an equivalence
from the quotient category. -/
theorem finiteCohomologyHomotopyCategory_equivalence {w : R} (hw : w ∈ maximalIdeal R) :
    Nonempty (CategoryTheory.Quotient (finiteCohomologyHomotopic.{u} hw) ≌
      FiniteCohomologyHomotopyCategory.{u} hw) :=
  finiteCohomologyHomotopyCategory_equiv_quotient hw

/-- Property. Two homomorphisms of `MF_w` have the same class in `HMF_w` exactly when they are
homotopic. -/
theorem finiteCohomologyToHomotopy_map_eq_iff_homotopic {w : R} (hw : w ∈ maximalIdeal R)
    {M N : FiniteCohomologyCategory.{u} hw} (f g : M ⟶ N) :
    (finiteCohomologyToHomotopy hw).map f = (finiteCohomologyToHomotopy hw).map g ↔
      homotopic f.hom g.hom :=
  finiteCohomologyToHomotopy_map_eq_iff hw f g

end MatrixFactorization.DualitySanity

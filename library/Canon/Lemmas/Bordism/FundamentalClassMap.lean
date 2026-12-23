import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.Bordism.PointFundamentalCycle
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# Images of the fundamental class under continuous maps

## Main results

* `AlgebraicTopology.singularHomologyFunctor_map_const_apply`: a constant map induces the zero
  map of singular homology in positive degrees.
* `BordismB.ClosedOrientedManifold.fundamentalClass_ne_zero`,
  `BordismB.ClosedOrientedManifold.nsmul_fundamentalClass_ne_zero`: the fundamental class of a
  non-empty closed oriented manifold of positive dimension is not zero, and neither are its
  positive multiples.
* `BordismB.kronecker_one_map_fundamentalClass_point`: the image of the fundamental class of the
  positive point under a continuous map pairs to `1` with the constant cocycle `1`.
-/

open CategoryTheory AlgebraicTopology

namespace AlgebraicTopology

/-- A constant map induces the zero map of singular homology in positive degrees: it factors
through a point. -/
theorem singularHomologyFunctor_map_const_apply {m : ℕ} (hm : m ≠ 0) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (y : Y)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (ContinuousMap.const X y))).hom x = 0 := by
  have hfac : TopCat.ofHom (ContinuousMap.const X y) =
      TopCat.ofHom (ContinuousMap.const X PUnit.unit.{1}) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{1} y) := rfl
  have hs : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of PUnit.{1})) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ)) hm PUnit.{1}
  rw [hfac, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    Subsingleton.elim ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.const X PUnit.unit.{1}))).hom x) 0,
    map_zero]

end AlgebraicTopology

namespace BordismB

/-- The fundamental class of a non-empty closed oriented manifold of positive dimension is not
zero: a fundamental cycle is not a boundary. -/
theorem ClosedOrientedManifold.fundamentalClass_ne_zero {d : ℕ}
    (M : ClosedOrientedManifold (d + 1)) [Nonempty M.carrier] : M.fundamentalClass ≠ 0 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty M
  intro h0
  rw [M.fundamentalClass_eq_cycleClass y.isFundamentalCycle] at h0
  have key := cycleClass_symm_eq_iff y.chain 0 y.boundary_chain_eq_zero (map_zero _)
  rw [map_zero, cycleClass_zero, sub_zero] at key
  obtain ⟨a, ha⟩ := key.1 h0
  exact y.isFundamentalCycle.ne_boundary a ha

/-- No positive multiple of the fundamental class of a non-empty closed oriented manifold of
positive dimension is zero: a non-zero multiple of a fundamental cycle is not a boundary. -/
theorem ClosedOrientedManifold.nsmul_fundamentalClass_ne_zero {d : ℕ}
    (M : ClosedOrientedManifold (d + 1)) [Nonempty M.carrier] {n : ℕ} (hn : n ≠ 0) :
    n • M.fundamentalClass ≠ 0 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty M
  intro h0
  have hcyc : singularChainBoundary M.carrier (d + 1) ((n : ℤ) • y.chain) = 0 := by
    rw [map_smul, y.boundary_chain_eq_zero, smul_zero]
  have h1 : cycleClass ℤ (singularChainComplexB ℤ M.carrier) (d + 1)
      ((singularChainLinearEquivFinsupp ℤ M.carrier (d + 1)).symm ((n : ℤ) • y.chain)) = 0 :=
    (congrArg (cycleClass ℤ (singularChainComplexB ℤ M.carrier) (d + 1))
      ((singularChainLinearEquivFinsupp ℤ M.carrier (d + 1)).symm.map_smul (n : ℤ) y.chain)).trans
    ((cycleClass_smul ℤ (d + 1) (n : ℤ) _
      (isCycle_singularChainLinearEquivFinsupp_symm y.chain y.boundary_chain_eq_zero)).trans
    ((Nat.cast_smul_eq_nsmul ℤ n _).trans
    ((congrArg (n • ·) (M.fundamentalClass_eq_cycleClass y.isFundamentalCycle)).symm.trans h0)))
  have key := cycleClass_symm_eq_iff ((n : ℤ) • y.chain) 0 hcyc (map_zero _)
  rw [map_zero, cycleClass_zero, sub_zero] at key
  obtain ⟨a, ha⟩ := key.1 h1
  exact y.isFundamentalCycle.zsmul_ne_boundary (Nat.cast_ne_zero.2 hn) a ha

/-- In dimension zero, the constant cocycle `1` of a space pairs to `1` with the image of the
fundamental class of the positive point under every continuous map: the image is the class of a
point. -/
theorem kronecker_one_map_fundamentalClass_point {X : Type} [TopologicalSpace X]
    (γ : C(point.carrier, X)) (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ X ℤ 0) :
    singularCohomologyB.kronecker ℤ X ℤ 0 (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom γ)).hom point.fundamentalClass) = 1 := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty point
  refine (singularCohomologyB.kronecker_map ℤ γ
    (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩ : singularCohomologyB ℤ X ℤ 0)
    point.fundamentalClass).symm.trans ?_
  rw [singularCohomologyB.map_mk, point.kronecker_mk_fundamentalClass _ y.isFundamentalCycle]
  exact linearCombination_one_of_isFundamentalCycle_point y.isFundamentalCycle

end BordismB

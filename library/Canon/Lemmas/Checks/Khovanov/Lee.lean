/-
Lee homology by tensor powers of Lee's algebra.
-/
import Canon.Lemmas.Checks.Khovanov.RankTwoCube
import Canon.Lemmas.Checks.Khovanov.TotalCube
import Canon.Lemmas.Khovanov.RankTwoHomology
import Canon.Lemmas.Khovanov.RankTwoSignIso
import Canon.Lemmas.Lee.HomologicalGrading

/-!
# Lee homology by tensor powers

Rasmussen defines Lee's complex `CKh′` by another product `m′` and coproduct `Δ′` on the space `V`
with basis `v₊`, `v₋`.  So `V` is the algebra `ℚ[X] / (X² - 1)` with `v₊ = 1` and `v₋ = X`.  The
complex puts a tensor power of `V` at each smoothing, and its differential is a sum of the edge maps
with signs for which it squares to zero.  The library has functions on smoothings with labelled
circles and the standard signs.  This file shows that differential and homology agree.

## Main definitions

* `Checks.TensorCube.leeComplex`: Lee's complex, with tensor powers and any choice of signs.

## Main results

* `Checks.TensorCube.leeEquiv_leeDifferential`: the differentials agree.
* `Checks.TensorCube.nonempty_leeHomologyDegreeEquiv`: the homology agrees in each degree.
* `Checks.TensorCube.exists_leeHomologyEquiv`: the total homology agrees, as a graded space.
-/

open Diagram KhovanovB TensorProduct DirectSum Module CategoryTheory

noncomputable section

namespace Checks.TensorCube

variable (D : PD)

/-- The product of Lee's algebra has the structure constants `m′`. -/
theorem labelBasis_mul_lee (u v w : Bool) :
    (labelBasis (0 : ℚ) 1).repr (labelBasis 0 1 u * labelBasis 0 1 v) w = leeMulCoeff u v w := by
  rw [(isRankTwoBasis_labelBasis 0 1).mul]
  cases u <;> cases v <;> cases w <;> simp [rankTwoMulCoeff, leeMulCoeff]

/-- The coproduct of Lee's algebra has the structure constants `Δ′`. -/
theorem labelBasis_comul_lee (u v w : Bool) :
    ((labelBasis (0 : ℚ) 1).tensorProduct (labelBasis 0 1)).repr
      (rankTwoComul 0 1 (labelBasis 0 1 u)) (v, w) = leeComulCoeff u v w := by
  rw [(isRankTwoBasis_labelBasis 0 1).comul]
  cases u <;> cases v <;> cases w <;> simp [rankTwoComulCoeff, leeComulCoeff]

/-- The chains of Lee's complex, as combinations of labelled smoothings and as elements of the
tensor powers of `V`. -/
def leeEquiv : (EnhancedState D → ℚ) ≃ₗ[ℚ]
    ⨁ s : D.State, ⨂[ℚ] _ : D.Circle s, QuadraticAlgebra ℚ 1 0 :=
  (totalBasis D (labelBasis 0 1)).equivFun.symm

/-- **The differentials agree.** -/
theorem leeEquiv_leeDifferential (f : EnhancedState D → ℚ) :
    leeEquiv D (leeDifferential D f) = total (rankTwoComul 0 1) D (leeEquiv D f) := by
  refine (totalBasis D (labelBasis (0 : ℚ) 1)).equivFun.symm_apply_eq.2 ?_
  rw [equivFun_total labelBasis_mul_lee labelBasis_comul_lee]
  refine congrArg (leeDifferential D) ?_
  exact ((totalBasis D (labelBasis (0 : ℚ) 1)).equivFun.apply_symm_apply f).symm

variable {D}

/-- Lee's complex: the total complex of the cube of tensor powers of `V`, with the signs `σ`. -/
def leeComplex (o : D.Orientation) {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) :
    CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  cubeComplex D (rankTwoComul 0 1) o σ (d_comp_d (isRankTwoBasis_labelBasis 0 1) hσ)

/-- Lee homology in degree `i` is the homology in place `i` of the complex of tensor powers. -/
theorem nonempty_leeHomologyDegreeEquiv (o : D.Orientation) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) (i : ℤ) :
    Nonempty ((leeComplex o hσ).homology i ≃ₗ[ℚ] leeHomologyDegree D o i) := by
  have hs : IsSignAssignment D edgeSign := ⟨fun _ _ => neg_one_pow_eq_or ℤ _,
    fun s _ _ hne hc hc' => CubeCommutes.edgeSign_antisymm s hne hc hc'⟩
  obtain ⟨e⟩ := RankTwo.nonempty_rankTwoComplexIso_of_signs (0 : ℚ) 1 o hσ hs
  obtain ⟨f⟩ := RankTwo.nonempty_leeHomologyEquiv o hs i
  exact ⟨(HomologicalComplex.homologyMapIso
    (cubeComplexIso (isRankTwoBasis_labelBasis 0 1) o hσ ≪≫ e) i).toLinearEquiv.trans f⟩

/-- **Lee homology** is the homology of the complex of tensor powers, with any choice of signs. -/
theorem exists_leeHomologyEquiv (o : D.Orientation) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) :
    ∃ e : (⨁ i, (leeComplex o hσ).homology i) ≃ₗ[ℚ] LeeHomology D, ∀ i,
      (LinearMap.range (DirectSum.lof ℚ ℤ (fun i => (leeComplex o hσ).homology i) i)).map
        e.toLinearMap = leeHomologyDegree D o i := by
  classical
  let f := fun i => (nonempty_leeHomologyDegreeEquiv o hσ i).some
  let e := (DFinsupp.mapRange.linearEquiv f).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_leeHomologyDegree D o))
  have he : ∀ i x, e (DirectSum.lof ℚ ℤ _ i x) = f i x := fun i x =>
    (congrArg (DirectSum.coeLinearMap (leeHomologyDegree D o))
      (DFinsupp.mapRange_single (hf := fun i => map_zero (f i)))).trans
        (DirectSum.coeLinearMap_lof ..)
  refine ⟨e, fun i => ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact (he i x).symm ▸ (f i x).2
  · intro hz
    refine ⟨_, ⟨(f i).symm ⟨z, hz⟩, rfl⟩, (he i _).trans ?_⟩
    rw [LinearEquiv.apply_symm_apply]

end Checks.TensorCube

/-
The complex of a link diagram for a rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoCube
import Canon.Khovanov.SignAssignment
import Canon.Lemmas.GradedModule.Free
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.RankTwoDegree
import Canon.Lemmas.Khovanov.RankTwoSigns
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The complex of a rank two Frobenius system

The cube of smoothings of an oriented diagram for the algebra `A = R[X]/(X² - hX - t)`, with a
sign on each edge so that every square anticommutes, is flattened to a complex.  When `R` is
graded, `h` of degree `2` and `t` of degree `4`, the complex is one of graded modules: with
`V = A{-1}` the generators over a smoothing `v` lie in `V^{⊗ k}{-|v|}`, and the whole is shifted
by `{2 n₋ - n₊}`.

## Main definitions

* `KhovanovB.rankTwoComplex`: the complex of `R`-modules;
* `KhovanovB.rankTwoGradedComplex`: the complex of graded `R`-modules;
* `KhovanovB.rankTwoHomologyPart`: the classes of one quantum degree in its homology.
-/

namespace KhovanovB

open Diagram CategoryTheory

universe u w

variable {R : Type u} [CommRing R] (h t : R) (D : PD)

/-- The quantum degree of the generator of an enhanced state in the complex of a graded rank two
system: with `1` in degree `-1` and `X` in degree `1`, the sum over the circles, minus the number
of 1-smoothings, plus `2 n₋ - n₊`. -/
def rankTwoDegree (o : D.Orientation) (x : EnhancedState D) : ℤ :=
  -x.qDegree + (2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
    (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)

variable {D}

/-- An entry of the matrix of the cube is zero unless the height goes up by one. -/
theorem height_of_rankTwoIncidence_ne_zero {σ : D.State → D.Crossing → ℤ}
    {hσ : IsSignAssignment D σ} {x y : EnhancedState D} (hne : rankTwoIncidence h t D σ hσ
        x y ≠ 0) :
    y.height = x.height + 1 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcond : x.state c = false ∧ y.state = Function.update x.state c true := by
    by_contra hno
    refine right_ne_zero_of_mul hc (if_neg fun hh => hno ⟨hh.1, hh.2.1⟩)
  exact CubeDegree.height_of_update (x := EnhancedState.equivSigma D x)
    (y := EnhancedState.equivSigma D y) hcond.1 hcond.2

/-- Two consecutive blocks of the matrix of the cube compose to zero. -/
theorem vecMul_vecMul_rankTwoIncidence {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) {r₀ r₁ r₂ : ℤ} (h₁ : r₀ + 1 = r₁)
    (f : {x : EnhancedState D // x.height = r₀} → R) :
    Matrix.vecMul (Matrix.vecMul f
        (Matrix.of fun (x : {x : EnhancedState D // x.height = r₀})
          (y : {y : EnhancedState D // y.height = r₁}) => rankTwoIncidence h t D σ hσ x.1 y.1))
      (Matrix.of fun (y : {y : EnhancedState D // y.height = r₁})
        (z : {z : EnhancedState D // z.height = r₂}) =>
          rankTwoIncidence h t D σ hσ y.1 z.1) = 0 := by
  rw [Matrix.vecMul_vecMul]
  have hM : (Matrix.of fun (x : {x : EnhancedState D // x.height = r₀})
        (y : {y : EnhancedState D // y.height = r₁}) => rankTwoIncidence h t D σ hσ x.1 y.1) *
      (Matrix.of fun (y : {y : EnhancedState D // y.height = r₁})
        (z : {z : EnhancedState D // z.height = r₂}) =>
          rankTwoIncidence h t D σ hσ y.1 z.1) = 0 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [Matrix.of_apply]
    have h0 := RankTwo.sum_signedEdgeSum_mul_eq_zero D.isPlanar hσ h t (rankTwoMulCoeff h t)
      (rankTwoComulCoeff h t) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (rankTwoEdgeCoeff h t D)
      (fun _ _ _ => rfl) x.1 z.1
    refine Eq.trans ?_ h0
    rw [← Finset.sum_subtype (Finset.univ.filter fun y : EnhancedState D => y.height = r₁)
      (by simp) (fun y => rankTwoIncidence h t D σ hσ x.1 y * rankTwoIncidence h t D σ hσ y z.1),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    · have h2 : rankTwoIncidence h t D σ hσ x.1 y = 0 := by
        by_contra hne
        exact hy (by rw [height_of_rankTwoIncidence_ne_zero h t hne, x.2, h₁])
      show 0 = rankTwoIncidence h t D σ hσ x.1 y * rankTwoIncidence h t D σ hσ y z.1
      rw [h2, zero_mul]
  rw [hM, Matrix.vecMul_zero]

/-- The complex of the oriented diagram `D` for the algebra `A = R[X]/(X² - hX - t)` and a sign
assignment `σ` of its cube, a cochain complex of `R`-modules.  The module in place `i` is free on
the enhanced states with the 1-smoothing at `i + n₋` crossings, for the number `n₋` of negative
crossings, that is, it is the direct sum over these smoothings of the tensor powers of `A` over
their circles; the differential is the signed sum of the edge maps `m` and `Δ`.

See more: khovanov-link-homology-frobenius p.3
See more: lawson-lipshitz-sarkar-burnside p.80
Convention: a tensor power of `A` is given by its basis, the labellings of the circles by `1` (`false`) and `X` (`true`); the parameters are any two elements of any commutative ring, the universal ones being those of `ℤ[h, t]`; the orientation only shifts the place. -/
noncomputable def rankTwoComplex (D : PD) (o : D.Orientation) (σ : D.State → D.Crossing → ℤ)
    (hσ : IsSignAssignment D σ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of
    (fun i => ModuleCat.of R ({x : EnhancedState D // x.height =
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card} → R))
    (fun i => ModuleCat.ofHom (Matrix.vecMulLinear (Matrix.of
      fun (x : {x : EnhancedState D // x.height =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
        (y : {y : EnhancedState D // y.height =
          i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) =>
        rankTwoIncidence h t D σ hσ x.1 y.1)))
    fun i => ModuleCat.hom_ext (LinearMap.ext fun f =>
      vecMul_vecMul_rankTwoIncidence h t hσ (by ring) f)

variable {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜]

variable {h t} in
/-- The matrix of the cube is homogeneous when `h` has degree `2` and `t` degree `4`. -/
theorem rankTwoIncidence_mem (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) (o : D.Orientation) (x y : EnhancedState D) :
    rankTwoIncidence h t D σ hσ x y ∈ 𝒜 (rankTwoDegree D o x - rankTwoDegree D o y) := by
  obtain ⟨η, -, hg⟩ := RankTwo.exists_gauge_edgeSum (K := R) hσ
  have hP := D.isPlanar
  have hedge : ∀ c x y, rankTwoEdgeCoeff h t D c x y ≠ 0 →
      x.state c = false ∧ y.state = Function.update x.state c true := fun c x y hne => by
    by_contra hno
    exact hne (if_neg fun hh => hno ⟨hh.1, hh.2.1⟩)
  have h0 := RankTwo.isHomogeneous_incidence 𝒜 D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall _ _ _ fun s c hs => hP.circleOf_merge_or_split s c hs)
    (rankTwoMulCoeff h t) (rankTwoComulCoeff h t) (RankTwo.mulTable_mem 𝒜 hh ht)
    (RankTwo.comulTable_mem 𝒜 hh ht) CubeCommutes.edgeSign _ (fun _ _ => rfl)
    (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y)
  unfold rankTwoIncidence
  rw [hg (rankTwoEdgeCoeff h t D) hedge x y,
    RankTwo.edgeSum_eq_abstract hP _ _ (rankTwoEdgeCoeff h t D) (fun _ _ _ => rfl) x y]
  have h1 := SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (SetLike.intCast_mem_graded 𝒜 (η x.state)) h0.1)
    (SetLike.intCast_mem_graded 𝒜 (η y.state))
  simp only [qDegree_equivSigma] at h1
  rw [show rankTwoDegree D o x - rankTwoDegree D o y = 0 + (-x.qDegree - -y.qDegree) + 0 by
    unfold rankTwoDegree; ring]
  exact h1

/-- The complex of graded `R`-modules of the oriented diagram `D` for `A = R[X]/(X² - hX - t)`,
over a graded ring in which `h` has degree `2` and `t` degree `4`, and a sign assignment `σ`.
With `V = A{-1}`, so `1` in degree `-1` and `X` in degree `1`, the module in place `i` is the
direct sum, over the smoothings with the 1-smoothing at `i + n₋` crossings, of the modules
`V^{⊗ k}{-(i + n₋)}`, `k` the number of circles, and the whole is raised by `2 n₋ - n₊` for the
numbers `n₋`, `n₊` of negative and positive crossings.  The differential is the signed sum of the
edge maps `m` and `Δ`; it preserves the degree.

See more: khovanov-link-homology-frobenius p.5
See more: khovanov-link-homology-frobenius p.3
Convention: `{s}` raises all degrees by `s`; tensor powers are given by their bases of labellings, `false` standing for `1`; the degree of a generator is the negative of the one of Bar-Natan's convention (`KhovanovB.gradedComplex`), as `deg X = 2` here. -/
noncomputable def rankTwoGradedComplex (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (D : PD)
    (o : D.Orientation) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    CochainComplex (GradedModuleCatB 𝒜) ℤ :=
  CochainComplex.of
    (fun i => GradedModuleCatB.free 𝒜 fun x : {x : EnhancedState D // x.height =
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card} =>
        rankTwoDegree D o x.1)
    (fun i => GradedModuleCatB.ofLinearMap
      (Matrix.vecMulLinear (Matrix.of fun (x : {x : EnhancedState D // x.height =
          i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
        (y : {y : EnhancedState D // y.height =
          i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) =>
          rankTwoIncidence h t D σ hσ x.1 y.1))
      fun _ _ hf => GradedModuleCatB.vecMul_mem_freeDeg 𝒜 _ _ (fun x y =>
        rankTwoIncidence_mem 𝒜 hh ht hσ o x.1 y.1) hf)
    fun i => GradedModuleCatB.hom_ext_apply fun f =>
      vecMul_vecMul_rankTwoIncidence h t hσ (by ring) f

/-- The part of quantum degree `j` of the homology in place `i` of the complex of `D` for
`A = R[X]/(X² - hX - t)`: the classes of the cycles that are homogeneous of degree `j` in
`KhovanovB.rankTwoGradedComplex`.  The homology is the direct sum of these parts, which makes it a
bigraded module.

See more: khovanov-link-homology-frobenius p.5
Convention: the homology is that of `KhovanovB.rankTwoComplex`, whose modules are those of the graded complex with the degrees forgotten; a part is an additive subgroup. -/
noncomputable def rankTwoHomologyPart (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (D : PD)
    (o : D.Orientation) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (i j : ℤ) :
    AddSubgroup ((rankTwoComplex h t D o σ hσ).homology i) :=
  let chains : AddSubgroup ((rankTwoComplex h t D o σ hσ).X i) :=
    ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).deg j
  (chains.comap ((rankTwoComplex h t D o σ hσ).iCycles i).hom.toAddMonoidHom).map
    ((rankTwoComplex h t D o σ hσ).homologyπ i).hom.toAddMonoidHom

end KhovanovB

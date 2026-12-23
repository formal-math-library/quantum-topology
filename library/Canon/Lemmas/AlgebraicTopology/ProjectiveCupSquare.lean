import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.CupI.Values
import Canon.Lemmas.AlgebraicTopology.ProjectiveSpace
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The cup square of the generator of the cohomology of a real projective space

On the real projective space `AlgebraicTopology.RealProjectiveSpace n` the label cochain of
degree `1` is a cocycle modulo 2, and its cup product with itself is the label cochain of degree
`2`, which is not a coboundary when `n ≥ 2`.  So the class `x` of degree `1` of this cocycle has
a nonzero cup square `x ⌣ x` in `H²(ℝPⁿ; ℤ/2)`.

## Main statements

* `AlgebraicTopology.RealProjectiveSpace.generator`: the class `x` in `H¹(ℝPⁿ; ℤ/2)` of the label
  cochain of degree `1`.
* `AlgebraicTopology.RealProjectiveSpace.cupProductB_generator_ne_zero`: `x ⌣ x ≠ 0` for `n ≥ 2`.
-/

namespace AlgebraicTopology

namespace RealProjectiveSpace

variable {n : ℕ}

/-- The label cochain of degree `1` of the real projective space is a cocycle modulo 2. -/
theorem labelCochain_one_mem_singularCocycles :
    (isQuotientCoveringMap_mk n).labelCochain (signLabel n) 1 ∈
      singularCocyclesB (ZMod 2) (RealProjectiveSpace n) (ZMod 2) 1 :=
  mem_singularCocycles.2
    ((isQuotientCoveringMap_mk n).singularCoboundary_labelCochain_one (signLabel n)
      signLabel_smul_sub)

variable (n) in
/-- The class in `H¹(ℝPⁿ; ℤ/2)` of the label cochain of degree `1`: the cochain whose value on a
singular `1`-simplex is `1` exactly when the two end points of a lift of the simplex to the
sphere have different sign labels. -/
noncomputable def generator : singularCohomologyB (ZMod 2) (RealProjectiveSpace n) (ZMod 2) 1 :=
  Submodule.Quotient.mk ⟨_, labelCochain_one_mem_singularCocycles⟩

/-- On the real projective space of dimension `n ≥ 2` the cup square of the class of degree `1`
of the label cochain does not vanish. -/
theorem cupProductB_generator_ne_zero (hn : 2 ≤ n) :
    cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) (generator n) (generator n) ≠ 0 := by
  have h : cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) (generator n) (generator n) =
      Submodule.Quotient.mk
        ⟨cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 1
            ((isQuotientCoveringMap_mk n).labelCochain (signLabel n) 1)
            ((isQuotientCoveringMap_mk n).labelCochain (signLabel n) 1),
          cochainCup_mem_singularCocycles _ labelCochain_one_mem_singularCocycles
            labelCochain_one_mem_singularCocycles⟩ :=
    rfl
  rw [h]
  intro hmem
  rw [singularCohomologyB.mk_eq_zero_iff] at hmem
  change cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 1 _ _ ∈ _ at hmem
  rw [← cochainCupI_zero_eq_cochainCup] at hmem
  change cochainCupI 0 1 1 2 _ _ ∈ _ at hmem
  rw [(isQuotientCoveringMap_mk n).cochainCupI_zero_labelCochain_one (signLabel n)
    signLabel_smul_sub] at hmem
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1 hmem
  exact singularCoboundary_ne_labelCochain hn η hη

/-- On the real projective space of dimension `n ≥ 2` the class of degree `1` of the label
cochain is not zero. -/
theorem generator_ne_zero (hn : 2 ≤ n) : generator n ≠ 0 := fun h =>
  cupProductB_generator_ne_zero hn (by rw [h, map_zero])

end RealProjectiveSpace

end AlgebraicTopology

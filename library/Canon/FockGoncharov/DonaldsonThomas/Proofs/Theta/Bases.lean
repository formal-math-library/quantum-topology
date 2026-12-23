import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Seeds
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.XPart

/-!
# The bases of theta functions in all seeds

A seed with frozen indices whose exchangeable block has a cluster Donaldson–Thomas transformation
has in every seed reached from it, with any naming of the indices that keeps the exchangeable
ones, theta functions that are Laurent polynomials.  Those on the cluster Poisson variety form a
basis of its regular functions that follows the tropical runs, those among them whose labels
vanish at the frozen indices a basis for the block, and all of them a basis of the regular
functions on `A_prin` that each seed permutes.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isXThetaFunction_iff`: there is exactly one theta function of a
  label.
* `GarsideBaxter.DonaldsonThomas.exists_thetaBases`: the polynomials and the bases.
-/

open Cluster Matrix MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}

/-- **The theta function of a label is the one polynomial.** -/
theorem isXThetaFunction_iff (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    {l : J → ℤ} {θ : (J → ℤ) →₀ ℚ} :
    IsXThetaFunction η ex l θ ↔ θ = xThetaPoly η ex l := by
  rw [IsXThetaFunction, isThetaFunction_iff hη hfin, ← mapDomain_xThetaPoly hfin,
    (Finsupp.mapDomain_injective (principalLift_injective η)).eq_iff]

/-- The coefficient of the theta function of a label at the label of a degree. -/
theorem xThetaPoly_apply_add (hfin : HasFiniteThetas η ex) (n : J → ℤ)
    (ν : exIndices ex →₀ ℕ) :
    xThetaPoly η ex n (n + degreeCoord ν) = thetaCoeff η ex (principalLift η n) ν := by
  rw [xThetaPoly, Finsupp.comapDomain_apply, principalLift_add,
    show principalLift η (degreeCoord ν) = wallExponent (prinMatrix η ex) ν from
      (wallExponent_prinMatrix η ν).symm, thetaPoly_apply_add hfin]

/-- The labels of a theta function are those of degrees. -/
theorem exists_eq_add_of_xThetaPoly_ne_zero (hfin : HasFiniteThetas η ex) {n a : J → ℤ}
    (ha : xThetaPoly η ex n a ≠ 0) : ∃ ν : exIndices ex →₀ ℕ, a = n + degreeCoord ν := by
  rw [xThetaPoly, Finsupp.comapDomain_apply] at ha
  obtain ⟨ν, -, h⟩ := exists_eq_add_of_thetaPoly_ne_zero hfin ha
  refine ⟨ν, funext fun i => ?_⟩
  simpa [principalLift, wallExponent_prinMatrix] using congrFun h (.inr i)

/-- The label of a theta function is one of its exponents. -/
theorem mem_support_of_isXThetaFunction (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {l : J → ℤ} {θ : (J → ℤ) →₀ ℚ}
    (h : IsXThetaFunction η ex l θ) : l ∈ θ.support := by
  obtain rfl := (isXThetaFunction_iff hη hfin).1 h
  have key := xThetaPoly_apply_add hfin l 0
  rw [show l + degreeCoord (0 : exIndices ex →₀ ℕ) = l from funext fun i => by simp [degreeCoord],
    thetaCoeff_zero hη] at key
  rw [Finsupp.mem_support_iff, key]
  exact one_ne_zero

/-- For the zero exchange matrix the theta function of a label is its monomial. -/
theorem eq_single_of_isXThetaFunction_zero (hfin : HasFiniteThetas (0 : Matrix J J ℤ) ex)
    {l : J → ℤ} {θ : (J → ℤ) →₀ ℚ} (h : IsXThetaFunction 0 ex l θ) :
    θ = Finsupp.single l 1 := by
  have hskew : ∀ i ∈ ex, ∀ j, (0 : Matrix J J ℤ) i j = -(0 : Matrix J J ℤ) j i :=
    fun i _ j => by simp
  obtain rfl := (isXThetaFunction_iff hskew hfin).1 h
  ext a
  by_cases ha : ∃ ν : exIndices ex →₀ ℕ, a = l + degreeCoord ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [xThetaPoly_apply_add hfin, thetaCoeff_of_nonneg hskew (fun i _ => by simp [principalLift])]
    by_cases hν : ν = 0
    · subst hν
      rw [if_pos rfl, show l + degreeCoord (0 : exIndices ex →₀ ℕ) = l from
        funext fun i => by simp [degreeCoord], Finsupp.single_eq_same]
    · rw [if_neg hν, Finsupp.single_eq_of_ne]
      refine fun hl => hν (Finsupp.ext fun j => ?_)
      obtain ⟨i, rfl⟩ := exists_exIndex_eq j
      have h := congrFun hl i.1
      simp only [Pi.add_apply, degreeCoord_eq, add_eq_left, Nat.cast_eq_zero] at h
      exact h
  · rw [not_not.1 fun h => ha (exists_eq_add_of_xThetaPoly_ne_zero hfin h),
      Finsupp.single_eq_of_ne]
    rintro rfl
    exact ha ⟨0, funext fun i => by simp [degreeCoord]⟩

omit [DecidableEq J] in
/-- Renaming renames lifts. -/
theorem principalLift_comp_symm (η : Matrix J J ℤ) (π : Equiv.Perm J) (n : J → ℤ) :
    principalLift (η.submatrix π π) n ∘ (pairEquiv π).symm = principalLift η (n ∘ π.symm) := by
  funext s
  rcases s with a | a
  · simp only [Function.comp_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      principalLift, Sum.elim_inl, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact Fintype.sum_equiv π _ _ fun j => by simp
  · simp [principalLift]

/-- Renaming renames the labels of theta functions. -/
theorem xThetaPoly_relabel (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) (n : J → ℤ) :
    xThetaPoly η ex (n ∘ π.symm) =
      (xThetaPoly (η.submatrix π π) ex n).mapDomain fun a => a ∘ π.symm := by
  apply Finsupp.mapDomain_injective (principalLift_injective η)
  rw [mapDomain_xThetaPoly hfin, ← principalLift_comp_symm, thetaPoly_relabel hη hπ,
    ← mapDomain_xThetaPoly (hasFiniteThetas_relabel hη hfin hπ), ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · _) (funext (principalLift_comp_symm η π))

/-- A sum over the terms of a theta function of a renamed seed. -/
theorem sum_xThetaPoly_relabel (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) (n : J → ℤ) {M : Type*} [AddCommMonoid M]
    (f : (J → ℤ) → ℚ → M) :
    (xThetaPoly η ex (n ∘ π.symm)).sum f =
      (xThetaPoly (η.submatrix π π) ex n).sum fun a q => f (a ∘ π.symm) q := by
  rw [xThetaPoly_relabel hη hfin hπ]
  exact Finsupp.sum_mapDomain_index_inj fun a b hab => funext fun i => by
    simpa using congrFun hab (π i)

omit [Fintype J] in
/-- A cluster Donaldson–Thomas transformation of the image of an injective map is one of the
exchangeable block. -/
theorem hasClusterDTTransformation_block {I : Type*} [DecidableEq I] {ι : I → J}
    (hι : Function.Injective ι) (hex : ∀ j, j ∈ ex ↔ ∃ i, ι i = j)
    (hdt : HasClusterDTTransformation (η.submatrix ι ι)) :
    HasClusterDTTransformation (η.submatrix (Subtype.val : ex → J) Subtype.val) := by
  let e : I ≃ ex := Equiv.ofBijective (fun i => ⟨ι i, (hex _).2 ⟨i, rfl⟩⟩)
    ⟨fun a b h => hι (congrArg Subtype.val h),
      fun j => ((hex j).1 j.2).imp fun i hi => Subtype.ext hi⟩
  obtain ⟨ks, π, hseq, htrop⟩ := hdt
  refine ⟨ks.map e, e.permCongr π, fun i j => ?_, fun l i => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact (congrFun (congrFun (submatrix_foldl_matrixMutation e.injective _ ks) (π i))
      (π j)).trans (hseq i j)
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨l, rfl⟩ := e.surjective l
    rw [Equiv.permCongr_apply, e.symm_apply_apply, tropicalXRun_comp e.injective,
      show (Pi.single (e l) (1 : ℤ) : ex → ℤ) ∘ e = Pi.single l 1 from
        funext fun a => by simp [Pi.single_apply]]
    exact (htrop l i).trans (by simp [Pi.single_apply])

omit [DecidableEq J] in
/-- A Laurent polynomial with rational coefficients is the sum of its terms. -/
theorem monomialSum_eq_sum {F : Type*} [Field F] [Algebra ℚ F] (z : J ⊕ J → F)
    (θ : (J ⊕ J → ℤ) →₀ ℚ) :
    monomialSum z θ = θ.sum fun a c => (c : F) * ∏ s, z s ^ a s := by
  rw [monomialSum, Finsupp.linearCombination_apply]
  simp only [Algebra.smul_def, eq_ratCast]

section Variables

attribute [local instance 2000] OreLocalization.instAlgebra Field.toCommRing

/-- **The bases of theta functions.** A seed that is skew-symmetric at the exchangeable indices,
the image of `ι`, and whose block has a cluster Donaldson–Thomas transformation has in every seed
the finite theta functions; the regular functions on its cluster Poisson variety have the basis of
theta functions, the same in every seed with labels following the tropical run; those on the
Poisson variety of the block have the ones whose labels vanish at the frozen indices, and those
on `A_prin` all of them, permuted by every seed. -/
theorem exists_thetaBases {I : Type*} [Fintype I] [DecidableEq I] {ι : I → J}
    (hι : Function.Injective ι) (hex : ∀ j, j ∈ ex ↔ ∃ i, ι i = j)
    {εJ : Matrix J J ℤ} (hε : ∀ i ∈ ex, ∀ j, εJ i j = -εJ j i)
    (hdt : HasClusterDTTransformation (εJ.submatrix ι ι)) :
    (∀ (ks : List ex) (π : Equiv.Perm J), (∀ j, π j ∈ ex ↔ j ∈ ex) →
      (∀ p, ∃ θ, IsThetaFunction (((ks.map Subtype.val).foldl (matrixMutation id) εJ).submatrix π π)
        ex p θ) ∧
      ∀ l, ∃ θ, IsXThetaFunction
        (((ks.map Subtype.val).foldl (matrixMutation id) εJ).submatrix π π) ex l θ) ∧
    ∃ (basisX : Module.Basis (J → ℤ) ℚ ↥(frozenXUpperAlgebra εJ ex ℚ))
      (basisI : Module.Basis (I → ℤ) ℚ ↥(xUpperAlgebra (εJ.submatrix ι ι) ℚ))
      (basisA : Module.Basis (J ⊕ J → ℤ) ℚ ↥(frozenAPrinUpperAlgebra εJ ex ℚ)),
      (∀ (ks : List ex) (π : Equiv.Perm J) l l₀ θ, (∀ j, π j ∈ ex ↔ j ∈ ex) →
        IsXThetaFunction (((ks.map Subtype.val).foldl (matrixMutation id) εJ).submatrix π π)
          ex l θ →
        (∀ j, tropicalARun εJ (ks.map Subtype.val) l₀ (π j) = l j) →
        (basisX l₀ : FractionRing (MvPolynomial J ℚ)) =
          θ.sum fun a c => (c : FractionRing (MvPolynomial J ℚ)) * ∏ j,
            xMutationRun εJ (ks.map Subtype.val)
              (fun i => algebraMap (MvPolynomial J ℚ) _ (X i)) (π j) ^ a j) ∧
      (∀ l θ, (∀ j, j ∉ ex → l j = 0) → IsXThetaFunction εJ ex l θ →
        (∀ a ∈ θ.support, ∀ j, j ∉ ex → a j = 0) ∧
        (basisI (l ∘ ι) : FractionRing (MvPolynomial I ℚ)) =
          θ.sum fun a c => (c : FractionRing (MvPolynomial I ℚ)) *
            ∏ i, algebraMap (MvPolynomial I ℚ) _ (X i) ^ a (ι i)) ∧
      (∀ p θ, IsThetaFunction εJ ex p θ →
        (basisA p : FractionRing (MvPolynomial (J ⊕ J) ℚ)) =
          θ.sum fun a c => (c : FractionRing (MvPolynomial (J ⊕ J) ℚ)) *
            ∏ s, algebraMap (MvPolynomial (J ⊕ J) ℚ) _ (X s) ^ a s) ∧
      ∀ (ks : List ex) (π : Equiv.Perm J), (∀ j, π j ∈ ex ↔ j ∈ ex) →
        ∃ σ : Equiv.Perm (J ⊕ J → ℤ), ∀ p θ,
          IsThetaFunction (((ks.map Subtype.val).foldl (matrixMutation id) εJ).submatrix π π)
            ex p θ →
          (basisA (σ p) : FractionRing (MvPolynomial (J ⊕ J) ℚ)) =
            θ.sum fun a c => (c : FractionRing (MvPolynomial (J ⊕ J) ℚ)) * ∏ s,
              principalARun εJ (ks.map Subtype.val)
                (fun i => algebraMap (MvPolynomial (J ⊕ J) ℚ) _ (X i)) (Sum.map π π s) ^ a s := by
  have hdt' := hasClusterDTTransformation_block hι hex hdt
  have hfin := hasFiniteThetas_of_dt hε hdt'
  have hsk : ∀ ks : List ex, ∀ i ∈ ex, ∀ j, (ks.map Subtype.val).foldl (matrixMutation id) εJ i j =
      -(ks.map Subtype.val).foldl (matrixMutation id) εJ j i := fun ks =>
    foldl_matrixMutation_skew_of_mem ks hε
  have hfk := fun ks : List ex => hasFiniteThetas_foldl hε ks hfin
  have hiff : ∀ (ks : List ex) {π : Equiv.Perm J}, (∀ j, π j ∈ ex ↔ j ∈ ex) → ∀ {l θ},
      IsXThetaFunction (((ks.map Subtype.val).foldl (matrixMutation id) εJ).submatrix π π)
          ex l θ ↔
        θ = xThetaPoly (((ks.map Subtype.val).foldl (matrixMutation id) εJ).submatrix π π) ex l :=
    fun ks π hπ => isXThetaFunction_iff (submatrix_skew_of_mem (hsk ks) hπ)
      (hasFiniteThetas_relabel (hsk ks) (hfk ks) hπ)
  set z₀ : J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) ℚ) := fun s =>
    algebraMap (MvPolynomial (J ⊕ J) ℚ) _ (X s)
  obtain ⟨bX, hbX⟩ := exists_basis_frozenXUpperAlgebra hε hdt'
  obtain ⟨bI, hbI⟩ := exists_basis_xUpperAlgebra_block hε hdt' hι hex
  obtain ⟨bA, hbA⟩ := exists_basis_frozenAPrinUpperAlgebra hε hdt'
  refine ⟨fun ks π hπ => ⟨fun p => ⟨_, (isThetaFunction_iff (submatrix_skew_of_mem (hsk ks) hπ)
      (hasFiniteThetas_relabel (hsk ks) (hfk ks) hπ)).2 rfl⟩,
        fun l => ⟨_, (hiff ks hπ).2 rfl⟩⟩,
    bX, bI, bA, fun ks π l l₀ θ hπ hθ hl => ?_, fun l θ hl hθ => ?_, fun p θ hθ => ?_,
    fun ks π hπ => ?_⟩
  · have hlab : tropicalARun εJ (ks.map Subtype.val) l₀ = l ∘ π.symm := funext fun j => by
      rw [Function.comp_apply, ← hl, π.apply_symm_apply]
    rw [hbX ks, hlab, sum_xThetaPoly_relabel (hsk ks) (hfk ks) hπ, ← (hiff ks hπ).1 hθ]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [Algebra.smul_def, eq_ratCast, ← Equiv.prod_comp π]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · obtain rfl := (isXThetaFunction_iff hε hfin).1 hθ
    refine ⟨fun a ha j hj => apply_eq_zero_of_xThetaPoly_ne_zero hfin hl
      (Finsupp.mem_support_iff.1 ha) hj, ?_⟩
    rw [hbI [] l hl]
    exact Finsupp.sum_congr fun a _ => by rw [Algebra.smul_def, eq_ratCast]; rfl
  · rw [hbA, ← monomialSum_eq_sum, (isThetaFunction_iff hε hfin).1 hθ, monomialSum_thetaPoly hfin]
  · have hz : AlgebraicIndependent ℚ z₀ := (isTranscendenceBasis_algebraMap_X (J ⊕ J) ℚ).1
    have hzt := adjoin_range_algebraMap_X (J ⊕ J) ℚ
    refine ⟨((pairEquiv π).arrowCongr (Equiv.refl ℤ)).trans
      (Equiv.ofBijective _ (thetaRun_bijective ks hε)).symm, fun p θ hθ => ?_⟩
    rw [hbA, thetaElement_run ks hε hfin hz hzt, (isThetaFunction_iff
      (submatrix_skew_of_mem (hsk ks) hπ) (hasFiniteThetas_relabel (hsk ks) (hfk ks) hπ)).1 hθ]
    refine Eq.trans ?_ (monomialSum_eq_sum
      (principalARun εJ (ks.map Subtype.val) z₀ ∘ pairEquiv π) _)
    rw [monomialSum_thetaPoly_relabel (hsk ks) hπ, monomialSum_thetaPoly (hfk ks)]
    exact congrArg _ (Equiv.ofBijective_apply_symm_apply _ (thetaRun_bijective ks hε) _)

end Variables

end

end GarsideBaxter.DonaldsonThomas

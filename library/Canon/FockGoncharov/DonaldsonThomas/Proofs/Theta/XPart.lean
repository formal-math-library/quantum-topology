import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Bounded
import Canon.Cluster.TropicalARun
import Canon.GarsideBaxter.ThetaFunctions

/-!
# Theta functions on the cluster Poisson variety

The exponents of `A_prin` of the monomials in the Poisson coordinates are the lifts of the points
of `J → ℤ`.  The degrees of the coefficients lie among those of the points that vanish at the
frozen indices, so the theta function of a lift is a Laurent polynomial in the Poisson
coordinates, and in those of the exchangeable indices alone when the label vanishes at the frozen
ones.  Mutations move the labels as tropical points of the cluster `A`-variety.  With a
Donaldson–Thomas transformation of the exchangeable block the theta functions of the lifts are a
basis of the functions on the cluster Poisson variety of the whole seed, and those of the labels
that vanish at the frozen indices one of the functions on that of the block, with one expansion
in the coordinates of every seed.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.xThetaPoly`: a theta function in the Poisson coordinates.

## Main statements

* `GarsideBaxter.DonaldsonThomas.thetaMutation_principalLift`: the labels of lifts under mutations.
* `GarsideBaxter.DonaldsonThomas.exists_basis_frozenXUpperAlgebra`: the basis of the whole seed.
* `GarsideBaxter.DonaldsonThomas.exists_basis_xUpperAlgebra_block`: the basis of the block.
-/

open Cluster Matrix MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] {η : Matrix J J ℤ}

/-- A point is determined by its lift. -/
theorem principalLift_injective (η : Matrix J J ℤ) : Function.Injective (principalLift η) :=
  fun _ _ h => funext fun i => congrFun h (.inr i)

/-- The lift is additive. -/
theorem principalLift_add (η : Matrix J J ℤ) (m n : J → ℤ) :
    principalLift η (m + n) = principalLift η m + principalLift η n := by
  funext s
  rcases s with i | i
  · simp [principalLift, mul_add, Finset.sum_add_distrib]
  · rfl

variable [DecidableEq J] {ex : Finset J}

/-- A set of labels that degrees do not leave: its lifts are left by no exponent of a degree. -/
theorem add_wallExponent_mem_lift_image_iff (η : Matrix J J ℤ) {W : Set (J → ℤ)}
    (hW : ∀ (ν : exIndices ex →₀ ℕ) n, n + degreeCoord ν ∈ W ↔ n ∈ W) {g : J ⊕ J → ℤ}
    (ν : exIndices ex →₀ ℕ) :
    g + wallExponent (prinMatrix η ex) ν ∈ principalLift η '' W ↔ g ∈ principalLift η '' W := by
  rw [show wallExponent (prinMatrix η ex) ν = principalLift η (degreeCoord ν) from
    wallExponent_prinMatrix η ν]
  refine ⟨fun ⟨n, hn, hg⟩ => ⟨n - degreeCoord ν, ?_, ?_⟩,
    fun ⟨n, hn, hg⟩ => ⟨n + degreeCoord ν, (hW ν n).2 hn, by rw [principalLift_add, hg]⟩⟩
  · rwa [← hW ν, sub_add_cancel]
  · refine add_right_cancel (b := principalLift η (degreeCoord ν)) ?_
    rw [← principalLift_add, sub_add_cancel, hg]

omit [Fintype J] [DecidableEq J] in
/-- The labels that vanish at the frozen indices. -/
theorem add_degreeCoord_vanish_iff (ν : exIndices ex →₀ ℕ) (n : J → ℤ) :
    (n + degreeCoord ν ∈ {n : J → ℤ | ∀ j, j ∉ ex → n j = 0}) ↔
      n ∈ {n : J → ℤ | ∀ j, j ∉ ex → n j = 0} :=
  forall₂_congr fun j hj => by simp [degreeCoord_of_notMem ν hj]

/-- A theta function is supported on the lifts of a set of labels that degrees do not leave
exactly when its label is one. -/
theorem mem_lift_image_iff_of_thetaPoly_ne_zero (hfin : HasFiniteThetas η ex) {W : Set (J → ℤ)}
    (hW : ∀ (ν : exIndices ex →₀ ℕ) n, n + degreeCoord ν ∈ W ↔ n ∈ W) {g r : J ⊕ J → ℤ}
    (hr : thetaPoly η ex g r ≠ 0) :
    r ∈ principalLift η '' W ↔ g ∈ principalLift η '' W := by
  obtain ⟨ν, -, rfl⟩ := exists_eq_add_of_thetaPoly_ne_zero hfin hr
  exact add_wallExponent_mem_lift_image_iff η hW ν

/-- The theta function of the lift of a point as a Laurent polynomial in the Poisson
coordinates. -/
def xThetaPoly (η : Matrix J J ℤ) (ex : Finset J) (n : J → ℤ) : (J → ℤ) →₀ ℚ :=
  (thetaPoly η ex (principalLift η n)).comapDomain (principalLift η)
    (principalLift_injective η).injOn

/-- Its lift is the theta function of the lift. -/
theorem mapDomain_xThetaPoly (hfin : HasFiniteThetas η ex) (n : J → ℤ) :
    (xThetaPoly η ex n).mapDomain (principalLift η) = thetaPoly η ex (principalLift η n) :=
  Finsupp.mapDomain_comapDomain _ (principalLift_injective η) _ fun _ hr =>
    Set.image_univ ▸ (mem_lift_image_iff_of_thetaPoly_ne_zero hfin (W := Set.univ)
      (fun _ _ => Iff.rfl) (Finsupp.mem_support_iff.1 hr)).2 ⟨n, trivial, rfl⟩

/-- **The theta function of a label that vanishes at the frozen indices involves only the
exchangeable coordinates.** -/
theorem apply_eq_zero_of_xThetaPoly_ne_zero (hfin : HasFiniteThetas η ex) {n a : J → ℤ}
    (hn : ∀ j, j ∉ ex → n j = 0) (ha : xThetaPoly η ex n a ≠ 0) {j : J} (hj : j ∉ ex) :
    a j = 0 := by
  rw [xThetaPoly, Finsupp.comapDomain_apply] at ha
  obtain ⟨b, hb, hba⟩ := (mem_lift_image_iff_of_thetaPoly_ne_zero hfin add_degreeCoord_vanish_iff
    ha).2 ⟨n, hn, rfl⟩
  exact principalLift_injective η hba ▸ hb j hj

/-- A combination of theta functions is supported on the lifts of a set of labels that degrees do
not leave only if its labels are among them. -/
theorem mem_lift_image_of_thetaCombination (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {W : Set (J → ℤ)}
    (hW : ∀ (ν : exIndices ex →₀ ℕ) n, n + degreeCoord ν ∈ W ↔ n ∈ W) {h : (J ⊕ J → ℤ) →₀ ℚ}
    (hh : ∀ r, thetaCombination η ex h r ≠ 0 → r ∈ principalLift η '' W) {q : J ⊕ J → ℤ}
    (hq : h q ≠ 0) : q ∈ principalLift η '' W := by
  classical
  by_contra hout
  set h' := h.filter fun p => p ∉ principalLift η '' W with hh'
  have hzero : ∀ r, thetaCombination η ex h' r = 0 := fun r => by
    by_cases hr : r ∈ principalLift η '' W
    · rw [thetaCombination_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hh', Finsupp.support_filter, Finset.mem_filter] at hp
      by_contra hne
      exact hp.2 ((mem_lift_image_iff_of_thetaPoly_ne_zero hfin hW
        (right_ne_zero_of_mul hne)).1 hr)
    · have h0 : thetaCombination η ex h r = 0 := not_not.1 fun hne => hr (hh r hne)
      rw [← h0, thetaCombination_apply, thetaCombination_apply, hh', Finsupp.support_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with hs
      · by_contra hne
        exact hr ((mem_lift_image_iff_of_thetaPoly_ne_zero hfin hW
          (right_ne_zero_of_mul (Ne.symm hne))).2 hs)
      · rw [Finsupp.filter_apply_pos (fun p => p ∉ principalLift η '' W) h hs]
  have := eq_zero_of_thetaCombination hη hfin (h := h') (N := coefficientDegree ex q)
    (fun r _ => hzero r) le_rfl
  rw [hh', Finsupp.filter_apply_pos (fun p => p ∉ principalLift η '' W) h hout] at this
  exact hq this

/-- The tropical exchange at the mutated index, in the column of the matrix. -/
theorem tropicalAMutation_self {k : J} (hk : ∀ j, η k j = -η j k) (n : J → ℤ) :
    tropicalAMutation η k n k =
      -n k - max (∑ j, η j k * n j) 0 + ∑ j, max (η j k) 0 * n j := by
  have h1 : ∑ j, max (-η k j) 0 * n j = ∑ j, max (η j k) 0 * n j :=
    Finset.sum_congr rfl fun j _ => by rw [show -η k j = η j k by rw [hk j, neg_neg]]
  have h2 : ∑ j, max (η k j) 0 * n j =
      ∑ j, max (η j k) 0 * n j - ∑ j, η j k * n j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul]
    congr 1
    have := hk j
    omega
  rw [tropicalAMutation, Function.update_self, h1, h2]
  omega

/-- A column of the mutated matrix, away from the mutated index, applied to a point. -/
theorem sum_erase_matrixMutation_mul {k : J} (hk0 : η k k = 0) {a : J} (ha : a ≠ k) (n : J → ℤ) :
    ∑ j ∈ Finset.univ.erase k, matrixMutation id η k j a * n j =
      ∑ j, η j a * n j - η k a * n k + max (η k a) 0 * ∑ j, η j k * n j +
        η k a * ∑ j, max (-η j k) 0 * n j := by
  have hterm : ∀ j, max (η j k) 0 * η k a + η j k * max (-η k a) 0 =
      max (η k a) 0 * η j k + η k a * max (-η j k) 0 := fun j => by
    rcases le_total 0 (η j k) with h | h <;> rcases le_total 0 (η k a) with h' | h' <;>
      simp only [h, h', max_eq_left, max_eq_right, neg_nonpos, neg_nonneg] <;> ring
  rw [Finset.sum_congr rfl fun j hj =>
      show matrixMutation id η k j a * n j = η j a * n j +
          (max (η k a) 0 * (η j k * n j) + η k a * (max (-η j k) 0 * n j)) by
        rw [matrixMutation_of_ne id η k j a (Finset.ne_of_mem_erase hj) ha]
        simp only [id_eq]
        linear_combination n j * hterm j,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_erase_eq_sub (Finset.mem_univ k),
    Finset.sum_erase_eq_sub (Finset.mem_univ k), hk0]
  simp only [neg_zero, max_self, zero_mul, sub_zero, add_assoc]

/-- **Mutations move the lifts as tropical points of the cluster `A`-variety.** -/
theorem thetaMutation_principalLift {k : J} (hk : ∀ j, η k j = -η j k) (n : J → ℤ) :
    thetaMutation η k (principalLift η n) =
      principalLift (matrixMutation id η k) (tropicalAMutation η k n) := by
  have hk0 : η k k = 0 := by have := hk k; omega
  set n' := tropicalAMutation η k n with hn'
  have hn'k : n' k = _ := tropicalAMutation_self hk n
  have hn'j : ∀ j, j ≠ k → n' j = n j := fun j hj => by
    rw [hn', tropicalAMutation]
    exact Function.update_of_ne hj _ _
  set m := ∑ j, η j k * n j with hm
  funext s
  rcases s with a | a
  · simp only [thetaMutation, principalLift, Sum.elim_inl, ← hm]
    rw [← Finset.add_sum_erase Finset.univ (fun j => matrixMutation id η k j a * n' j)
      (Finset.mem_univ k), hn'k, matrixMutation_of_eq id η k k a (.inl rfl),
      Finset.sum_congr rfl fun j hj =>
        congrArg (matrixMutation id η k j a * ·) (hn'j j (Finset.ne_of_mem_erase hj))]
    by_cases ha : a = k
    · subst ha
      rw [if_pos rfl, hk0, neg_zero, zero_mul, zero_add, hm, ← Finset.sum_neg_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hk0, zero_mul, neg_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ => by
        rw [matrixMutation_of_eq id η a j a (.inr rfl), neg_mul]
    · rw [if_neg ha, sum_erase_matrixMutation_mul hk0 ha, ← hm]
      have h3 : ∑ j, max (η j k) 0 * n j = m + ∑ j, max (-η j k) 0 * n j := by
        rw [hm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_mul]
        congr 1
        omega
      have h4 : max m 0 = m + max (-m) 0 := by omega
      rw [h3, h4]
      ring
  · simp only [thetaMutation, principalLift, Sum.elim_inr, Sum.elim_inl, ← hm]
    by_cases ha : a = k
    · subst ha
      rw [if_pos rfl, hn'k]
    · rw [if_neg ha, hn'j a ha]

/-- **Runs move the lifts as tropical points of the cluster `A`-variety.** -/
theorem thetaRun_principalLift (ks : List ex) :
    ∀ {η : Matrix J J ℤ}, (∀ i ∈ ex, ∀ j, η i j = -η j i) → ∀ n : J → ℤ,
      thetaRun η (ks.map Subtype.val) (principalLift η n) =
        principalLift ((ks.map Subtype.val).foldl (matrixMutation id) η)
          (tropicalARun η (ks.map Subtype.val) n) := by
  induction ks with
  | nil => exact fun _ _ => rfl
  | cons k ks ih =>
    intro η hη n
    rw [List.map_cons, thetaRun, thetaMutation_principalLift (hη k k.2),
      ih (matrixMutation_skew_of_mem hη k)]
    rfl

/-- A run keeps the coordinates of a tropical point at the indices that are not mutated. -/
theorem tropicalARun_apply_of_notMem (ks : List J) :
    ∀ (η : Matrix J J ℤ) (n : J → ℤ) {j : J}, j ∉ ks → tropicalARun η ks n j = n j := by
  induction ks with
  | nil => exact fun _ _ _ _ => rfl
  | cons k ks ih =>
    intro η n j hj
    rw [List.mem_cons, not_or] at hj
    rw [tropicalARun, ih _ _ hj.2, tropicalAMutation, Function.update_of_ne hj.1]

omit [DecidableEq J] in
/-- The monomial of a lift is the monomial in the Poisson coordinates. -/
theorem prod_zpow_principalLift {F : Type*} [Field F] (η : Matrix J J ℤ) {z : J ⊕ J → F}
    (hz : ∀ s, z s ≠ 0) (n : J → ℤ) :
    ∏ s, z s ^ principalLift η n s = ∏ i, xLift η z i ^ n i := by
  simp only [principalLift, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, xLift, mul_zpow,
    Finset.prod_mul_distrib, ← Finset.prod_zpow, ← _root_.zpow_mul]
  rw [mul_comm, Finset.prod_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => (prod_zpow_eq (hz _) _ _).symm

attribute [local instance 2000] OreLocalization.instAlgebra Field.toCommRing

omit [DecidableEq J] in
/-- The embedding of the rational functions is linear. -/
theorem principalChart_smul (η : Matrix J J ℤ) (q : ℚ) (f : FractionRing (MvPolynomial J ℚ)) :
    principalChart ℚ η (q • f) = q • principalChart ℚ η f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes]

/-- **Laurent polynomials in the Poisson coordinates of a seed go to those in its lifts.** -/
theorem monomialSum_mapDomain_principalLift (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (ks : List ex)
    (c : (J → ℤ) →₀ ℚ) :
    monomialSum (principalARun η (ks.map Subtype.val) fun s =>
          algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
        (c.mapDomain (principalLift ((ks.map Subtype.val).foldl (matrixMutation id) η))) =
      principalChart ℚ η (c.sum fun a q => q • ∏ i, xMutationRun η (ks.map Subtype.val) (fun i =>
          algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X i)) i ^ a i) := by
  rw [monomialSum, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    map_finsuppSum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [principalChart_smul, map_prod, Function.comp_apply,
    prod_zpow_principalLift _ (coordinates_principalARun_X ℚ hη ks).1.ne_zero]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, principalChart_xMutationRun ℚ hη ks i]

/-- **A theta function in the Poisson coordinates is one function in every seed.** -/
theorem principalChart_sum_xThetaPoly (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) (ks : List ex) (n : J → ℤ) :
    principalChart ℚ η ((xThetaPoly ((ks.map Subtype.val).foldl (matrixMutation id) η) ex
        (tropicalARun η (ks.map Subtype.val) n)).sum fun a q =>
          q • ∏ i, xMutationRun η (ks.map Subtype.val) (fun i =>
            algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X i)) i ^ a i) =
      thetaElement η ex (fun s =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
          (principalLift η n) := by
  have hfin' := hasFiniteThetas_foldl hη ks hfin
  have hz := coordinates_principalARun_X ℚ hη ([] : List ex)
  rw [← monomialSum_mapDomain_principalLift hη ks, mapDomain_xThetaPoly hfin',
    monomialSum_thetaPoly hfin', ← thetaRun_principalLift ks hη]
  exact (thetaElement_run ks hη hfin hz.1 hz.2 _).symm

/-- The expansion on `A_prin` of a function with a Laurent polynomial supported in a set of labels
that degrees do not leave has only lifts of these labels. -/
theorem principalChart_mem_span_thetaElement (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hdt : HasClusterDTTransformation (η.submatrix (Subtype.val : ex → J) Subtype.val))
    {W : Set (J → ℤ)} (hW : ∀ (ν : exIndices ex →₀ ℕ) n, n + degreeCoord ν ∈ W ↔ n ∈ W)
    {c : (J → ℤ) →₀ ℚ} (hcW : ↑c.support ⊆ W)
    (hc : (c.sum fun a q => q • ∏ i,
      algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X i) ^ a i) ∈
        frozenXUpperAlgebra η ex ℚ) :
    principalChart ℚ η (c.sum fun a q => q • ∏ i,
        algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X i) ^ a i) ∈
      Submodule.span ℚ ((fun n => thetaElement η ex (fun s =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
          (principalLift η n)) '' W) := by
  have hfin := hasFiniteThetas_of_dt hη hdt
  obtain ⟨b, hb⟩ := exists_basis_frozenAPrinUpperAlgebra hη hdt
  set z₀ : J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) ℚ) :=
    fun s => algebraMap (MvPolynomial (J ⊕ J) ℚ) _ (X s)
  set w : ↥(frozenAPrinUpperAlgebra η ex ℚ) :=
    ⟨_, (principalChart_mem_frozenAPrinUpperAlgebra_iff hη).2 hc⟩
  have hα : Finsupp.linearCombination ℚ (thetaElement η ex z₀) (b.repr w) = w.1 := by
    rw [← (funext hb : (frozenAPrinUpperAlgebra η ex ℚ).val.toLinearMap ∘ ⇑b =
        thetaElement η ex z₀), ← Finsupp.apply_linearCombination, b.linearCombination_repr]
    rfl
  have hP : thetaCombination η ex (b.repr w) = c.mapDomain (principalLift η) :=
    (linearIndependent_prod_zpow (coordinates_principalARun_X ℚ hη ([] : List ex)).1)
      (show monomialSum z₀ _ = monomialSum z₀ _ by
        rw [monomialSum_thetaCombination hfin, hα]
        exact (monomialSum_mapDomain_principalLift hη [] c).symm)
  rw [show principalChart ℚ η _ = w.1 from rfl, ← hα, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ ?_
  obtain ⟨n, hn, rfl⟩ : q ∈ principalLift η '' W := by
    refine mem_lift_image_of_thetaCombination hη hfin hW (fun r hr => ?_)
      (Finsupp.mem_support_iff.1 hq)
    classical
    rw [hP] at hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hr))
    exact ⟨a, hcW ha, rfl⟩
  exact Submodule.subset_span ⟨n, hn, rfl⟩

/-- Functions whose images on `A_prin` are the theta functions of distinct lifts, and whose span
contains the algebra, are a basis of it. -/
theorem exists_basis_of_chart (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    {κ : Type*} {L : Type*} [Field L] [Algebra ℚ L] {A : Subalgebra ℚ L}
    (φ : L →ₗ[ℚ] FractionRing (MvPolynomial (J ⊕ J) ℚ)) (hφ : Function.Injective φ)
    {lab : κ → J → ℤ} (hlab : Function.Injective lab) (e : κ → L)
    (he : ∀ i, φ (e i) = thetaElement η ex (fun s =>
      algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
        (principalLift η (lab i)))
    (hmem : ∀ i, e i ∈ A)
    (hspan : ∀ f ∈ A, φ f ∈ Submodule.span ℚ (Set.range fun i => thetaElement η ex (fun s =>
      algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
        (principalLift η (lab i)))) :
    ∃ b : Module.Basis κ ℚ ↥A, ∀ i, (b i : L) = e i := by
  let v : κ → ↥A := fun i => ⟨e i, hmem i⟩
  let ψ := φ ∘ₗ A.val.toLinearMap
  have hψv : ψ ∘ v = fun i => thetaElement η ex (fun s =>
      algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
        (principalLift η (lab i)) := funext he
  have hli : LinearIndependent ℚ v := LinearIndependent.of_comp ψ (hψv ▸
    (linearIndependent_thetaElement hη hfin (linearIndependent_prod_zpow
      (coordinates_principalARun_X ℚ hη ([] : List ex)).1)).comp _
        ((principalLift_injective η).comp hlab))
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range v) := fun f _ =>
    (Submodule.apply_mem_span_image_iff_mem_span (f := ψ)
      (hφ.comp Subtype.val_injective)).1 <| by
      rw [← Set.range_comp, hψv]
      exact hspan f f.2
  exact ⟨Module.Basis.mk hli htop, fun i => by rw [Module.Basis.mk_apply]⟩

/-- **The basis of the functions on the cluster Poisson variety of the whole seed.**  With a
Donaldson–Thomas transformation of the exchangeable block the theta functions of the lifts form a
basis, written in every seed with the label moved by the tropical run. -/
theorem exists_basis_frozenXUpperAlgebra (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hdt : HasClusterDTTransformation (η.submatrix (Subtype.val : ex → J) Subtype.val)) :
    ∃ bX : Module.Basis (J → ℤ) ℚ ↥(frozenXUpperAlgebra η ex ℚ),
      ∀ (ks : List ex) (n : J → ℤ), (bX n : FractionRing (MvPolynomial J ℚ)) =
        (xThetaPoly ((ks.map Subtype.val).foldl (matrixMutation id) η) ex
          (tropicalARun η (ks.map Subtype.val) n)).sum fun a q =>
            q • ∏ i, xMutationRun η (ks.map Subtype.val) (fun i =>
              algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X i)) i ^ a i := by
  have hfin := hasFiniteThetas_of_dt hη hdt
  set x₀ : J → FractionRing (MvPolynomial J ℚ) := fun i => algebraMap (MvPolynomial J ℚ) _ (X i)
  set e : (J → ℤ) → FractionRing (MvPolynomial J ℚ) :=
    fun n => (xThetaPoly η ex n).sum fun a q => q • ∏ i, x₀ i ^ a i
  have he := principalChart_sum_xThetaPoly hη hfin ([] : List ex)
  have hspan : ∀ f ∈ frozenXUpperAlgebra η ex ℚ,
      principalChart ℚ η f ∈ Submodule.span ℚ (Set.range fun n => thetaElement η ex (fun s =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
          (principalLift η n)) := fun f hf => by
    have hf0 : f ∈ Algebra.adjoin ℚ (Set.range x₀ ∪ Set.range fun i => (x₀ i)⁻¹) :=
      Algebra.mem_iInf.1 hf []
    rw [← Subalgebra.mem_toSubmodule, adjoin_toSubmodule_eq_span_prod_zpow
      (isTranscendenceBasis_algebraMap_X J ℚ).1.ne_zero,
      Finsupp.mem_span_range_iff_exists_finsupp] at hf0
    obtain ⟨c, rfl⟩ := hf0
    have h := principalChart_mem_span_thetaElement hη hdt (W := Set.univ) (fun _ _ => Iff.rfl)
      (Set.subset_univ _) hf
    rwa [Set.image_univ] at h
  obtain ⟨bX, hbX⟩ := exists_basis_of_chart hη hfin (A := frozenXUpperAlgebra η ex ℚ)
    (principalChart ℚ η).toLinearMap (principalChart_injective ℚ η) (lab := id)
    Function.injective_id e he
    (fun n => (principalChart_mem_frozenAPrinUpperAlgebra_iff hη).1
      ((he n).symm ▸ thetaElement_mem_frozenAPrinUpperAlgebra hη hfin (principalLift η n))) hspan
  refine ⟨bX, fun ks n => principalChart_injective ℚ η ?_⟩
  rw [hbX, principalChart_sum_xThetaPoly hη hfin ks n]
  exact he n

section Block

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] in
/-- The variables of the block among those of the seed. -/
theorem algebraicIndependent_block (k : Type*) [Field k] {e : κ → J}
    (he : Function.Injective e) :
    AlgebraicIndependent k fun i =>
      algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) (X (e i)) :=
  (isTranscendenceBasis_algebraMap_X J k).1.comp e he

/-- The embedding of the rational functions in the coordinates of the block. -/
def blockChart {e : κ → J} (he : Function.Injective e) :
    FractionRing (MvPolynomial κ ℚ) →ₐ[ℚ] FractionRing (MvPolynomial J ℚ) :=
  IsFractionRing.liftAlgHom (g := aeval _)
    (algebraicIndependent_iff_injective_aeval.1 (algebraicIndependent_block ℚ he))

omit [Fintype J] [Fintype κ] in
/-- The embedding follows the runs of the block. -/
theorem blockChart_xMutationRun {e : κ → J} (he : Function.Injective e) (η : Matrix J J ℤ)
    (ks : List κ) (i : κ) :
    blockChart he (xMutationRun (η.submatrix e e) ks
        (fun j => algebraMap (MvPolynomial κ ℚ) _ (X j)) i) =
      xMutationRun η (ks.map e)
        (fun j => algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X j)) (e i) := by
  rw [xMutationRun_comp he]
  refine (map_xMutationRun (blockChart he).toRingHom ks (η.submatrix e e) _ i).trans ?_
  refine congrArg (fun x => xMutationRun (η.submatrix e e) ks x i) (funext fun j => ?_)
  change blockChart he _ = _
  rw [blockChart, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact aeval_X _ j

omit [DecidableEq J] [DecidableEq κ] in
/-- A monomial with no frozen exponent is one in the variables of the block. -/
theorem prod_zpow_eq_prod_block {K : Type*} [Field K] {e : κ → J} (he : Function.Injective e)
    (hex : ∀ j, j ∈ ex ↔ ∃ i, e i = j) (x : J → K) {a : J → ℤ}
    (ha : ∀ j, j ∉ ex → a j = 0) :
    ∏ j, x j ^ a j = ∏ i, x (e i) ^ a (e i) := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)) fun j _ hj => by
      rw [ha j fun h => hj (by simpa using (hex j).1 h), zpow_zero]]
  exact Finset.prod_map _ _ _

omit [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] in
/-- A run of the block is one of exchangeable indices. -/
theorem exists_map_val_eq {e : κ → J} (hex : ∀ j, j ∈ ex ↔ ∃ i, e i = j) (ks : List κ) :
    ∃ ks' : List ex, ks'.map Subtype.val = ks.map e :=
  ⟨ks.map fun i => ⟨e i, (hex _).2 ⟨i, rfl⟩⟩, by simp [Function.comp_def]⟩

/-- A Laurent polynomial with no frozen exponent in the coordinates of the block, in those of the
seed. -/
theorem blockChart_sum_smul_prod_zpow {e : κ → J} (he : Function.Injective e)
    (hex : ∀ j, j ∈ ex ↔ ∃ i, e i = j) (η : Matrix J J ℤ) (ks : List κ) {c : (J → ℤ) →₀ ℚ}
    (hc : ∀ a ∈ c.support, ∀ j, j ∉ ex → a j = 0) :
    blockChart he (c.sum fun a q => q • ∏ i, xMutationRun (η.submatrix e e) ks
        (fun i => algebraMap (MvPolynomial κ ℚ) _ (X i)) i ^ a (e i)) =
      c.sum fun a q => q • ∏ j, xMutationRun η (ks.map e)
        (fun j => algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X j)) j ^
          a j := by
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes, map_prod,
    prod_zpow_eq_prod_block he hex _ (hc a ha)]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, blockChart_xMutationRun he]

omit [Fintype J] [Fintype κ] in
/-- A regular function of the block is one of the whole seed. -/
theorem blockChart_mem_frozenXUpperAlgebra {e : κ → J} (he : Function.Injective e)
    (hex : ∀ j, j ∈ ex ↔ ∃ i, e i = j) {f : FractionRing (MvPolynomial κ ℚ)}
    (hf : f ∈ xUpperAlgebra (η.submatrix e e) ℚ) :
    blockChart he f ∈ frozenXUpperAlgebra η ex ℚ := Algebra.mem_iInf.2 fun ls => by
  obtain ⟨ks, hks⟩ : ∃ ks : List κ, ks.map e = ls.map Subtype.val :=
    ⟨ls.map fun j : ex => ((hex j.1).1 j.2).choose, by
      rw [List.map_map]
      exact List.map_congr_left fun j _ => ((hex j.1).1 j.2).choose_spec⟩
  have h : blockChart he f ∈ (Algebra.adjoin ℚ _).map (blockChart he) :=
    ⟨f, Algebra.mem_iInf.1 hf ks, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine (Algebra.adjoin_le ?_) h
  rintro _ ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
  · rw [blockChart_xMutationRun he, hks]
    exact Algebra.subset_adjoin (Or.inl ⟨e i, rfl⟩)
  · rw [map_inv₀, blockChart_xMutationRun he, hks]
    exact Algebra.subset_adjoin (Or.inr ⟨e i, rfl⟩)

/-- **A theta function with no frozen label is one function in the coordinates of the block of
every seed.** -/
theorem principalChart_blockChart_sum_xThetaPoly (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {e : κ → J} (he : Function.Injective e)
    (hex : ∀ j, j ∈ ex ↔ ∃ i, e i = j) (ks : List κ) {n : J → ℤ}
    (hn : ∀ j, j ∉ ex → n j = 0) :
    principalChart ℚ η (blockChart he ((xThetaPoly ((ks.map e).foldl (matrixMutation id) η) ex
        (tropicalARun η (ks.map e) n)).sum fun a q =>
          q • ∏ i, xMutationRun (η.submatrix e e) ks (fun i =>
            algebraMap (MvPolynomial κ ℚ) _ (X i)) i ^ a (e i))) =
      thetaElement η ex (fun s =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
          (principalLift η n) := by
  obtain ⟨ks', hks⟩ := exists_map_val_eq hex ks
  have hfin' := hasFiniteThetas_foldl hη ks' hfin
  rw [hks] at hfin'
  have hsupp : ∀ j, j ∉ ex → tropicalARun η (ks.map e) n j = 0 := fun j hj => by
    rw [tropicalARun_apply_of_notMem _ η n fun h => hj ?_, hn j hj]
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact (hex _).2 ⟨i, rfl⟩
  rw [blockChart_sum_smul_prod_zpow he hex η ks fun a ha j hj =>
    apply_eq_zero_of_xThetaPoly_ne_zero hfin' hsupp (Finsupp.mem_support_iff.1 ha) hj, ← hks]
  exact principalChart_sum_xThetaPoly hη hfin ks' n

/-- **The basis of the functions on the cluster Poisson variety of the block.**  The members of
the basis of the whole seed whose labels vanish at the frozen indices are, seed by seed, theta
functions in the coordinates of the block, and form a basis there. -/
theorem exists_basis_xUpperAlgebra_block (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hdt : HasClusterDTTransformation (η.submatrix (Subtype.val : ex → J) Subtype.val))
    {e : κ → J} (he : Function.Injective e) (hex : ∀ j, j ∈ ex ↔ ∃ i, e i = j) :
    ∃ bI : Module.Basis (κ → ℤ) ℚ ↥(xUpperAlgebra (η.submatrix e e) ℚ),
      ∀ (ks : List κ) (n : J → ℤ), (∀ j, j ∉ ex → n j = 0) →
        (bI (n ∘ e) : FractionRing (MvPolynomial κ ℚ)) =
          (xThetaPoly ((ks.map e).foldl (matrixMutation id) η) ex
            (tropicalARun η (ks.map e) n)).sum fun a q =>
              q • ∏ i, xMutationRun (η.submatrix e e) ks (fun i =>
                algebraMap (MvPolynomial κ ℚ) (FractionRing (MvPolynomial κ ℚ)) (X i)) i ^
                  a (e i) := by
  have hfin := hasFiniteThetas_of_dt hη hdt
  set φ : FractionRing (MvPolynomial κ ℚ) →ₗ[ℚ] FractionRing (MvPolynomial (J ⊕ J) ℚ) :=
    (principalChart ℚ η).toLinearMap ∘ₗ (blockChart he).toLinearMap
  have hφ : Function.Injective φ :=
    (principalChart_injective ℚ η).comp (blockChart he).toRingHom.injective
  set x₀ : κ → FractionRing (MvPolynomial κ ℚ) := fun i => algebraMap (MvPolynomial κ ℚ) _ (X i)
  set lab : (κ → ℤ) → J → ℤ := fun l => Function.extend e l 0
  have hlabW : ∀ l, ∀ j, j ∉ ex → lab l j = 0 := fun l j hj =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj ((hex j).2 ⟨i, hi⟩)
  have hlab : ∀ n : J → ℤ, (∀ j, j ∉ ex → n j = 0) → lab (n ∘ e) = n := fun n hn =>
    funext fun j => by
      by_cases hj : j ∈ ex
      · obtain ⟨i, rfl⟩ := (hex j).1 hj
        exact he.extend_apply _ _ i
      · rw [hlabW _ j hj, hn j hj]
  have hlabi : Function.Injective lab := Function.extend_injective he _
  have hkey := fun ks l => principalChart_blockChart_sum_xThetaPoly hη hfin he hex ks (hlabW l)
  have hmem : ∀ l, (xThetaPoly η ex (lab l)).sum (fun a q => q • ∏ i, x₀ i ^ a (e i)) ∈
      xUpperAlgebra (η.submatrix e e) ℚ := fun l => by
    rw [xUpperAlgebra, Algebra.mem_iInf]
    intro ks
    refine Eq.subst (motive := (· ∈ _)) (hφ ((hkey ks l).trans (hkey [] l).symm)) ?_
    exact Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (prod_zpow_mem_adjoin
      (coordinates_xMutationRun ks _ (isTranscendenceBasis_algebraMap_X κ ℚ).1
        (adjoin_range_algebraMap_X κ ℚ)).1.ne_zero _) _
  have hspan : ∀ f ∈ xUpperAlgebra (η.submatrix e e) ℚ,
      φ f ∈ Submodule.span ℚ (Set.range fun l => thetaElement η ex (fun s =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s))
          (principalLift η (lab l))) := fun f hf => by
    have hmemX := blockChart_mem_frozenXUpperAlgebra he hex hf
    have hf0 : f ∈ Algebra.adjoin ℚ (Set.range x₀ ∪ Set.range fun i => (x₀ i)⁻¹) :=
      Algebra.mem_iInf.1 hf []
    rw [← Subalgebra.mem_toSubmodule, adjoin_toSubmodule_eq_span_prod_zpow
      (isTranscendenceBasis_algebraMap_X κ ℚ).1.ne_zero,
      Finsupp.mem_span_range_iff_exists_finsupp] at hf0
    obtain ⟨c, rfl⟩ := hf0
    classical
    have hsupp : ∀ a ∈ (c.mapDomain lab).support, ∀ j, j ∉ ex → a j = 0 := fun a ha => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
      exact hlabW l
    have hc : blockChart he (c.sum fun a q => q • ∏ i, x₀ i ^ a i) =
        (c.mapDomain lab).sum fun a q => q • ∏ j,
          algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X j) ^ a j := by
      refine Eq.trans ?_ (blockChart_sum_smul_prod_zpow he hex η [] hsupp)
      rw [Finsupp.sum_mapDomain_index_inj hlabi]
      simp only [lab, he.extend_apply]
      rfl
    change principalChart ℚ η (blockChart he _) ∈ _
    rw [hc] at hmemX ⊢
    refine Submodule.span_mono ?_ (principalChart_mem_span_thetaElement hη hdt
      add_degreeCoord_vanish_iff hsupp hmemX)
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n ∘ e, by simp only [hlab n hn]⟩
  obtain ⟨bI, hbI⟩ := exists_basis_of_chart hη hfin (A := xUpperAlgebra (η.submatrix e e) ℚ)
    φ hφ hlabi _ (hkey []) hmem hspan
  refine ⟨bI, fun ks n hn => hφ ?_⟩
  have h := principalChart_blockChart_sum_xThetaPoly hη hfin he hex ks hn
  rw [hbI, show φ _ = _ from h, hlab n hn]
  exact principalChart_blockChart_sum_xThetaPoly hη hfin he hex [] hn

end Block

end

end GarsideBaxter.DonaldsonThomas

import Canon.Cluster.LaurentClusterMonomial
import Canon.Cluster.Scattering.ClusterChamber
import Canon.GarsideBaxter.FrozenUpperAlgebras.Sanity
import Canon.FurtherTheorems.ThetaBases
import Canon.FurtherTheorems.ThetaBases.Witnesses.Degrees

/-!
# Tests for global monomials

For all skew-symmetrisable matrices the cluster monomials are those of the library, the global
monomials on `A_prin` are homogeneous with the right degree and restrict to cluster monomials on
`A`, and those on `X` pull back to global monomials on `A_prin` with the same g-vector.  For an
arrow from an exchangeable to a frozen index all cluster monomials and all global monomials on
`A_prin` are computed with their g-vectors, and some on `X`; type `B₂` gives values with
multipliers.
-/

noncomputable section

namespace FurtherTheorems.ThetaBasesSanity

open Cluster GarsideBaxter GarsideBaxter.DonaldsonThomas MvPolynomial ThetaBases
  ThetaBasesWitnesses Cluster.UpperAlgebraExamples

-- over `ℚ` too the field of fractions is an algebra as a localisation
attribute [local instance 2000] OreLocalization.instAlgebra

/-! ### Cluster monomials on `A` -/

section ClusterMonomials

variable {m : ℕ} {ex : Finset (Fin m)} {F : Type*} [Field F]

/-- The columns of the exchangeable indices in the transposed matrix. -/
def columns (ex : Finset (Fin m)) (ε : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) ex ℤ :=
  Matrix.of fun i j => ε j i

theorem mutationAt_columns (ε : Matrix (Fin m) (Fin m) ℤ) (k : ex) (x : Fin m → F) :
    SkewSymmetrizableSeed.mutationAt k x (columns ex ε) =
      (exchange ε k x, columns ex (matrixMutation id ε k)) := by
  refine Prod.ext rfl (Matrix.ext fun i j => ?_)
  simp only [SkewSymmetrizableSeed.mutationAt, matrixMutation, columns, Matrix.of_apply, id,
    Subtype.ext_iff]
  refine if_congr or_comm rfl ?_
  rw [mul_comm |ε k i|, mul_comm (ε k i), add_comm (_ * |ε k i|)]

/-- The seed reached by mutations, as a pair of a family and a matrix. -/
theorem labelledReachable_run (ks : List ex) : ∀ (ε : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → F),
    SkewSymmetrizableSeed.LabelledReachable (x, columns ex ε)
      (fun i => principalARun ε (ks.map Subtype.val) (Sum.elim x 1) (.inl i),
        columns ex ((ks.map Subtype.val).foldl (matrixMutation id) ε)) := by
  induction ks with
  | nil => exact fun ε x => Relation.ReflTransGen.refl
  | cons k ks ih =>
    intro ε x
    rw [List.map_cons]
    simp only [principalARun_cons, List.foldl_cons]
    exact Relation.ReflTransGen.head ⟨k, (mutationAt_columns ε k x).symm⟩ (ih _ _)

theorem exists_run_of_labelledReachable {S T : (Fin m → F) × Matrix (Fin m) ex ℤ}
    (h : SkewSymmetrizableSeed.LabelledReachable S T) :
    ∀ (ε : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → F), S = (x, columns ex ε) → ∃ ks : List ex,
      T.1 = fun i => principalARun ε (ks.map Subtype.val) (Sum.elim x 1) (.inl i) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun ε x h => ⟨[], by rw [h]; rfl⟩
  | head h _ ih =>
    rintro ε x rfl
    obtain ⟨k, rfl⟩ := h
    obtain ⟨ks, hks⟩ := ih _ _ (mutationAt_columns ε k x)
    exact ⟨k :: ks, by rw [hks, List.map_cons]; simp only [principalARun_cons]⟩

/-- **Link**: the cluster monomials, with any g-vector, are those of the library. -/
theorem exists_isClusterMonomial_iff {k : Type*} [Field k] (ε : Matrix (Fin m) (Fin m) ℤ)
    (f : FractionRing (MvPolynomial (Fin m) k)) :
    (∃ (ks : List ex) (q : Fin m → ℤ), IsClusterMonomial ε ks q f) ↔
      f ∈ SkewSymmetrizableSeed.laurentClusterMonomials
        (fun i => algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) (X i),
          (Matrix.of fun i j => ε j i : Matrix (Fin m) ex ℤ)) := by
  constructor
  · rintro ⟨ks, q, hq, h⟩
    exact ⟨_, labelledReachable_run ks ε _, _, hq, h⟩
  · rintro ⟨T, hT, a, ha, h⟩
    obtain ⟨ks, hks⟩ := exists_run_of_labelledReachable hT ε _ rfl
    obtain ⟨q, hq⟩ := exists_tropicalXRun_eq ε.transpose (ks.map Subtype.val) a
    change dualCoordinates ε ks q = a at hq
    refine ⟨ks, q, fun i hi => hq ▸ ha i hi, ?_⟩
    rw [hq, ← h, hks]

end ClusterMonomials

section OneIndex

variable {J : Type*} [DecidableEq J] [Fintype J]

/-- With one exchangeable index the cluster monomials are those of two seeds. -/
theorem isClusterMonomial_of_singleton_iff {ε : Matrix J J ℤ} {ex : Finset J} {k : J}
    (hex : ∀ j, j ∈ ex ↔ j = k) (hkk : ε k k = 0) {K : Type*} [Field K]
    {x : J → FractionRing (MvPolynomial J K)}
    (hx : x = fun j => algebraMap (MvPolynomial J K) _ (X j))
    (h : ∏ j, x j ^ (ε k j).toNat + ∏ j, x j ^ (-ε k j).toNat ≠ 0) (q : J → ℤ)
    (f : FractionRing (MvPolynomial J K)) :
    (∃ ks : List ex, IsClusterMonomial ε ks q f) ↔ (0 ≤ q k ∧ ∏ i, x i ^ q i = f) ∨
      (q k ≤ 0 ∧ ∏ i, exchange ε k x i ^ tropicalXMutation ε.transpose k q i = f) := by
  have hqk : tropicalXMutation ε.transpose k q k = -q k := if_pos rfl
  have hk := (hex k).2 rfl
  subst hx
  constructor
  · rintro ⟨ks, hq, rfl⟩
    have hq' := hq k hk
    rcases eq_or_eq_exchange (fun j hj => (hex j).1 hj) hkk h ε.transpose q ks with
      ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [dualCoordinates, e1, e2] at hq' ⊢
    · exact .inl ⟨hq', trivial⟩
    · rw [hqk] at hq'
      exact .inr ⟨by omega, trivial⟩
  · rintro (⟨hq, rfl⟩ | ⟨hq, rfl⟩)
    · exact ⟨[], fun i hi => (hex i).1 hi ▸ hq, rfl⟩
    · refine ⟨[⟨k, hk⟩], fun i hi => ?_, ?_⟩
      · obtain rfl := (hex i).1 hi
        change 0 ≤ tropicalXMutation ε.transpose i q i
        omega
      · simp only [List.map_cons, principalARun_cons]
        rfl

end OneIndex

/-! ### An arrow from an exchangeable to a frozen index -/

section Arrow

open GarsideBaxter.FrozenUpperAlgebrasSanity

/-- **Values**: all cluster monomials for the arrow from `0` to the frozen `1`, with their
g-vectors.  The cluster variable `(A 1 + 1) / A 0` has the g-vector `(-1, 0)`. -/
theorem isClusterMonomial_typeATwo_iff (q : Fin 2 → ℤ) (f : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    (∃ ks : List ({0} : Finset (Fin 2)), IsClusterMonomial typeATwo ks q f) ↔
      (0 ≤ q 0 ∧ coord ℚ 0 ^ q 0 * coord ℚ 1 ^ q 1 = f) ∨
        (q 0 ≤ 0 ∧ ((coord ℚ 1 + 1) / coord ℚ 0) ^ (-q 0) * coord ℚ 1 ^ q 1 = f) := by
  have hsum : ∏ j, coord ℚ j ^ (typeATwo 0 j).toNat + ∏ j, coord ℚ j ^ (-typeATwo 0 j).toNat =
      coord ℚ (1 : Fin 2) + 1 := by
    simp [Fin.prod_univ_two, typeATwo]
  rw [isClusterMonomial_of_singleton_iff (k := 0) (x := coord ℚ) (by simp) (by decide)
    rfl (by rw [hsum]; exact coord_add_one_ne_zero 1), Fin.prod_univ_two, Fin.prod_univ_two]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  have h1 : tropicalXMutation typeATwo.transpose 0 q 1 = q 1 := by
    simp [tropicalXMutation, typeATwo, h]
  rw [h1, exchange, hsum]
  rfl

/-- The inverse of the exchangeable variable is no cluster monomial. -/
theorem not_isClusterMonomial_inv (q : Fin 2 → ℤ) (ks : List ({0} : Finset (Fin 2))) :
    ¬ IsClusterMonomial typeATwo ks q (coord ℚ (0 : Fin 2))⁻¹ := by
  intro h
  set c : Fin 2 → Polynomial ℚ := ![Polynomial.X, -1 + Polynomial.X] with hc
  let S : Set (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
    {coord ℚ 0, (coord ℚ 1 + 1) / coord ℚ 0, coord ℚ 1, (coord ℚ 1)⁻¹}
  have h0 : coord ℚ (0 : Fin 2) ≠ 0 := coord_ne_zero 0
  have h1 : coord ℚ (1 : Fin 2) ≠ 0 := coord_ne_zero 1
  have hpow : ∀ b : ℤ, coord ℚ (1 : Fin 2) ^ b ∈ Algebra.adjoin ℚ S := by
    rintro (b | b)
    · simpa using pow_mem (Algebra.subset_adjoin (show coord ℚ 1 ∈ S by simp [S])) b
    · simpa [← inv_pow] using pow_mem (Algebra.subset_adjoin
        (show (coord ℚ 1)⁻¹ ∈ S by simp [S])) (b + 1)
  have hnat : ∀ {y : FractionRing (MvPolynomial (Fin 2) ℚ)} {a : ℤ}, y ∈ S → 0 ≤ a →
      y ^ a ∈ Algebra.adjoin ℚ S := fun {y a} hy ha => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    simpa using pow_mem (Algebra.subset_adjoin hy) n
  refine not_isFiniteAlong_inv (c := c) (i := 0) rfl (isFiniteAlong_of_mem_adjoin (S := S) ?_ ?_)
  · rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨X 0, 1, 0, 1, Polynomial.X, by simp, by simp, by simp, by simp [hc]⟩
    · refine ⟨X 1 + 1, X 0, 1, 1, 1, ?_, by simp, by simp [hc], by simp [hc]⟩
      rw [map_add, map_one, div_mul_cancel₀ _ h0]
    · exact ⟨X 1, 1, 0, 1, -1 + Polynomial.X, by simp, by simp, by simp, by simp [hc]⟩
    · refine ⟨1, X 1, 0, -1 + Polynomial.X, 1, ?_, by simp, by simp [hc], by simp⟩
      rw [map_one, inv_mul_cancel₀ h1]
  · rcases (isClusterMonomial_typeATwo_iff q _).1 ⟨ks, h⟩ with ⟨hq, e⟩ | ⟨hq, e⟩ <;> rw [← e]
    · exact mul_mem (hnat (by simp [S]) hq) (hpow _)
    · exact mul_mem (hnat (by simp [S]) (by omega)) (hpow _)

/-- The inverse of the frozen variable is a cluster monomial. -/
theorem isClusterMonomial_frozen_inv :
    IsClusterMonomial typeATwo ([] : List ({0} : Finset (Fin 2))) ![0, -1]
      (coord ℚ (1 : Fin 2))⁻¹ := by
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hi
    exact le_rfl
  · rw [Fin.prod_univ_two]
    simp [dualCoordinates, tropicalXRun, principalARun]

/-- With multipliers the g-vector of `(A 1 ^ 2 + 1) / A 0` is `(-1, 2)`. -/
theorem isClusterMonomial_typeBTwo :
    IsClusterMonomial typeBTwo [(⟨0, by decide⟩ : ({0} : Finset (Fin 2)))] ![-1, 2]
      ((coord ℚ 1 ^ 2 + 1) / coord ℚ (0 : Fin 2)) := by
  have h : dualCoordinates typeBTwo [(⟨0, by decide⟩ : ({0} : Finset (Fin 2)))] ![-1, 2] =
    ![1, 0] := by decide
  refine ⟨by rw [h]; decide, ?_⟩
  rw [h, Fin.prod_univ_two]
  simp [principalARun, principalAMutation, typeBTwo, div_eq_inv_mul, add_comm]

end Arrow

/-! ### Global monomials on `A_prin` -/

section Principal

variable {J : Type*} [DecidableEq J] [Fintype J] {ε : Matrix J J ℤ} {ex : Finset J}

/-- **Link**: the walls of the scattering diagram with principal coefficients have the rows of the
matrix of `A_prin` as exponents. -/
theorem principalCoefficientMatrix_eq_row (ε : Matrix J J ℤ) (ex : Finset J) (d : J → ℕ+)
    (i : J ⊕ J) (j : (ex.map Function.Embedding.inl : Finset (J ⊕ J))) :
    principalCoefficientMatrix (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d i j =
      dualBasisPoint (Sum.elim d d) (Matrix.fromBlocks ε 1 (-1) 0 (j : J ⊕ J)) i := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hj
  rcases i with i | i <;>
    simp [principalCoefficientMatrix, dualBasisPoint, multiplierLcm_sumElim_self, Matrix.one_apply,
      eq_comm]

/-- **Link**: a global monomial on `A_prin` with the g-vector `(m, n)` is homogeneous of degree
`m - p*(n)` for the grading with principal coefficients, and its restriction to the part `A`, where
the coefficients are `1`, is a cluster monomial with the g-vector `m`. -/
theorem exists_restriction {D : J → ℤ} (hD : ∀ i, 0 < D i)
    (hε : ∀ i ∈ ex, ∀ j, D i * ε i j = -(D j * ε j i)) {q : J ⊕ J → ℤ}
    {f : FractionRing (MvPolynomial (J ⊕ J) ℚ)} (h : IsPrincipalClusterMonomial ε ex q f) :
    ∃ (ks : List ex) (f₀ : FractionRing (MvPolynomial J ℚ)),
      IsClusterMonomial ε ks (q ∘ Sum.inl) f₀ ∧
        HasDegreeAndRestriction ε f (q ∘ Sum.inl - Matrix.vecMul (q ∘ Sum.inr) ε) f₀ := by
  obtain ⟨ks, hq, rfl⟩ := h
  have hex : ∀ e : (ex.map Function.Embedding.inl : Finset (J ⊕ J)), ∃ i : ex, .inl i.1 = e.1 :=
    fun e => by
      obtain ⟨i, hi, h⟩ := Finset.mem_map.1 e.2
      exact ⟨⟨i, hi⟩, h⟩
  choose g hg using hex
  have hks : ks.map Subtype.val = ((ks.map g).map Subtype.val).map Sum.inl := by
    simp [hg, Function.comp_def]
  have hdual : ∀ i, dualCoordinates (Matrix.fromBlocks ε 1 (-1) 0) ks q (.inl i) =
      dualCoordinates ε (ks.map g) (q ∘ Sum.inl) i := fun i => by
    rw [dualCoordinates, hks, tropicalXRun_comp Sum.inl_injective]
    rfl
  have key := hasDegreeAndRestriction_fromBlocks hD hε ks q
  have hval := congrFun (principalARun_sumElim_one ((ks.map g).map Subtype.val)
    (Matrix.fromBlocks ε 1 (-1) 0 : Matrix (J ⊕ J) (J ⊕ J) ℤ) fun j =>
      algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) (X j))
  rw [← hks] at hval
  refine ⟨ks.map g, _, ⟨fun i hi => ?_, rfl⟩, ?_⟩
  · rw [← hdual]
    exact hq _ (Finset.mem_map_of_mem Function.Embedding.inl hi)
  · refine Eq.mp (congrArg (HasDegreeAndRestriction ε _ _) ?_) key
    rw [Fintype.prod_sum_type]
    simp only [hval, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, one_zpow, Finset.prod_const_one,
      mul_one]
    exact Finset.prod_congr rfl fun i _ => congrArg _ (hdual i)

end Principal

section PrincipalArrow

open GarsideBaxter.FrozenUpperAlgebrasSanity

/-- **Values**: all global monomials on `A_prin` for this arrow, with their g-vectors.  The cluster
variable `(t 0 * A 1 + 1) / A 0` has the g-vector `(-1, 0)`. -/
theorem isPrincipalClusterMonomial_typeATwo_iff (q : Fin 2 ⊕ Fin 2 → ℤ)
    (f : FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) :
    let A : Fin 2 → FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) := fun i => coord ℚ (Sum.inl i)
    let t : Fin 2 → FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) := fun i => coord ℚ (Sum.inr i)
    IsPrincipalClusterMonomial typeATwo {0} q f ↔
      (0 ≤ q (.inl 0) ∧
        A 0 ^ q (.inl 0) * A 1 ^ q (.inl 1) * (t 0 ^ q (.inr 0) * t 1 ^ q (.inr 1)) = f) ∨
      (q (.inl 0) ≤ 0 ∧ ((t 0 * A 1 + 1) / A 0) ^ (-q (.inl 0)) * A 1 ^ q (.inl 1) *
        (t 0 ^ q (.inr 0) * t 1 ^ q (.inr 1)) = f) := by
  intro A t
  set M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.fromBlocks typeATwo 1 (-1) 0 with hM
  have hsum : ∏ j, coord ℚ j ^ (M (.inl 0) j).toNat + ∏ j, coord ℚ j ^ (-M (.inl 0) j).toNat =
      t 0 * A 1 + 1 := by
    simp [hM, typeATwo, mul_comm, A, t]
  have hne : t 0 * A 1 + 1 ≠ 0 := by
    rw [show t 0 * A 1 + 1 =
      algebraMap (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) _ (X (.inr 0) * X (.inl 1) + 1) by
        rw [map_add, map_one, map_mul]]
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun e => ?_
    simpa using congrArg constantCoeff e
  rw [IsPrincipalClusterMonomial, isClusterMonomial_of_singleton_iff (k := .inl 0) (x := coord ℚ)
    (by simp) (by decide) rfl (by rw [hsum]; exact hne)]
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  have h1 : ∀ i, i ≠ .inl 0 → tropicalXMutation M.transpose (.inl 0) q i = q i := by
    intro i hi
    rw [tropicalXMutation_eq _ _ _ hi (.inr rfl) (by simpa using h)]
    rcases i with i | i <;> fin_cases i <;> simp_all [typeATwo]
  rw [h1 (.inl 1) (by decide), h1 (.inr 0) (by decide), h1 (.inr 1) (by decide), exchange, hsum]
  rfl

/-- With multipliers the g-vector of `(A 1 ^ 2 + t 0) / A 0` is `(-1, 2; 0, 0)`. -/
theorem isPrincipalClusterMonomial_typeBTwo :
    IsPrincipalClusterMonomial typeBTwo {0} (Sum.elim ![-1, 2] ![0, 0])
      ((coord ℚ (.inl 1) ^ 2 + coord ℚ (.inr 0)) / coord ℚ (.inl 0 : Fin 2 ⊕ Fin 2)) := by
  have h : dualCoordinates (Matrix.fromBlocks typeBTwo 1 (-1) 0)
      [(⟨.inl 0, by decide⟩ : (Finset.map Function.Embedding.inl {0} : Finset (Fin 2 ⊕ Fin 2)))]
      (Sum.elim ![-1, 2] ![0, 0]) = Pi.single (.inl 0) 1 := by
    decide
  refine ⟨[⟨.inl 0, by decide⟩], fun i _ => ?_, ?_⟩
  · rw [h, Pi.single_apply]
    split_ifs <;> norm_num
  · rw [h, Finset.prod_eq_single (.inl 0)
      (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])
      (fun hi => absurd (Finset.mem_univ _) hi), Pi.single_eq_same, zpow_one]
    simp [principalARun, principalAMutation, typeBTwo, div_eq_inv_mul, add_comm]

/-- **Link**: for this arrow the global monomials on `A_prin` are regular functions on `A_prin`. -/
theorem mem_of_isPrincipalClusterMonomial {q : Fin 2 ⊕ Fin 2 → ℤ}
    {f : FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)}
    (h : IsPrincipalClusterMonomial typeATwo {0} q f) :
    f ∈ GarsideBaxter.frozenAPrinUpperAlgebra typeATwo {0} ℚ := by
  obtain ⟨h0, -, -, -, h1⟩ := frozenAPrin_members
  have hz : ∀ {y : FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)},
      y ∈ GarsideBaxter.frozenAPrinUpperAlgebra typeATwo {0} ℚ ∧
        y⁻¹ ∈ GarsideBaxter.frozenAPrinUpperAlgebra typeATwo {0} ℚ → ∀ b : ℤ,
      y ^ b ∈ GarsideBaxter.frozenAPrinUpperAlgebra typeATwo {0} ℚ := by
    rintro y ⟨hy, hy'⟩ (b | b)
    · simpa using pow_mem hy b
    · simpa [← inv_pow] using pow_mem hy' (b + 1)
  have hn : ∀ {y : FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)} {a : ℤ},
      y ∈ GarsideBaxter.frozenAPrinUpperAlgebra typeATwo {0} ℚ → 0 ≤ a →
        y ^ a ∈ GarsideBaxter.frozenAPrinUpperAlgebra typeATwo {0} ℚ := fun {y a} hy ha => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    simpa using pow_mem hy n
  have hA := hz (frozen_variable_mem typeATwo ℚ (show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by simp))
  have ht := fun i => hz (coefficient_mem typeATwo ℚ {0} i)
  rcases (isPrincipalClusterMonomial_typeATwo_iff q f).1 h with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
  · exact mul_mem (mul_mem (hn h0 hq) (hA _)) (mul_mem (ht 0 _) (ht 1 _))
  · exact mul_mem (mul_mem (hn h1 (by omega)) (hA _)) (mul_mem (ht 0 _) (ht 1 _))

/-- The inverse of the exchangeable variable is no global monomial on `A_prin`. -/
theorem not_isPrincipalClusterMonomial_inv (q : Fin 2 ⊕ Fin 2 → ℤ) :
    ¬ IsPrincipalClusterMonomial typeATwo {0} q (coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2))⁻¹ :=
  fun h => inv_exchangeable_notMem_frozenAPrin (mem_of_isPrincipalClusterMonomial h)

end PrincipalArrow

/-! ### Global monomials on `X` -/

section Poisson

variable {J : Type*} [DecidableEq J] [Fintype J] {ε : Matrix J J ℤ} {ex : Finset J}

/-- **Link**: the g-vector of a global monomial on `X` is a point of the image of the tropical
points of the dual of `X` in those of the dual of `A_prin`. -/
theorem exists_xTropicalPoint_eq {k : Type*} [Field k] (s : CoordinateSeed J) (d : J → ℕ+)
    (hd : ∀ i, s.d i = (d i : ℕ)) (ε : Matrix J J ℤ)
    (hε : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (ε i j : ℚ) = s.ε i j) {ex : Finset J}
    {q : J ⊕ J → ℤ} {f : FractionRing (MvPolynomial J k)} (h : IsXGlobalMonomial ε ex q f) :
    ∃ n, dualBasisPoint (Sum.elim d d) q =
      xTropicalPoint s d hd ε.transpose (fun i j hij => hε j i hij.symm) n := by
  obtain ⟨-, n, -, rfl, -⟩ := h
  exact ⟨-n, by simp [xTropicalPoint, Matrix.mulVec_neg, Matrix.mulVec_transpose]⟩

/-- **Link**: the pullback to `A_prin` of a global monomial on `X` is a global monomial with the
same g-vector. -/
theorem isPrincipalClusterMonomial_principalChart {D : J → ℤ} (hD : ∀ i, 0 < D i)
    (hε : ∀ i ∈ ex, ∀ j, D i * ε i j = -(D j * ε j i)) {q : J ⊕ J → ℤ}
    {f : FractionRing (MvPolynomial J ℚ)} (h : IsXGlobalMonomial ε ex q f) :
    IsPrincipalClusterMonomial ε ex q (principalChart ℚ ε f) := by
  obtain ⟨hf, n, ks, rfl, rfl⟩ := h
  set M : Matrix (J ⊕ J) (J ⊕ J) ℤ := Matrix.fromBlocks ε 1 (-1) 0 with hM
  set x : J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) ℚ) := fun t =>
    algebraMap (MvPolynomial (J ⊕ J) ℚ) _ (X t) with hx
  let ls : List (ex.map Function.Embedding.inl : Finset (J ⊕ J)) :=
    ks.map fun i : ex => ⟨.inl i.1, Finset.mem_map_of_mem Function.Embedding.inl i.2⟩
  have hls : ls.map Subtype.val = (ks.map Subtype.val).map Sum.inl := by
    simp [ls, Function.comp_def]
  obtain ⟨P, hP, hxP⟩ : ∃ P, FockGoncharov.IsPositivePart P ∧ ∀ t, x t ∈ P :=
    ⟨_, isPositivePart_fractionRing ℚ (J ⊕ J), fun t =>
      ⟨X t, 1, ⟨1, 1, one_pos, one_pos, by simp, by simp⟩, by simp [hx]⟩⟩
  have hz : ∀ t, (Sum.elim x 1 : (J ⊕ J) ⊕ (J ⊕ J) → _) t ∈ P := by
    rintro (t | t)
    exacts [hxP t, hP.one_mem]
  have hne := fun t => hP.ne_zero (principalARun_mem hP (ls.map Subtype.val) M hz t)
  have key := xMutationRun_xLift (D := Sum.elim D D) (by simp [hD]) hP ls (M := M)
    (symmetrizable_fromBlocks hε) hz (Sum.elim n 0)
  have hsub : M.submatrix Sum.inl Sum.inl = ε := by
    ext i j
    simp [hM]
  have hq : (Sum.elim (Matrix.vecMul n ε) n : J ⊕ J → ℤ) = M.transpose.mulVec (Sum.elim n 0) := by
    funext t
    rcases t with i | i <;>
      simp [hM, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]
  have hdual : ∀ t, dualCoordinates M ls (Sum.elim (Matrix.vecMul n ε) n) t =
      ∑ i, (ls.map Subtype.val).foldl (matrixMutation id) M (.inl i) t *
        tropicalARun ε.transpose (ks.map Subtype.val) n i := fun t => by
    rw [dualCoordinates, hq, key.2, hls, tropicalARun_sumElim_zero,
      ← Matrix.transpose_submatrix, hsub]
    simp [Matrix.mulVec, dotProduct]
  have hfold : ∀ i j, (ls.map Subtype.val).foldl (matrixMutation id) M (.inl i) (.inl j) =
      (ks.map Subtype.val).foldl (matrixMutation id) ε i j := fun i j => by
    rw [hls, ← hsub, ← submatrix_foldl_matrixMutation Sum.inl_injective]
    rfl
  refine ⟨ls, fun t ht => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 ht
    change 0 ≤ dualCoordinates M ls (Sum.elim (Matrix.vecMul n ε) n) (.inl j)
    rw [hdual]
    simp only [hfold]
    exact nonneg_of_mem_frozenXUpperAlgebra ks hf ⟨j, hj⟩
      (apply_self_of_symmetrizable hD (foldl_matrixMutation_symmetrizable hD ks hε) ⟨j, hj⟩)
  · have hy : ∀ i, principalChart ℚ ε (xMutationRun ε (ks.map Subtype.val)
        (fun j => algebraMap (MvPolynomial J ℚ) _ (X j)) i) =
        ∏ t, principalARun M (ls.map Subtype.val) (Sum.elim x 1) (.inl t) ^
          (ls.map Subtype.val).foldl (matrixMutation id) M (.inl i) t := by
      intro i
      have h1 := congrFun key.1 (.inl i)
      rw [xLift, principalARun_inr_eq_one _ _ (fun _ => rfl), one_mul, hls,
        xMutationRun_comp Sum.inl_injective, hsub, ← hls] at h1
      refine (map_xMutationRun (principalChart ℚ ε).toRingHom _ _ _ _).trans (Eq.trans ?_ h1)
      congr 1
      funext j
      refine (principalChart_X ℚ ε j).trans ?_
      simp [xLift, hM, Fintype.prod_sum_type, Matrix.one_apply, mul_comm, hx]
    change ∏ t, principalARun M (ls.map Subtype.val) (Sum.elim x 1) (.inl t) ^
      dualCoordinates M ls _ t = _
    simp only [map_prod, map_zpow₀, hy, hdual, ← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun t _ => (prod_zpow_eq (hne _) _ _).symm

end Poisson

section PoissonArrow

open GarsideBaxter.FrozenUpperAlgebrasSanity

/-- `X 0` and `(X 1)⁻¹` are global monomials, characters of the initial torus. -/
theorem isXGlobalMonomial_initial :
    IsXGlobalMonomial typeATwo {0} (Sum.elim ![0, 1] ![1, 0]) (coord ℚ (0 : Fin 2)) ∧
      IsXGlobalMonomial typeATwo {0} (Sum.elim ![1, 0] ![0, -1]) (coord ℚ (1 : Fin 2))⁻¹ := by
  refine ⟨⟨frozenX_members.1, ![1, 0], [], by decide, ?_⟩,
    ⟨frozenX_members.2.2.1, ![0, -1], [], by decide, ?_⟩⟩ <;>
  simp [tropicalARun, xMutationRun]

/-- `X 1 * (1 + X 0)` is a global monomial, a character of the torus of the mutated seed.  It has
the g-vector of `t 1 / A 0`. -/
theorem isXGlobalMonomial_mutated :
    IsXGlobalMonomial typeATwo {0} (Sum.elim ![-1, 0] ![0, 1])
      (coord ℚ 1 * (1 + coord ℚ (0 : Fin 2))) := by
  refine ⟨frozenX_members.2.2.2, ![0, 1], [⟨0, by decide⟩], by decide, ?_⟩
  have h : tropicalARun typeATwo.transpose
      ([(⟨0, by decide⟩ : ({0} : Finset (Fin 2)))].map Subtype.val) ![0, 1] = ![0, 1] := by
    decide
  rw [h, Fin.prod_univ_two]
  simp [xMutationRun, xMutationValue, typeATwo]

/-- With multipliers `(1 + X 0) / X 1` is a global monomial on `X` with the g-vector of
`(A 0)⁻¹ * (t 1)⁻¹`. -/
theorem isXGlobalMonomial_typeBTwo :
    IsXGlobalMonomial typeBTwo {0} (Sum.elim ![-1, 0] ![0, -1])
      ((1 + coord ℚ 0) / coord ℚ (1 : Fin 2)) := by
  have h0 : coord ℚ (0 : Fin 2) ≠ 0 := coord_ne_zero 0
  have h1 : 1 + coord ℚ (0 : Fin 2) ≠ 0 := by rw [add_comm]; exact coord_add_one_ne_zero 0
  have hval : xMutationValue typeBTwo 0 (coord ℚ) =
      ![(coord ℚ 0)⁻¹, coord ℚ 1 * (1 + (coord ℚ (0 : Fin 2))⁻¹)⁻¹] := by
    funext i
    fin_cases i <;> simp [xMutationValue, typeBTwo]
  have hf : (1 + coord ℚ 0) / coord ℚ (1 : Fin 2) =
      (xMutationValue typeBTwo 0 (coord ℚ) 0)⁻¹ * (xMutationValue typeBTwo 0 (coord ℚ) 1)⁻¹ := by
    simp [hval]
    field_simp
    ring
  have key : ∀ ks : List ({0} : Finset (Fin 2)),
      let y := xMutationRun typeBTwo (ks.map Subtype.val) (coord ℚ)
      (1 + coord ℚ 0) / coord ℚ (1 : Fin 2) ∈
        Algebra.adjoin ℚ (Set.range y ∪ Set.range fun i => (y i)⁻¹) := by
    intro ks y
    have hy : ∀ i, y i ∈ Algebra.adjoin ℚ (Set.range y ∪ Set.range fun i => (y i)⁻¹) ∧
        (y i)⁻¹ ∈ Algebra.adjoin ℚ (Set.range y ∪ Set.range fun i => (y i)⁻¹) := fun i =>
      ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
    rcases eq_or_eq_xMutationValue (k := 0) (fun j hj => Finset.mem_singleton.1 hj) typeBTwo h0 h1
      (η := 0) (fun _ => rfl) 0 ks with ⟨e, -⟩ | ⟨e, -⟩
    · replace e : y = coord ℚ := e
      rw [div_eq_mul_inv]
      rw [e] at hy ⊢
      exact mul_mem (add_mem (one_mem _) (hy 0).1) (hy 1).2
    · replace e : y = xMutationValue typeBTwo 0 (coord ℚ) := e
      rw [hf, ← e]
      exact mul_mem (hy 0).2 (hy 1).2
  refine ⟨Algebra.mem_iInf.2 key, ![0, -1], [⟨0, by decide⟩], by decide, ?_⟩
  have h : tropicalARun typeBTwo.transpose
      ([(⟨0, by decide⟩ : ({0} : Finset (Fin 2)))].map Subtype.val) ![0, -1] =
        ![-1, -1] := by
    decide
  rw [h, Fin.prod_univ_two, hf]
  simp [xMutationRun]

/-- The frozen `X 1` is a character of a torus and no global monomial. -/
theorem not_isXGlobalMonomial_frozen (q : Fin 2 ⊕ Fin 2 → ℤ) :
    ¬ IsXGlobalMonomial typeATwo {0} q (coord ℚ (1 : Fin 2)) :=
  fun h => frozen_notMem_frozenX h.1

end PoissonArrow

end FurtherTheorems.ThetaBasesSanity

end

import Canon.Cluster.SemifieldSeed
import Canon.Cluster.CartanCounterpart
import Canon.Cluster.FieldSeedMutationAt
import Canon.Cluster.SemifieldSeed.Witnesses.SignSeed
import Canon.Lemmas.Cluster.SemifieldGroupRing
import Canon.Lemmas.Cluster.TwoFinite
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests of seeds with coefficients in a semifield

The last section compares the seeds with those of *Cluster algebras II*, whose exchange matrix is
only sign-skew-symmetric.
-/

namespace Cluster.SemifieldSeedTest

open ClusterAlgebra MvPolynomial

attribute [local instance] CoefficientSemifield.isDomain_groupRing

/-- The group of a semifield is torsion-free, and its group ring over `ℤ` is a domain. -/
theorem torsionFree_and_domain (P : Type*) [CoefficientSemifield P] :
    IsMulTorsionFree P ∧ IsDomain (MonoidAlgebra ℤ P) :=
  ⟨CoefficientSemifield.isMulTorsionFree P, CoefficientSemifield.isDomain_groupRing P⟩

variable {P : Type*} [CoefficientSemifield P] {ι : Type*}

/-- A coefficient `y` is the same as a normalized pair `(p, q)`, `p ⊕ q = 1`, of ratio `p / q = y`:
the pairs of the exchange relations and the coefficient tuple determine each other. -/
theorem existsUnique_normalizedPair (P : Type*) [CoefficientSemifield P] (y : P) :
    ∃! pq : P × P, pq.1 + pq.2 = 1 ∧ pq.1 / pq.2 = y := by
  refine ⟨(y / (y + 1), 1 / (y + 1)), ⟨?_, by simp⟩, ?_⟩
  · show y / (y + 1) + 1 / (y + 1) = 1
    rw [div_eq_mul_inv, div_eq_mul_inv, ← CoefficientSemifield.add_mul, mul_inv_cancel]
  · rintro ⟨p, q⟩ ⟨h, rfl⟩
    have e : p / q + 1 = q⁻¹ :=
      calc p / q + 1 = p * q⁻¹ + q * q⁻¹ := by rw [div_eq_mul_inv, mul_inv_cancel]
        _ = q⁻¹ := by rw [← CoefficientSemifield.add_mul, h, one_mul]
    simp [e]

/-- The positive rationals with their usual sum and product are a semifield. -/
theorem exists_posRat_semifield :
    ∃ S : CoefficientSemifield {x : ℚ // 0 < x},
      ∀ a b : {x : ℚ // 0 < x}, (S.toAddCommSemigroup.toAdd.add a b : ℚ) = a + b ∧
        (S.toCommGroup.toMul.mul a b : ℚ) = a * b :=
  ⟨{ (inferInstance : CommGroup {x : ℚ // 0 < x}),
      (inferInstance : AddCommSemigroup {x : ℚ // 0 < x}) with
      add_mul := fun a b c => Subtype.ext (add_mul (a : ℚ) b c) }, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The variables of the field of rational functions are algebraically independent. -/
theorem algebraicIndependent_var :
    AlgebraicIndependent (MonoidAlgebra ℤ P) (AmbientField.var : ι → AmbientField P ι) :=
  (algebraicIndependent_X ι (MonoidAlgebra ℤ P)).map'
    (f := IsScalarTower.toAlgHom (MonoidAlgebra ℤ P) (MvPolynomial ι (MonoidAlgebra ℤ P))
      (AmbientField P ι))
    (IsFractionRing.injective (MvPolynomial ι (MonoidAlgebra ℤ P)) (AmbientField P ι))

/-- The variables and the group ring generate the field of rational functions. -/
theorem closure_var_eq_top :
    Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) (AmbientField P ι)) ∪
      Set.range AmbientField.var) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  set K := Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) (AmbientField P ι)) ∪
      Set.range (AmbientField.var : ι → AmbientField P ι))
  have h : ∀ p : MvPolynomial ι (MonoidAlgebra ℤ P),
      algebraMap _ (AmbientField P ι) p ∈ K := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact Subfield.subset_closure (.inl ⟨a, rfl⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Subfield.subset_closure (.inr ⟨i, rfl⟩))
  obtain ⟨a, b, -, rfl⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial ι (MonoidAlgebra ℤ P)) z
  exact div_mem (h a) (h b)

/-- For every coefficient tuple and every skew-symmetrizable matrix, the seed whose cluster is
made of the variables of the field of rational functions over the fraction field of `ℤP`. -/
@[simps]
noncomputable def initialSeed (y : ι → P) (B : Matrix ι ι ℤ) (hB : B.IsSkewSymmetrizable) :
    SemifieldSeed P (AmbientField P ι) ι :=
  ⟨AmbientField.var, y, B, algebraicIndependent_var, closure_var_eq_top, hB⟩

/-- There are seeds of every rank over every semifield. -/
theorem nonempty_seed : Nonempty (SemifieldSeed P (AmbientField P ι) ι) :=
  ⟨initialSeed (fun _ => 1) 0 ⟨fun _ => 1, fun _ => one_pos, fun i j => by simp⟩⟩

section General

variable {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- The structure map of a seed is injective, and the field is that of rational functions in the
cluster with coefficients in `ℤP`. -/
theorem exists_equiv_ambientField (S : SemifieldSeed P F ι) :
    Function.Injective (algebraMap (MonoidAlgebra ℤ P) F) ∧
      ∃ e : AmbientField P ι ≃ₐ[MonoidAlgebra ℤ P] F, ∀ i, e (AmbientField.var i) = S.x i := by
  refine ⟨S.algebraicIndependent.algebraMap_injective, ?_⟩
  have hinj : Function.Injective (aeval (R := MonoidAlgebra ℤ P) S.x) := S.algebraicIndependent
  let f : AmbientField P ι →ₐ[MonoidAlgebra ℤ P] F := IsFractionRing.liftAlgHom hinj
  have hx : ∀ i, f (AmbientField.var i) = S.x i := fun i => by
    simp [f, AmbientField.var, IsFractionRing.liftAlgHom_apply]
  refine ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective, ?_⟩, hx⟩
  intro z
  have hz : z ∈ Subfield.closure
      (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x) := by
    rw [S.generates]
    trivial
  have hsub : Subfield.closure
      (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x) ≤ f.toRingHom.fieldRange := by
    rw [Subfield.closure_le]
    rintro w (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨algebraMap _ _ a, f.commutes a⟩
    · exact ⟨_, hx i⟩
  exact hsub hz

/-- The cluster of a seed is algebraically independent over the fraction field of the group ring,
and generates the field over it. -/
theorem over_fractionRing (S : SemifieldSeed P F ι)
    [Algebra (FractionRing (MonoidAlgebra ℤ P)) F]
    [IsScalarTower (MonoidAlgebra ℤ P) (FractionRing (MonoidAlgebra ℤ P)) F] :
    AlgebraicIndependent (FractionRing (MonoidAlgebra ℤ P)) S.x ∧
      IntermediateField.adjoin (FractionRing (MonoidAlgebra ℤ P)) (Set.range S.x) = ⊤ := by
  refine ⟨?_, ?_⟩
  · have := IsLocalization.isAlgebraic (FractionRing (MonoidAlgebra ℤ P))
      (nonZeroDivisors (MonoidAlgebra ℤ P))
    exact S.algebraicIndependent.extendScalars _
  · refine eq_top_iff.2 fun z _ => ?_
    have hz : z ∈ Subfield.closure
        (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x) := by
      rw [S.generates]
      trivial
    refine (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MonoidAlgebra ℤ P))
      (Set.range S.x)).toSubfield)).2 ?_ hz
    rintro w (⟨a, rfl⟩ | hw)
    · rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) (FractionRing (MonoidAlgebra ℤ P))]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ hw

/-- A family with a repeated entry is not the cluster of a seed. -/
theorem x_injective (S : SemifieldSeed P F ι) : Function.Injective S.x :=
  S.algebraicIndependent.injective

/-- A matrix with a non-zero diagonal entry is not the exchange matrix of a seed. -/
theorem B_ne_one (S : SemifieldSeed P F (Fin 1)) : S.B ≠ !![1] := fun h => by
  simpa [h] using S.B_self 0

/-- A matrix that is sign-skew-symmetric and not skew-symmetrizable is not the exchange matrix of
a seed. -/
theorem B_ne_cyclic (S : SemifieldSeed P F (Fin 3)) :
    S.B ≠ !![0, 2, -1; -1, 0, 1; 1, -1, 0] := fun h => by
  obtain ⟨d, hd, hs⟩ := S.skewSymmetrizable
  have h1 := hs 0 1
  have h2 := hs 1 2
  have h3 := hs 0 2
  simp [h] at h1 h2 h3
  linarith [hd 0, hd 1, hd 2]

variable [Fintype ι] [DecidableEq ι]

/-- The exchange relation. -/
theorem mutate_exchange_relation (S : SemifieldSeed P F ι) (k : ι) :
    S.x k * (S.mutate k).x k * SemifieldSeed.coeff (S.y k + 1) =
      SemifieldSeed.coeff (S.y k) * ∏ i, S.x i ^ (max (S.B i k) 0).toNat +
        ∏ i, S.x i ^ (max (-S.B i k) 0).toNat := by
  have h2 : (SemifieldSeed.coeff (S.y k + 1) : F) ≠ 0 :=
    ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
  have h3 := S.algebraicIndependent.ne_zero k
  have hz : ∀ a : ℤ, (max a 0).toNat = a.toNat := fun a => by omega
  simp only [SemifieldSeed.mutate, Function.update_self, SemifieldSeed.exchangeVariable, hz]
  field_simp

/-- The other cluster variables stay. -/
theorem mutate_x_of_ne (S : SemifieldSeed P F ι) {k j : ι} (h : j ≠ k) :
    (S.mutate k).x j = S.x j :=
  Function.update_of_ne h _ _

/-- The matrix rule in the form `b_ij + sgn(b_ik) [b_ik b_kj]₊`. -/
theorem mutate_B (S : SemifieldSeed P F ι) (k i j : ι) :
    (S.mutate k).B i j = if i = k ∨ j = k then -S.B i j
      else S.B i j + (S.B i k).sign * max (S.B i k * S.B k j) 0 := by
  simp only [SemifieldSeed.mutate, matrixMutation, Matrix.of_apply, id_eq]
  split_ifs with h
  · rfl
  · congr 1
    generalize S.B i k = a
    generalize S.B k j = b
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [Int.sign_eq_neg_one_of_neg ha, abs_of_neg ha]
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb, max_eq_right (mul_nonpos_of_nonpos_of_nonneg ha.le hb)]
        rw [show -a * b + a * b = 0 by ring]
        simp
      · rw [abs_of_nonpos hb, max_eq_left (mul_nonneg_of_nonpos_of_nonpos ha.le hb)]
        rw [show -a * b + a * -b = 2 * (-1 * (a * b)) by ring,
          Int.mul_ediv_cancel_left _ two_ne_zero]
    · simp
    · rw [Int.sign_eq_one_of_pos ha, abs_of_pos ha]
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb, max_eq_left (mul_nonneg ha.le hb)]
        rw [show a * b + a * b = 2 * (a * b) by ring]
        simp
      · rw [abs_of_nonpos hb, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.le hb)]
        rw [show a * b + a * -b = 0 by ring]
        simp

/-- The coefficient rule at `j ≠ k` in the two cases of the source: with `p⁺ = y/(y ⊕ 1)` and
`p⁻ = 1/(y ⊕ 1)`, the ratio at `j` is multiplied by `(p⁺) ^ b_kj` for `b_kj ≥ 0` and by
`(p⁻) ^ b_kj` for `b_kj ≤ 0`. -/
theorem mutate_y (S : SemifieldSeed P F ι) {k j : ι} (h : j ≠ k) :
    (0 ≤ S.B k j → (S.mutate k).y j = S.y j * (S.y k / (S.y k + 1)) ^ S.B k j) ∧
      (S.B k j ≤ 0 → (S.mutate k).y j = S.y j * (1 / (S.y k + 1)) ^ S.B k j) ∧
      (S.mutate k).y k = (S.y k)⁻¹ := by
  simp only [SemifieldSeed.mutate, if_neg h, if_pos, mul_assoc]
  refine ⟨fun hb => ?_, fun hb => ?_, trivial⟩
  · rw [max_eq_left hb, div_zpow, zpow_neg, div_eq_mul_inv]
  · rw [max_eq_right hb, zpow_zero, one_mul, one_div, inv_zpow, zpow_neg]

/-- A seed mutated twice in one direction comes back. -/
theorem mutate_mutate (S : SemifieldSeed P F ι) (k : ι) : (S.mutate k).mutate k = S := by
  have hB : matrixMutation id (matrixMutation id S.B k) k = S.B := by
    ext i j
    simp only [matrixMutation, Matrix.of_apply, id_eq, true_or, or_true, if_true, abs_neg]
    by_cases h : i = k ∨ j = k
    · simp [h]
    · simp only [h, if_false]
      rw [show |S.B i k| * -S.B k j + -S.B i k * |S.B k j| =
        -(|S.B i k| * S.B k j + S.B i k * |S.B k j|) by ring,
        Int.neg_ediv_of_dvd (two_dvd_exchangeTerm _ _)]
      ring
  have hy : ∀ (a : P) (b : ℤ), a ^ max b 0 * (a + 1) ^ (-b) *
      (a⁻¹ ^ max (-b) 0 * (a⁻¹ + 1) ^ b) = 1 := by
    intro a b
    have h1 : a⁻¹ + 1 = (a + 1) * a⁻¹ := by
      rw [CoefficientSemifield.add_mul, mul_inv_cancel, one_mul, add_comm]
    rw [h1, mul_zpow, zpow_neg, inv_zpow, inv_zpow]
    rcases le_total 0 b with hb | hb
    · rw [max_eq_left hb, max_eq_right (neg_nonpos.2 hb)]
      simp [mul_assoc, mul_comm, mul_left_comm]
    · rw [max_eq_right hb, max_eq_left (neg_nonneg.2 hb), zpow_neg]
      simp [mul_comm]
  have hBk : ∀ i, (S.mutate k).B i k = -S.B i k := fun i => by
    simp [SemifieldSeed.mutate, matrixMutation]
  refine SemifieldSeed.ext ?_ ?_ hB
  · funext i
    rcases eq_or_ne i k with rfl | hi
    · simp only [SemifieldSeed.mutate, Function.update_self]
      rw [S.x_eq_div i]
      simp only [SemifieldSeed.exchangeVariable, Function.update_self, if_true]
      have hp : ∀ f : ι → ℕ, f i = 0 → ∏ l, Function.update S.x i (S.exchangeVariable i) l ^ f l =
          ∏ l, S.x l ^ f l := fun f hf => Finset.prod_congr rfl fun l _ => by
        rcases eq_or_ne l i with rfl | hl
        · simp [hf]
        · rw [Function.update_of_ne hl]
      have hb : ∀ l, matrixMutation id S.B i l i = -S.B l i := hBk
      simp only [hb, neg_neg]
      rw [← SemifieldSeed.exchangeVariable, hp _ (by simp [S.B_self]), hp _ (by simp [S.B_self])]
      have h2 : ∀ p : P, (SemifieldSeed.coeff p : F) ≠ 0 := fun p =>
        ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
      have h1 : (S.y i)⁻¹ + 1 = (S.y i + 1) * (S.y i)⁻¹ := by
        rw [CoefficientSemifield.add_mul, mul_inv_cancel, one_mul, add_comm]
      have he := S.exchangeVariable_ne_zero i
      rw [h1, map_mul, map_inv, add_comm]
      field_simp [h2]
    · simp [SemifieldSeed.mutate, hi]
  · funext j
    rcases eq_or_ne j k with rfl | hj
    · simp [SemifieldSeed.mutate]
    · simp only [SemifieldSeed.mutate, if_neg hj, if_true, matrixMutation, Matrix.of_apply, id_eq,
        true_or, neg_neg]
      calc _ = S.y j * (S.y k ^ max (S.B k j) 0 * (S.y k + 1) ^ (-S.B k j) *
            ((S.y k)⁻¹ ^ max (-S.B k j) 0 * ((S.y k)⁻¹ + 1) ^ S.B k j)) := by
            simp only [mul_assoc]
        _ = S.y j := by rw [hy, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- The seed `(x, y⁻¹, -B)`. -/
@[simps]
noncomputable def dualSeed (S : SemifieldSeed P F ι) : SemifieldSeed P F ι :=
  ⟨S.x, fun j => (S.y j)⁻¹, -S.B, S.algebraicIndependent, S.generates, by
    obtain ⟨d, hd, h⟩ := S.skewSymmetrizable
    exact ⟨d, hd, fun i j => by simp only [Matrix.neg_apply]; linarith [h i j]⟩⟩

/-- Passing to `(x, y⁻¹, -B)` commutes with mutation. -/
theorem mutate_dualSeed (S : SemifieldSeed P F ι) (k : ι) :
    (dualSeed S).mutate k = dualSeed (S.mutate k) := by
  have h1 : (S.y k)⁻¹ + 1 = (S.y k + 1) * (S.y k)⁻¹ := by
    rw [CoefficientSemifield.add_mul, mul_inv_cancel, one_mul, add_comm]
  have h2 : ∀ p : P, (SemifieldSeed.coeff p : F) ≠ 0 := fun p =>
    ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
  refine SemifieldSeed.ext ?_ ?_ ?_
  · have he : (dualSeed S).exchangeVariable k = S.exchangeVariable k := by
      have := S.algebraicIndependent.ne_zero k
      simp only [SemifieldSeed.exchangeVariable, dualSeed_x, dualSeed_y, dualSeed_B,
        Matrix.neg_apply, neg_neg, h1, map_mul, map_inv]
      field_simp [h2]
      ring
    simp only [SemifieldSeed.mutate, he]
    rfl
  · funext j
    rcases eq_or_ne j k with rfl | hj
    · simp [SemifieldSeed.mutate]
    · simp only [SemifieldSeed.mutate, dualSeed_y, dualSeed_B, Matrix.neg_apply, if_neg hj,
        neg_neg, h1, mul_zpow, inv_zpow, mul_inv, zpow_neg, inv_inv]
      rcases le_total 0 (S.B k j) with hb | hb
      · simp [max_eq_left hb, max_eq_right (neg_nonpos.2 hb), mul_comm, mul_left_comm]
      · simp [max_eq_right hb, max_eq_left (neg_nonneg.2 hb), mul_assoc]
  · ext i j
    simp only [SemifieldSeed.mutate, dualSeed_B, matrixMutation, Matrix.of_apply, Matrix.neg_apply,
      id_eq, abs_neg]
    split_ifs
    · ring
    · rw [show |S.B i k| * -S.B k j + -S.B i k * |S.B k j| =
        -(|S.B i k| * S.B k j + S.B i k * |S.B k j|) by ring,
        Int.neg_ediv_of_dvd (two_dvd_exchangeTerm _ _)]
      ring

/-- Reachability is symmetric. -/
theorem reachable_symm {S T : SemifieldSeed P F ι} (h : S.Reachable T) : T.Reachable S := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    exact .head ⟨k, (mutate_mutate _ k).symm⟩ ih

/-- A sequence of two mutations is allowed. -/
theorem reachable_mutate_mutate (S : SemifieldSeed P F ι) (k l : ι) :
    S.Reachable ((S.mutate k).mutate l) :=
  .tail (.single ⟨k, rfl⟩) ⟨l, rfl⟩

/-- The cluster variables of all the seeds of the cluster algebra are cluster variables. -/
theorem x_mem_clusterVariables (S : SemifieldSeed P F ι) (k l i : ι) :
    ((S.mutate k).mutate l).x i ∈ S.clusterVariables :=
  Set.mem_iUnion₂.2 ⟨_, reachable_mutate_mutate S k l, Set.mem_range_self i⟩

/-- The seeds of one cluster algebra have the same cluster variables. -/
theorem clusterVariables_eq_of_reachable {S T : SemifieldSeed P F ι} (h : S.Reachable T) :
    T.clusterVariables = S.clusterVariables := by
  ext z
  simp only [SemifieldSeed.clusterVariables, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact exists_congr fun U => and_congr_left fun _ =>
    ⟨fun hU => Relation.ReflTransGen.trans h hU,
      fun hU => Relation.ReflTransGen.trans (reachable_symm h) hU⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The Laurent ring holds the group ring, the cluster and the inverses of the cluster. -/
theorem mem_laurentRing (S : SemifieldSeed P F ι) (i : ι) (a : MonoidAlgebra ℤ P) :
    algebraMap _ F a ∈ S.laurentRing ∧ S.x i ∈ S.laurentRing ∧ (S.x i)⁻¹ ∈ S.laurentRing :=
  ⟨S.laurentRing.algebraMap_mem a, Algebra.subset_adjoin (.inl ⟨i, rfl⟩),
    Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩

/-- The elements of the Laurent ring are the quotients of a polynomial in the cluster by a power
of the product of the cluster. -/
theorem mem_laurentRing_iff (S : SemifieldSeed P F ι) (z : F) :
    z ∈ S.laurentRing ↔ ∃ (N : ℕ) (p : MvPolynomial ι (MonoidAlgebra ℤ P)),
      z * (∏ i, S.x i) ^ N = aeval S.x p := by
  classical
  have hX : (∏ i, S.x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => S.algebraicIndependent.ne_zero i
  constructor
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨0, X i, by simp⟩
      · refine ⟨1, ∏ j ∈ Finset.univ.erase i, X j, ?_⟩
        rw [pow_one, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc,
          inv_mul_cancel₀ (S.algebraicIndependent.ne_zero i), one_mul]
        simp
    | algebraMap r => exact ⟨0, C r, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨N, a, ha⟩ := hz
      obtain ⟨M, b, hb⟩ := hw
      refine ⟨N + M, a * (∏ i, X i) ^ M + b * (∏ i, X i) ^ N, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_prod, ← ha, ← hb]
      simp only [aeval_X]
      ring
    | mul z w _ _ hz hw =>
      obtain ⟨N, a, ha⟩ := hz
      obtain ⟨M, b, hb⟩ := hw
      refine ⟨N + M, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  · rintro ⟨N, p, hp⟩
    have hpm : aeval S.x p ∈ S.laurentRing := by
      have h : aeval S.x p ∈ Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range S.x) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, rfl⟩
      exact Algebra.adjoin_mono Set.subset_union_left h
    have hinv : ((∏ i, S.x i) ^ N)⁻¹ ∈ S.laurentRing := by
      rw [← inv_pow, ← Finset.prod_inv_distrib]
      exact pow_mem (prod_mem fun i _ => Algebra.subset_adjoin (R := MonoidAlgebra ℤ P)
        (s := Set.range S.x ∪ Set.range fun j => (S.x j)⁻¹) (Set.mem_union_right _ ⟨i, rfl⟩)) _
    have : z = aeval S.x p * ((∏ i, S.x i) ^ N)⁻¹ := by
      rw [← hp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hX), mul_one]
    exact this ▸ mul_mem hpm hinv

/-- A cluster variable one mutation away is a Laurent polynomial. -/
theorem exchange_mem_laurentRing (S : SemifieldSeed P F ι) (k : ι) :
    (S.mutate k).x k ∈ S.laurentRing := by
  simp only [SemifieldSeed.mutate, Function.update_self, SemifieldSeed.exchangeVariable]
  rw [div_eq_mul_inv, mul_inv, ← map_inv]
  have hx : ∀ (f : ι → ℕ), ∏ i, S.x i ^ f i ∈ S.laurentRing := fun f =>
    prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (.inl ⟨i, rfl⟩)) _
  exact mul_mem (add_mem (mul_mem (S.laurentRing.algebraMap_mem _) (hx _)) (hx _))
    (mul_mem (S.laurentRing.algebraMap_mem _) (Algebra.subset_adjoin (.inr ⟨k, rfl⟩)))

/-- With one label exactly two seeds are reachable, the seed and its mutation. -/
theorem reachable_iff_rank_one (S T : SemifieldSeed P F (Fin 1)) :
    S.Reachable T ↔ T = S ∨ T = S.mutate 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | tail _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      obtain rfl := Subsingleton.elim k 0
      rcases ih with rfl | rfl
      · exact .inr rfl
      · exact .inl (mutate_mutate S 0)
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single ⟨0, rfl⟩

/-- With one label the cluster algebra has exactly two cluster variables, `x` and
`(y + 1) / ((y ⊕ 1) x)`, and is of finite type. -/
theorem rank_one (S : SemifieldSeed P F (Fin 1)) :
    S.clusterVariables = {S.x 0, (SemifieldSeed.coeff (S.y 0) + 1) /
      (SemifieldSeed.coeff (S.y 0 + 1) * S.x 0)} ∧ S.IsFiniteType := by
  have hset : S.clusterVariables = {S.x 0, (SemifieldSeed.coeff (S.y 0) + 1) /
      (SemifieldSeed.coeff (S.y 0 + 1) * S.x 0)} := by
    ext z
    simp [SemifieldSeed.clusterVariables, reachable_iff_rank_one, eq_comm, SemifieldSeed.mutate,
      SemifieldSeed.exchangeVariable, S.B_self]
  refine ⟨hset, ?_⟩
  rw [SemifieldSeed.IsFiniteType, hset]
  exact Set.toFinite _

end General

section Links

variable {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- Where all coefficients are trivial and all indices exchangeable, mutation is that of seeds of
geometric type. -/
theorem mutate_eq_mutationAt {m : ℕ} [Subsingleton P] (S : SemifieldSeed P F (Fin m))
    (k : Fin m) :
    (S.mutate k).x = (SkewSymmetrizableSeed.mutationAt (ex := Finset.univ) ⟨k, Finset.mem_univ k⟩
      S.x (Matrix.of fun i j => S.B i j)).1 ∧
      ∀ i j : Fin m, (S.mutate k).B i j = (SkewSymmetrizableSeed.mutationAt (ex := Finset.univ)
        ⟨k, Finset.mem_univ k⟩ S.x (Matrix.of fun i j => S.B i j)).2 i ⟨j, Finset.mem_univ j⟩ := by
  refine ⟨?_, fun i j => ?_⟩
  · have h1 : ∀ p : P, (SemifieldSeed.coeff p : F) = 1 := fun p => by
      rw [Subsingleton.elim p 1, map_one]
    funext i
    simp [SkewSymmetrizableSeed.mutationAt, SemifieldSeed.mutate, SemifieldSeed.exchangeVariable,
      h1]
  · simp [SkewSymmetrizableSeed.mutationAt, SemifieldSeed.mutate, matrixMutation]

/-- In a normalized exchange pattern whose two monomials at the root in direction `k` have the
exponents of the exchange matrix of an initial seed and coefficients of ratio `y k`, the cluster
next to the root is that of the mutated seed. -/
theorem cluster_step_eq_mutate [Fintype ι] [DecidableEq ι] (M : ExchangePattern P ι)
    (hM : M.IsNormalized) (y : ι → P) (B : Matrix ι ι ℤ) (hB : B.IsSkewSymmetrizable) (k : ι)
    (hy : (M.mono .root k).coeff / (M.mono (RegularTree.root.step k) k).coeff = y k)
    (he : ∀ i, (M.mono .root k).exp i = (B i k).toNat ∧
      (M.mono (RegularTree.root.step k) k).exp i = (-B i k).toNat) :
    M.cluster (RegularTree.root.step k) = ((initialSeed y B hB).mutate k).x := by
  set p := (M.mono .root k).coeff with hpdef
  set q := (M.mono (RegularTree.root.step k) k).coeff with hqdef
  have hq : (y k + 1) * q = 1 := by
    rw [CoefficientSemifield.add_mul, ← hy, div_mul_cancel, one_mul]
    exact hM .root k
  have hm : ∀ (m : ExchangeMonomial P ι) (e : ι → ℕ), (∀ i, m.exp i = e i) →
      aeval AmbientField.var m.toMvPolynomial =
        SemifieldSeed.coeff m.coeff * ∏ i, (AmbientField.var i : AmbientField P ι) ^ e i := by
    intro m e h
    rw [ExchangeMonomial.toMvPolynomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [SemifieldSeed.coeff, h]
  have h1 : M.cluster (RegularTree.root.step k) = Function.update AmbientField.var k
      (aeval AmbientField.var (M.exchangePolynomial .root k) / AmbientField.var k) := rfl
  rw [h1]
  refine congrArg (Function.update AmbientField.var k) ?_
  simp only [ExchangePattern.exchangePolynomial, map_add, hm _ _ fun i => (he i).1,
    hm _ _ fun i => (he i).2, SemifieldSeed.exchangeVariable, initialSeed_x, initialSeed_y,
    initialSeed_B, ← hpdef, ← hqdef]
  have hp : p = y k * q := by rw [← hy, div_mul_cancel]
  have hcq : (SemifieldSeed.coeff (y k + 1) : AmbientField P ι) * SemifieldSeed.coeff q = 1 := by
    rw [← map_mul, hq, map_one]
  have hne : (SemifieldSeed.coeff (y k + 1) : AmbientField P ι) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hcq
  rw [hp, map_mul, eq_one_div_of_mul_eq_one_right hcq]
  field_simp

end Links

section Values

variable (P)

/-- An exchange matrix `[[0, b], [-c, 0]]` with `b, c` positive is skew-symmetrizable. -/
theorem isSkewSymmetrizable_rankTwo {b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    (!![0, b; -c, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable :=
  ⟨![c, b], fun i => by fin_cases i <;> simpa,
    fun i j => by fin_cases i <;> fin_cases j <;> simp [mul_comm]⟩

variable {P}

/-- The semifield with one element. -/
abbrev Trivial : Type := Fin 0 → Tropical ℤ

/-- The rank two seed with trivial coefficients and exchange matrix `[[0, b], [-c, 0]]`. -/
noncomputable def rankTwoSeed (b c : ℤ) (hb : 0 < b) (hc : 0 < c) :
    SemifieldSeed Trivial (AmbientField Trivial (Fin 2)) (Fin 2) :=
  initialSeed (fun _ => 1) !![0, b; -c, 0] (isSkewSymmetrizable_rankTwo hb hc)

/-- The pentagon of type `A₂`: mutating `(x₁, x₂)` at `1` and then at `2` gives
`(x₂ + 1) / x₁` and then `(x₁ + x₂ + 1) / (x₁ x₂)`. -/
theorem pentagon :
    let S := rankTwoSeed 1 1 one_pos one_pos
    let x := (AmbientField.var : Fin 2 → AmbientField Trivial (Fin 2))
    (S.mutate 0).x 0 = (x 1 + 1) / x 0 ∧
      ((S.mutate 0).mutate 1).x 1 = (x 0 + x 1 + 1) / (x 0 * x 1) := by
  intro S x
  have h1 : ∀ p : Trivial, (SemifieldSeed.coeff p : AmbientField Trivial (Fin 2)) = 1 :=
    fun p => by rw [Subsingleton.elim p 1, map_one]
  have h0 : (AmbientField.var 0 : AmbientField Trivial (Fin 2)) ≠ 0 :=
    algebraicIndependent_var.ne_zero 0
  have hx1 : (AmbientField.var 1 : AmbientField Trivial (Fin 2)) ≠ 0 :=
    algebraicIndependent_var.ne_zero 1
  refine ⟨?_, ?_⟩
  · simp [S, x, rankTwoSeed, SemifieldSeed.mutate, SemifieldSeed.exchangeVariable, h1,
      Fin.prod_univ_two, add_comm]
  · simp [S, x, rankTwoSeed, SemifieldSeed.mutate, SemifieldSeed.exchangeVariable, h1,
      Fin.prod_univ_two, matrixMutation]
    field_simp
    ring

/-- `1 / (x + 1)` is not a Laurent polynomial in `x`. -/
theorem one_div_x_add_one_not_mem_laurentRing :
    let S := initialSeed (P := Trivial) (fun _ : Fin 1 => 1) 0
      ⟨fun _ => 1, fun _ => one_pos, fun i j => by simp⟩
    1 / (S.x 0 + 1) ∉ S.laurentRing := by
  intro S hmem
  set R := MonoidAlgebra ℤ Trivial
  let v : AmbientField Trivial (Fin 1) := AmbientField.var 0
  have hv : v ≠ 0 := algebraicIndependent_var.ne_zero 0
  have key : ∀ z ∈ S.laurentRing, ∃ (N : ℕ) (a : MvPolynomial (Fin 1) R),
      z * v ^ N = algebraMap _ (AmbientField Trivial (Fin 1)) a := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> obtain rfl := Subsingleton.elim i 0
      · refine ⟨0, X 0, ?_⟩
        rw [pow_zero, mul_one]
        rfl
      · refine ⟨1, 1, ?_⟩
        rw [pow_one, map_one]
        exact inv_mul_cancel₀ hv
    | algebraMap r =>
      exact ⟨0, C r, by
        rw [pow_zero, mul_one]
        exact (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 1) R) _ r)⟩
    | add z w _ _ hz hw =>
      obtain ⟨N, a, ha⟩ := hz
      obtain ⟨M, b, hb⟩ := hw
      refine ⟨N + M, a * X 0 ^ M + b * X 0 ^ N, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
      change _ = z * v ^ N * v ^ M + w * v ^ M * v ^ N
      ring
    | mul z w _ _ hz hw =>
      obtain ⟨N, a, ha⟩ := hz
      obtain ⟨M, b, hb⟩ := hw
      refine ⟨N + M, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  obtain ⟨N, a, ha⟩ := key _ hmem
  have hne : v + 1 ≠ 0 := by
    intro h
    have h' : algebraMap (MvPolynomial (Fin 1) R) (AmbientField Trivial (Fin 1)) (X 0 + 1) = 0 := by
      rw [map_add, map_one]
      exact h
    have := congrArg (MvPolynomial.eval fun _ => (0 : R))
      ((IsFractionRing.injective (MvPolynomial (Fin 1) R) (AmbientField Trivial (Fin 1)))
        (h'.trans (map_zero _).symm))
    simp at this
  have he : (X 0 : MvPolynomial (Fin 1) R) ^ N = a * (X 0 + 1) := by
    apply IsFractionRing.injective (MvPolynomial (Fin 1) R) (AmbientField Trivial (Fin 1))
    rw [map_pow, map_mul, map_add, map_one, ← ha]
    change v ^ N = 1 / (v + 1) * v ^ N * (v + 1)
    field_simp
  have := congrArg (MvPolynomial.eval fun _ => (-1 : R)) he
  simp at this

/-- The value of a rational function at the point where all variables and coefficients are `1`,
as a relation: `z` has the value `r` there. -/
def HasValueOne (z : AmbientField Trivial (Fin 2)) (r : ℚ) : Prop :=
  ∃ a b : MvPolynomial (Fin 2) (MonoidAlgebra ℤ Trivial),
    let ε := MvPolynomial.eval₂Hom ((Int.castRingHom ℚ).comp
      (MonoidAlgebra.lift ℤ ℤ Trivial (1 : Trivial →* ℤ)).toRingHom) (fun _ => (1 : ℚ))
    z * algebraMap _ _ b = algebraMap _ _ a ∧ ε b ≠ 0 ∧ r * ε b = ε a

/-- The value at `1` is unique. -/
theorem HasValueOne.unique {z : AmbientField Trivial (Fin 2)} {r s : ℚ} (hr : HasValueOne z r)
    (hs : HasValueOne z s) : r = s := by
  obtain ⟨a, b, hz, hb, hr⟩ := hr
  obtain ⟨a', b', hz', hb', hs⟩ := hs
  have h : a * b' = a' * b := IsFractionRing.injective _ (AmbientField Trivial (Fin 2)) (by
    rw [map_mul, map_mul, ← hz, ← hz']
    ring)
  have := congrArg (MvPolynomial.eval₂Hom ((Int.castRingHom ℚ).comp
    (MonoidAlgebra.lift ℤ ℤ Trivial (1 : Trivial →* ℤ)).toRingHom) (fun _ => (1 : ℚ))) h
  rw [map_mul, map_mul, ← hr, ← hs] at this
  exact mul_right_cancel₀ (mul_ne_zero hb hb') (by linarith)

/-- Values at `1` along the exchange relation with trivial coefficients and exponent `2`. -/
theorem HasValueOne.exchange {z w : AmbientField Trivial (Fin 2)} {r s : ℚ}
    (hz : HasValueOne z r) (hw : HasValueOne w s) (hr : r ≠ 0) :
    HasValueOne ((w ^ 2 + 1) / z) ((s ^ 2 + 1) / r) := by
  obtain ⟨a, b, hzb, hb, hra⟩ := hz
  obtain ⟨c, d, hwd, hd, hsc⟩ := hw
  have ha : algebraMap _ (AmbientField Trivial (Fin 2)) a ≠ 0 := by
    intro h
    have := IsFractionRing.injective _ (AmbientField Trivial (Fin 2)) (h.trans (map_zero _).symm)
    rw [this, map_zero] at hra
    exact (mul_ne_zero hr hb) hra
  refine ⟨(c ^ 2 + d ^ 2) * b, d ^ 2 * a, ?_, ?_, ?_⟩
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_mul] at hzb
      exact ha hzb.symm
    simp only [map_mul, map_add, map_pow, ← hwd, ← hzb]
    field_simp
  · simp only [map_mul, map_pow, ← hra]
    exact mul_ne_zero (pow_ne_zero _ hd) (mul_ne_zero hr hb)
  · simp only [map_mul, map_add, map_pow, ← hra, ← hsc]
    field_simp

/-- The cluster algebra of the Kronecker quiver is not of finite type: the values at `1` of its
cluster variables increase without end. -/
theorem kronecker_not_isFiniteType : ¬ (rankTwoSeed 2 2 two_pos two_pos).IsFiniteType := by
  set S := rankTwoSeed 2 2 two_pos two_pos with hS
  have h1 : ∀ p : Trivial, (SemifieldSeed.coeff p : AmbientField Trivial (Fin 2)) = 1 :=
    fun p => by rw [Subsingleton.elim p 1, map_one]
  have e : ∀ i : Fin 2,
      matrixMutation id (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i = !![0, -2; 2, 0] ∧
      matrixMutation id (!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i = !![0, 2; -2, 0] := by
    intro i
    fin_cases i <;> decide
  have next' : ∀ (T : SemifieldSeed Trivial (AmbientField Trivial (Fin 2)) (Fin 2)) (i j : Fin 2),
      i ≠ j → (T.B = !![0, 2; -2, 0] ∨ T.B = !![0, -2; 2, 0]) →
      ((T.mutate i).B = !![0, 2; -2, 0] ∨ (T.mutate i).B = !![0, -2; 2, 0]) ∧
        (T.mutate i).x i = (T.x j ^ 2 + 1) / T.x i := by
    intro T i j hij hB
    refine ⟨?_, ?_⟩
    · rcases hB with hB | hB <;> simp [SemifieldSeed.mutate, hB, e i]
    · simp only [SemifieldSeed.mutate, Function.update_self, SemifieldSeed.exchangeVariable,
        h1, one_mul]
      rcases hB with hB | hB <;> fin_cases i <;> fin_cases j <;>
        simp_all [Fin.prod_univ_two, add_comm]
  -- after `n + 1` steps: a seed, the older and the newer variable and their values
  have step : ∀ n : ℕ, ∃ T, S.Reachable T ∧ ∃ i j : Fin 2, i ≠ j ∧
      (T.B = !![0, 2; -2, 0] ∨ T.B = !![0, -2; 2, 0]) ∧ ∃ r s : ℚ,
      HasValueOne (T.x i) r ∧ HasValueOne (T.x j) s ∧ 1 ≤ r ∧ r + 1 ≤ s ∧ (n : ℚ) + 2 ≤ s := by
    intro n
    induction n with
    | zero =>
      have hv : ∀ i, HasValueOne (AmbientField.var i) 1 := fun i =>
        ⟨X i, 1, by simp [AmbientField.var], by simp, by simp⟩
      obtain ⟨hB, hx⟩ := next' S 0 1 (by decide) (.inl rfl)
      refine ⟨S.mutate 0, .single ⟨0, rfl⟩, 1, 0, by decide, hB, 1, 2, ?_, ?_, le_rfl,
        by norm_num, by simp⟩
      · rw [mutate_x_of_ne S (by decide)]
        exact hv 1
      · have := (hv 0).exchange (hv 1) one_ne_zero
        norm_num at this
        rw [hx]
        simpa [S, rankTwoSeed] using this
    | succ n ih =>
      obtain ⟨T, hT, i, j, hij, hB, r, s, hr, hs, h1r, hrs, hn⟩ := ih
      obtain ⟨hB', hx⟩ := next' T i j hij hB
      refine ⟨T.mutate i, .tail hT ⟨i, rfl⟩, j, i, hij.symm, hB', s, (s ^ 2 + 1) / r,
        ?_, ?_, by linarith, ?_, ?_⟩
      · rwa [mutate_x_of_ne T hij.symm]
      · rw [hx]
        exact hr.exchange hs (by linarith)
      · rw [le_div_iff₀ (by linarith)]
        nlinarith
      · push_cast
        rw [le_div_iff₀ (by linarith)]
        nlinarith
  intro hfin
  classical
  choose T hT i j hij hB r s hr hs h1r hrs hn using step
  have hmem : ∀ n, (T n).x (j n) ∈ S.clusterVariables := fun n =>
    Set.mem_iUnion₂.2 ⟨T n, hT n, Set.mem_range_self _⟩
  let g : AmbientField Trivial (Fin 2) → ℚ :=
    fun z => if h : ∃ q, HasValueOne z q then h.choose else 0
  have hg : ∀ n, g ((T n).x (j n)) = s n := fun n => by
    simp only [g, dif_pos (⟨_, hs n⟩ : ∃ q, HasValueOne ((T n).x (j n)) q)]
    exact (Exists.choose_spec (⟨_, hs n⟩ : ∃ q, HasValueOne ((T n).x (j n)) q)).unique (hs n)
  obtain ⟨C, hC⟩ := (hfin.image g).bddAbove
  obtain ⟨n, hnC⟩ := exists_nat_gt C
  linarith [hn n, hC ⟨_, hmem n, hg n⟩]

/-- The five cluster variables of type `A₂`, in the order of the pentagon. -/
noncomputable def pentagonVar : Fin 5 → AmbientField Trivial (Fin 2) :=
  let u := (AmbientField.var 0 : AmbientField Trivial (Fin 2))
  let w := (AmbientField.var 1 : AmbientField Trivial (Fin 2))
  ![u, w, (w + 1) / u, (u + w + 1) / (u * w), (u + 1) / w]

/-- The exchange relations of the pentagon. -/
theorem pentagonVar_add_two (m : Fin 5) :
    pentagonVar (m + 2) = (pentagonVar (m + 1) + 1) / pentagonVar m := by
  have h0 : (AmbientField.var 0 : AmbientField Trivial (Fin 2)) ≠ 0 :=
    algebraicIndependent_var.ne_zero 0
  have h1 : (AmbientField.var 1 : AmbientField Trivial (Fin 2)) ≠ 0 :=
    algebraicIndependent_var.ne_zero 1
  have hX : ∀ p : MvPolynomial (Fin 2) (MonoidAlgebra ℤ Trivial),
      MvPolynomial.eval (fun _ => (0 : MonoidAlgebra ℤ Trivial)) p = 1 →
        algebraMap _ (AmbientField Trivial (Fin 2)) p ≠ 0 := fun p hp h => by
    rw [IsFractionRing.injective _ _ (h.trans (map_zero _).symm), map_zero] at hp
    exact zero_ne_one hp
  have h2 : AmbientField.var 1 + 1 ≠ (0 : AmbientField Trivial (Fin 2)) := by
    exact fun h => hX (X 1 + 1) (by simp) (by rw [map_add, map_one]; exact h)
  have h3 : AmbientField.var 0 + 1 ≠ (0 : AmbientField Trivial (Fin 2)) := by
    exact fun h => hX (X 0 + 1) (by simp) (by rw [map_add, map_one]; exact h)
  have h4 : AmbientField.var 0 + AmbientField.var 1 + 1 ≠ (0 : AmbientField Trivial (Fin 2)) := by
    exact fun h => hX (X 0 + X 1 + 1) (by simp) (by rw [map_add, map_add, map_one]; exact h)
  fin_cases m <;> simp [pentagonVar] <;> field_simp <;> ring

/-- Type `A₂` is of finite type: its cluster variables are the five of the pentagon. -/
theorem typeATwo_isFiniteType :
    (rankTwoSeed 1 1 one_pos one_pos).clusterVariables = Set.range pentagonVar ∧
      (rankTwoSeed 1 1 one_pos one_pos).IsFiniteType := by
  set S := rankTwoSeed 1 1 one_pos one_pos
  have h1 : ∀ p : Trivial, (SemifieldSeed.coeff p : AmbientField Trivial (Fin 2)) = 1 :=
    fun p => by rw [Subsingleton.elim p 1, map_one]
  have inv : ∀ T, S.Reachable T → (T.B = !![0, 1; -1, 0] ∨ T.B = !![0, -1; 1, 0]) ∧
      ∃ (i j : Fin 2) (m : Fin 5), i ≠ j ∧ T.x i = pentagonVar m ∧
        T.x j = pentagonVar (m + 1) := by
    intro T hT
    induction hT with
    | refl =>
      exact ⟨.inl rfl, 0, 1, 0, by decide, rfl, rfl⟩
    | @tail U V _ hs ih =>
      obtain ⟨k, rfl⟩ := hs
      obtain ⟨hB, i, j, m, hij, hi, hj⟩ := ih
      refine ⟨?_, ?_⟩
      · rcases hB with hB | hB <;> fin_cases k <;>
          simp only [SemifieldSeed.mutate, hB] <;> decide
      · have hx : ∀ l : Fin 2, l ≠ k → (U.mutate k).x k = (U.x l + 1) / U.x k := by
          intro l hl
          simp only [SemifieldSeed.mutate, Function.update_self,
            SemifieldSeed.exchangeVariable, h1, one_mul]
          rcases hB with hB | hB <;> fin_cases k <;> fin_cases l <;>
            simp_all [Fin.prod_univ_two, add_comm]
        rcases (by omega : k = i ∨ k = j) with rfl | rfl
        · refine ⟨j, k, m + 1, hij.symm, by rw [mutate_x_of_ne U hij.symm, hj], ?_⟩
          rw [hx j hij.symm, hi, hj, show m + 1 + 1 = m + 2 by omega, pentagonVar_add_two]
        · refine ⟨k, i, m - 1, hij.symm, ?_, by rw [mutate_x_of_ne U hij, hi, sub_add_cancel]⟩
          have e1 := pentagonVar_add_two (m - 1)
          rw [show m - 1 + 2 = m + 1 by omega, sub_add_cancel] at e1
          rw [hx i hij, hi, hj, e1]
          have hm : pentagonVar m + 1 ≠ 0 := by
            intro h
            have hne : U.x k ≠ 0 := U.algebraicIndependent.ne_zero k
            rw [hj, e1, h, zero_div] at hne
            exact hne rfl
          have hne : pentagonVar (m - 1) ≠ 0 := by
            intro h
            have hne : U.x k ≠ 0 := U.algebraicIndependent.ne_zero k
            rw [hj, e1, h, div_zero] at hne
            exact hne rfl
          field_simp
  have hsub : S.clusterVariables ⊆ Set.range pentagonVar := by
    intro z hz
    obtain ⟨T, hT, l, rfl⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨-, i, j, m, hij, hi, hj⟩ := inv T hT
    rcases (by omega : l = i ∨ l = j) with rfl | rfl
    · exact ⟨m, hi.symm⟩
    · exact ⟨m + 1, hj.symm⟩
  refine ⟨hsub.antisymm ?_, (Set.finite_range _).subset hsub⟩
  have hmem : ∀ T, S.Reachable T → ∀ l, T.x l ∈ S.clusterVariables := fun T hT l =>
    Set.mem_iUnion₂.2 ⟨T, hT, Set.mem_range_self l⟩
  rintro _ ⟨m, rfl⟩
  fin_cases m
  · exact hmem S .refl 0
  · exact hmem S .refl 1
  · convert hmem (S.mutate 0) (.single ⟨0, rfl⟩) 0 using 1
    exact pentagon.1.symm
  · convert hmem _ (reachable_mutate_mutate S 0 1) 1 using 1
    exact pentagon.2.symm
  · convert hmem (S.mutate 1) (.single ⟨1, rfl⟩) 1 using 1
    simp [S, pentagonVar, rankTwoSeed, SemifieldSeed.mutate, SemifieldSeed.exchangeVariable, h1,
      Fin.prod_univ_two]

/-- A cluster algebra with only finitely many seeds is of finite type. -/
theorem isFiniteType_of_finite_seeds {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    [Fintype ι] [DecidableEq ι] (S : SemifieldSeed P F ι) (h : {T | S.Reachable T}.Finite) :
    S.IsFiniteType :=
  h.biUnion fun _ _ => Set.finite_range _

end Values

section SmallCases

/-- Two mutations in distinct directions are allowed. -/
theorem reachable_two_steps : ∀ (P : Type) [CoefficientSemifield P] (F : Type) [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin 2)),
    S.Reachable ((S.mutate 0).mutate 1) :=
  fun _ _ _ _ _ S => reachable_mutate_mutate S 0 1

/-- A variable two mutations away is a cluster variable. -/
theorem x_mem_clusterVariables_two : ∀ (P : Type) [CoefficientSemifield P] (F : Type) [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin 2)),
    ((S.mutate 0).mutate 1).x 1 ∈ S.clusterVariables :=
  fun _ _ _ _ _ _ => x_mem_clusterVariables _ _ _ _

/-- The inverse of a cluster variable is a Laurent polynomial. -/
theorem inv_mem_laurentRing : ∀ (P : Type) [CoefficientSemifield P] (F : Type) [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin 1)),
    (S.x 0)⁻¹ ∈ S.laurentRing :=
  fun _ _ _ _ _ S => (mem_laurentRing S 0 0).2.2

/-- The exchange relation on a matrix that is not skew-symmetric: with `b₀₁ = 2`, `b₁₀ = -1` and
`y₁ = u` in the tropical semifield of one generator, mutation at `1` replaces `x₁` by
`(u x₀² + 1) / x₁`. -/
theorem mutate_x_tropical : ∀ (F : Type) [Field F] [Algebra (MonoidAlgebra ℤ (Tropical ℤ)) F]
    (S : SemifieldSeed (Tropical ℤ) F (Fin 2)), S.B = !![0, 2; -1, 0] →
      S.y 1 = Tropical.trop 1 →
        (S.mutate 1).x 1 =
          (SemifieldSeed.coeff (Tropical.trop (1 : ℤ)) * S.x 0 ^ 2 + 1) / S.x 1 := by
  intro F _ _ S hB hy
  have h : (Tropical.trop (1 : ℤ) + 1 : Tropical ℤ) = 1 := by
    apply Tropical.untrop_injective
    simp
  simp [SemifieldSeed.mutate, SemifieldSeed.exchangeVariable, Fin.prod_univ_two, hB, hy, h]

/-- The tropical coefficient rule: with `b₀₁ = 2` and `y = (u⁻¹, 1)` in the tropical semifield of
one generator `u`, mutation at `0` gives `y' = (u, 1)`; with `y = (u, 1)` it gives
`y' = (u⁻¹, u²)`. -/
theorem mutate_y_tropical : ∀ (F : Type) [Field F] [Algebra (MonoidAlgebra ℤ (Tropical ℤ)) F]
    (S : SemifieldSeed (Tropical ℤ) F (Fin 2)), S.B = !![0, 2; -1, 0] →
      (S.y = ![Tropical.trop (-1), 1] → (S.mutate 0).y = ![Tropical.trop 1, 1]) ∧
        (S.y = ![Tropical.trop 1, 1] →
          (S.mutate 0).y = ![Tropical.trop (-1), Tropical.trop 2]) := by
  intro F _ _ S hB
  constructor <;>
  · intro hy
    funext i
    fin_cases i <;> apply Tropical.untrop_injective <;> simp [SemifieldSeed.mutate, hB, hy]

/-- An exchange matrix of type `B₂`, which is not skew-symmetric, occurs in a seed. -/
theorem exists_seed_B_two :
    ∃ S : SemifieldSeed (Fin 0 → Tropical ℤ) (AmbientField (Fin 0 → Tropical ℤ) (Fin 2)) (Fin 2),
      S.B = !![0, 2; -1, 0] :=
  ⟨rankTwoSeed 2 1 two_pos one_pos, rfl⟩

/-- Some cluster algebra of rank two is not of finite type. -/
theorem exists_not_isFiniteType :
    ∃ S : SemifieldSeed (Fin 0 → Tropical ℤ) (AmbientField (Fin 0 → Tropical ℤ) (Fin 2)) (Fin 2),
      ¬ S.IsFiniteType :=
  ⟨_, kronecker_not_isFiniteType⟩

end SmallCases

section SignSkewSymmetric

open SignSeed

variable {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- The seeds of *Cluster algebras II*, whose exchange matrix is only sign-skew-symmetric, are
seeds here if and only if the exchange matrix is skew-symmetrizable. -/
theorem exists_ofSeed_eq_iff (S : SignSeed P F ι) :
    (∃ S' : SemifieldSeed P F ι, ofSeed S' = S) ↔ S.B.IsSkewSymmetrizable :=
  ⟨by rintro ⟨S', rfl⟩; exact S'.skewSymmetrizable,
    fun h => ⟨⟨S.x, S.y, S.B, S.algebraicIndependent, S.generates, h⟩, rfl⟩⟩

variable [Fintype ι] [DecidableEq ι]

/-- The mutations of a seed are its mutations in the sense of *Cluster algebras II*. -/
theorem isMutation_ofSeed_iff (S : SemifieldSeed P F ι) (k : ι) (T : SignSeed P F ι) :
    (ofSeed S).IsMutation k T ↔ T = ofSeed (S.mutate k) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact SignSeed.ext h1 (funext h2) h3
  · rintro rfl
    exact ⟨rfl, fun _ => rfl, rfl⟩

/-- The seeds reachable from a seed are those of a cluster algebra in the sense of *Cluster
algebras II*. -/
theorem isClusterAlgebra_reachable (S₀ : SemifieldSeed P F ι) :
    IsClusterAlgebra (ofSeed '' {S | S₀.Reachable S}) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩ k
    exact ⟨_, ⟨S.mutate k, hS.tail ⟨k, rfl⟩, rfl⟩, (isMutation_ofSeed_iff S k _).2 rfl⟩
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ((reachable_symm hS).trans hT).lift ofSeed
      fun A _ ⟨k, hk⟩ => ⟨k, (isMutation_ofSeed_iff A k _).2 (by rw [hk])⟩

/-- **Cluster algebras with a skew-symmetrizable exchange matrix.** If one exchange matrix of a
cluster algebra in the sense of *Cluster algebras II* is skew-symmetrizable, all its seeds are
seeds here, and they are the seeds reachable from any one of them. -/
theorem exists_eq_reachable {𝒮 : Set (SignSeed P F ι)} (h : IsClusterAlgebra 𝒮)
    {S : SignSeed P F ι} (hS : S ∈ 𝒮) (hB : S.B.IsSkewSymmetrizable) :
    ∃ S₀ : SemifieldSeed P F ι, ofSeed S₀ = S ∧ 𝒮 = ofSeed '' {S | S₀.Reachable S} := by
  obtain ⟨S₀, rfl⟩ := (exists_ofSeed_eq_iff S).2 hB
  refine ⟨S₀, rfl, Set.Subset.antisymm (fun T hT => ?_) ?_⟩
  · have hr := h.2 _ hS _ hT
    clear hT
    induction hr with
    | refl => exact ⟨S₀, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨S, hS, rfl⟩ := ih
      obtain ⟨k, hk⟩ := hstep
      exact ⟨S.mutate k, hS.tail ⟨k, rfl⟩, ((isMutation_ofSeed_iff S k _).1 hk).symm⟩
  · rintro _ ⟨T, hT, rfl⟩
    induction hT with
    | refl => exact hS
    | tail _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨T', hT', hk⟩ := h.1 _ ih k
      rwa [(isMutation_ofSeed_iff _ k T').1 hk] at hT'

/-- **For cluster algebras of finite type the two notions of a seed are the same.** In a cluster
algebra in the sense of *Cluster algebras II* with finitely many cluster variables every exchange
matrix is skew-symmetrizable; so its seeds are seeds here, those reachable from any one of
them. -/
theorem exists_eq_reachable_of_finite {𝒮 : Set (SignSeed P F ι)} (h : IsClusterAlgebra 𝒮)
    (hfin : (⋃ S ∈ 𝒮, Set.range S.x).Finite) {S : SignSeed P F ι} (hS : S ∈ 𝒮) :
    ∃ S₀ : SemifieldSeed P F ι, ofSeed S₀ = S ∧ S₀.IsFiniteType ∧
      𝒮 = ofSeed '' {S | S₀.Reachable S} := by
  have hB : S.B.IsSkewSymmetrizable := by
    refine isSkewSymmetrizable_of_twoFinite (𝓑 := SignSeed.B '' 𝒮) ?_ ?_ ?_ ⟨S, hS, rfl⟩
    · rintro _ ⟨T, hT, rfl⟩ k
      obtain ⟨T', hT', -, -, hB⟩ := h.1 T hT k
      exact ⟨T', hT', hB⟩
    · rintro _ ⟨T, -, rfl⟩
      exact T.signSkewSymmetric
    · rintro _ ⟨T, hT, rfl⟩
      exact abs_mul_le_three_of_finite h hfin hT
  obtain ⟨S₀, h0, rfl⟩ := exists_eq_reachable h hS hB
  refine ⟨S₀, h0, hfin.subset (Set.iUnion₂_subset fun T hT => ?_), rfl⟩
  exact Set.subset_biUnion_of_mem (u := fun S : SignSeed P F ι => Set.range S.x)
    (Set.mem_image_of_mem ofSeed hT)

/-- A seed of *Cluster algebras II* that is not a seed here and has no mutation at `0`: it belongs
to no cluster algebra. -/
theorem exists_signSeed_cyclic (P : Type*) [CoefficientSemifield P] :
    ∃ S : SignSeed P (AmbientField P (Fin 3)) (Fin 3), S.B = !![0, 2, -1; -1, 0, 1; 1, -1, 0] ∧
      ∀ T, ¬ S.IsMutation 0 T := by
  have hB : ¬ StandardForms.ClusterType.IsSignSkewSymmetric
      (matrixMutation id (!![0, 2, -1; -1, 0, 1; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) 0) :=
    fun h => absurd (h 1 2) (by decide)
  refine ⟨⟨AmbientField.var, 1, !![0, 2, -1; -1, 0, 1; 1, -1, 0], algebraicIndependent_var,
    closure_var_eq_top, fun i j => ?_⟩, rfl, fun T hT => hB (hT.2.2 ▸ T.signSkewSymmetric)⟩
  fin_cases i <;> fin_cases j <;> decide

end SignSkewSymmetric

end Cluster.SemifieldSeedTest

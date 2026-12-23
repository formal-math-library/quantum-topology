import Canon.Cluster.ClusterType
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.SemifieldSeed.MutationSystem
import Canon.Lemmas.Cluster.Bipartite.Irreducible
import Canon.Lemmas.Cluster.Bipartite.SourceMutated
import Canon.Lemmas.Cluster.FiniteClusterType.RankTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Tests for the type of a cluster algebra of finite type

* One exchangeable indeterminate: finite type `A₁`, and not `A₂`.
* The quiver `A₂` on two indeterminates: five cluster variables and finite type `A₂`.
* The Kronecker quiver on two indeterminates has infinitely many variables: their values at
  `(1, 1)` grow without bound.  So it has no finite type.
* A seed with frozen variables whose quiver is an oriented triangle is of type `A₃`, which is
  read at a mutated seed only, and not of the affine type of its own counterpart.
* Every seed of indeterminates, half of them frozen, reached from one whose counterpart is of
  finite type has that type, whether skew-symmetric or not; for instance type `B₂`, and then it
  is not of type `A₂`: two types of finite type of the same size are told apart.
* Over a field of two elements there are finitely many elements and still no finite type: the
  cluster is not algebraically independent.
-/

noncomputable section

namespace Cluster.ClusterTypeTest

open SkewSymmetrizableSeed MvPolynomial

/-- The Cartan matrix of type `A₁` is of finite type. -/
theorem isFiniteTypeCartan_A_one : (CartanMatrix.A 1).IsFiniteTypeCartan := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- The Cartan matrix of type `A₃` is of finite type. -/
theorem isFiniteTypeCartan_A_three : (CartanMatrix.A 3).IsFiniteTypeCartan := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- One exchangeable indeterminate. -/
def oneSeed : (Fin 1 → FractionRing (MvPolynomial (Fin 1) ℚ)) ×
    Matrix (Fin 1) (Finset.univ : Finset (Fin 1)) ℤ :=
  (fun i => algebraMap (MvPolynomial (Fin 1) ℚ) _ (X i), 0)

/-- The labels are the exchangeable labels. -/
def labelEquiv (m : ℕ) : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
  Equiv.subtypeUnivEquiv Finset.mem_univ

/-- Indeterminates over `ℚ` are algebraically independent over `ℤ`. -/
theorem algebraicIndependent_int_indeterminates {ι : Type} :
    ∀ alg : Algebra ℤ (FractionRing (MvPolynomial ι ℚ)),
      @AlgebraicIndependent ι ℤ _ (fun i : ι => algebraMap (MvPolynomial ι ℚ)
        (FractionRing (MvPolynomial ι ℚ)) (X i)) _ _ alg := fun alg => by
  rw [algebraicIndependent_iff_injective_aeval]
  have h : (aeval fun i : ι => algebraMap (MvPolynomial ι ℚ)
      (FractionRing (MvPolynomial ι ℚ)) (X i) :
        MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom =
      (algebraMap (MvPolynomial ι ℚ) _).comp (MvPolynomial.map (Int.castRingHom ℚ)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_ <;> simp
  intro a b hab
  refine map_injective (Int.castRingHom ℚ) Int.cast_injective
    (IsFractionRing.injective (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) ?_)
  simpa using (RingHom.congr_fun h a).symm.trans (hab.trans (RingHom.congr_fun h b))

/-- A single exchangeable variable has type `A₁`. -/
theorem hasFiniteClusterType_oneSeed : HasFiniteClusterType oneSeed (CartanMatrix.A 1) := by
  have hx : oneSeed.1 0 ≠ 0 := by
    simp [oneSeed]
  have key : ∀ T, LabelledReachable oneSeed T →
      T.2 = 0 ∧ (T.1 0 = oneSeed.1 0 ∨ T.1 0 = 2 / oneSeed.1 0) := by
    intro T hT
    induction hT with
    | refl => exact ⟨rfl, .inl rfl⟩
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      obtain ⟨k, hk⟩ := k
      obtain rfl : k = 0 := Subsingleton.elim _ _
      refine ⟨Matrix.ext fun i j => ?_, ?_⟩
      · simp [mutationAt, matrixMutation, ih.1]
      · rcases ih.2 with e | e
        · right
          simp [mutationAt, ih.1, e]
          norm_num
        · left
          simp [mutationAt, ih.1, e]
          field_simp
          norm_num
  refine ⟨?_, ⟨fun _ => 1, fun _ => Int.one_pos, fun i j => by
      simp [oneSeed, Cluster.principalPart]⟩,
    isFiniteTypeCartan_A_one,
    ((Set.finite_singleton (oneSeed.1 0)).insert (2 / oneSeed.1 0)).subset ?_,
    oneSeed, .refl, labelEquiv 1, ?_⟩
  · exact algebraicIndependent_int_indeterminates _
  · rintro z ⟨T, hT, i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases (key T hT).2 with e | e <;> simp [e]
  · ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [Matrix.cartanCounterpart, CartanMatrix.A]

/-- It is not of type `A₂`. -/
theorem not_hasFiniteClusterType_oneSeed_A_two :
    ¬ HasFiniteClusterType oneSeed (CartanMatrix.A 2) := by
  rintro ⟨-, -, -, -, T, -, e, -⟩
  simpa using Fintype.card_congr ((labelEquiv 1).symm.trans e)

/-- Two indeterminates with the quiver `A₂` have type `A₂`. -/
theorem hasFiniteClusterType_A_two :
    HasFiniteClusterType (freeRankTwo 1) (CartanMatrix.A 2) :=
  hasFiniteClusterType_free_A_two

/-- The matrix of the Kronecker quiver. -/
def kroneckerMatrix : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, 2; -2, 0] i j

/-- The Kronecker seed at the values `1`. -/
def kronecker : (Fin 2 → ℚ) × Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  (![1, 1], kroneckerMatrix)

/-- The variables of the Kronecker seed are unbounded. -/
theorem exists_kronecker_variable_ge (N : ℕ) :
    ∃ z ∈ clusterVariables kronecker, (N : ℚ) ≤ z := by
  suffices ∀ N : ℕ, ∃ T, LabelledReachable kronecker T ∧
      (T.2 = kroneckerMatrix ∨ T.2 = -kroneckerMatrix) ∧
      ∃ i j : Fin 2, i ≠ j ∧ 1 ≤ T.1 i ∧ T.1 i ≤ T.1 j ∧ (N : ℚ) ≤ T.1 j ∧
        T.1 i ^ 2 + T.1 j ^ 2 + 1 = 3 * T.1 i * T.1 j by
    obtain ⟨T, hT, -, i, j, -, -, -, hN, -⟩ := this N
    exact ⟨_, ⟨T, hT, j, rfl⟩, hN⟩
  intro N
  induction N with
  | zero => exact ⟨kronecker, .refl, .inl rfl, 0, 1, by decide, by simp [kronecker],
      by simp [kronecker], by simp [kronecker], by norm_num [kronecker]⟩
  | succ N ih =>
    obtain ⟨T, hT, hB, i, j, hij, h1, hle, hN, hinv⟩ := ih
    let k : (Finset.univ : Finset (Fin 2)) := ⟨i, Finset.mem_univ i⟩
    refine ⟨mutationAt k T.1 T.2, hT.tail ⟨k, rfl⟩, ?_, j, i, hij.symm, ?_⟩
    · rcases hB with hB | hB
      · right
        ext u v
        obtain ⟨v, hv⟩ := v
        rw [mutationAt, hB]
        fin_cases i <;> fin_cases u <;> fin_cases v <;>
          simp [k, kroneckerMatrix, matrixMutation]
      · left
        ext u v
        obtain ⟨v, hv⟩ := v
        rw [mutationAt, hB]
        fin_cases i <;> fin_cases u <;> fin_cases v <;>
          simp [k, kroneckerMatrix, matrixMutation]
    have hne : T.1 i ≠ 0 := by linarith
    have hval : (mutationAt k T.1 T.2).1 i = 3 * T.1 j - T.1 i := by
      have h2 : (T.1 j ^ 2 + 1) / T.1 i = 3 * T.1 j - T.1 i := by
        rw [div_eq_iff hne]
        linarith
      rw [← h2]
      rcases hB with hB | hB <;> fin_cases i <;> fin_cases j <;>
        simp [k, mutationAt, hB, kroneckerMatrix, Fin.prod_univ_two, add_comm] at hij ⊢
    have hother : (mutationAt k T.1 T.2).1 j = T.1 j := by
      simp [mutationAt, k, Function.update_of_ne hij.symm]
    rw [hval, hother]
    refine ⟨h1.trans hle, by linarith, by push_cast; linarith, ?_⟩
    linear_combination hinv

/-- The Kronecker seed on two indeterminates. -/
def kroneckerSeed : (Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ)) ×
    Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  (fun i => algebraMap (MvPolynomial (Fin 2) ℚ) _ (X i), kroneckerMatrix)

/-- `z` has the value `r` at the point `(1, 1)`. -/
def HasValue (z : FractionRing (MvPolynomial (Fin 2) ℚ)) (r : ℚ) : Prop :=
  ∃ p q : MvPolynomial (Fin 2) ℚ, eval 1 q ≠ 0 ∧
    z * algebraMap _ _ q = algebraMap _ _ p ∧ r * eval 1 q = eval 1 p

/-- A value is unique. -/
theorem HasValue.unique {z r r'} (h : HasValue z r) (h' : HasValue z r') : r = r' := by
  obtain ⟨p, q, hq, hz, hr⟩ := h
  obtain ⟨p', q', hq', hz', hr'⟩ := h'
  have h1 : p * q' = p' * q := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
    (FractionRing (MvPolynomial (Fin 2) ℚ)) (by rw [map_mul, map_mul, ← hz, ← hz']; ring)
  have h2 := congrArg (eval (1 : Fin 2 → ℚ)) h1
  rw [map_mul, map_mul, ← hr, ← hr'] at h2
  exact mul_right_cancel₀ (mul_ne_zero hq hq') (by linear_combination h2)

/-- Values add. -/
theorem HasValue.add {z w r s} (h : HasValue z r) (h' : HasValue w s) :
    HasValue (z + w) (r + s) := by
  obtain ⟨p, q, hq, hz, hr⟩ := h
  obtain ⟨p', q', hq', hz', hr'⟩ := h'
  refine ⟨p * q' + p' * q, q * q', by simp [hq, hq'], ?_, ?_⟩ <;>
    simp only [map_add, map_mul, ← hz, ← hz', ← hr, ← hr'] <;> ring

/-- Values multiply. -/
theorem HasValue.mul {z w r s} (h : HasValue z r) (h' : HasValue w s) :
    HasValue (z * w) (r * s) := by
  obtain ⟨p, q, hq, hz, hr⟩ := h
  obtain ⟨p', q', hq', hz', hr'⟩ := h'
  refine ⟨p * p', q * q', by simp [hq, hq'], ?_, ?_⟩ <;>
    simp only [map_mul, ← hz, ← hz', ← hr, ← hr'] <;> ring

/-- Values invert. -/
theorem HasValue.inv {z r} (h : HasValue z r) (hr0 : r ≠ 0) : HasValue z⁻¹ r⁻¹ := by
  obtain ⟨p, q, hq, hz, hr⟩ := h
  have hp : eval 1 p ≠ 0 := hr ▸ mul_ne_zero hr0 hq
  have hz0 : z ≠ 0 := fun h0 => hp (by
    rw [IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
      (show algebraMap _ _ p = algebraMap _ (FractionRing (MvPolynomial (Fin 2) ℚ)) 0 by
        rw [← hz, h0, zero_mul, map_zero]), map_zero])
  refine ⟨q, p, hp, ?_, ?_⟩
  · rw [← hz, inv_mul_cancel_left₀ hz0]
  · rw [← hr, inv_mul_cancel_left₀ hr0]

/-- Every seed reached from the values has one over it reached from the indeterminates. -/
theorem exists_lift {T : (Fin 2 → ℚ) × Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ}
    (hT : LabelledReachable kronecker T) :
    ∃ U, LabelledReachable kroneckerSeed U ∧ U.2 = T.2 ∧ ∀ i, 0 < T.1 i ∧
      HasValue (U.1 i) (T.1 i) := by
  have one : HasValue 1 1 := ⟨1, 1, by simp, by simp, by simp⟩
  induction hT with
  | refl =>
    refine ⟨kroneckerSeed, .refl, rfl, fun i => ⟨by fin_cases i <;> simp [kronecker],
      X i, 1, by simp, by simp [kroneckerSeed], ?_⟩⟩
    fin_cases i <;> simp [kronecker]
  | @tail V W _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    obtain ⟨U, hU, hB, hval⟩ := ih
    have hprod : ∀ a : Fin 2 → ℕ,
        HasValue (∏ i, U.1 i ^ a i) (∏ i, V.1 i ^ a i) ∧ 0 < ∏ i, V.1 i ^ a i := by
      intro a
      refine ⟨?_, Finset.prod_pos fun i _ => pow_pos (hval i).1 _⟩
      have hpow : ∀ (i : Fin 2) (e : ℕ), HasValue (U.1 i ^ e) (V.1 i ^ e) := fun i e => by
        induction e with
        | zero => simpa using one
        | succ e he => simpa [pow_succ] using he.mul (hval i).2
      simpa [Fin.prod_univ_two] using (hpow 0 (a 0)).mul (hpow 1 (a 1))
    refine ⟨mutationAt k U.1 U.2, hU.tail ⟨k, rfl⟩, by simp only [mutationAt, hB], fun i => ?_⟩
    rcases eq_or_ne i (k : Fin 2) with rfl | hi
    · obtain ⟨h1, h1'⟩ := hprod fun i => (V.2 i k).toNat
      obtain ⟨h2, h2'⟩ := hprod fun i => (-V.2 i k).toNat
      simp only [mutationAt, Function.update_self, hB, div_eq_mul_inv]
      exact ⟨mul_pos (add_pos h1' h2') (inv_pos.2 (hval k).1),
        (h1.add h2).mul ((hval k).2.inv (hval k).1.ne')⟩
    · simp only [mutationAt, Function.update_of_ne hi]
      exact hval i

/-- The Kronecker seed on two indeterminates has infinitely many cluster variables. -/
theorem infinite_clusterVariables_kroneckerSeed : (clusterVariables kroneckerSeed).Infinite := by
  classical
  intro hfin
  let v : FractionRing (MvPolynomial (Fin 2) ℚ) → ℚ := fun z =>
    if h : ∃ r, HasValue z r then h.choose else 0
  obtain ⟨M, hM⟩ := (hfin.image v).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt M
  obtain ⟨z, ⟨T, hT, i, rfl⟩, hzN⟩ := exists_kronecker_variable_ge N
  obtain ⟨U, hU, -, hval⟩ := exists_lift hT
  have hex : ∃ r, HasValue (U.1 i) r := ⟨_, (hval i).2⟩
  have hv : v (U.1 i) = T.1 i := by
    simp only [v, dif_pos hex]
    exact hex.choose_spec.unique (hval i).2
  have := hM ⟨_, ⟨U, hU, i, rfl⟩, hv⟩
  linarith

/-- The Kronecker seed has no finite type. -/
theorem not_hasFiniteClusterType_kronecker {J : Type} [Finite J] [DecidableEq J]
    (A : Matrix J J ℤ) : ¬ HasFiniteClusterType kroneckerSeed A := fun h =>
  infinite_clusterVariables_kroneckerSeed h.2.2.2.1

/-- Over a field of two elements every seed has finitely many variables, and none has a finite
type: its cluster is not independent. -/
theorem not_hasFiniteClusterType_zmod {m : ℕ} {J : Type} [Finite J] [DecidableEq J]
    (S : (Fin (m + 1) → ZMod 2) × Matrix (Fin (m + 1)) (Finset.univ : Finset (Fin (m + 1))) ℤ)
    (A : Matrix J J ℤ) :
    (clusterVariables S).Finite ∧ ¬ HasFiniteClusterType S A := by
  refine ⟨Set.toFinite _, fun h => ?_⟩
  have h2 : (algebraMap ℤ (ZMod 2)) 2 = (algebraMap ℤ (ZMod 2)) 0 := by decide
  exact absurd (h.1.algebraMap_injective h2) (by norm_num)

/-- The seed two mutations away from the quiver of Hernandez and Leclerc of type `A₃`: an
oriented triangle, with frozen variables. -/
def triangle : (Fin (3 + 3) → DoubledField 3) × Matrix (Fin (3 + 3)) (mutableLabels 3) ℤ :=
  let U := mutationAt (mutableEquiv 3 0) indeterminates
    (-hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2})
  mutationAt (mutableEquiv 3 1) U.1 U.2

/-- The triangle has no zero entry off the diagonal. -/
theorem triangle_ne_zero (i j : Fin 3) (h : i ≠ j) :
    Cluster.principalPart triangle.2 (mutableEquiv 3 i) (mutableEquiv 3 j) ≠ 0 := by
  revert h i j
  decide

/-- The type is read at any reachable seed: the triangle has type `A₃`. -/
theorem hasFiniteClusterType_triangle : HasFiniteClusterType triangle (CartanMatrix.A 3) := by
  have hB : (Matrix.of fun i j => (-hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2})
      (Fin.castAdd 3 i) (mutableEquiv 3 j)).IsSkewSymmetrizable :=
    ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩
  have hT : LabelledReachable ((indeterminates (n := 3)),
      -hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2}) triangle :=
    (Relation.ReflTransGen.single ⟨mutableEquiv 3 0, rfl⟩).tail ⟨mutableEquiv 3 1, rfl⟩
  have key : ∀ alg : Algebra ℤ (DoubledField 3),
      @AlgebraicIndependent _ ℤ (DoubledField 3) triangle.1 _ _ alg := fun alg => by
    have h := algebraicIndependent_int_of_labelledReachable hB hT
    convert h
    exact Subsingleton.elim _ _
  refine ⟨key _, ⟨fun _ => 1, fun _ => Int.one_pos, fun a b => ?_⟩,
    isFiniteTypeCartan_A_three, ?_,
    _, labelledReachable_symm hB hT, (mutableEquiv 3).symm, Matrix.ext ?_⟩
  · obtain ⟨i, rfl⟩ := (mutableEquiv 3).surjective a
    obtain ⟨j, rfl⟩ := (mutableEquiv 3).surjective b
    revert i j
    decide
  · obtain ⟨S, f, hS, hf⟩ :=
      exists_isCoefficientImage (-hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2}) hB
    have hfin : S.clusterVariables.Finite := SemifieldSeed.finite_clusterVariables_of_finite_reachable (SemifieldSeed.finite_setOf_reachable S (by
      rw [show S.B = Matrix.of fun i j => (-hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2})
          (Fin.castAdd 3 i) (mutableEquiv 3 j) from Matrix.ext fun i j => (hS.principal i j).symm,
        show (Matrix.of fun i j => (-hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2})
          (Fin.castAdd 3 i) (mutableEquiv 3 j)).cartanCounterpart = CartanMatrix.A 3 by decide]
      exact isFiniteTypeCartan_A_three))
    refine ((hfin.image f).union (Set.finite_range fun s : Fin 3 =>
      indeterminates (Fin.natAdd 3 s))).subset ?_
    rintro z ⟨T, hT', u, rfl⟩
    obtain ⟨S', hS', hT''⟩ := hS.exists_of_reachable hf
      (fun s => indeterminates_ne_zero (Fin.natAdd 3 s)) (hT.trans hT')
    induction u using Fin.addCases with
    | left i => exact Or.inl ⟨S'.x i, Set.mem_biUnion hS' ⟨i, rfl⟩, (hT''.cluster i).symm⟩
    | right s => exact Or.inr ⟨s, (hT''.frozen s).symm⟩
  · intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    show (Cluster.principalPart (-hernandezLeclercMatrix (CartanMatrix.A 3) {0, 2} :
      Matrix (Fin (3 + 3)) {u // u ∈ mutableLabels 3} ℤ)).cartanCounterpart
        (mutableEquiv 3 i) (mutableEquiv 3 j) = _
    fin_cases i <;> fin_cases j <;> rfl

/-- The Cartan matrix of affine type `A₂`, the counterpart of an oriented triangle. -/
def affineTriangle : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, -1; -1, 2, -1; -1, -1, 2]

/-- The affine matrix is not of finite type: its determinant is zero. -/
theorem not_isFiniteTypeCartan_affineTriangle : ¬ affineTriangle.IsFiniteTypeCartan := by
  intro h
  have hd := h.2 Finset.univ
  rw [show affineTriangle.submatrix (fun i : (Finset.univ : Finset (Fin 3)) => (i : Fin 3))
      (fun i : (Finset.univ : Finset (Fin 3)) => (i : Fin 3)) =
      affineTriangle.submatrix (labelEquiv 3) (labelEquiv 3) from rfl,
    Matrix.det_submatrix_equiv_self] at hd
  revert hd
  decide

/-- The counterpart of the triangle itself is affine, and that matrix is not its type. -/
theorem not_hasFiniteClusterType_triangle_affine :
    ¬ HasFiniteClusterType triangle affineTriangle := fun h =>
  not_isFiniteTypeCartan_affineTriangle h.2.2.1

/-- The notion is the source's: if the Cartan counterpart of the principal part is of finite type,
every seed reached from the indeterminates has that type, in particular finitely many cluster
variables. -/
theorem hasFiniteClusterType_of_counterpart {n : ℕ}
    {B : Matrix (Fin (n + n)) (mutableLabels n) ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hB : (Matrix.of fun i j => B (Fin.castAdd n i) (mutableEquiv n j)).IsSkewSymmetrizable)
    (hA : A.IsFiniteTypeCartan)
    (hc : (Matrix.of fun i j => B (Fin.castAdd n i) (mutableEquiv n j)).cartanCounterpart = A)
    {T : (Fin (n + n) → DoubledField n) × Matrix (Fin (n + n)) (mutableLabels n) ℤ}
    (hT : LabelledReachable ((indeterminates (n := n)), B) T) : HasFiniteClusterType T A := by
  obtain ⟨S, f, hS, hf⟩ := exists_isCoefficientImage B hB
  have hfin : S.clusterVariables.Finite :=
    SemifieldSeed.finite_clusterVariables_of_finite_reachable <|
      SemifieldSeed.finite_setOf_reachable S (by
        rw [show S.B = Matrix.of fun i j => B (Fin.castAdd n i) (mutableEquiv n j) from
          Matrix.ext fun i j => (hS.principal i j).symm, hc]
        exact hA)
  have hne : ∀ s : Fin n, indeterminates (Fin.natAdd n s) ≠ 0 := fun s =>
    indeterminates_ne_zero (Fin.natAdd n s)
  have key : ∀ alg : Algebra ℤ (DoubledField n),
      @AlgebraicIndependent _ ℤ (DoubledField n) T.1 _ _ alg := fun alg => by
    have h := algebraicIndependent_int_of_labelledReachable hB hT
    convert h
    exact Subsingleton.elim _ _
  obtain ⟨S₁, hS₁, hT₁⟩ := hS.exists_of_reachable hf hne hT
  obtain ⟨d, hd, hskew⟩ := S₁.skewSymmetrizable
  refine ⟨key _, ⟨d ∘ (mutableEquiv n).symm, fun _ => hd _, fun a b => ?_⟩, hA, ?_,
    _, labelledReachable_symm hB hT, (mutableEquiv n).symm, Matrix.ext fun i j => ?_⟩
  · obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective a
    obtain ⟨j, rfl⟩ := (mutableEquiv n).surjective b
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Cluster.principalPart,
      Matrix.submatrix_apply, id_eq, coe_mutableEquiv]
    rw [hT₁.principal, hT₁.principal]
    exact hskew i j
  · refine ((hfin.image f).union (Set.finite_range fun s : Fin n =>
      indeterminates (Fin.natAdd n s))).subset ?_
    rintro z ⟨U, hU, u, rfl⟩
    obtain ⟨S', hS', hU'⟩ := hS.exists_of_reachable hf hne (hT.trans hU)
    induction u using Fin.addCases with
    | left i => exact Or.inl ⟨S'.x i, Set.mem_biUnion hS' ⟨i, rfl⟩, (hU'.cluster i).symm⟩
    | right s => exact Or.inr ⟨s, (hU'.frozen s).symm⟩
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, ← hc]
    simp only [Matrix.cartanCounterpart, Matrix.of_apply, Cluster.principalPart,
      Matrix.submatrix_apply, id_eq, coe_mutableEquiv]
    exact if_congr (mutableEquiv n).injective.eq_iff rfl rfl

/-- Two indeterminates with the exchange matrix of type `B₂` and two frozen ones beside them. -/
def bTwoMatrix : Matrix (Fin (2 + 2)) (mutableLabels 2) ℤ :=
  Matrix.of fun u k => ![![0, 2], ![-1, 0], ![1, 0], ![0, 1]] u (mutableVertex k)

/-- They have type `B₂`: the principal part is skew-symmetrizable, not skew-symmetric. -/
theorem hasFiniteClusterType_B_two :
    HasFiniteClusterType ((indeterminates (n := 2)), bTwoMatrix) (CartanMatrix.B 2) := by
  refine hasFiniteClusterType_of_counterpart ⟨![1, 2], by decide, by decide⟩ ?_ (by decide) .refl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- In rank two a mutation only changes the sign of the principal part. -/
theorem principalPart_of_labelledReachable_B_two
    {T : (Fin (2 + 2) → DoubledField 2) × Matrix (Fin (2 + 2)) (mutableLabels 2) ℤ}
    (hT : LabelledReachable ((indeterminates (n := 2)), bTwoMatrix) T) :
    Cluster.principalPart T.2 = Cluster.principalPart bTwoMatrix ∨
      Cluster.principalPart T.2 = -Cluster.principalPart bTwoMatrix := by
  induction hT with
  | refl => exact Or.inl rfl
  | @tail U V _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    have hm : Cluster.principalPart (mutationAt k U.1 U.2).2 =
        matrixMutation id (Cluster.principalPart U.2) k := by
      ext i j
      simp [mutationAt, Cluster.principalPart, matrixMutation]
    have h : ∀ k : mutableLabels 2,
        matrixMutation id (Cluster.principalPart bTwoMatrix) k =
            -Cluster.principalPart bTwoMatrix ∧
          matrixMutation id (-Cluster.principalPart bTwoMatrix) k =
            Cluster.principalPart bTwoMatrix := by
      decide
    rw [hm]
    rcases ih with e | e <;> rw [e]
    · exact Or.inr (h k).1
    · exact Or.inl (h k).2

/-- The type is read to the entry: the seed of type `B₂` is not of type `A₂`, though both matrices
are of finite type and of size two. -/
theorem not_hasFiniteClusterType_B_two_A_two :
    ¬ HasFiniteClusterType ((indeterminates (n := 2)), bTwoMatrix) (CartanMatrix.A 2) := by
  rintro ⟨-, -, -, -, T, hT, e, he⟩
  have h : ∀ i j, (Cluster.principalPart bTwoMatrix).cartanCounterpart i j =
      CartanMatrix.A 2 (e i) (e j) := fun i j => by
    rw [← he]
    rcases principalPart_of_labelledReachable_B_two hT with hP | hP <;>
      simp [Matrix.reindex_apply, hP, Matrix.cartanCounterpart]
  have hne : ∀ u v : Fin 2, CartanMatrix.A 2 u v ≠ (-2 : ℤ) := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  exact hne _ _ ((h ⟨0, by decide⟩ ⟨1, by decide⟩).symm.trans (by decide))

end Cluster.ClusterTypeTest

end

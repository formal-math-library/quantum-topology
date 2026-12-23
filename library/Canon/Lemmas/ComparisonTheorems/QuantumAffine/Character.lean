import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSlTwo
import Canon.Lemmas.RootSystem.Highest
import Canon.QuantumGroup.QuantumAffine.ExtendedDatum
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Small representations

At `q = 1` the algebra of Drinfeld's new realisation and the quantum groups have one-dimensional
representations in which the raising and lowering generators vanish and the others take any given
values.  The quantum group of type `A₁^(1)` has a two-dimensional representation.

## Main statements

* `exists_character_quantumAffine`, `exists_character_uq`: the one-dimensional representations.
* `exists_evaluation_uq`: the two-dimensional representation.
* `exists_lift_ringQuot`: the universal property of a quotient of the Laurent polynomials.
-/

namespace ComparisonTheorems.DrinfeldJimbo

open QuantumGroup LaurentPolynomial

/-- The one-dimensional representations at `q = 1` of the algebra of Drinfeld's new realisation. -/
theorem exists_character_quantumAffine {I : Type*} (C : CartanDatum I) (κ : I → ℂˣ) (γ : ℂˣ) :
    ∃ φ : QuantumAffine C 1 →ₐ[ℂ] ℂ,
      (∀ s i, φ (QuantumAffine.k C 1 s i) = (κ i ^ (s : ℤ) : ℂˣ)) ∧
      (∀ s i r, φ (QuantumAffine.x C 1 s i r) = 0) ∧
      ∀ s : ℤˣ, φ (QuantumAffine.cHalf C 1 s) = (γ ^ (s : ℤ) : ℂˣ) := by
  let g : QuantumAffine.Gen I → ℂ := fun a => match a with
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (s, i))) => (κ i ^ (s : ℤ) : ℂˣ)
    | .inr (.inr (.inr s)) => (γ ^ (s : ℤ) : ℂˣ)
  have hq : ∀ i, QuantumAffine.qPow C (1 : ℂˣ) i = 1 := fun i => by simp [QuantumAffine.qPow]
  refine ⟨QuantumAffine.lift g ?_, fun s i => ?_, fun s i r => ?_, fun s => ?_⟩
  · rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [QuantumAffine.freeC, g]
    · simp [mul_comm]
    · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [QuantumAffine.freeK, g]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [QuantumAffine.freeX, g]
    · split <;> simp [QuantumAffine.freeH, g, hq]
    · simp [QuantumAffine.freeH, QuantumAffine.freeX, g]
    · simp [QuantumAffine.freeX, g]
    · simp [QuantumAffine.freeX, g, hq]
    · simp [QuantumAffine.freeX, g]
    · simp [QuantumAffine.freeSerre, QuantumAffine.freeX, g]
  · simp [QuantumAffine.k, QuantumAffine.freeK, g]
  · simp [QuantumAffine.x, QuantumAffine.freeX, g]
  · simp [QuantumAffine.cHalf, QuantumAffine.freeC, g]

/-- The one-dimensional representations at `q = 1` of a quantum group. -/
theorem exists_character_uq {J Λ : Type*} [AddCommGroup Λ] {D : CartanDatum J}
    (R : LatticeDatum D Λ) (χ : Multiplicative Λ →* ℂˣ) :
    ∃ ψ : Uq ℂ 1 R →ₐ[ℂ] ℂ, (∀ i, ψ (Uq.E ℂ 1 R i) = 0) ∧ (∀ i, ψ (Uq.F ℂ 1 R i) = 0) ∧
      ∀ μ, ψ (Uq.K ℂ 1 R μ) = χ (.ofAdd μ) := by
  refine ⟨Uq.lift 0 0 (fun μ => χ (.ofAdd μ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩ <;>
    simp [qSerre]

open CartanDatum in
/-- The highest root of `sl(2)`. -/
private theorem highestRoot_typeA1 : (CartanDatum.typeA 1).highestRoot = ![1] := by
  first
  | exact typeA1_highestRoot
  | exact RootSystem.typeA1_highestRoot
  | exact RootSystem.CartanDatum.typeA1_highestRoot
  | exact highestRoot_eq_of_forall_mem mem_roots_typeA1 (by decide) (by decide)

/-- The coefficients of the null root for `sl(2)`. -/
theorem nullRoot_typeA1 (o : Option (Fin 1)) : nullRoot (CartanDatum.typeA 1) o = 1 := by
  rcases o with _ | i
  · simp [nullRoot]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [nullRoot, highestRoot_typeA1]

/-- The one-dimensional representations at `q = 1` of the quantum affine algebra of `sl(2)`. -/
theorem exists_character_affine (hC : (CartanDatum.typeA 1).IsSimple) (a b : ℂˣ) :
    ∃ ψ : Uq ℂ 1 (RootDatum.rootLattice (extendedDatum hC)) →ₐ[ℂ] ℂ,
      (∀ i, ψ (Uq.E ℂ 1 _ i) = 0) ∧ (∀ i, ψ (Uq.F ℂ 1 _ i) = 0) ∧
      (∀ n : ℤ, ψ (Uq.K ℂ 1 _ (Finsupp.single none n)) = (a ^ n : ℂˣ)) ∧
      (∀ n : ℤ, ψ (Uq.K ℂ 1 _ (Finsupp.single (some 0) n)) = (b ^ n : ℂˣ)) ∧
      ψ (Uq.K ℂ 1 _ (nullRoot (CartanDatum.typeA 1))) = a * b := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_character_uq (RootDatum.rootLattice (extendedDatum hC))
    ((zpowersHom ℂˣ a).comp (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom none)) *
      (zpowersHom ℂˣ b).comp (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (some 0))))
  refine ⟨ψ, h1, h2, fun n => by simp [h3], fun n => by simp [h3], ?_⟩
  simp [h3, nullRoot, highestRoot_typeA1]

/-- The two-dimensional evaluation representation of the quantum group of a datum on two nodes with
the matrix of type `A₁^(1)`. -/
theorem exists_evaluation_uq {D : CartanDatum (Option (Fin 1))} (q : ℂˣ)
    (hq : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)
    (hd : ∀ o, D.d o = 1) (h : D.cartan none (some 0) = -2) :
    ∃ ψ : Uq ℂ q (RootDatum.rootLattice D) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ψ (Uq.E ℂ q _ (some 0)) = !![0, 1; 0, 0] ∧ ψ (Uq.E ℂ q _ none) = !![0, 0; 1, 0] ∧
      ψ (Uq.F ℂ q _ (some 0)) = !![0, 0; 1, 0] ∧ ψ (Uq.F ℂ q _ none) = !![0, 1; 0, 0] ∧
      ∀ μ, ψ (Uq.K ℂ q _ μ) =
        !![(q : ℂ) ^ (μ (some 0) - μ none), 0; 0, (q : ℂ) ^ (μ none - μ (some 0))] := by
  have hq0 := q.ne_zero
  have h' : D.cartan (some 0) none = -2 := by
    have := D.symm none (some 0); simp only [hd, h] at this; omega
  have hp : ∀ μ : Option (Fin 1) →₀ ℤ,
      (RootDatum.rootLattice D).pairing (some 0) μ = 2 * (μ (some 0) - μ none) ∧
      (RootDatum.rootLattice D).pairing none μ = 2 * (μ none - μ (some 0)) := by
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha.1, ha.2, hb.1, hb.2]; simp; constructor <;> ring
    | single p t =>
      have e (o) : (RootDatum.rootLattice D).pairing o (Finsupp.single p t) = t * D.cartan p o := by
        have : Finsupp.single p t = t • (RootDatum.rootLattice D).root p := by
          simp [RootDatum.rootLattice]
        rw [this, map_zsmul, (RootDatum.rootLattice D).pairing_root, hd]; simp
      rw [e, e]
      rcases p with _ | p
      · simp [h, D.cartan_diag]; ring
      · obtain rfl : p = 0 := Subsingleton.elim _ _
        simp [h', D.cartan_diag]; ring
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  let K : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun n => !![(q : ℂ) ^ n, 0; 0, (q : ℂ) ^ (-n)]
  have hK (m n) : K m * K n = K (m + n) := by
    simp [K, zpow_add₀ hq0, mul_comm]
  have hKX (n) : K n * X = ((q ^ (2 * n) : ℂˣ) : ℂ) • (X * K n) := by
    have : (q : ℂ) ^ n = q ^ (2 * n) * q ^ (-n) := by rw [← zpow_add₀ hq0]; congr 1; ring
    simpa [K, X, Matrix.smul_of] using this
  have hKY (n) : K n * Y = ((q ^ (-(2 * n)) : ℂˣ) : ℂ) • (Y * K n) := by
    have : (q : ℂ) ^ (-n) = q ^ (-(2 * n)) * q ^ n := by rw [← zpow_add₀ hq0]; congr 1; ring
    simpa [K, Y, Matrix.smul_of] using this
  have hXY : X * Y - Y * X = ((q : ℂ) - (q⁻¹ : ℂˣ))⁻¹ • (K 1 - K (-1)) := by
    have := inv_mul_cancel₀ hq
    simp only [Units.val_inv_eq_inv_val] at this
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, X, Y, this]
    rw [← neg_sub (q : ℂ), mul_neg, this]
  have hs : ∀ o p, o ≠ p → D.serreExp o p = 3 := by
    rintro (_ | o) (_ | p) hop
    · exact absurd rfl hop
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      simp [CartanDatum.serreExp, h]
    · obtain rfl : o = 0 := Subsingleton.elim _ _
      simp [CartanDatum.serreExp, h']
    · exact absurd (congrArg some (Subsingleton.elim o p)) hop
  have hXX : X * X = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hYY : Y * Y = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hS : ∀ (v : ℂˣ) (M N : Matrix (Fin 2) (Fin 2) ℂ), M * M = 0 → qSerre ℂ v 3 M N = 0 := by
    intro v M N hM
    simp [qSerre, Finset.sum_range_succ, pow_succ, hM, mul_assoc]
  have hne {P : Prop} {i j : Fin 1} (hij : some i ≠ some j) : P :=
    absurd (congrArg some (Subsingleton.elim i j)) hij
  refine ⟨Uq.lift (fun o => o.elim Y fun _ => X) (fun o => o.elim X fun _ => Y)
    (fun μ => K (μ (some 0) - μ none)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [K, Matrix.one_fin_two]
  · intro μ ν
    rw [hK]
    exact congrArg K (by simp; ring)
  · rintro μ (_ | i)
    · rw [(hp μ).2, ← neg_sub (μ (some 0)), mul_neg]; exact hKY _
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [(hp μ).1]; exact hKX _
  · rintro μ (_ | i)
    · rw [(hp μ).2, ← neg_sub (μ (some 0)), mul_neg, neg_neg]; exact hKX _
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [(hp μ).1]; exact hKY _
  · rintro (_ | i)
    · rw [hd, pow_one]
      refine (neg_sub (X * Y) (Y * X)).symm.trans ?_
      rw [hXY, ← smul_neg, neg_sub]
      simp [RootDatum.rootLattice]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [hd, pow_one]
      refine hXY.trans ?_
      simp [RootDatum.rootLattice]
  · rintro (_ | i) (_ | j) hij
    exacts [absurd rfl hij, hYY.trans hYY.symm, hXX.trans hXX.symm, hne hij]
  · rintro (_ | i) j hij <;> rw [hs _ _ hij]
    exacts [hS _ _ _ hYY, hS _ _ _ hXX]
  · rintro (_ | i) j hij <;> rw [hs _ _ hij]
    exacts [hS _ _ _ hXX, hS _ _ _ hYY]
  · simp [X]
  · simp [Y]
  · simp [Y]
  · simp [X]
  · exact fun μ => by simp only [Uq.lift_K, K, neg_sub]

/-- The two-dimensional evaluation representation of the quantum affine algebra of `sl(2)`. -/
theorem exists_evaluation_affine (hC : (CartanDatum.typeA 1).IsSimple) (q : ℂˣ)
    (hq : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) :
    ∃ ψ : Uq ℂ q (RootDatum.rootLattice (extendedDatum hC)) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ψ (Uq.E ℂ q _ (some 0)) = !![0, 1; 0, 0] ∧ ψ (Uq.F ℂ q _ (some 0)) = !![0, 0; 1, 0] ∧
      (∀ n : ℤ, ψ (Uq.K ℂ q _ (Finsupp.single (some 0) n)) =
        !![(q : ℂ) ^ n, 0; 0, (q : ℂ) ^ (-n)]) ∧
      ψ (Uq.K ℂ q _ (nullRoot (CartanDatum.typeA 1))) = 1 := by
  obtain ⟨ψ, h1, -, h2, -, h3⟩ := exists_evaluation_uq (D := extendedDatum hC) q hq
    (by
      rintro (_ | i)
      · simp [extendedDatum, highestRoot_typeA1]; decide
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl)
    (by simp [extendedDatum, highestRoot_typeA1, CartanDatum.corootPairing]; decide)
  refine ⟨ψ, h1, h2, fun n => by simp [h3], ?_⟩
  simp [h3, nullRoot, highestRoot_typeA1, Matrix.one_fin_two]

/-- The relations between the generators of the node `1` in the quantum affine algebra of
`sl(2)`. -/
theorem relations_affine (hC : (CartanDatum.typeA 1).IsSimple) (q : ℂˣ) {B : Type*} [Ring B]
    [Algebra ℂ B] (ψ : Uq ℂ q (RootDatum.rootLattice (extendedDatum hC)) →ₐ[ℂ] B) :
    ψ (Uq.K ℂ q _ (Finsupp.single (some 0) 1)) * ψ (Uq.E ℂ q _ (some 0)) =
        ((q ^ (2 : ℤ) : ℂˣ) : ℂ) •
          (ψ (Uq.E ℂ q _ (some 0)) * ψ (Uq.K ℂ q _ (Finsupp.single (some 0) 1))) ∧
      ψ (Uq.E ℂ q _ (some 0)) * ψ (Uq.F ℂ q _ (some 0)) -
          ψ (Uq.F ℂ q _ (some 0)) * ψ (Uq.E ℂ q _ (some 0)) =
        ((q : ℂ) - (q⁻¹ : ℂˣ))⁻¹ • (ψ (Uq.K ℂ q _ (Finsupp.single (some 0) 1)) -
          ψ (Uq.K ℂ q _ (Finsupp.single (some 0) (-1)))) := by
  constructor
  · have h := congrArg ψ (Uq.K_mul_E (q := q) (R := RootDatum.rootLattice (extendedDatum hC))
      (Finsupp.single (some 0) 1) (some 0))
    have hp : (RootDatum.rootLattice (extendedDatum hC)).pairing (some 0)
        (Finsupp.single (some 0) 1) = 2 :=
      ((RootDatum.rootLattice (extendedDatum hC)).pairing_root (some 0) (some 0)).trans (by
        rw [CartanDatum.cartan_diag]; rfl)
    rwa [map_mul, map_smul, map_mul, hp] at h
  · have h := congrArg ψ (Uq.E_mul_F_sub (k := ℂ) (q := q)
      (R := RootDatum.rootLattice (extendedDatum hC)) (some 0))
    have hd : (extendedDatum hC).d (some 0) = 1 := rfl
    rw [hd, pow_one, map_sub, map_mul, map_mul, map_smul, map_sub] at h
    rw [Finsupp.single_neg]
    exact h

/-- The number `2` is no root of unity. -/
theorem not_isOfFinOrder_two : ¬ IsOfFinOrder (Units.mk0 (2 : ℂ) two_ne_zero) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h
  exact (Nat.one_lt_two_pow hn.ne').ne' (by exact_mod_cast h)

/-- The two-dimensional evaluation representations of the quantum loop algebra of `sl(2)`. -/
theorem exists_evaluation_quantumLoop (q a : ℂˣ) (hq : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) :
    ∃ f : QuantumAffine.QuantumLoop (CartanDatum.typeA 1) q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ r, f (QuantumAffine.toLoop _ q (QuantumAffine.x _ q 1 0 r)) =
        ((a ^ r : ℂˣ) : ℂ) • !![0, 1; 0, 0]) ∧
      (∀ r, f (QuantumAffine.toLoop _ q (QuantumAffine.x _ q (-1) 0 r)) =
        ((a ^ r : ℂˣ) : ℂ) • !![0, 0; 1, 0]) ∧
      ∀ s : ℤˣ, f (QuantumAffine.toLoop _ q (QuantumAffine.k _ q s 0)) =
        !![(q : ℂ) ^ (s : ℤ), 0; 0, (q : ℂ) ^ (-(s : ℤ))] := by
  have h : QuantumAffine.qPow (CartanDatum.typeA 1) q 0 = q := pow_one q
  refine ⟨RingQuot.liftAlgHom ℂ ⟨QuantumAffine.evalRep _ q a (by rwa [h]), ?_⟩, fun r => ?_,
    fun r => ?_, fun s => ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩
    simp [QuantumAffine.evalRep, QuantumAffine.cHalf, QuantumAffine.freeC, QuantumAffine.evalGen]
  · refine (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans ?_
    simp [QuantumAffine.evalRep, QuantumAffine.x, QuantumAffine.freeX, QuantumAffine.evalGen]
  · refine (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans ?_
    simp [QuantumAffine.evalRep, QuantumAffine.x, QuantumAffine.freeX, QuantumAffine.evalGen]
  · refine (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [QuantumAffine.evalRep, QuantumAffine.k,
      QuantumAffine.freeK, QuantumAffine.evalGen, h]

/-- A quotient of the Laurent polynomials over an algebra `A`: a map from `A` extends to it by any
unit that commutes with its image and satisfies the relations. -/
theorem exists_lift_ringQuot {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (r : A[T;T⁻¹] → A[T;T⁻¹] → Prop) (f : A →ₐ[ℂ] B) (u : Bˣ) (hu : ∀ a, Commute (f a) u)
    (hr : ∀ g : A[T;T⁻¹] →ₐ[ℂ] B, (∀ a, g (C a) = f a) → (∀ n : ℤ, g (T n) = (u ^ n : Bˣ)) →
      ∀ x y, r x y → g x = g y) :
    ∃ g : RingQuot r →ₐ[ℂ] B, (∀ a, g (RingQuot.mkAlgHom ℂ r (C a)) = f a) ∧
      ∀ n : ℤ, g (RingQuot.mkAlgHom ℂ r (T n)) = (u ^ n : Bˣ) := by
  let g : A[T;T⁻¹] →ₐ[ℂ] B := AddMonoidAlgebra.liftNCAlgHom f
    ((Units.coeHom B).comp (zpowersHom Bˣ u)) fun a n => by
      simpa using (hu a).units_zpow_right n.toAdd
  have h1 : ∀ a, g (C a) = f a := fun a => (AddMonoidAlgebra.liftNC_single (f : A →+ B)
    ((Units.coeHom B).comp (zpowersHom Bˣ u)) (0 : ℤ) a).trans (by simp)
  have h2 : ∀ n : ℤ, g (T n) = (u ^ n : Bˣ) := fun n =>
    (AddMonoidAlgebra.liftNC_single (f : A →+ B)
      ((Units.coeHom B).comp (zpowersHom Bˣ u)) n (1 : A)).trans (by simp)
  exact ⟨RingQuot.liftAlgHom ℂ ⟨g, @(hr g h1 h2)⟩,
    fun a => (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (h1 a),
    fun n => (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (h2 n)⟩

end ComparisonTheorems.DrinfeldJimbo

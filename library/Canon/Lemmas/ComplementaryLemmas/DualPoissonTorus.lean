import Canon.Algebra.Lie.Bialgebra.TangentPair
import Canon.Lemmas.Lie.LogTorus
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# Subgroups of the square of the multiplicative group

For the classical r-matrix `r = -½ x ⊗ x` of `𝔾_m = Spec ℚ[T, T⁻¹]` the dual of the Lie algebra
embeds in the pairs `(-s x, s x)`, the Lie algebra of the subgroup `{(p, p⁻¹)}` of `𝔾_m × 𝔾_m`.

## Main results

* `ComplementaryLemmas.DualPoissonTorus.isHopfIdeal_antidiagonal`: the equation `p q = 1` defines a
  subgroup.
* `ComplementaryLemmas.DualPoissonTorus.tangentPair_antidiagonal_iff`: its Lie algebra is the image of the
  dual.
* `ComplementaryLemmas.DualPoissonTorus.isHopfIdeal_ker_counit`: the functions that vanish at the unit
  define a subgroup.
-/

noncomputable section

namespace ComplementaryLemmas.DualPoissonTorus

open TensorProduct HopfAlgebra LaurentPolynomial HopfAlgebra.LogTorus

section Unit

variable {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- The functions that vanish at the unit form a Hopf ideal. -/
theorem isHopfIdeal_ker_counit : (RingHom.ker (Bialgebra.counitAlgHom R A)).IsHopfIdeal R := by
  set I := RingHom.ker (Bialgebra.counitAlgHom R A)
  have hI : ∀ a : A, Ideal.Quotient.mkₐ R I a = algebraMap R _ (Coalgebra.counit a) := fun a => by
    rw [← AlgHom.commutes (Ideal.Quotient.mkₐ R I), ← sub_eq_zero, ← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  have key : ∀ x : A ⊗[R] A,
      TensorProduct.map (I.restrictScalars R).mkQ (I.restrictScalars R).mkQ x =
        Coalgebra.counit (R := R)
          (TensorProduct.lid R A ((Coalgebra.counit (R := R)).rTensor A x)) •
          TensorProduct.map (I.restrictScalars R).mkQ (I.restrictScalars R).mkQ (1 ⊗ₜ 1) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_smul]
    | tmul a b =>
      have h : ∀ a : A, (I.restrictScalars R).mkQ a =
          Coalgebra.counit (R := R) a • (I.restrictScalars R).mkQ 1 := fun a => by
        refine (hI a).trans ?_
        rw [Algebra.algebraMap_eq_smul_one]
        rfl
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, h a, h b, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, smul_eq_mul, TensorProduct.smul_tmul_smul]
  refine (Ideal.isHopfIdeal_iff R I).mpr ⟨⟨fun x hx => hx, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [key, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul,
      show Coalgebra.counit (R := R) x = 0 from hx, zero_smul]
  · exact (counit_antipode x).trans hx

variable (R A) in
/-- The zero Poisson bracket on a commutative Hopf algebra. -/
def zeroPoisson : PoissonHopfAlgebra R A where
  bracket := 0
  bracket_self _ := rfl
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp
  comul_bracket _ _ := by
    have h0 : TensorProduct.lift (0 : A →ₗ[R] A →ₗ[R] A) = 0 :=
      TensorProduct.ext' fun _ _ => by simp
    simp [PoissonAlgebra.tensorBracket, h0, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right]

end Unit

/-- The equation `p q = 1` of `{(p, p⁻¹)} ⊆ 𝔾_m × 𝔾_m`. -/
def antidiagonal : O ⊗[ℚ] O := T 1 ⊗ₜ T 1 - 1

/-- `(1, 1)` satisfies the equation. -/
theorem counit_antidiagonal : Coalgebra.counit (R := ℚ) antidiagonal = 0 := by
  simp only [antidiagonal, map_sub, TensorProduct.counit_tmul, counit_T',
    Algebra.TensorProduct.one_def, smul_eq_mul, mul_one]
  erw [Bialgebra.counit_one]; simp

/-- The equation `p q = 1` defines a subgroup of `𝔾_m × 𝔾_m`. -/
theorem isHopfIdeal_antidiagonal : (Ideal.span {antidiagonal}).IsHopfIdeal ℚ := by
  refine (Ideal.isHopfIdeal_iff ℚ _).mpr ⟨⟨fun f hf => ?_, fun f hf => ?_⟩, fun f hf => ?_⟩ <;>
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  · exact (Bialgebra.counit_mul (R := ℚ) g antidiagonal).trans
      ((congrArg _ counit_antidiagonal).trans (mul_zero _))
  · set q := Ideal.Quotient.mkₐ ℚ (Ideal.span {antidiagonal})
    have hq : q (T 1 ⊗ₜ T 1) = 1 := by
      rw [← sub_eq_zero, ← map_one q, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hc : Coalgebra.comul (R := ℚ) antidiagonal =
        (T 1 ⊗ₜ[ℚ] T 1 : O ⊗[ℚ] O) ⊗ₜ[ℚ] (T 1 ⊗ₜ[ℚ] T 1 : O ⊗[ℚ] O) - 1 := by
      rw [antidiagonal, map_sub, TensorProduct.comul_tmul]
      erw [comul_T']
      rw [show Coalgebra.comul (R := ℚ) (1 : O ⊗[ℚ] O) = 1 from
        Bialgebra.comul_one (R := ℚ) (A := O ⊗[ℚ] O)]
      rfl
    change Algebra.TensorProduct.map q q (Coalgebra.comul (R := ℚ) (g * antidiagonal)) = 0
    rw [show Coalgebra.comul (R := ℚ) (g * antidiagonal) =
      Coalgebra.comul g * Coalgebra.comul antidiagonal from
        Bialgebra.comul_mul (R := ℚ) g antidiagonal, map_mul, hc, map_sub, map_one,
      Algebra.TensorProduct.map_tmul, hq]
    exact (congrArg _ (sub_self _)).trans (mul_zero _)
  · erw [antipode_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have : antipode ℚ antidiagonal = -(T (-1) ⊗ₜ T (-1)) * antidiagonal := by
      have h1 : antipode ℚ (T 1 ⊗ₜ[ℚ] T 1 : O ⊗[ℚ] O) = T (-1) ⊗ₜ T (-1) := by
        rw [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul, antipode_T']
      have h2 : antipode ℚ (1 : O ⊗[ℚ] O) = 1 := by erw [antipode_one]
      have h3 : (T (-1) ⊗ₜ[ℚ] T (-1) : O ⊗[ℚ] O) * (T 1 ⊗ₜ T 1) = 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← T_add, show (-1 : ℤ) + 1 = 0 by norm_num,
          T_zero, ← Algebra.TensorProduct.one_def]
      rw [antidiagonal, map_sub, h1, h2]
      linear_combination h3
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- The derivation rule of a tangent vector of `𝔾_m`. -/
theorem toDual_mul (X : TangentLieAlgebra ℚ Gm) (a b : O) :
    TangentLieAlgebra.toDual ℚ Gm X (a * b) =
      Coalgebra.counit (R := ℚ) a * TangentLieAlgebra.toDual ℚ Gm X b +
        TangentLieAlgebra.toDual ℚ Gm X a * Coalgebra.counit (R := ℚ) b := X.2 a b

/-- `(X ⊗ ε + ε ⊗ Y)(g (T ⊗ T - 1)) = ε(g) (X(T) + Y(T))`. -/
theorem tangentPair_mul_antidiagonal (X Y : TangentLieAlgebra ℚ Gm) (g : O ⊗[ℚ] O) :
    tangentPair Gm X Y (g * antidiagonal) = Coalgebra.counit (R := ℚ) g *
      (TangentLieAlgebra.toDual ℚ Gm X (T 1) + TangentLieAlgebra.toDual ℚ Gm Y (T 1)) := by
  induction g using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
  | tmul a b =>
    simp only [antidiagonal, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.TensorProduct.one_def, map_sub, tangentPair, TensorProduct.lift.tmul,
      LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      TensorProduct.counit_tmul, smul_eq_mul]
    rw [toDual_mul, toDual_mul, Bialgebra.counit_mul, Bialgebra.counit_mul, counit_T']
    ring

/-- `r₊ξ = -½ ξ(x) x`. -/
theorem rplus (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) :
    TensorProduct.lid ℚ _ (ξ.rTensor _ rGm) = (-(1 / 2) * ξ x) • x := by
  simp [rGm, mul_smul]

/-- `(1 ⊗ ξ) r = -½ ξ(x) x`, so `r₋ξ = ½ ξ(x) x`. -/
theorem rminus (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) :
    TensorProduct.rid ℚ _ (ξ.lTensor _ rGm) = (-(1 / 2) * ξ x) • x := by
  simp [rGm, mul_smul]

/-- The Lie algebra of `{(p, p⁻¹)}` is the image `{(r₊ξ, r₋ξ)}` of the dual of the Lie algebra. -/
theorem tangentPair_antidiagonal_iff (X Y : TangentLieAlgebra ℚ Gm) :
    (∀ f ∈ Ideal.span {antidiagonal}, tangentPair Gm X Y f = 0) ↔
      ∃ ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm), X = TensorProduct.lid ℚ _ (ξ.rTensor _ rGm) ∧
        Y = -TensorProduct.rid ℚ _ (ξ.lTensor _ rGm) := by
  have key : (∀ f ∈ Ideal.span {antidiagonal}, tangentPair Gm X Y f = 0) ↔
      TangentLieAlgebra.toDual ℚ Gm X (T 1) + TangentLieAlgebra.toDual ℚ Gm Y (T 1) = 0 := by
    constructor
    · intro h
      have := h (1 * antidiagonal) (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      erw [tangentPair_mul_antidiagonal] at this
      rwa [show Coalgebra.counit (R := ℚ) (1 : O ⊗[ℚ] O) = 1 from
        Bialgebra.counit_one (R := ℚ) (A := O ⊗[ℚ] O), one_mul] at this
    · intro h f hf
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [tangentPair_mul_antidiagonal, h, mul_zero]
  refine key.trans ⟨fun h => ⟨(-2 * TangentLieAlgebra.toDual ℚ Gm X (T 1)) • evT, ?_, ?_⟩, ?_⟩
  · rw [rplus, LinearMap.smul_apply, evT_x]
    conv_lhs => rw [tangent_eq X]
    congr 1; simp only [smul_eq_mul]; ring
  · rw [rminus, LinearMap.smul_apply, evT_x]
    conv_lhs => rw [tangent_eq Y]
    rw [← neg_smul]; congr 1; simp only [smul_eq_mul]; linarith
  · rintro ⟨ξ, rfl, rfl⟩
    rw [rplus, rminus]
    simp

/-- The Lie algebra of the trivial subgroup is zero. -/
theorem tangentPair_ker_counit_iff (X Y : TangentLieAlgebra ℚ Gm) :
    (∀ f ∈ RingHom.ker (Bialgebra.counitAlgHom ℚ (O ⊗[ℚ] O)), tangentPair Gm X Y f = 0) ↔
      X = 0 ∧ Y = 0 := by
  have h1 : ∀ Z : TangentLieAlgebra ℚ Gm, TangentLieAlgebra.toDual ℚ Gm Z 1 = 0 := fun Z => by
    simpa [T_zero] using tangent_T Z 0
  have hc : Coalgebra.counit (R := ℚ) (1 : O) = 1 := Bialgebra.counit_one
  have hm : ∀ a b : O, Coalgebra.counit (R := ℚ) a * Coalgebra.counit (R := ℚ) b = 0 →
      a ⊗ₜ[ℚ] b ∈ RingHom.ker (Bialgebra.counitAlgHom ℚ (O ⊗[ℚ] O)) := fun a b h => by
    rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul, smul_eq_mul,
      mul_comm]
    exact h
  have ht : Coalgebra.counit (R := ℚ) (T 1 - 1 : O) = 0 := by
    rw [map_sub, counit_T', hc, sub_self]
  have hp : ∀ a b : O, tangentPair Gm X Y (a ⊗ₜ b) =
      TangentLieAlgebra.toDual ℚ Gm X a * Coalgebra.counit b +
        Coalgebra.counit a * TangentLieAlgebra.toDual ℚ Gm Y b := fun a b => rfl
  refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
  · have := h ((T 1 - 1) ⊗ₜ 1) (hm _ _ (by rw [ht, zero_mul]))
    rw [hp, ht, hc, map_sub, h1, sub_zero, mul_one, zero_mul, add_zero] at this
    rw [tangent_eq X, this, zero_smul]
  · have := h (1 ⊗ₜ (T 1 - 1)) (hm _ _ (by rw [ht, mul_zero]))
    rw [hp, ht, hc, h1, map_sub, h1, sub_zero, one_mul, mul_zero, zero_add] at this
    rw [tangent_eq Y, this, zero_smul]
  · rintro ⟨rfl, rfl⟩ f -
    have : tangentPair Gm 0 0 = 0 := TensorProduct.ext' fun a b => by simp [tangentPair]
    rw [this, LinearMap.zero_apply]

/-- The tensor `r = -½ x ⊗ x` solves the classical Yang–Baxter equation. -/
theorem isClassicalYangBaxter_rGm : LieAlgebra.IsClassicalYangBaxter ℚ rGm := by
  rw [rGm, TensorProduct.smul_tmul']
  simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter]

/-- The symmetrisation of `r = -½ x ⊗ x` is nondegenerate and invariant. -/
theorem isInvariantPairing_rGm :
    LieAlgebra.IsInvariantPairing ℚ (rGm + TensorProduct.comm ℚ _ _ rGm) := by
  have h : rGm + TensorProduct.comm ℚ _ _ rGm = (-1 : ℚ) • (x ⊗ₜ[ℚ] x) := by
    rw [rGm, map_smul, TensorProduct.comm_tmul, ← add_smul]
    norm_num
  rw [h]
  exact (isClassicalTwist_smul_tmul (by norm_num)).1

/-- The tangent vectors `(r₊ξ, r₋ξ)` are the multiples `ξ(x) (-½ x, ½ x)`. -/
theorem tangentPair_rGm (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) (f : O ⊗[ℚ] O) :
    ξ (tangentPair Gm ((-(1 / 2) : ℚ) • x) ((1 / 2 : ℚ) • x) f • x) =
      tangentPair Gm (TensorProduct.lid ℚ _ (ξ.rTensor _ rGm))
        (-TensorProduct.rid ℚ _ (ξ.lTensor _ rGm)) f := by
  rw [rplus, rminus]
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f g hf hg => simp only [map_add, add_smul, ← hf, ← hg]
  | tmul a b =>
    simp [tangentPair]
    ring

end ComplementaryLemmas.DualPoissonTorus

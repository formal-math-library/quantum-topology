import Canon.DAHA.TypeA.JonesPolynomial
import Canon.DAHA.TypeA.Algebra.Sanity
import Canon.DAHA.TypeA.Operators.Sanity
import Canon.DAHA.TypeA.Polynomial.Sanity
import Canon.DAHA.TypeA.Macdonald.Sanity
import Canon.DAHA.TypeA.Superpolynomial
import Canon.Lemmas.DAHA.TypeA.ColumnTrefoil
import Canon.Lemmas.DAHA.TypeA.ModularColumn
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.DAHA.TypeA.TauValues
import Canon.Lemmas.DAHA.TypeA.StableDunkl
import Canon.Lemmas.DAHA.TypeA.WeightComparison
import Canon.Lemmas.DAHA.TypeA.WeightReverse
import Canon.Lemmas.DAHA.TypeA.WeightTau
import Canon.Lemmas.DAHA.TypeA.WeightWord
import Canon.Lemmas.FurtherTheory.IteratedJones.CableDegree
import Canon.Lemmas.FurtherTheory.OneBoxMacdonald
import Canon.Lemmas.FurtherTheory.TorusWordValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the DAHA-Jones values

The matrices of the letters and of both words of `σ`, the braid relation in both forms of the
automorphisms, the words of torus knots, the value `1` of the unknot, and the values of `T(1,1)`
for the colour `X_1`, and of the trefoil in two variables.
-/

namespace DAHA.TypeA.JonesPolynomialSanity

variable {K : Type*} [Field K] {n : ℕ}

open FreeGroup in
/-- The matrices of the letters and of `σ = τ₊ τ₋⁻¹ τ₊`. -/
theorem modularImage_values :
    (modularImage (of 0)).1 = !![1, 1; 0, 1] ∧ (modularImage (of 1)).1 = !![1, 0; 1, 1] ∧
      (modularImage (of 0 * (of 1)⁻¹ * of 0)).1 = !![0, 1; -1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [modularImage, upperLetter]
  · simp [modularImage, lowerLetter]
  · decide

open FreeGroup in
/-- The letters go to `τ₊` and `τ₋`, and a product of words to the composite. -/
theorem tauWord_values (r v : Kˣ) (a b : FreeGroup (Fin 2)) (z : Algebra n (r ^ 2) v) :
    tauWord n r v (of 0) = tauPlus r ∧ tauWord n r v (of 1) = tauMinus r ∧
      tauWord n r v (a * b) z = tauWord n r v a (tauWord n r v b z) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [tauWord]

open FreeGroup in
/-- On the weight lattice the letters go to `τ₊` and `τ₋`. -/
theorem weightTauWord_values (u v : Kˣ) :
    weightTauWord n u v (of 0) = weightTauPlus n u v ∧
      weightTauWord n u v (of 1) = weightTauMinus n u v := by
  refine ⟨?_, ?_⟩ <;> simp [weightTauWord]

/-- The value of the trivial word is `1`. -/
theorem jonesValue_one (r v : Kˣ) (P : Laurent K n) (h : evalRho v P ≠ 0) :
    (evaluation n (r ^ 2) v (tauWord n r v 1 (scaledOfLaurent P)) /
        evalRho v P) = 1 := by
  simp [PolynomialSanity.evaluation_ofLaurent, h]

/-- On the weight lattice the value of the trivial word is `1`. -/
theorem weightQuotient_one (u v : Kˣ) (P : Laurent K n) (h : evalRho v P ≠ 0) :
    weightEvaluation n u v (weightTauWord n u v 1 (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P = 1 := by
  simp [PolynomialSanity.weightEvaluation_toWeight,
    PolynomialSanity.evaluation_ofLaurent, h]

/-- `f(X)` for the variable `X_1` is `X_1`. -/
theorem ofLaurent_eps (q e v : Kˣ) (hn : 0 < n + 1) :
    (scaledOfLaurent (mon (eps ⟨0, hn⟩)) : ScaledAlgebra n q e v) = (xUnit : (ScaledAlgebra n q e v)ˣ) := by
  have hx : xMonomial (Multiplicative.ofAdd (eps (⟨0, hn⟩ : Fin (n + 1)))) =
      (xUnit : (ScaledAlgebra n q e v)ˣ) := by
    simp only [xMonomial, MonoidHom.comp_apply]
    rw [show (MulEquiv.piMultiplicative fun _ : Fin (n + 1) => ℤ).toMonoidHom
        (Multiplicative.ofAdd (eps ⟨0, hn⟩)) =
        Pi.mulSingle (M := fun _ : Fin (n + 1) => Multiplicative ℤ) ⟨0, hn⟩
          (Multiplicative.ofAdd 1) from ?_,
      MonoidHom.noncommPiCoprod_mulSingle]
    · simp [x, Words.lift_zero]
    · funext k
      by_cases hk : k = ⟨0, hn⟩
      · subst hk; simp [eps]
      · have hk' : k ≠ 0 := hk
        simp [eps, hk']
  simp only [scaledOfLaurent, mon, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
    Units.coeHom_apply, hx]

/-- In one variable `T(1,1)` with colour `X` has value `q^(-1/2)`. -/
theorem jonesValue_one_one (r v : Kˣ) :
    (evaluation 0 (r ^ 2) v
        (tauWord 0 r v (FreeGroup.of 1) (scaledOfLaurent (mon (eps 0) : Laurent K 0))) /
        evalRho v (mon (eps 0) : Laurent K 0)) = (↑r⁻¹ : K) := by
  obtain ⟨hx, hp, -⟩ := polynomialRep_units 0 (r ^ 2) 1 v
  have hτ : tauMinus r ((xUnit : (Algebra 0 (r ^ 2) v)ˣ) : Algebra 0 (r ^ 2) v) =
      ((scalar _ r * y 0 * xUnit : (Algebra 0 (r ^ 2) v)ˣ) : Algebra 0 (r ^ 2) v) :=
    congrArg Units.val (xHom_apply r).1
  have h0 : evalRho v (mon (eps 0) : Laurent K 0) = 1 := by
    simp [evalRho, mon, rhoScalar, eps]
  rw [(tauWord_values r v 1 1 0).2.1, show (0 : Fin 1) = ⟨0, Nat.one_pos⟩ from rfl,
    ofLaurent_eps _ _ _ Nat.one_pos, hτ, ← show (0 : Fin 1) = ⟨0, Nat.one_pos⟩ from rfl, h0,
    div_one]
  have e1 : polynomialRep 0 (r ^ 2) v (xUnit : (Algebra 0 (r ^ 2) v)ˣ) 1 = mon (eps 0) := by
    refine (LinearMap.congr_fun (congrArg Units.val hx) 1).trans ?_
    simp [monUnit_apply]
  have e2 : ∀ f, polynomialRep 0 (r ^ 2) v (piUnit : (Algebra 0 (r ^ 2) v)ˣ) f =
      scaledShift (r ^ 2) 1 f := fun f => LinearMap.congr_fun (congrArg Units.val hp) f
  simp [scaledEvaluation, y, Words.down, scalar, e1, e2, shift_mon]
  simp [evalRho, mon, rhoScalar, shiftScalar, eps, rotate]
  field_simp

/-- In two variables on the weight lattice `T(1,1)` with colour `X_1` has value
`q^(-1/4) t^(-1/2)`. -/
theorem weightQuotient_one_one (u v : Kˣ) :
    weightEvaluation 1 u v (weightTauWord 1 u v (FreeGroup.of 1)
        (toWeight 1 u v (scaledOfLaurent (mon (eps 0) : Laurent K 1)))) /
        evalRho v (mon (eps 0) : Laurent K 1) =
      (↑u⁻¹ : K) * (↑v⁻¹ : K) := by
  obtain ⟨hx, hp, ht⟩ := polynomialRep_units 1 (u ^ (2 * (1 + 1))) (u ^ 2) v
  have hτ : weightTauMinus 1 u v (toWeight 1 u v
      ((xUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) :
        ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)) =
      toWeight 1 u v ((scalar _ (u ^ 1) * y 0 * xUnit :
        (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v) :=
    (descend_toWeight _ _ _).trans
      (congrArg (toWeight 1 u v) (congrArg Units.val (xHom_apply _).1))
  rw [(weightTauWord_values u v).2, show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
    ofLaurent_eps _ _ _ (by omega), hτ, PolynomialSanity.weightEvaluation_toWeight,
    ← show (0 : Fin 2) = ⟨0, by omega⟩ from rfl]
  have e1 : scaledRep 1 (u ^ (2 * (1 + 1))) (u ^ 2) v
      (xUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) 1 = mon (eps 0) := by
    refine (LinearMap.congr_fun (congrArg Units.val hx) 1).trans ?_
    simp [monUnit_apply]
  have e2 : ∀ f, scaledRep 1 (u ^ (2 * (1 + 1))) (u ^ 2) v
      (piUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) f =
      scaledShift (u ^ (2 * (1 + 1))) (u ^ 2) f :=
    fun f => LinearMap.congr_fun (congrArg Units.val hp) f
  have e3 : scaledRep 1 (u ^ (2 * (1 + 1))) (u ^ 2) v
      (tUnit 0 : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) (mon (eps 0)) =
      (↑v⁻¹ : K) • mon (eps 1) := by
    refine (LinearMap.congr_fun (congrArg Units.val (ht 0)) _).trans ?_
    rw [heckeUnit_apply v Nat.one_pos]
    show demazureLusztig v (0 : Fin 1) (mon (eps 0)) = _
    refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero 0)) ?_
    rw [demazureLusztig_spec, simpleSwap_mon]
    have hs : swapExponent (0 : Fin 1) (eps 0) = eps 1 := by
      rw [swapExponent_eps]; simp
    have hm : (mon (root (0 : Fin 1)) * mon (eps 1) : Laurent K 1) = mon (eps 0) := by
      rw [mon_mul]; congr 1; simp [root]
    simp at hs ⊢
    simp only [hs, sub_mul, one_mul, hm]
    module
  simp [scaledEvaluation, y, Words.down, scalar, e1, e2, e3, shift_mon, rotate_eps]
  simp [evalRho, mon, rhoScalar, shiftScalar, eps, Fin.sum_univ_two]
  field_simp

/-- `T` on `X_1²` in two variables. -/
theorem demazureLusztig_X1_sq (v : Kˣ) :
    demazureLusztig v (0 : Fin 1) (mon ![2, 0] : Laurent K 1) =
      (↑v⁻¹ : K) • mon ![0, 2] - ((v : K) - ↑v⁻¹) • mon ![1, 1] := by
  have hd : dividedDifference (0 : Fin 1) (mon ![2, 0] : Laurent K 1) =
      -(mon ![1, 1] + mon ![0, 2]) := by
    rw [mon, ← AddMonoidAlgebra.basis_apply, dividedDifference, Module.Basis.constr_basis]
    show mon ![2, 0] * geomQuotient (root 0) (Int.negSucc 1) = _
    simp only [geomQuotient, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_neg,
      mul_add, mon, AddMonoidAlgebra.single_mul_single, mul_one, neg_inj]
    congr 2 <;> (funext j; fin_cases j <;> simp [root, eps])
  have hs : simpleSwap (0 : Fin 1) (mon ![2, 0] : Laurent K 1) = mon ![0, 2] := by
    simp only [simpleSwap, mon, AddMonoidAlgebra.domCongr_single]
    congr 1
    funext j; fin_cases j <;> simp [swapExponent]
  simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, hd, hs]
  module

open FreeGroup in
/-- The trefoil in two variables: the word `τ₊ τ₋²` has first column `(3, 2)` and colour `X_1`
gives `q^(-3) t^(-2) (1 + q t - q t²)`, the value of `1 + q t + a q` at `a = -t²`. -/
theorem jonesValue_trefoil (r v : Kˣ) :
    (modularImage (of 0 * of 1 * of 1)).1 = !![3, 1; 2, 1] ∧
    (evaluation 1 (r ^ 2) v
        (tauWord 1 r v (of 0 * of 1 * of 1) (scaledOfLaurent (mon (eps 0) : Laurent K 1))) /
        evalRho v (mon (eps 0) : Laurent K 1)) =
      ((r⁻¹ ^ 6 * v⁻¹ ^ 4 : Kˣ) : K) *
        (1 + (r : K) ^ 2 * (v : K) ^ 2 - (r : K) ^ 2 * (v : K) ^ 4) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨hx, hp, ht⟩ := polynomialRep_units 1 (r ^ 2) 1 v
  let A := Algebra 1 (r ^ 2) v
  have hM : Units.map ((tauMinus r : A ≃ₐ[K] A) : A →* A) (y 0) = y 0 :=
    map_y_zero (xHom_apply r).2.1 (xHom_apply r).2.2
  have hP : Units.map ((tauPlus r : A ≃ₐ[K] A) : A →* A) (y 0) =
      scalar _ r⁻¹ * x 0 * y 0 :=
    Units.ext (AlgebraSanity.tauPlus_values (n := 1) r v 0).2
  have hX : Units.map ((tauPlus r : A ≃ₐ[K] A) : A →* A) xUnit = xUnit :=
    (piHom_apply r⁻¹).1
  have key : Units.map ((tauWord 1 r v (of 0 * of 1 * of 1) : A ≃ₐ[K] A) : A →* A) xUnit =
      x 0 * y 0 * x 0 * y 0 * x 0 := by
    have h : ∀ (f g : A ≃ₐ[K] A) (w : Aˣ), Units.map ((f * g : A ≃ₐ[K] A) : A →* A) w =
        Units.map (f : A →* A) (Units.map (g : A →* A) w) := fun _ _ _ => Units.ext rfl
    have h1 : Units.map ((tauMinus r : A ≃ₐ[K] A) : A →* A) xUnit =
        scalar _ r * y 0 * xUnit := (xHom_apply r).1
    rw [(tauWord 1 r v).map_mul, (tauWord 1 r v).map_mul, h, h, (tauWord_values r v 1 1 0).1,
      (tauWord_values r v 1 1 0).2.1,
      h1]
    simp only [_root_.map_mul, hM, h1, hP, hX, x, Words.lift_zero]
    refine Units.ext ?_
    simp [scalar, Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc]
  have hkey : tauWord 1 r v (of 0 * of 1 * of 1) (xUnit : Aˣ) =
      (x 0 * y 0 * x 0 * y 0 * x 0 : Aˣ).val := congrArg Units.val key
  have h0 : evalRho v (mon (eps 0) : Laurent K 1) = (↑v⁻¹ : K) := by
    simp [evalRho, mon, rhoScalar, eps, Fin.sum_univ_two]
  have h2 : (scaledOfLaurent (mon (eps (0 : Fin 2))) : A) = (xUnit : Aˣ) :=
    ofLaurent_eps (n := 1) _ _ _ (Nat.succ_pos 1)
  rw [h2, hkey, h0]
  have e0 : eps (0 : Fin 2) = ![1, 0] := by funext j; fin_cases j <;> simp [eps]
  have e1 : ∀ f, polynomialRep 1 (r ^ 2) v (xUnit : Aˣ) f = mon ![1, 0] * f := fun f => by
    refine (LinearMap.congr_fun (congrArg Units.val hx) f).trans ?_
    rw [monUnit_apply, e0]
  have e2 : ∀ f, polynomialRep 1 (r ^ 2) v (piUnit : Aˣ) f = scaledShift (r ^ 2) 1 f :=
    fun f => LinearMap.congr_fun (congrArg Units.val hp) f
  have e3 : ∀ f, polynomialRep 1 (r ^ 2) v (tUnit 0 : Aˣ) f = demazureLusztig v 0 f :=
    fun f => ((LinearMap.congr_fun (congrArg Units.val (ht 0)) f).trans
      (heckeUnit_apply v Nat.one_pos f))
  have e4 : ∀ a b : ℤ, scaledShift (r ^ 2) 1 (mon ![a, b] : Laurent K 1) =
      (((r ^ 2) ^ (-b) : Kˣ) : K) • mon ![b, a] := fun a b => by
    have hr : rotate 1 ![a, b] = ![b, a] := by
      funext j
      have h0 : (finRotate 2).symm 0 = 1 := by decide
      have h1 : (finRotate 2).symm 1 = 0 := by decide
      fin_cases j <;> simp [rotate, h0, h1]
    rw [shift_mon, hr]
    simp [shiftScalar, show (Fin.last 1 : Fin 2) = 1 from rfl]
  simp only [scaledEvaluation, y, x, Words.lift_zero, Words.down, LinearMap.comp_apply,
    LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply, Units.val_mul,
    _root_.map_mul, mul_one, Module.End.mul_apply, e1, e2, e3]
  simp only [OperatorsSanity.demazureLusztig_X1, map_smul, e4, mul_smul_comm, mon_mul,
    Matrix.cons_add_cons, add_zero, Matrix.empty_add_empty]
  norm_num only
  simp only [demazureLusztig_X1_sq, smul_sub, map_sub, map_smul, e4, mul_sub, mul_smul_comm]
  simp [evalRho, mon, rhoScalar, Fin.sum_univ_two]
  field_simp
  ring

open FreeGroup in
/-- Both words of `σ` have one matrix, one automorphism in the form of `GL_N` and one on the
weight lattice; that of `GL_N` carries `X_1` to `Y_1⁻¹`. -/
theorem sigma_words (n : ℕ) (r u v : Kˣ) :
    (modularImage ((of 1)⁻¹ * of 0 * (of 1)⁻¹)).1 = !![0, 1; -1, 0] ∧
      tauWord n r v (of 0 * (of 1)⁻¹ * of 0) = tauWord n r v ((of 1)⁻¹ * of 0 * (of 1)⁻¹) ∧
      weightTauWord n u v (of 0 * (of 1)⁻¹ * of 0) =
        weightTauWord n u v ((of 1)⁻¹ * of 0 * (of 1)⁻¹) ∧
      tauWord n r v (of 0 * (of 1)⁻¹ * of 0) (xUnit : (Algebra n (r ^ 2) v)ˣ) =
        ((y 0)⁻¹ : (Algebra n (r ^ 2) v)ˣ).val := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp only [_root_.map_mul, tauWord, lift_apply_of, Matrix.cons_val_zero]
    exact (AlgebraSanity.sigma_forms (n := n) (r ^ 2) 1 v r).1
  · simp only [_root_.map_mul, weightTauWord, lift_apply_of, Matrix.cons_val_zero]
    exact (AlgebraSanity.weightTau_fixes_and_braid (n := n) u v 0).2.2
  · simp only [_root_.map_mul, _root_.map_inv, tauWord, lift_apply_of, Matrix.cons_val_zero]
    exact (AlgebraSanity.sigma_forms (n := n) (r ^ 2) 1 v r).2

open FreeGroup in
/-- `τ₊ τ₋²` is a word of the trefoil `(3, 2)`, also read as `(-3, -2)` in `PSL_2(ℤ)`, and not of
`(2, 3)`; powers of `τ₊` are words of the unknot `(1, 0)`. -/
theorem isTorusKnotWord_values (k : ℤ) :
    IsTorusKnotWord 3 2 (of 0 * of 1 * of 1) ∧ IsTorusKnotWord (-3) (-2) (of 0 * of 1 * of 1) ∧
      ¬ IsTorusKnotWord 2 3 (of 0 * of 1 * of 1) ∧ IsTorusKnotWord 1 0 (of 0 ^ k) := by
  have h := (jonesValue_trefoil (K := ℚ) 1 1).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsTorusKnotWord, h]; simp
  · rw [IsTorusKnotWord, h]; simp
  · rw [IsTorusKnotWord, h]; simp
  · induction k using Int.induction_on with
    | zero => simp [IsTorusKnotWord]
    | succ k ih =>
      rw [IsTorusKnotWord, zpow_add_one, _root_.map_mul]
      simpa [IsTorusKnotWord, Matrix.mul_apply, Fin.sum_univ_two, modularImage_values.1] using ih
    | pred k ih =>
      rw [IsTorusKnotWord, zpow_sub_one, _root_.map_mul, _root_.map_inv]
      simpa [IsTorusKnotWord, Matrix.mul_apply, Fin.sum_univ_two, modularImage_values.1,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using ih

/-- Only coprime pairs have torus-knot words. -/
theorem isCoprime_of_isTorusKnotWord {r s : ℤ} {g : FreeGroup (Fin 2)}
    (h : IsTorusKnotWord r s g) : IsCoprime r s := by
  have hd := (modularImage g).2
  rw [Matrix.det_fin_two] at hd
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨(modularImage g).1 1 1, -(modularImage g).1 0 1, by rw [← h0, ← h1]; linear_combination hd⟩
  · refine ⟨-(modularImage g).1 1 1, (modularImage g).1 0 1, ?_⟩
    rw [show r = -(modularImage g).1 0 0 by omega, show s = -(modularImage g).1 1 0 by omega]
    linear_combination hd

/-- Words map onto `SL(2, ℤ)`, and `(r, s)` has a word exactly for coprime `r` and `s`. -/
theorem exists_isTorusKnotWord_iff :
    Function.Surjective modularImage ∧
      ∀ r s : ℤ, (∃ g, IsTorusKnotWord r s g) ↔ IsCoprime r s := by
  refine ⟨modularImage_surjective, fun r s => ⟨fun ⟨g, hg⟩ => isCoprime_of_isTorusKnotWord hg,
    fun h => ?_⟩⟩
  obtain ⟨M, hr, hs⟩ := h.exists_SL2_col 0
  obtain ⟨g, rfl⟩ := modularImage_surjective M
  exact ⟨g, Or.inl ⟨hr, hs⟩⟩

/-- Maps of algebras that agree on the `X_i` agree on `f(X)`. -/
theorem apply_ofLaurent {q e v : Kˣ} {B : Type*} [Ring B] [_root_.Algebra K B]
    (φ ψ : ScaledAlgebra n q e v →ₐ[K] B)
    (h : ∀ i, φ (x i : (ScaledAlgebra n q e v)ˣ) = ψ (x i : (ScaledAlgebra n q e v)ˣ)) (f : Laurent K n) :
    φ (scaledOfLaurent f) = ψ (scaledOfLaurent f) := by
  have hu : (Units.map (φ : ScaledAlgebra n q e v →* B)).comp (xMonomial (K := K)) =
      (Units.map (ψ : ScaledAlgebra n q e v →* B)).comp xMonomial := by
    refine MonoidHom.ext fun a => ?_
    simp only [xMonomial, MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_apply]
    rw [Finset.map_noncommProd, Finset.map_noncommProd]
    refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
    have hi : Units.map (φ : ScaledAlgebra n q e v →* B) (x i.val) =
        Units.map (ψ : ScaledAlgebra n q e v →* B) (x i.val) := Units.ext (h i.val)
    simp [zpowersHom_apply, map_zpow, hi]
  suffices hφψ : φ.comp scaledOfLaurent = ψ.comp scaledOfLaurent from DFunLike.congr_fun hφψ f
  refine AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
  simpa [scaledOfLaurent] using congrArg Units.val (DFunLike.congr_fun hu (Multiplicative.ofAdd a))

open FreeGroup in
/-- The powers of `τ₊` are words of the unknot, and their values are `1`, as `τ₊` fixes every
`f(X)`. -/
theorem unknot_values (r u v : Kˣ) (P : Laurent K n) (h : evalRho v P ≠ 0) (k : ℤ) :
    IsTorusKnotWord 1 0 (of 0 ^ k) ∧ (evaluation n (r ^ 2) v
        (tauWord n r v (of 0 ^ k) (scaledOfLaurent P)) /
        evalRho v P) = 1 ∧
      weightEvaluation n u v (weightTauWord n u v (of 0 ^ k) (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P = 1 := by
  have h1 : tauWord n r v (of 0) ∈
      MulAction.stabilizer _ (scaledOfLaurent P : Algebra n (r ^ 2) v) := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, (tauWord_values r v 1 1 0).1]
    exact apply_ofLaurent (tauPlus r).toAlgHom (AlgHom.id K _)
      (fun i => (AlgebraSanity.tauPlus_values r v i).1) P
  have h2 : weightTauWord n u v (of 0) ∈
      MulAction.stabilizer _ (toWeight n u v (scaledOfLaurent P)) := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, (weightTauWord_values u v).1]
    exact apply_ofLaurent ((weightTauPlus n u v).toAlgHom.comp (toWeight n u v)) (toWeight n u v)
      (fun i => (weightTauPlus_fixes i).1) P
  have k1 := zpow_mem h1 k
  have k2 := zpow_mem h2 k
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, ← map_zpow] at k1 k2
  refine ⟨(isTorusKnotWord_values k).2.2.2, ?_, ?_⟩
  · rw [k1, PolynomialSanity.evaluation_ofLaurent, div_self h]
  · rw [k2, PolynomialSanity.weightEvaluation_toWeight,
      PolynomialSanity.evaluation_ofLaurent, div_self h]

open FreeGroup in
/-- At the Macdonald polynomial `P_(1) = X_1 + X_2` and a word of the unknot both values are the
DAHA-Jones polynomial `1` of the unknot. -/
theorem macdonald_unknot (r u v : Kˣ) (h : (v : K) + ↑v⁻¹ ≠ 0) (k : ℤ) :
    IsMacdonaldPolynomial (r ^ 2) v MacdonaldSanity.box (mon ![1, 0] + mon ![0, 1] : Laurent K 1) ∧
      IsMacdonaldPolynomial (u ^ (2 * (1 + 1))) v MacdonaldSanity.box
        (mon ![1, 0] + mon ![0, 1] : Laurent K 1) ∧
      IsTorusKnotWord 1 0 (of 0 ^ k) ∧
      (evaluation 1 (r ^ 2) v (tauWord 1 r v (of 0 ^ k) (scaledOfLaurent (mon ![1, 0] + mon ![0, 1]))) /
        evalRho v (mon ![1, 0] + mon ![0, 1])) = 1 ∧
      weightEvaluation 1 u v (weightTauWord 1 u v (of 0 ^ k)
        (toWeight 1 u v (scaledOfLaurent (mon ![1, 0] + mon ![0, 1])))) /
        evalRho v (mon ![1, 0] + mon ![0, 1]) = 1 :=
  ⟨MacdonaldSanity.isMacdonald_one_two_variables _ v,
    MacdonaldSanity.isMacdonald_one_two_variables _ v,
    unknot_values r u v _ (by
      simpa [evalRho, mon, rhoScalar, Fin.sum_univ_two, add_comm] using h) k⟩

open FreeGroup in
/-- On the weight lattice `τ₋` sends `X_1` to `u^n Y_1 X_1`, and `σ = τ₊ τ₋⁻¹ τ₊` sends every
`X_(k+1)` to `Y_(k+1)⁻¹` and `Y_1` to `u^(-2n) Y_1⁻¹ X_1 Y_1`, where `u^(2n) = q^((ω_1, ω_1))`. -/
theorem weightTauWord_sigma_values (u v : Kˣ) (k : ℕ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    weightTauWord n u v (of 1) (toWeight n u v (xUnit : Aˣ)) =
        ((u ^ n : Kˣ) : K) • toWeight n u v ((y 0 * xUnit : Aˣ) : A) ∧
      weightTauWord n u v (of 0 * (of 1)⁻¹ * of 0) (toWeight n u v (x k : Aˣ)) =
          toWeight n u v (((y k)⁻¹ : Aˣ) : A) ∧
        weightTauWord n u v (of 0 * (of 1)⁻¹ * of 0) (toWeight n u v (y 0 : Aˣ)) =
          ((u ^ (2 * n))⁻¹ : Kˣ) • toWeight n u v (((y 0)⁻¹ * xUnit * y 0 : Aˣ) : A) := by
  intro A
  refine ⟨?_, weightTauWord_sigma_x k, weightTauWord_sigma_y_zero⟩
  rw [(weightTauWord_values u v).2]
  exact weightTauMinus_xUnit

/-- At the Macdonald polynomial of one column of two boxes and a word of the knot `(3, 2)` the
value in two variables is `q⁻⁶`: the colour is a power of the determinant. -/
theorem jonesValue_macdonald_column {r v : Kˣ} {P : Laurent K 1}
    (h : IsMacdonaldPolynomial (r ^ 2) v twoBoxColumn P) :
    IsTorusKnotWord 3 2 trefoilWord ∧
      (evaluation 1 (r ^ 2) v (tauWord 1 r v trefoilWord (scaledOfLaurent P)) /
        evalRho v P) = ((r ^ (-12 : ℤ) : Kˣ) : K) := by
  rw [eq_of_isMacdonaldPolynomial_column_two h]
  refine ⟨?_, jonesValue_column_two_variables⟩
  rw [IsTorusKnotWord, modularImage_trefoilWord]
  simp

open MvPolynomial in
/-- For the knot `(3, 2)` and that column no polynomial in `ℤ[q, t, a]` with constant term `1`
gives the values in every rank, so a superpolynomial may have negative powers of `t`. -/
theorem column_values_not_polynomial {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) :
    ¬ ∃ HD : MvPolynomial (Fin 3) ℤ, coeff 0 HD = 1 ∧
      ∀ n, twoBoxColumn.colLen 0 ≤ n + 1 →
        ∀ P, IsMacdonaldPolynomial (n := n) (r ^ 2) v twoBoxColumn P →
          ∃ c d : ℤ, ∀ g : FreeGroup (Fin 2),
            (modularImage g).1 0 0 = 3 → (modularImage g).1 1 0 = 2 →
              (evaluation n (r ^ 2) v (tauWord n r v g (scaledOfLaurent P)) /
        evalRho v P) =
                ((r ^ c * v ^ d : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
                    FractionRing (MvPolynomial (Fin 2) ℚ)) *
                  eval₂ (Int.castRingHom (FractionRing (MvPolynomial (Fin 2) ℚ)))
                    ![(r : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
                      (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
                      -((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (n + 1)] HD :=
  not_exists_polynomial_superpolynomial hr hv

/-- In every rank, at the Macdonald polynomial `P_(ω_1)` the unknot word `τ₋` has the value
`q^(-(ω_1, ω_1)/2) t^(-(ω_1, ρ))` and the word of the knot `(3, 2)` has the value
`u^(-6n) v^(-4n) (1 + q t - q t^N)`. -/
theorem weightQuotient_box {u v : Kˣ} (hv : (v : K) ^ 2 ≠ 1) {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (u ^ (2 * (n + 1))) v MacdonaldSanity.box P)
    (hs : evalRho v P ≠ 0) :
    weightEvaluation n u v (weightTauWord n u v (FreeGroup.of 1) (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P =
        ((u ^ (-(n : ℤ)) * v ^ (-(n : ℤ)) : Kˣ) : K) ∧
      weightEvaluation n u v (weightTauWord n u v trefoilWord (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P =
        ((u ^ (-(6 * n : ℤ)) * v ^ (-(4 * n : ℤ)) : Kˣ) : K) *
          (1 + ((u ^ (2 * (n + 1)) : Kˣ) : K) * (v : K) ^ 2 -
            ((u ^ (2 * (n + 1)) : Kˣ) : K) * ((v : K) ^ 2) ^ (n + 1)) := by
  have hcol : MacdonaldSanity.box.colLen 0 = 1 := by
    simp only [MacdonaldSanity.box, YoungDiagram.colLen, Nat.find_eq_iff]
    exact ⟨fun h => absurd (YoungDiagram.mem_ofRowLens.1 h).1 (by simp),
      fun m hm h => h (by
        obtain rfl : m = 0 := by omega
        exact YoungDiagram.mem_ofRowLens.2 ⟨by simp, by simp⟩)⟩
  have h0 : MacdonaldSanity.box.rowLen 0 = 1 := by simp [MacdonaldSanity.box_rowLen]
  have hpos : ∀ j, 0 < j → MacdonaldSanity.box.rowLen j = 0 := fun j hj => by
    simp [MacdonaldSanity.box_rowLen, hj.ne']
  exact ⟨weightQuotient_unknot_box hv hcol h0 hpos hP hs,
    weightQuotient_trefoil_box hv hcol h0 hpos hP hs⟩

open FreeGroup in
/-- The letter `τ₊` sends `Y_1` to `q^(-1/2) X_1 Y_1` in the form of `GL_N`, and to
`q^(-(ω_1, ω_1)/2) X_1 Y_1` with `q^((ω_1, ω_1)/2) = u^n` on the weight lattice. -/
theorem tauWord_plus_y (r v : Kˣ) :
    tauWord n r v (of 0) (y 0 : (Algebra n (r ^ 2) v)ˣ) =
      ((scalar _ r⁻¹ * x 0 * y 0 : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) := by
  rw [(tauWord_values r v 1 1 0).1]
  exact (AlgebraSanity.tauPlus_values (n := n) r v 0).2

open FreeGroup in
/-- On the weight lattice `τ₊` sends `Y_1` to `u^(-n) X_1 Y_1`. -/
theorem weightTauWord_plus_y (u v : Kˣ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    weightTauWord n u v (of 0) (toWeight n u v (y 0 : Aˣ)) =
      (((u ^ n)⁻¹ : Kˣ) : K) • toWeight n u v ((x 0 * y 0 : Aˣ) : A) := by
  intro A
  rw [(weightTauWord_values u v).1, weightTauPlus_toWeight, ← map_smul]
  refine congrArg (toWeight n u v) ((congrArg Units.val (piHom_y (u ^ n)⁻¹)).trans ?_)
  rw [x, Words.lift_zero, Units.val_mul, scalar, Units.coe_map, Algebra.smul_def]
  rfl

/-- The anti-involution `φ` exchanges the two letters of every word, `φ τ₊ φ = τ₋`, in the form of
`GL_N` and on the weight lattice. -/
theorem tauWord_phi (r v : Kˣ) (g : FreeGroup (Fin 2)) (a : Algebra n (r ^ 2) v) :
    (reverseHom (tauWord n r v g a)).unop = tauWord n r v (swapLetters g) (reverseHom a).unop ∧
      swapLetters (FreeGroup.of 0) = FreeGroup.of 1 ∧
      swapLetters (FreeGroup.of 1) = FreeGroup.of 0 :=
  ⟨reverseHom_scalarTauWord (c := r) g a, by simp [swapLetters], by simp [swapLetters]⟩

open FreeGroup in
/-- On the weight lattice `φ τ₊ φ = τ₋` and `φ τ₋ φ = τ₊`, and so for every word. -/
theorem weightTauWord_phi (u v : Kˣ) (g : FreeGroup (Fin 2)) (a : WeightAlgebra n u v) :
    let φ := fun b => (weightReverseHom n u v b).unop
    φ (weightTauWord n u v g a) = weightTauWord n u v (swapLetters g) (φ a) ∧
      φ (weightTauWord n u v (of 0) a) = weightTauWord n u v (of 1) (φ a) ∧
      φ (weightTauWord n u v (of 1) a) = weightTauWord n u v (of 0) (φ a) := by
  intro φ
  have h : ∀ g, φ (weightTauWord n u v g a) = weightTauWord n u v (swapLetters g) (φ a) :=
    fun g => weightReverseHom_weightTauWord g a
  exact ⟨h g, by rw [h, (tauWord_phi (n := n) u v g 0).2.1],
    by rw [h, (tauWord_phi (n := n) u v g 0).2.2]⟩

/-- The value of `A_n` at a word of `(a, b)` and a polynomial of degree `d` is
`q^(a b d² / (2N))` times the value in the form of `GL_N`, `u = q^(1/(2N))`. -/
theorem jonesValue_weight {u v : Kˣ} {P : Laurent K n} {d a b : ℤ}
    (hP : P ∈ degreePart K n d) {g : FreeGroup (Fin 2)} (hg : IsTorusKnotWord a b g) :
    weightEvaluation n u v (weightTauWord n u v g (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P =
      ((u ^ (a * b * d ^ 2) : Kˣ) : K) * (evaluation n ((u ^ (n + 1)) ^ 2) v
          (tauWord n (u ^ (n + 1)) v g (scaledOfLaurent P)) /
        evalRho v P) := by
  rw [weightQuotient_eq_smul_jonesValue hP g]
  rcases hg with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  rw [neg_mul_neg]

/-- The form of `GL_N` and that of `A_n` are equivalent forms of the DAHA-Jones polynomial: they
have the same tilde-normalised polynomials. -/
theorem jonesValue_tilde {u v : Kˣ} {P : Laurent K n} {k : ℤ} (hP : P ∈ degreePart K n k)
    (g : FreeGroup (Fin 2)) (d : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    IsTildeNormalization u v d ((evaluation n ((u ^ (n + 1)) ^ 2) v
        (tauWord n (u ^ (n + 1)) v g (scaledOfLaurent P)) /
        evalRho v P)) p ↔
      IsTildeNormalization u v d (weightEvaluation n u v
        (weightTauWord n u v g (toWeight n u v (scaledOfLaurent P))) / evalRho v P) p := by
  rw [weightQuotient_eq_smul_jonesValue hP g]
  generalize (modularImage g).1 0 0 * (modularImage g).1 1 0 * k ^ 2 = e
  unfold IsTildeNormalization
  refine and_congr_right' (and_congr_right' (and_congr_right' ⟨?_, ?_⟩))
  · rintro ⟨a, b, h⟩
    exact ⟨e + a, b, by rw [h, ← mul_assoc, ← Units.val_mul, zpow_add, mul_assoc (u ^ e)]⟩
  · rintro ⟨a, b, h⟩
    refine ⟨-e + a, b, ?_⟩
    refine mul_left_cancel₀ (Units.ne_zero (u ^ e)) ?_
    rw [h, ← mul_assoc, ← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel_left]

/-- The value of `A_n` is a monomial times Gorsky–Neguț's reduced value `ε(γ(P) 1) / ε(P)`, the
word `γ` taken in the algebra of `GL_N` and `ε` the value at `(1, t, …, t^n)`: the monomial is
`q^(m l d² / (2N)) t^(-n d (m - 1) / 2)`, `(m, l)` the first column. -/
theorem weightQuotient_epsilon {u v : Kˣ} {P : Laurent K n} {d : ℤ}
    (hP : P ∈ degreePart K n d) (g : FreeGroup (Fin 2)) :
    let M := (modularImage g).1
    let F := polynomialRep n ((u ^ (n + 1)) ^ 2) v
      (tauWord n (u ^ (n + 1)) v g (scaledOfLaurent P)) 1
    F ∈ degreePart K n (M 0 0 * d) ∧
      weightEvaluation n u v (weightTauWord n u v g (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P =
        ((u ^ (M 0 0 * M 1 0 * d ^ 2) * v ^ (-((n : ℤ) * d * (M 0 0 - 1))) : Kˣ) : K) *
          (evalPow v F / evalPow v P) := by
  intro M F
  have hF : F ∈ degreePart K n (M 0 0 * d) := by
    have h := (((twist_ofLaurent (u := u) (v := v) hP).word g).apply (d := 0) (f := 1)
      (by rw [← mon_zero]; exact mon_mem_degreePart (by simp))).1
    simpa [M, F] using h
  refine ⟨hF, ?_⟩
  have hs : ((v ^ (-((n : ℤ) * d * (M 0 0 - 1))) : Kˣ) : K) =
      ((v ^ (-((n : ℤ) * (M 0 0 * d))) : Kˣ) : K) / ((v ^ (-((n : ℤ) * d)) : Kˣ) : K) := by
    rw [eq_div_iff (Units.ne_zero _), ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  rw [weightQuotient_eq_smul_jonesValue hP g]
  show ((u ^ (M 0 0 * M 1 0 * d ^ 2) : Kˣ) : K) * (evalRho v F / evalRho v P) = _
  rw [evalRho_eq_smul_evalPow v hF, evalRho_eq_smul_evalPow v hP, Units.val_mul, hs,
    mul_div_mul_comm]
  ring

open FreeGroup in
/-- For every colour whose Macdonald polynomial has non-zero evaluation, the unknot `(1, 0)` has the
DAHA-Jones polynomial `1`. -/
theorem isWeightJonesPolynomial_unknot {u v : Kˣ} {b : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (u ^ (2 * (n + 1))) v b P) (h : evalRho v P ≠ 0) :
    IsWeightJonesPolynomial n u v 1 0 b 1 ∧ IsWeightJonesPolynomial n u v (-1) 0 b 1 :=
  have hg := (isTorusKnotWord_values 0).2.2.2
  have hv := (unknot_values u u v P h 0).2.2
  ⟨⟨P, _, hP, h, hg, hv⟩,
    ⟨P, _, hP, h, by simp [IsTorusKnotWord], hv⟩⟩

/-- In every rank `u^(-6n) v^(-4n) (1 + q t - q t^N)` is a DAHA-Jones polynomial of the trefoil
`(3, 2)` for the colour `ω_1`. -/
theorem isWeightJonesPolynomial_trefoil {u v : Kˣ} (hv : (v : K) ^ 2 ≠ 1) {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (u ^ (2 * (n + 1))) v MacdonaldSanity.box P)
    (hs : evalRho v P ≠ 0) :
    IsWeightJonesPolynomial n u v 3 2 MacdonaldSanity.box
      (((u ^ (-(6 * n : ℤ)) * v ^ (-(4 * n : ℤ)) : Kˣ) : K) *
        (1 + ((u ^ (2 * (n + 1)) : Kˣ) : K) * (v : K) ^ 2 -
          ((u ^ (2 * (n + 1)) : Kˣ) : K) * ((v : K) ^ 2) ^ (n + 1))) :=
  ⟨P, trefoilWord, hP, hs, by rw [IsTorusKnotWord, modularImage_trefoilWord]; simp,
    (weightQuotient_box hv hP hs).2⟩

/-- An example over `ℚ` at `q = 1`, `t = 4` in two variables: for a colour of one box the trefoil
has the polynomial `-11 / 16`. -/
theorem exists_isWeightJonesPolynomial_trefoil :
    ∃ b : YoungDiagram, b.rowLen 0 = 1 ∧ b.rowLen 1 = 0 ∧
      IsWeightJonesPolynomial 1 (1 : ℚˣ) (Units.mk0 2 two_ne_zero) 3 2 b (-11 / 16) := by
  have hs : evalRho (Units.mk0 (2 : ℚ) two_ne_zero)
      (mon ![1, 0] + mon ![0, 1] : Laurent ℚ 1) ≠ 0 := by
    simp [evalRho, mon, rhoScalar, Fin.sum_univ_two]
    norm_num
  refine ⟨MacdonaldSanity.box, by simp [MacdonaldSanity.box_rowLen],
    by simp [MacdonaldSanity.box_rowLen], ?_⟩
  convert isWeightJonesPolynomial_trefoil (n := 1) (u := (1 : ℚˣ))
    (v := Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num)
    (MacdonaldSanity.isMacdonald_one_two_variables _ _) hs using 1
  norm_num

open FreeGroup in
/-- The parameter of the Macdonald polynomial is `q = u^(2N)`: at `u = 2`, `t = 1 / 64` in two
variables `q = 16` is generic for a colour of two boxes in a row, though `q = 1` and `q = 64` are
not, and the unknot of this colour has the polynomial `1`. -/
theorem exists_isWeightJonesPolynomial_two_boxes :
    ∃ b : YoungDiagram, b.rowLen 0 = 2 ∧ b.rowLen 1 = 0 ∧
      IsWeightJonesPolynomial 1 (Units.mk0 (2 : ℚ) two_ne_zero)
        (Units.mk0 (1 / 8 : ℚ) (by norm_num)) 1 0 b 1 := by
  set u : ℚˣ := Units.mk0 2 two_ne_zero with hu
  set v : ℚˣ := Units.mk0 (1 / 8 : ℚ) (by norm_num) with hv
  set q : ℚˣ := u ^ (2 * (1 + 1)) with hq
  refine ⟨MacdonaldSanity.twoBox, by simp [MacdonaldSanity.twoBox_rowLen],
    by simp [MacdonaldSanity.twoBox_rowLen],
    (isWeightJonesPolynomial_unknot (MacdonaldSanity.isMacdonald_two_two_variables q v
      (by simp [hq, hu, hv]; norm_num) (by simp [hq, hu]; norm_num)) ?_).1⟩
  simp [evalRho, mon, rhoScalar, Fin.sum_univ_two, hq, hu, hv]
  norm_num

/-- A pair with a common factor has no DAHA-Jones polynomial in any colour. -/
theorem not_isWeightJonesPolynomial_two_two {u v : Kˣ} {b : YoungDiagram} {F : K} :
    ¬ IsWeightJonesPolynomial n u v 2 2 b F := by
  rintro ⟨P, g, -, -, hg, -⟩
  simpa [Int.isCoprime_iff_gcd_eq_one] using isCoprime_of_isTorusKnotWord hg

open FreeGroup in
/-- For every colour of non-zero evaluation the unknot `(1, 0)` has the DAHA-Jones polynomial `1`
in the form of `GL_N`. -/
theorem isJonesPolynomial_unknot {r v : Kˣ} {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) (h : evalRho v P ≠ 0) :
    IsJonesPolynomial n r v 1 0 μ 1 :=
  ⟨P, of 0 ^ (0 : ℤ), hP, h, by simp, (unknot_values r r v P h 0).2.1⟩

/-- For `GL_1` and one box the knot `(1, 1)` has the polynomial `q^(-1/2)`; at `q = 4` it is
`1 / 2`. -/
theorem exists_isJonesPolynomial_one_one :
    ∃ μ : YoungDiagram, μ.rowLen 0 = 1 ∧
      IsJonesPolynomial 0 (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 1 μ (1 / 2) := by
  have hcol : MacdonaldSanity.box.colLen 0 = 1 := by
    simp only [MacdonaldSanity.box, YoungDiagram.colLen, Nat.find_eq_iff]
    exact ⟨fun h => absurd (YoungDiagram.mem_ofRowLens.1 h).1 (by simp),
      fun m hm h => h (by
        obtain rfl : m = 0 := by omega
        exact YoungDiagram.mem_ofRowLens.2 ⟨by simp, by simp⟩)⟩
  have hP : IsMacdonaldPolynomial ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 1 MacdonaldSanity.box
      (mon (eps 0) : Laurent ℚ 0) :=
    (isMacdonaldPolynomial_box_iff _ _ _ hcol (by simp [MacdonaldSanity.box_rowLen])
      (fun j hj => by simp [MacdonaldSanity.box_rowLen, hj.ne']) _).2 (by simp [variableSum])
  refine ⟨MacdonaldSanity.box, by simp [MacdonaldSanity.box_rowLen], _, FreeGroup.of 1, hP,
    by simp [evalRho, mon, rhoScalar], by simp [modularImage_values.2.1],
    (jonesValue_one_one _ _).trans (by simp)⟩

/-- The form of `GL_N` gives that of `A_n`: a DAHA-Jones polynomial of `(a, b)` in the colour `μ`
of `d` boxes times `u^(a b d²) = q^(a b d² / (2N))` is one of `A_n`. -/
theorem isWeightJonesPolynomial_of_isJonesPolynomial {u v : Kˣ} {a b : ℤ} {μ : YoungDiagram}
    {F : K} (h : IsJonesPolynomial n (u ^ (n + 1)) v a b μ F) :
    IsWeightJonesPolynomial n u v a b μ
      (((u ^ (a * b * partialSum μ (n + 1) ^ 2) : Kˣ) : K) * F) := by
  obtain ⟨P, g, hP, hne, hg, rfl⟩ := h
  have hd : P ∈ degreePart K n (partialSum μ (n + 1)) := by
    rw [← AddMonoidAlgebra.sum_coeff_single P]
    refine Submodule.sum_mem _ fun c hc => ?_
    rw [show AddMonoidAlgebra.single c (P.coeff c) = P.coeff c • (mon c : Laurent K n) by
      simp [mon]]
    exact Submodule.smul_mem _ _
      (mon_mem_degreePart (hP.triangular c (Finsupp.mem_support_iff.1 hc)).2.2)
  refine ⟨P, g, ?_, hne, Or.inl hg, (jonesValue_weight hd (Or.inl hg))⟩
  rw [← pow_mul, mul_comm] at hP
  exact hP

open FreeGroup in
/-- The parameter in the form of `GL_N` is `q = r²`: at `r = 4`, `t = 1 / 64` in two variables
`q = 16` is generic for a colour of two boxes in a row, though `q = 64` is not, and the unknot of
this colour has the polynomial `1`. -/
theorem exists_isJonesPolynomial_two_boxes :
    ∃ μ : YoungDiagram, μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 0 ∧
      IsJonesPolynomial 1 (Units.mk0 (4 : ℚ) (by norm_num))
        (Units.mk0 (1 / 8 : ℚ) (by norm_num)) 1 0 μ 1 := by
  set r : ℚˣ := Units.mk0 (4 : ℚ) (by norm_num) with hr
  set v : ℚˣ := Units.mk0 (1 / 8 : ℚ) (by norm_num) with hv
  refine ⟨MacdonaldSanity.twoBox, by simp [MacdonaldSanity.twoBox_rowLen],
    by simp [MacdonaldSanity.twoBox_rowLen],
    isJonesPolynomial_unknot (MacdonaldSanity.isMacdonald_two_two_variables (r ^ 2) v
      (by simp [hr, hv]; norm_num) (by simp [hr]; norm_num)) ?_⟩
  simp [evalRho, mon, rhoScalar, Fin.sum_univ_two, hr, hv]
  norm_num

/-- A pair with a common factor has no DAHA-Jones polynomial in the form of `GL_N` either. -/
theorem not_isJonesPolynomial_two_two {r v : Kˣ} {μ : YoungDiagram} {F : K} :
    ¬ IsJonesPolynomial n r v 2 2 μ F := by
  rintro ⟨P, g, -, -, hg, -⟩
  simpa [Int.isCoprime_iff_gcd_eq_one] using isCoprime_of_isTorusKnotWord (Or.inl hg)

/-- The choice of the word does not matter: one word of the torus knot `(a, b)` gives the
DAHA-Jones polynomial exactly when all do, and the column may be read up to sign, as in
`PSL_2(ℤ)`. -/
theorem isJonesPolynomial_iff_forall_word {r v : Kˣ} {a b : ℤ} {μ : YoungDiagram} {F : K} :
    IsJonesPolynomial n r v a b μ F ↔ IsCoprime a b ∧ ∃ P : Laurent K n,
      IsMacdonaldPolynomial (r ^ 2) v μ P ∧ evalRho v P ≠ 0 ∧ ∀ g, IsTorusKnotWord a b g →
        evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) / evalRho v P = F := by
  have hq : r * r * 1 = r ^ 2 := by rw [mul_one, sq]
  refine ⟨?_, fun ⟨hab, P, hP, hne, h⟩ => ?_⟩
  · rintro ⟨P, g, hP, hne, hg, rfl⟩
    refine ⟨isCoprime_of_isTorusKnotWord (Or.inl hg), P, hP, hne, fun h hh => ?_⟩
    exact congrArg (· / evalRho v P)
      (FurtherTheory.TorusWordValue.evaluation_word_eq hq hP.symmetric hh (Or.inl hg))
  · obtain ⟨M, ha, hb⟩ := hab.exists_SL2_col 0
    obtain ⟨g, rfl⟩ := modularImage_surjective M
    exact ⟨P, g, hP, hne, ⟨ha, hb⟩, h g (Or.inl ⟨ha, hb⟩)⟩

/-- The torus knots `(a, b)`, `(-a, -b)` and `(b, a)` have the same DAHA-Jones polynomials. -/
theorem isJonesPolynomial_symmetries {r v : Kˣ} {a b : ℤ} {μ : YoungDiagram} {F : K} :
    (IsJonesPolynomial n r v (-a) (-b) μ F ↔ IsJonesPolynomial n r v a b μ F) ∧
      (IsJonesPolynomial n r v b a μ F ↔ IsJonesPolynomial n r v a b μ F) := by
  have hq : r * r * 1 = r ^ 2 := by rw [mul_one, sq]
  have hneg : ∀ g, IsTorusKnotWord (-a) (-b) g ↔ IsTorusKnotWord a b g := fun g => by
    unfold IsTorusKnotWord
    omega
  have hswap : ∀ {a b : ℤ}, IsJonesPolynomial n r v b a μ F → IsJonesPolynomial n r v a b μ F := by
    rintro a b ⟨P, g, hP, hne, hg, rfl⟩
    refine isJonesPolynomial_iff_forall_word.2
      ⟨(isCoprime_of_isTorusKnotWord (Or.inl hg)).symm, P, hP, hne, fun h hh => ?_⟩
    exact congrArg (· / evalRho v P)
      (FurtherTheory.TorusWordValue.evaluation_word_swap hq hP.symmetric hh (Or.inl hg))
  refine ⟨?_, hswap, hswap⟩
  rw [isJonesPolynomial_iff_forall_word, isJonesPolynomial_iff_forall_word, IsCoprime.neg_neg_iff]
  simp only [hneg]

/-- For `q` and `t` without relations every colour with at most `N` parts has exactly one
DAHA-Jones polynomial of every torus knot. -/
theorem existsUnique_isJonesPolynomial {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v)
    {a b : ℤ} (hab : IsCoprime a b) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1) :
    ∃! F, IsJonesPolynomial n r v a b μ F := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData hgen
  have hP := D.isMacdonald μ n hμ
  have hne : evalRho v (D.poly μ n) ≠ 0 := by
    rw [D.evalRho_poly hμ, hval, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero (inv_ne_zero (boxNorm_ne_zero hgen μ))
      (boxValue_eval_ne_zero hgen μ hμ))
  obtain ⟨M, ha, hb⟩ := hab.exists_SL2_col 0
  obtain ⟨g, rfl⟩ := modularImage_surjective M
  refine ⟨_, ⟨_, g, hP, hne, ⟨ha, hb⟩, rfl⟩, fun F hF => ?_⟩
  obtain ⟨-, Q, hQ, -, h⟩ := isJonesPolynomial_iff_forall_word.1 hF
  obtain rfl := hQ.unique hgen hP
  exact (h g (Or.inl ⟨ha, hb⟩)).symm

open FreeGroup in
/-- In every colour the twisted unknot `(1, 1)` has a monomial as its DAHA-Jones polynomial, with one
factor `q^(-(j + 1/2)) t^(i - n/2)` for each box in row `i` and column `j`.  Of the symmetric
polynomials with this leading term only the Macdonald polynomial gives it. -/
theorem isJonesPolynomial_one_one_iff {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1) {F : K} :
    IsJonesPolynomial n r v 1 1 μ F ↔
      F = ((∏ b ∈ μ.cells, r ^ (-(2 * (b.2 : ℤ) + 1)) * v ^ (2 * (b.1 : ℤ) - n) : Kˣ) : K) := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData hgen
  have hP := D.isMacdonald μ n hμ
  have hne : evalRho v (D.poly μ n) ≠ 0 := by
    rw [D.evalRho_poly hμ, hval, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero (inv_ne_zero (boxNorm_ne_zero hgen μ))
      (boxValue_eval_ne_zero hgen μ hμ))
  have h : IsJonesPolynomial n r v 1 1 μ (twistScalar r v n μ) := by
    refine ⟨_, of 1, hP, hne, by simp [modularImage_values.2.1], ?_⟩
    rw [div_eq_iff hne, (tauWord_values r v 1 1 0).2.1]
    exact (congrArg (evalRho v) (D.twist μ n hμ)).trans (map_smul _ _ _)
  exact ⟨fun hF => (existsUnique_isJonesPolynomial hgen isCoprime_one_left hμ).unique hF h,
    fun hF => hF ▸ h⟩

/-- Both forms of the DAHA-Jones polynomial determine each other: `F` is one of `(a, b)` in the
form of `GL_N`, where the column is `(a, b)`, exactly when `q^(a b |μ|² / (2N)) F` is one of `A_n`,
where it may be `(-a, -b)` too. -/
theorem isWeightJonesPolynomial_iff {u v : Kˣ} {a b : ℤ} {μ : YoungDiagram} {F : K} :
    IsWeightJonesPolynomial n u v a b μ (((u ^ (a * b * (μ.card : ℤ) ^ 2) : Kˣ) : K) * F) ↔
      IsJonesPolynomial n (u ^ (n + 1)) v a b μ F := by
  have hu : u ^ (2 * (n + 1)) = (u ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
  have hd {P : Laurent K n} (hP : IsMacdonaldPolynomial ((u ^ (n + 1)) ^ 2) v μ P) :
      P ∈ degreePart K n μ.card :=
    FurtherTheory.IteratedJones.mem_degreePart_of_isMacdonaldPolynomial hP
  constructor
  · rintro ⟨P, g, hP, hne, hg, h⟩
    rw [hu] at hP
    rw [jonesValue_weight (hd hP) hg, mul_right_inj' (Units.ne_zero _)] at h
    refine isJonesPolynomial_iff_forall_word.2
      ⟨isCoprime_of_isTorusKnotWord hg, P, hP, hne, fun w hw => h ▸ ?_⟩
    exact congrArg (· / evalRho v P) (FurtherTheory.TorusWordValue.evaluation_word_eq
      (by rw [mul_one, sq]) hP.symmetric hw hg)
  · rintro ⟨P, g, hP, hne, hg, rfl⟩
    exact ⟨P, g, hu ▸ hP, hne, Or.inl hg, jonesValue_weight (hd hP) (Or.inl hg)⟩

/-- The twisted unknot `(1, 1)` in the form of `A_n`: the monomial of the form of `GL_N` times
`q^(|μ|² / (2N))`. -/
theorem isWeightJonesPolynomial_one_one_iff {u v : Kˣ}
    (hgen : IndependentParameters ((u ^ (n + 1)) ^ 2) v) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) {F : K} :
    IsWeightJonesPolynomial n u v 1 1 μ F ↔
      F = ((u ^ ((μ.card : ℤ) ^ 2) * ∏ b ∈ μ.cells,
        (u ^ (n + 1)) ^ (-(2 * (b.2 : ℤ) + 1)) * v ^ (2 * (b.1 : ℤ) - n) : Kˣ) : K) := by
  have h := isWeightJonesPolynomial_iff (u := u) (v := v) (a := 1) (b := 1) (μ := μ) (n := n)
    (F := ((u ^ (-(μ.card : ℤ) ^ 2) : Kˣ) : K) * F)
  rw [isJonesPolynomial_one_one_iff hgen hμ, one_mul, one_mul, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul] at h
  rw [h, zpow_neg, Units.inv_mul_eq_iff_eq_mul, Units.val_mul]

/-- For one box the unknot `(1, 0)` has the DAHA-Jones polynomial `1` and no other.  It has none
where `1 + t + ⋯ + t^n` vanishes, as the value of the Macdonald polynomial at `t^(-ρ)` is this sum up
to a power of `t^(1/2)`. -/
theorem isJonesPolynomial_unknot_iff {r v : Kˣ} {μ : YoungDiagram} (hμ : μ.card = 1) {F : K} :
    IsJonesPolynomial n r v 1 0 μ F ↔
      F = 1 ∧ ∑ j ∈ Finset.range (n + 1), ((v : K) ^ 2) ^ j ≠ 0 := by
  have hbox := FurtherTheory.OneBoxMacdonald.isMacdonaldPolynomial_iff (n := n) (r ^ 2) v hμ
  have hs : evalRho v (variableSum K n) ≠ 0 ↔
      ∑ j ∈ Finset.range (n + 1), ((v : K) ^ 2) ^ j ≠ 0 := by
    rw [FurtherTheory.OneBoxMacdonald.evalRho_variableSum, mul_ne_zero_iff_left (Units.ne_zero _)]
  constructor
  · intro h
    obtain ⟨-, P, hP, hne, hw⟩ := isJonesPolynomial_iff_forall_word.1 h
    refine ⟨?_, hs.1 ((hbox P).1 hP ▸ hne)⟩
    rw [← hw _ (unknot_values r r v P hne 0).1, (unknot_values r r v P hne 0).2.1]
  · rintro ⟨rfl, h⟩
    exact isJonesPolynomial_unknot ((hbox _).2 rfl) (hs.2 h)

/-- In every rank the trefoil `(3, 2)` has for one box exactly one DAHA-Jones polynomial, the
monomial `q^(-3) t^(-2n)` times `1 + q t - q t^N`. -/
theorem isJonesPolynomial_trefoil_iff {r v : Kˣ} (hv : ((v : K) ^ 2) ^ (n + 1) ≠ 1)
    {μ : YoungDiagram} (hμ : μ.card = 1) {F : K} :
    IsJonesPolynomial n r v 3 2 μ F ↔
      F = ((r ^ (-6 : ℤ) * v ^ (-(4 * n : ℤ)) : Kˣ) : K) *
        (1 + (r : K) ^ 2 * (v : K) ^ 2 - (r : K) ^ 2 * ((v : K) ^ 2) ^ (n + 1)) := by
  have hbox := FurtherTheory.OneBoxMacdonald.isMacdonaldPolynomial_iff (n := n) (r ^ 2) v hμ
  have hv1 : (v : K) ^ 2 ≠ 1 := fun h => hv (by rw [h, one_pow])
  have hs : evalRho v (variableSum K n) ≠ 0 := by
    rw [FurtherTheory.OneBoxMacdonald.evalRho_variableSum]
    refine mul_ne_zero (Units.ne_zero _) fun h0 => hv ?_
    rw [← sub_eq_zero, ← geom_sum_mul, h0, zero_mul]
  have hw : IsTorusKnotWord 3 2 trefoilWord := by
    rw [IsTorusKnotWord, modularImage_trefoilWord]
    simp
  have hval : evaluation n (r ^ 2) v (tauWord n r v trefoilWord (ofLaurent (variableSum K n))) /
      evalRho v (variableSum K n) = ((r ^ (-6 : ℤ) * v ^ (-(4 * n : ℤ)) : Kˣ) : K) *
        (1 + (r : K) ^ 2 * (v : K) ^ 2 - (r : K) ^ 2 * ((v : K) ^ 2) ^ (n + 1)) := by
    rw [div_eq_iff hs]
    refine (evaluation_trefoil_variableSum (q := r ^ 2) (e := 1) (c := r) hv1).trans ?_
    rw [one_mul, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg, Units.val_pow_eq_pow_val]
    push_cast
    ring
  constructor
  · intro h
    obtain ⟨-, P, hP, -, hF⟩ := isJonesPolynomial_iff_forall_word.1 h
    obtain rfl := (hbox P).1 hP
    rw [← hF trefoilWord hw, hval]
  · rintro rfl
    exact ⟨_, trefoilWord, (hbox _).2 rfl, hs, by rw [modularImage_trefoilWord]; simp, hval⟩

end DAHA.TypeA.JonesPolynomialSanity

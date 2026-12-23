import Canon.Lemmas.Checks.QuantumAffine.DiagonalSeries
import Canon.Lemmas.Checks.QuantumGroup.YangianContours
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldModule

/-!
# The deformed Drinfeld coproduct of the Yangian

Drinfeld's coproduct, with the first factor moved by `s`, is a series in `s⁻¹`.  On
finite-dimensional modules it is the expansion at infinity of a rational function of `s`, whose
values give the tensor product `V ⊗_s W` of `QuantumGroup.Yangian.IsDrinfeldTensor`, which is
defined by integrals.

## Main definitions

* `Checks.YangianCoproduct.diffPoly`: a polynomial whose roots are differences of roots.

## Main results

* `Checks.YangianCoproduct.isDrinfeldTensor_iff_coproduct`
-/

noncomputable section

open Polynomial Finset LinearRecurrence TensorProduct
open QuantumGroup QuantumGroup.Yangian QuantumGroup.GTL Checks.DiagonalSeries

namespace Checks.YangianCoproduct

section Difference

variable {A : Type*} [CommRing A] [Algebra ℂ A] {x y : A} {p : ℂ[X]} {Q : Finset ℂ} {K : ℕ}

/-- A polynomial whose roots are the differences of the roots of two polynomials. -/
def diffPoly (p : ℂ[X]) (Q : Finset ℂ) (K : ℕ) : ℂ[X] :=
  ∏ b ∈ Q, p.comp (Polynomial.C b - X) ^ K

/-- It vanishes at the difference of two roots. -/
theorem aeval_diffPoly (hx : aeval x p = 0) (hy : aeval y (polesPoly Q K) = 0) :
    aeval (y - x) (diffPoly p Q K) = 0 := by
  rw [polesPoly, map_prod] at hy
  rw [diffPoly, map_prod, ← zero_dvd_iff, ← hy]
  refine prod_dvd_prod_of_dvd _ _ fun b _ => ?_
  rw [map_pow, map_pow]
  refine pow_dvd_pow_of_dvd ?_ K
  have h := sub_dvd_eval_sub x (algebraMap ℂ A b - (y - x)) (p.map (algebraMap ℂ A))
  rw [eval_map_algebraMap, eval_map_algebraMap, hx, zero_sub, dvd_neg,
    show x - (algebraMap ℂ A b - (y - x)) = y - algebraMap ℂ A b by ring] at h
  simpa [aeval_comp] using h

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ζ : ℂ} {Φ b : A →ₗ[ℂ] M}

/-- **The inverse of a difference as a series.**  Let `Φ` be a linear map on the algebra of `x` and
`y` that vanishes on the multiples of two polynomials in `x` and in `y`.  Then `Φ` is the series of
the powers of `y - x` applied to `(ζ - (y - x)) Φ`. -/
theorem value_sub_pow (hΦ : ∀ a, Φ ((y - x) * a) = ζ • Φ a - b a)
    (hp : ∀ a, Φ (a * aeval x p) = 0) (hQ : ∀ a, Φ (a * aeval y (polesPoly Q K)) = 0)
    (hζ : ∀ q ∈ Q, p.eval (q - ζ) ≠ 0) (m n : ℕ) :
    RationalSeries.value (fun N => ∑ k ∈ range (N + 1), ((-1) ^ k * N.choose k : ℂ) •
      b (x ^ (m + k) * y ^ (n + (N - k)))) ζ = Φ (x ^ m * y ^ n) := by
  have h1 : aeval (y - x) (diffPoly p Q K) ∈
      Ideal.span {aeval x p, aeval y (polesPoly Q K)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← aeval_algHom_apply,
      map_sub]
    refine aeval_diffPoly ?_ ?_ <;>
    · rw [aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 h1
  refine (value_eq_of_recursion (R := fun N => Φ ((y - x) ^ N * (x ^ m * y ^ n)))
    (g := diffPoly p Q K) (fun N => ?_) (isGeneratingPoly_iff.2 fun f => ?_) ?_).trans (by simp)
  · rw [pow_succ', mul_assoc, hΦ, sub_eq_neg_add y, add_pow, sum_mul, map_sum b]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [← map_smul, Algebra.smul_def, neg_pow x]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    exact congrArg b (by ring)
  · have h2 : (fun N => Φ ((y - x) ^ N * (x ^ m * y ^ n))) = fun N =>
        (Φ ∘ₗ LinearMap.mulRight ℂ (x ^ m * y ^ n) ∘ₗ (aeval (y - x)).toLinearMap) (X ^ N) :=
      funext fun N => by simp [mul_assoc]
    have h3 (r u t w : A) : r * (u * t) * w = r * u * w * t := by ring
    rw [h2, evalSeq_linearMap]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ← huv, mul_add, map_add,
      LinearMap.mulRight_apply]
    rw [h3, h3 _ v, hp, hQ, add_zero]
  · rw [diffPoly, eval_prod, prod_ne_zero_iff]
    exact fun q hq => by simpa [eval_comp] using fun h => absurd h (hζ q hq)

end Difference

section Pairing

variable {R : Type*} [Ring R] [Algebra ℂ R] {c z : ℕ → R} {P Q : Finset ℂ} {K : ℕ} {s : ℂ}

/-- The poles of a shifted series. -/
theorem polesPoly_comp (P : Finset ℂ) (K : ℕ) (s : ℂ) :
    (polesPoly P K).comp (X - Polynomial.C s) = polesPoly (P.image (· + s)) K := by
  rw [polesPoly, polesPoly, prod_image fun x _ y _ h => add_right_cancel h, Polynomial.prod_comp]
  refine prod_congr rfl fun p _ => ?_
  simp [sub_sub, add_comm]

/-- **The residue pairing as a series** in the distance `s` of the poles. -/
theorem value_eq_neg_residuePairing (hc : IsAdapted c P K) (hz : IsAdapted z Q K)
    (hPQ : Disjoint (P.image (· + s)) Q) (m n : ℕ) :
    RationalSeries.value (fun N => ∑ k ∈ range (N + 1), ((-1) ^ k * N.choose k : ℂ) •
      (c (m + k) * z (n + (N - k)))) s =
      -residuePairing (shiftedSeq c s) z (P.image (· + s)) Q K ((X - Polynomial.C s) ^ m)
        (X ^ n) := by
  set π := residuePairing (shiftedSeq c s) z (P.image (· + s)) Q K
  set Φ : ℂ[X] ⊗[ℂ] ℂ[X] →ₗ[ℂ] R := -TensorProduct.lift (π ∘ₗ taylor (-s)) with hΦdef
  set b : ℂ[X] ⊗[ℂ] ℂ[X] →ₗ[ℂ] R := LinearMap.mul' ℂ R ∘ₗ TensorProduct.map (evalSeq c) (evalSeq z)
  let ι₁ : ℂ[X] →ₐ[ℂ] ℂ[X] ⊗[ℂ] ℂ[X] := Algebra.TensorProduct.includeLeft
  let ι₂ : ℂ[X] →ₐ[ℂ] ℂ[X] ⊗[ℂ] ℂ[X] := Algebra.TensorProduct.includeRight
  have hι (i : ℂ[X] →ₐ[ℂ] ℂ[X] ⊗[ℂ] ℂ[X]) (p) : aeval (i X) p = i p := by
    rw [aeval_algHom_apply, aeval_X_left_apply]
  have hmul (g f : ℂ[X]) : ι₁ g * ι₂ f = g ⊗ₜ f :=
    (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by rw [one_mul, mul_one])
  have hxy (i j : ℕ) : ι₁ X ^ i * ι₂ X ^ j = (X ^ i) ⊗ₜ (X ^ j) := by
    rw [← map_pow, ← map_pow, hmul]
  have hΦ (g f : ℂ[X]) : Φ (g ⊗ₜ f) = -π (g.comp (X - Polynomial.C s)) f := by
    simp [hΦdef, taylor_apply, sub_eq_add_neg]
  have hb (g f : ℂ[X]) : b (g ⊗ₜ f) = evalSeq c g * evalSeq z f := rfl
  have hind {T : ℂ[X] ⊗[ℂ] ℂ[X] →ₗ[ℂ] R} (h : ∀ g f, T (g ⊗ₜ f) = 0) (a) : T a = 0 :=
    LinearMap.congr_fun (TensorProduct.ext' (h := 0) h) a
  have key := value_sub_pow (x := ι₁ X) (y := ι₂ X) (Φ := Φ) (b := b) (ζ := s)
    (p := polesPoly P K) (Q := Q) (K := K) (fun a => ?_) (fun a => ?_) (fun a => ?_)
    (fun q hq => ?_) m n
  · simpa only [hxy, hΦ, hb, evalSeq_X_pow, pow_comp, X_comp] using key
  · rw [← sub_eq_zero]
    refine hind (T := Φ ∘ₗ LinearMap.mulLeft ℂ (ι₂ X - ι₁ X) - (s • Φ - b)) (fun g f => ?_) a
    have h1 := residuePairing_X (hc.shiftedSeq s) hz hPQ (g.comp (X - Polynomial.C s)) f
    rw [evalSeq_shiftedSeq, comp_assoc] at h1
    have h2 : (ι₂ X - ι₁ X) * g ⊗ₜ f = g ⊗ₜ (X * f) - (X * g) ⊗ₜ f := by
      rw [← hmul, ← hmul, ← hmul, map_mul, map_mul]
      ring
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply, h2, sub_mul, map_sub, hΦ, hb, mul_comp, X_comp, ← smul_eq_C_mul,
      map_smul]
    simp only [sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X] at h1
    linear_combination (norm := module) -h1
  · refine hind (T := Φ ∘ₗ LinearMap.mulRight ℂ _) (fun g f => ?_) a
    rw [hι, LinearMap.comp_apply, LinearMap.mulRight_apply, ← hmul, mul_right_comm, ← map_mul, hmul,
      hΦ, mul_comp, polesPoly_comp, neg_eq_zero]
    exact residuePairing_left_eq_zero (hc.shiftedSeq s) _ _
  · refine hind (T := Φ ∘ₗ LinearMap.mulRight ℂ _) (fun g f => ?_) a
    rw [hι, LinearMap.comp_apply, LinearMap.mulRight_apply, ← hmul, mul_assoc, ← map_mul, hmul, hΦ,
      neg_eq_zero]
    exact residuePairing_right_eq_zero hz _ _
  · rw [polesPoly, eval_prod, prod_ne_zero_iff]
    intro p hp
    rw [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ fun h => disjoint_left.1 hPQ (mem_image_of_mem _ hp) ?_
    rwa [← sub_eq_zero.1 h, sub_add_cancel]

end Pairing

section Tensor

variable {I : Type*} {C : CartanDatum I} {ħ s : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]
  [IsScalarTower ℂ (Yangian C ħ) U]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The product of the actions on the two factors. -/
theorem leftAction_mul_rightAction (a b : Yangian C ħ) :
    leftAction C ħ V W a * rightAction C ħ V W b =
      TensorProduct.map (Algebra.lsmul ℂ ℂ V a) (Algebra.lsmul ℂ ℂ W b) :=
  TensorProduct.ext' fun _ _ => rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] in
/-- The shifted operators of a sequence of elements on the first factor. -/
theorem shiftedSeq_leftAction (a : ℕ → Yangian C ħ) (r : ℕ) :
    shiftedSeq (fun r => leftAction C ħ V W (a r)) s r =
      TensorProduct.map (shiftedOp (fun r => Algebra.lsmul ℂ ℂ V (a r)) s r) 1 := by
  rw [shiftedOp_eq]
  exact (map_shiftedSeq (Module.End.rTensorAlgHom ℂ V W) _ s r).symm

section Action

variable {P Q : I → Finset ℂ} {K : ℕ} (hħ : ħ ≠ 0)
  (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
  (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K) (hs : IsGenericShift P Q s)

/-- The raising operators of the tensor product. -/
theorem tensorAction_raising (i : I) (r : ℕ) :
    tensorAction hħ hV hW hs (x C ħ true i r) =
      TensorProduct.map (shiftedOp (xOp C ħ V true i) s r) 1 +
        TensorProduct.map 1 (xOp C ħ W true i r) - ħ • RationalSeries.value (fun N =>
          ∑ n ∈ range (N + 1), ((-1) ^ n * N.choose n : ℂ) •
            TensorProduct.map (xiOp C ħ V i n) (xOp C ħ W true i (r + (N - n)))) s := by
  have h1 := congrFun (congrFun (congrFun (tensorHom_x hħ (isPoleBound_leftAction hV)
    (isPoleBound_rightAction hW) commute_leftAction_rightAction hs) true) i) r
  have h2 := value_eq_neg_residuePairing ((isPoleBound_leftAction (W := W) hV).xiSeq_adapted i)
    (isPoleBound_rightAction (V := V) hW true i) (hs.disjoint i i) 0 r
  refine h1.trans ?_
  rw [tensorXSeq, tensorX, if_pos rfl, dressed_eq (isPoleBound_rightAction hW true i),
    evalSeq_X_pow, ← add_assoc, ← pow_zero (X - Polynomial.C s), ← neg_eq_iff_eq_neg.2 h2, smul_neg,
    ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg (ħ • ·)
    (congrArg (RationalSeries.value · s) (funext fun N => sum_congr rfl fun n _ => ?_)))
  · exact shiftedSeq_leftAction (fun r => x C ħ true i r) r
  · rfl
  · rw [zero_add]
    exact congrArg _ (leftAction_mul_rightAction _ _)

/-- The lowering operators of the tensor product. -/
theorem tensorAction_lowering (i : I) (r : ℕ) :
    tensorAction hħ hV hW hs (x C ħ false i r) =
      TensorProduct.map (shiftedOp (xOp C ħ V false i) s r) 1 +
        TensorProduct.map 1 (xOp C ħ W false i r) + ħ • (∑ p ∈ range r,
          TensorProduct.map (shiftedOp (xOp C ħ V false i) s p) (xiOp C ħ W i (r - 1 - p)) +
        RationalSeries.value (fun N => ∑ n ∈ range (N + 1), ((-1) ^ n * N.choose n : ℂ) •
          TensorProduct.map (xOp C ħ V false i n) (xiOp C ħ W i (r + (N - n)))) s) := by
  have h1 := congrFun (congrFun (congrFun (tensorHom_x hħ (isPoleBound_leftAction hV)
    (isPoleBound_rightAction hW) commute_leftAction_rightAction hs) false) i) r
  have hc := isPoleBound_leftAction (W := W) hV false i
  have hz := (isPoleBound_rightAction (V := V) hW).xiSeq_adapted i
  have h2 := value_eq_neg_residuePairing hc hz (hs.disjoint i i) 0 r
  have h3 := evalSeq_tensorXi (ħ := ħ) (hc.shiftedSeq s) hz (hs.disjoint i i)
    (fun m n => (isCommutingData_shiftedSeq commute_leftAction_rightAction s).x_xi false i i m n)
    (X ^ r)
  rw [pow_zero] at h2
  refine h1.trans ?_
  rw [tensorXSeq, tensorX, if_neg (by simp), ← sub_eq_iff_eq_add'.2 h3, dressed_eq hz,
    evalSeq_X_pow, evalSeq_X_pow, tensorXi, ← neg_eq_iff_eq_neg.2 h2]
  have h4 (p : ℕ) : shiftedSeq (xSeq (leftAction C ħ V W) false i) s p =
      TensorProduct.map (shiftedOp (xOp C ħ V false i) s p) 1 :=
    shiftedSeq_leftAction (fun r => x C ħ false i r) p
  have h5 (p m : ℕ) : shiftedSeq (xSeq (leftAction C ħ V W) false i) s p *
      xiSeq (rightAction C ħ V W) i m =
        TensorProduct.map (shiftedOp (xOp C ħ V false i) s p) (xiOp C ħ W i m) := by
    rw [h4]
    exact TensorProduct.ext' fun _ _ => rfl
  have h6 (n m : ℕ) : xSeq (leftAction C ħ V W) false i n * xiSeq (rightAction C ħ V W) i m =
      TensorProduct.map (xOp C ħ V false i n) (xiOp C ħ W i m) := leftAction_mul_rightAction _ _
  have h7 : xSeq (rightAction C ħ V W) false i r = TensorProduct.map 1 (xOp C ħ W false i r) := rfl
  simp only [h5, h6, zero_add]
  rw [h4, h7]
  module

end Action

/-- **The deformed Drinfeld coproduct of the Yangian.**  Let `τ_s` be the shift of the first factor.
On `V ⊗_s W` the series `ξ_i(u)` act as `ξ_i(u - s) ⊗ ξ_i(u)`, the raising operators as
`τ_s x^+_r ⊗ 1 + 1 ⊗ x^+_r - ħ ∑ s ^ (-N-1) (-1) ^ n (N choose n) ξ_n ⊗ x^+_{r+N-n}`, and the
lowering ones as `τ_s x^-_r ⊗ 1 + 1 ⊗ x^-_r + ħ ∑ τ_s x^-_p ⊗ ξ_{r-1-p}` and
`ħ ∑ s ^ (-N-1) (-1) ^ n (N choose n) x^-_n ⊗ ξ_{r+N-n}`, over `n ≤ N` and `p < r`.  The series in
`s⁻¹` are expansions at infinity of rational functions, of which the values at `s` are meant. -/
theorem isDrinfeldTensor_iff_coproduct [Finite I] (hħ : ħ ≠ 0)
    (hd : Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) :
    IsDrinfeldTensor C ħ s e ↔
      (∀ i r v w, xi C ħ i r • e (v ⊗ₜ w) =
        e (shiftedOp (xiOp C ħ V i) s r v ⊗ₜ w + v ⊗ₜ (xi C ħ i r • w) +
          ħ • ∑ p ∈ range r, shiftedOp (xiOp C ħ V i) s p v ⊗ₜ (xi C ħ i (r - 1 - p) • w))) ∧
      (∀ i r t, x C ħ true i r • e t = e ((TensorProduct.map (shiftedOp (xOp C ħ V true i) s r) 1 +
        TensorProduct.map 1 (xOp C ħ W true i r) - ħ • RationalSeries.value (fun N =>
          ∑ n ∈ range (N + 1), ((-1) ^ n * N.choose n : ℂ) •
            TensorProduct.map (xiOp C ħ V i n) (xOp C ħ W true i (r + (N - n)))) s :
              Module.End ℂ (V ⊗[ℂ] W)) t)) ∧
      ∀ i r t, x C ħ false i r • e t = e ((TensorProduct.map (shiftedOp (xOp C ħ V false i) s r) 1 +
        TensorProduct.map 1 (xOp C ħ W false i r) + ħ • (∑ p ∈ range r,
          TensorProduct.map (shiftedOp (xOp C ħ V false i) s p) (xiOp C ħ W i (r - 1 - p)) +
        RationalSeries.value (fun N => ∑ n ∈ range (N + 1), ((-1) ^ n * N.choose n : ℂ) •
          TensorProduct.map (xOp C ħ V false i n) (xiOp C ħ W i (r + (N - n)))) s) :
            Module.End ℂ (V ⊗[ℂ] W)) t) := by
  have := Fintype.ofFinite I
  obtain ⟨P, K, hV, hP⟩ := exists_isPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _)
  obtain ⟨Q, L, hW, hQ⟩ := exists_isPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _)
  replace hV := hV.mono (fun i => subset_rfl) (le_max_left K L)
  replace hW := hW.mono (fun i => subset_rfl) (le_max_right K L)
  have hs : IsGenericShift P Q s := fun i j p hp hq => by
    rw [← mem_coe, hP, Set.mem_iUnion] at hp
    rw [← mem_coe, hQ, Set.mem_iUnion] at hq
    obtain ⟨ε, hp⟩ := hp
    obtain ⟨η, hq⟩ := hq
    exact Set.disjoint_left.1 hd ⟨p, YangianContours.poles_xOp_subset hħ ε i hp, rfl⟩
      (YangianContours.poles_xOp_subset hħ η j hq)
  rw [isDrinfeldTensor_iff hħ hV hW hs e, and_iff_right hd]
  simp only [← tensorAction_raising hħ hV hW hs, ← tensorAction_lowering hħ hV hW hs,
    ← tensorAction_xi hħ hV hW hs]
  refine ⟨fun h => ⟨fun i r v w => h _ _, fun i r t => h _ _, fun i r t => h _ _⟩,
    fun ⟨hxi, hplus, hminus⟩ a t => ?_⟩
  have hext (y : Yangian C ħ) (hy : ∀ v w, y • e (v ⊗ₜ w) =
      e (tensorAction hħ hV hW hs y (v ⊗ₜ w))) :
      (LinearEquiv.conjAlgEquiv ℂ e.symm).toAlgHom.comp (Algebra.lsmul ℂ ℂ U) y =
        tensorAction hħ hV hW hs y := TensorProduct.ext' fun v w => by
    simpa using (e.symm_apply_eq).2 (hy v w)
  have key : (LinearEquiv.conjAlgEquiv ℂ e.symm).toAlgHom.comp (Algebra.lsmul ℂ ℂ U) =
      tensorAction hħ hV hW hs := by
    refine algHom_ext_seq (funext fun i => funext fun r => hext _ (hxi i r))
      (funext fun ε => funext fun i => funext fun r => ?_)
    cases ε
    · exact hext _ fun v w => hminus i r _
    · exact hext _ fun v w => hplus i r _
  rw [← key]
  simp

end Tensor

end Checks.YangianCoproduct

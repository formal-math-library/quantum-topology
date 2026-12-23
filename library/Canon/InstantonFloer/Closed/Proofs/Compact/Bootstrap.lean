/-
One order gained for the difference of two connections, linearly in the curvature.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.PairBootstrap

/-!
# The bootstrap of the difference of two connections

Let `B` be fixed and let `v` be a pair with real function at least one half on which all powers of
the twisted operator of `A` and `B` are bounded in square mean.  Then the coderivative and the
curl of `A - B` are bounded in the order `k` by the order `k` of the curvature of `A` and a
sublinear power of the order `k + 1` of `A - B`, so the elliptic estimate gains one order.

* `FarTopology.InstantonClosed.exists_jetNorm_sub_succ_le`: the bootstrap step.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Algebra

/-- A quaternion as the component `k` of four. -/
def valueSlot (k : Fin 4) : ℍ[ℝ] →L[ℝ] PairValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 fun l => if l = k then q else 0
      map_add' := fun q q' => by ext l : 1; by_cases h : l = k <;> simp [h]
      map_smul' := fun c q => by ext l : 1; by_cases h : l = k <;> simp [h] }

/-- The sum of the components is the vector. -/
theorem sum_valueSlot (p : PairValue) : ∑ k, valueSlot k (p k) = p := by
  ext l : 1
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single l (fun k _ hk => ?_) (by simp)).trans ?_
  · simp [valueSlot, Ne.symm hk]
  · simp [valueSlot]

/-- The commutator as a bilinear map. -/
def bracketMul : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip

/-- The commutator, applied. -/
theorem bracketMul_apply (p q : ℍ[ℝ]) : bracketMul p q = ⁅p, q⁆ := by
  simp [bracketMul, Ring.lie_def]

end Algebra

/-- The interpolated bound inside a sum that has the sublinear power. -/
theorem add_rpow_mul_rpow_le {R Z p X S : ℝ} (hZ : 0 ≤ Z) (hp : 0 ≤ p) (hX : 0 ≤ X) (hS : 0 ≤ S)
    (hZX : Z ≤ p * X) :
    |R| + |R| ^ (1 / 4 : ℝ) * Z ^ (3 / 4 : ℝ) ≤
      (|R| + |R| ^ (1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) * (1 + S + X ^ (3 / 4 : ℝ)) := by
  have h1 : Z ^ (3 / 4 : ℝ) ≤ p ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) :=
    (Real.rpow_le_rpow hZ hZX (by norm_num)).trans_eq (Real.mul_rpow hp hX)
  have h2 : 0 ≤ |R| ^ (1 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg R) _
  have h3 : 0 ≤ p ^ (3 / 4 : ℝ) := Real.rpow_nonneg hp _
  have h4 : 0 ≤ X ^ (3 / 4 : ℝ) := Real.rpow_nonneg hX _
  nlinarith [mul_le_mul_of_nonneg_left h1 h2, abs_nonneg R, mul_nonneg (abs_nonneg R) hS,
    mul_nonneg (abs_nonneg R) h4, mul_nonneg (mul_nonneg h2 h3) hS, mul_nonneg h2 h3]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {B : Form M}

/-- The star of the curvature of a connection is smooth. -/
theorem contMDiff_starCurvature {A : Form M} (hA : IsConnection A) (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (starCurvature e A a) := by
  unfold starCurvature
  simp only [Ring.lie_def]
  exact (((e.contMDiff_deriv _ (hA _).1).sub (e.contMDiff_deriv _ (hA _).1)).sub
    (contMDiff_finsetSum fun k _ => (Manifold.contMDiff_structureFunction e.isFrame _ _ k).smul
      (hA k).1)).add ((Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hA _).1
        (hA _).1).sub (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hA _).1
          (hA _).1))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The vector of the difference of two connections, as a form, is smooth. -/
theorem contMDiff_pairVec_sub {A : Form M} (hA : IsConnection A) (hB : IsConnection B) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
      (pairVec ((0, fun i y => A i y - B i y) : Pair M)) :=
  contMDiff_pairVec contMDiff_const fun i => (hA i).1.sub (hB i).1

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- A jet norm by those of the components. -/
theorem jetNorm_le_sum_components {f : M → PairValue}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ f) (k : ℕ) :
    jetNorm e.toFun k f ≤ ∑ l, ‖valueSlot l‖ * jetNorm e.toFun k (fun x => f x l) := by
  have hc : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x l := fun l =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) l).contMDiff.comp hf
  have he : f = ∑ l, fun x => valueSlot l (f x l) := funext fun x => by
    rw [Finset.sum_apply, sum_valueSlot]
  conv_lhs => rw [he]
  exact (jetNorm_sum_le e.isFrame k _ fun l => (valueSlot l).contMDiff.comp (hc l)).trans
    (Finset.sum_le_sum fun l _ => jetNorm_clm_le e.isFrame _ k (hc l))

variable [T2Space M] [ConnectedSpace M]

/-- The coderivative of the difference, times the function of the pair. -/
theorem exists_jetNorm_smul_covAdjoint_le (e : OrientedFrame o) (hB : IsConnection B) {k : ℕ}
    (hk : 1 ≤ k) (R : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A : Form M} (hA : IsConnection A) (v : QuatPairs e),
      (∀ x, v x 0 = (((v x 0).re : ℝ) : ℍ[ℝ])) →
      jetNorm e.toFun (k + 1) ⇑v ≤ R →
      jetNorm e.toFun k ⇑(twistedEnd hA hB (twistedEnd hA hB v)) ≤ R →
      (∀ i, jetNorm e.toFun k (A i - B i) ≤ R) →
      jetNorm e.toFun k (fun x => (v x 0).re • covAdjoint e B (fun i y => A i y - B i y) x) ≤
        c * (1 + (∑ b, jetNorm e.toFun k (starCurvature e A b)) +
          jetNorm e.toFun (k + 1) (pairVec ((0, fun i y => A i y - B i y) : Pair M)) ^
            (3 / 4 : ℝ)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  set π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ])
  set β : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (2 : ℝ) • ContinuousLinearMap.lsmul ℝ ℝ
  set μ₁ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  set μ₂ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  obtain ⟨P, hP0, hP⟩ :=
    exists_jetNorm_bilin_le_interp (V := ℝ) (V' := ℍ[ℝ]) e.isFrame hE β hk
  obtain ⟨Q, hQ0, hQ⟩ :=
    exists_jetNorm_bilin_le_succ (V := ℍ[ℝ]) (V' := ℍ[ℝ]) e.isFrame hE μ₁ hk
  obtain ⟨Q', hQ'0, hQ'⟩ :=
    exists_jetNorm_bilin_le_succ (V := ℍ[ℝ]) (V' := ℍ[ℝ]) e.isFrame hE μ₂ hk
  set n₁ : ℝ := ‖imaginaryPart.comp (π₀ 0)‖
  set n₂ : ℝ := ‖realPart.comp (π₀ 0)‖
  set c₂ : ℝ := ∑ i : Fin 3,
    P * (n₂ * |R|) * (|R| + |R| ^ (1 / 4 : ℝ) * ‖π₀ i.succ‖ ^ (3 / 4 : ℝ))
  set c₃ : ℝ := ‖imaginaryPart‖ * ∑ a : Fin 3,
    (Q * (‖π₀ a.succ‖ * |R|) + Q' * (jetNorm e.toFun k (starCurvature e B a) * (‖π₀ a.succ‖ * |R|)))
  have hc₂ : 0 ≤ c₂ := Finset.sum_nonneg fun i _ => by positivity
  have hc₃ : 0 ≤ c₃ := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Finset.sum_nonneg
    fun a _ =>
    add_nonneg (by positivity) (mul_nonneg hQ'0 (mul_nonneg (jetNorm_nonneg _ _) (by positivity))))
  refine ⟨n₁ * |R| + (c₂ + c₃), by positivity, fun {A} hA v hre hv hw ha => ?_⟩
  set α := pairVec ((0, fun i y => A i y - B i y) : Pair M) with hα
  have hαs : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ α := contMDiff_pairVec_sub hA hB
  set X := jetNorm e.toFun (k + 1) α
  set S := ∑ b, jetNorm e.toFun k (starCurvature e A b)
  have hX : 0 ≤ X := jetNorm_nonneg _ _
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ => jetNorm_nonneg _ _
  have hY : 1 ≤ 1 + S + X ^ (3 / 4 : ℝ) := by linarith [Real.rpow_nonneg hX (3 / 4 : ℝ)]
  set Y := 1 + S + X ^ (3 / 4 : ℝ) with hYdef
  have hv' : ∀ l, jetNorm e.toFun (k + 1) (fun x => v x l) ≤ ‖π₀ l‖ * |R| := fun l =>
    (jetNorm_clm_le e.isFrame (π₀ l) (k + 1) v.contMDiff).trans
      (mul_le_mul_of_nonneg_left (hv.trans (le_abs_self R)) (norm_nonneg _))
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (v y 0).re :=
    (realPart.comp (π₀ 0)).contMDiff.comp v.contMDiff
  have hws : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => v x l := fun l =>
    (π₀ l).contMDiff.comp v.contMDiff
  let f₁ : M → ℍ[ℝ] := fun x => imaginaryPart (twistedEnd hA hB (twistedEnd hA hB v) x 0)
  let f₂ : Fin 3 → M → ℍ[ℝ] := fun i x =>
    β (Manifold.frameDeriv e.toFun i (fun y => (v y 0).re) x) ((A i - B i) x)
  let f₃ : Fin 3 → M → ℍ[ℝ] := fun a x =>
    μ₁ (starCurvature e A a x) (v x a.succ) - μ₂ (starCurvature e B a x) (v x a.succ)
  have hf₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f₁ :=
    (imaginaryPart.comp (π₀ 0)).contMDiff.comp (twistedEnd hA hB (twistedEnd hA hB v)).contMDiff
  have hf₂ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f₂ i) := fun i =>
    Manifold.contMDiff_bilin β (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun i) hρ)
      ((hA i).1.sub (hB i).1)
  have hf₃ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f₃ a) := fun a =>
    (Manifold.contMDiff_bilin μ₁ (contMDiff_starCurvature hA a) (hws _)).sub
      (Manifold.contMDiff_bilin μ₂ (contMDiff_starCurvature hB a) (hws _))
  have hsum₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ i, f₂ i) := by
    simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun i _ => hf₂ i
  have hsum₃ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ a, f₃ a) := by
    simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun a _ => hf₃ a
  have hh : (fun x => (v x 0).re • covAdjoint e B (fun i y => A i y - B i y) x) =
      f₁ + (∑ i, f₂ i + fun x => imaginaryPart ((∑ a, f₃ a) x)) := funext fun x => by
    rw [smul_covAdjoint_sub hA hB v hre x]
    simp [f₁, f₂, f₃, β, μ₁, μ₂, Finset.smul_sum]
  rw [hh]
  refine (jetNorm_add_le e.isFrame k hf₁ (hsum₂.add (imaginaryPart.contMDiff.comp hsum₃))).trans ?_
  rw [add_mul (n₁ * |R|), add_mul c₂]
  refine add_le_add ?_ ((jetNorm_add_le e.isFrame k hsum₂
    (imaginaryPart.contMDiff.comp hsum₃)).trans (add_le_add ?_ ?_))
  · refine ((jetNorm_clm_le e.isFrame (imaginaryPart.comp (π₀ 0)) k
      (twistedEnd hA hB (twistedEnd hA hB v)).contMDiff).trans
        (mul_le_mul_of_nonneg_left (hw.trans (le_abs_self R)) (norm_nonneg _))).trans ?_
    exact le_mul_of_one_le_right (by positivity) hY
  · refine (jetNorm_sum_le e.isFrame k _ hf₂).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (hP _ (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun i) hρ) _
      ((hA i).1.sub (hB i).1)).trans ?_
    rw [mul_assoc P, mul_assoc P]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    rw [mul_assoc (n₂ * |R|)]
    refine mul_le_mul ((jetNorm_frameDeriv_le k _ i).trans
      ((jetNorm_clm_le e.isFrame (realPart.comp (π₀ 0)) (k + 1) v.contMDiff).trans
        (mul_le_mul_of_nonneg_left (hv.trans (le_abs_self R)) (norm_nonneg _)))) ?_
      (add_nonneg (jetNorm_nonneg _ _) (mul_nonneg (Real.rpow_nonneg (jetNorm_nonneg _ _) _)
        (Real.rpow_nonneg (jetNorm_nonneg _ _) _))) (by positivity)
    refine le_trans (add_le_add ((ha i).trans (le_abs_self R)) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (jetNorm_nonneg _ _) ((ha i).trans (le_abs_self R)) (by norm_num))
      (Real.rpow_nonneg (jetNorm_nonneg _ _) _))) (add_rpow_mul_rpow_le (jetNorm_nonneg _ _)
        (ContinuousLinearMap.opNorm_nonneg _) hX hS ?_)
    have he : (fun y => π₀ i.succ (α y)) = fun y => A i y - B i y := funext fun y => by
      fin_cases i <;> simp [π₀, α, pairVec]
    rw [← he]
    exact jetNorm_clm_le e.isFrame (π₀ i.succ) (k + 1) hαs
  · refine (jetNorm_clm_le e.isFrame imaginaryPart k hsum₃).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((jetNorm_sum_le e.isFrame k _ hf₃).trans ?_)
      (norm_nonneg _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (jetNorm_sub_le e.isFrame k
      (Manifold.contMDiff_bilin μ₁ (contMDiff_starCurvature hA a) (hws _))
      (Manifold.contMDiff_bilin μ₂ (contMDiff_starCurvature hB a) (hws _))).trans ?_
    rw [add_mul]
    refine add_le_add ((hQ _ (contMDiff_starCurvature hA a) _ (hws _)).trans ?_)
      ((hQ' _ (contMDiff_starCurvature hB a) _ (hws _)).trans ?_)
    · rw [mul_assoc Q, mul_comm (‖π₀ a.succ‖ * |R|)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hv' _) (jetNorm_nonneg _ _)
        (le_trans zero_le_one hY)) hQ0
      refine (Finset.single_le_sum (f := fun b => jetNorm e.toFun k (starCurvature e A b))
        (fun b _ => jetNorm_nonneg _ _) (Finset.mem_univ a)).trans ?_
      linarith [Real.rpow_nonneg hX (3 / 4 : ℝ)]
    · refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hv' _) (jetNorm_nonneg _ _)) hQ'0).trans ?_
      exact le_mul_of_one_le_right (mul_nonneg hQ'0 (mul_nonneg (jetNorm_nonneg _ _)
        (by positivity))) hY

/-- The curl of the difference. -/
theorem exists_jetNorm_starCovCurl_le (e : OrientedFrame o) (hB : IsConnection B) {k : ℕ}
    (hk : 1 ≤ k) (R : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A : Form M}, IsConnection A →
      (∀ i, jetNorm e.toFun k (A i - B i) ≤ R) → ∀ a,
      jetNorm e.toFun k (starCovCurl e B (fun i y => A i y - B i y) a) ≤
        c * (1 + (∑ b, jetNorm e.toFun k (starCurvature e A b)) +
          jetNorm e.toFun (k + 1) (pairVec ((0, fun i y => A i y - B i y) : Pair M)) ^
            (3 / 4 : ℝ)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨P, hP0, hP⟩ :=
    exists_jetNorm_bilin_le_interp (V := ℍ[ℝ]) (V' := ℍ[ℝ]) e.isFrame hE bracketMul hk
  set N : ℝ := ∑ b, jetNorm e.toFun k (starCurvature e B b)
  set π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ])
  set p : ℝ := ∑ l, ‖π₀ l‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun b _ => jetNorm_nonneg _ _
  have hp : 0 ≤ p := Finset.sum_nonneg fun l _ => ContinuousLinearMap.opNorm_nonneg _
  refine ⟨1 + N + P * (|R| * (|R| + |R| ^ (1 / 4 : ℝ) * p ^ (3 / 4 : ℝ))), by positivity,
    fun {A} hA ha a => ?_⟩
  set α := pairVec ((0, fun i y => A i y - B i y) : Pair M)
  set X := jetNorm e.toFun (k + 1) α
  set S := ∑ b, jetNorm e.toFun k (starCurvature e A b)
  have hX : 0 ≤ X := jetNorm_nonneg _ _
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ => jetNorm_nonneg _ _
  have hY : 1 ≤ 1 + S + X ^ (3 / 4 : ℝ) := by linarith [Real.rpow_nonneg hX (3 / 4 : ℝ)]
  set Y := 1 + S + X ^ (3 / 4 : ℝ)
  let f : M → ℍ[ℝ] := fun x => bracketMul ((A (a + 1) - B (a + 1)) x) ((A (a + 2) - B (a + 2)) x)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f :=
    Manifold.contMDiff_bilin bracketMul ((hA _).1.sub (hB _).1) ((hA _).1.sub (hB _).1)
  have he : starCovCurl e B (fun i y => A i y - B i y) a =
      starCurvature e A a - starCurvature e B a - f := funext fun x => by
    simp only [Pi.sub_apply, f, bracketMul_apply, starCurvature_eq_add (e := e) hA hB a x]
    abel
  rw [he]
  refine (jetNorm_sub_le e.isFrame k ((contMDiff_starCurvature hA a).sub
    (contMDiff_starCurvature hB a)) hf).trans ?_
  rw [add_mul (1 + N)]
  refine add_le_add ((jetNorm_sub_le e.isFrame k (contMDiff_starCurvature hA a)
    (contMDiff_starCurvature hB a)).trans ?_) ((hP _ ((hA _).1.sub (hB _).1) _
      ((hA _).1.sub (hB _).1)).trans ?_)
  · rw [add_mul 1 N, one_mul]
    refine add_le_add ((Finset.single_le_sum
      (f := fun b => jetNorm e.toFun k (starCurvature e A b)) (fun b _ => jetNorm_nonneg _ _)
        (Finset.mem_univ a)).trans (by linarith [Real.rpow_nonneg hX (3 / 4 : ℝ)]))
      ((Finset.single_le_sum (f := fun b => jetNorm e.toFun k (starCurvature e B b))
        (fun b _ => jetNorm_nonneg _ _) (Finset.mem_univ a)).trans (le_mul_of_one_le_right hN hY))
  · rw [mul_assoc P, mul_assoc |R|]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((ha _).trans (le_abs_self R)) ?_
      (add_nonneg (jetNorm_nonneg _ _) (mul_nonneg (Real.rpow_nonneg (jetNorm_nonneg _ _) _)
        (Real.rpow_nonneg (jetNorm_nonneg _ _) _))) (abs_nonneg R)) hP0
    refine le_trans (add_le_add ((ha _).trans (le_abs_self R)) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (jetNorm_nonneg _ _) ((ha _).trans (le_abs_self R)) (by norm_num))
      (Real.rpow_nonneg (jetNorm_nonneg _ _) _))) (add_rpow_mul_rpow_le (jetNorm_nonneg _ _)
        hp hX hS ?_)
    have he' : (fun y => π₀ (a + 2).succ (α y)) = fun y => A (a + 2) y - B (a + 2) y :=
      funext fun y => by fin_cases a <;> simp [π₀, α, pairVec]
    rw [← he']
    refine (jetNorm_clm_le e.isFrame (π₀ (a + 2).succ) (k + 1)
      (contMDiff_pairVec_sub hA hB)).trans (mul_le_mul_of_nonneg_right ?_ hX)
    exact Finset.single_le_sum (f := fun l => ‖π₀ l‖)
      (fun l _ => ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ _)

/-- **The bootstrap step**: if the difference is bounded in the order `k ≥ 1`, it is bounded in
the order `k + 1`, linearly in the order `k` of the curvature. -/
theorem exists_jetNorm_sub_succ_le (e : OrientedFrame o) (hB : IsConnection B) {k : ℕ}
    (hk : 1 ≤ k) (R : ℝ) :
    ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ {A : Form M} (hA : IsConnection A) (v : QuatPairs e),
      (∀ x, v x 0 = (((v x 0).re : ℝ) : ℍ[ℝ]) ∧ 1 / 2 ≤ (v x 0).re) →
      (∀ n : ℕ, ‖(twistedEnd hA hB ^ n) v‖ ≤ R) →
      (∀ i, jetNorm e.toFun k (A i - B i) ≤ R) →
      ∀ i, jetNorm e.toFun (k + 1) (A i - B i) ≤
        Φ * (1 + ∑ b, jetNorm e.toFun k (starCurvature e A b)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨Φv, hΦv⟩ := exists_jetNorm_pow_twistedEnd_le e hB k R
  set R' : ℝ := |Φv 0| + |Φv 2| + |R| with hR'
  obtain ⟨c₀, hc₀0, hc₀⟩ := exists_jetNorm_smul_covAdjoint_le e hB hk R'
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_jetNorm_starCovCurl_le e hB hk R
  set π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ])
  obtain ⟨d, hd0, hd⟩ := exists_jetNorm_le_smul (V := ℍ[ℝ]) e.isFrame hE k
    (‖realPart.comp (π₀ 0)‖ * R')
  obtain ⟨g, hg0, hg⟩ := jetNorm_succ_le_of_diracType e.isFrame inner_hessianSymbol
    hessianSymbol_clifford (contMDiff_zeroOrder e fun a => (hB a).1) k
  set σ : ℝ := ∑ l, ‖valueSlot l‖
  set b : ℝ := g * (σ * (d * c₀ + c₁) + σ * |R|)
  set p : ℝ := ∑ l, ‖π₀ l‖
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun l _ => ContinuousLinearMap.opNorm_nonneg _
  have hp : 0 ≤ p := Finset.sum_nonneg fun l _ => ContinuousLinearMap.opNorm_nonneg _
  have hb0 : 0 ≤ b := by positivity
  refine ⟨p * (4 * b + b ^ 4), by positivity, fun {A} hA v hv0 hv ha i => ?_⟩
  have hk1 : max k 1 = k := max_eq_left hk
  have hΦ := hΦv hA v hv (by rw [hk1]; exact ha)
  set α := pairVec ((0, fun i y => A i y - B i y) : Pair M) with hα
  have hαs : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ α := contMDiff_pairVec_sub hA hB
  set X := jetNorm e.toFun (k + 1) α with hXdef
  set S := ∑ b, jetNorm e.toFun k (starCurvature e A b)
  have hX : 0 ≤ X := jetNorm_nonneg _ _
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ => jetNorm_nonneg _ _
  have hY : 1 ≤ 1 + S + X ^ (3 / 4 : ℝ) := by linarith [Real.rpow_nonneg hX (3 / 4 : ℝ)]
  set Y := 1 + S + X ^ (3 / 4 : ℝ) with hYdef
  set w : Pair M := (0, fun i y => A i y - B i y) with hw
  have hsys : systemApply hessianSymbol (zeroOrder e B) e.toFun α =
      pairVec (extendedHessian e B w) := funext fun x =>
    (pairVec_extendedHessian_eq e B (u := w) contMDiff_const
      (fun i => (hA i).1.sub (hB i).1) x).symm
  have hρlow : ∀ x, 1 / 2 ≤ (v x 0).re := fun x => (hv0 x).2
  have hv1 : jetNorm e.toFun (k + 1) ⇑v ≤ R' := by
    refine le_trans ?_ (by linarith [le_abs_self (Φv 0), abs_nonneg (Φv 2), abs_nonneg R] :
      Φv 0 ≤ R')
    simpa using hΦ 0
  have hv2 : jetNorm e.toFun k ⇑(twistedEnd hA hB (twistedEnd hA hB v)) ≤ R' := by
    refine le_trans (jetNorm_mono k.le_succ _) (le_trans ?_
      (by linarith [le_abs_self (Φv 2), abs_nonneg (Φv 0), abs_nonneg R] : Φv 2 ≤ R'))
    simpa [pow_succ'] using hΦ 2
  have hcov : jetNorm e.toFun k (covAdjoint e B (fun i y => A i y - B i y)) ≤ d * c₀ * Y := by
    have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (v y 0).re :=
      (realPart.comp (π₀ 0)).contMDiff.comp v.contMDiff
    have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (covAdjoint e B (fun i y => A i y - B i y)) := by
      have h := (π₀ 0).contMDiff.comp (contMDiff_systemApply e.isFrame (σ := hessianSymbol)
        (contMDiff_zeroOrder e fun a => (hB a).1) hαs)
      rw [hsys] at h
      exact h
    refine (hd _ hρ hρlow ((jetNorm_clm_le e.isFrame (realPart.comp (π₀ 0)) (k + 1)
      v.contMDiff).trans (mul_le_mul_of_nonneg_left hv1 (norm_nonneg _))) _ hcs).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc₀ hA v (fun x => (hv0 x).1) hv1 hv2 fun i => (ha i).trans
      (by linarith [le_abs_self R, abs_nonneg (Φv 0), abs_nonneg (Φv 2)])) hd0
  have hsys' : jetNorm e.toFun k (systemApply hessianSymbol (zeroOrder e B) e.toFun α) ≤
      σ * (d * c₀ + c₁) * Y := by
    refine (jetNorm_le_sum_components (contMDiff_systemApply e.isFrame
      (contMDiff_zeroOrder e fun a => (hB a).1) hαs) k).trans ?_
    rw [mul_assoc σ, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
    rw [hsys, add_mul]
    have h0 : 0 ≤ d * c₀ * Y := by positivity
    have h1 : 0 ≤ c₁ * Y := by positivity
    refine Fin.cases ?_ (fun a => ?_) l
    · refine le_trans (le_of_eq ?_) (hcov.trans (le_add_of_nonneg_right h1))
      rfl
    · refine le_trans (le_of_eq ?_) ((hc₁ hA ha a).trans (le_add_of_nonneg_left h0))
      congr 1
      funext x
      fin_cases a <;> simp [pairVec, w, extendedHessian, covDeriv, OrientedFrame.deriv,
        Manifold.frameDeriv_fun_const, Pi.zero_def, Ring.lie_def]
  have hα' : jetNorm e.toFun k α ≤ σ * |R| := by
    refine (jetNorm_le_sum_components hαs k).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
    refine Fin.cases ?_ (fun a => ?_) l
    · rw [show (fun x => α x 0) = fun x => (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ((A 0 - B 0) x) from
        funext fun x => by simp [α, pairVec]]
      refine (jetNorm_clm_le e.isFrame _ k ((hA 0).1.sub (hB 0).1)).trans ?_
      simp
    · rw [show (fun x => α x a.succ) = A a - B a from funext fun x => by
        fin_cases a <;> simp [α, pairVec]]
      exact (ha a).trans (le_abs_self R)
  have hXle : X ≤ b * (1 + S) + b * X ^ (3 / 4 : ℝ) := by
    refine (hg α hαs).trans ((mul_le_mul_of_nonneg_left (add_le_add hsys'
      (hα'.trans (le_mul_of_one_le_right (by positivity) hY))) hg0).trans_eq ?_)
    simp only [b, hYdef]
    ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (le_of_le_add_mul_rpow hX hb0 hXle) hp).trans ?_)
  · rw [show (A i - B i) = fun y => π₀ i.succ (α y) from funext fun y => by
      fin_cases i <;> simp [π₀, α, pairVec]]
    exact (jetNorm_clm_le e.isFrame (π₀ i.succ) (k + 1) hαs).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun l => ‖π₀ l‖)
        (fun l _ => ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ _)) hX)
  · rw [mul_assoc p, add_mul, ← mul_assoc (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
      (by linarith))) hp

end FarTopology.InstantonClosed

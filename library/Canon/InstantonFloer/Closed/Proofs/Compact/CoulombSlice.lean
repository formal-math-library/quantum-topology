/-
The Coulomb slice at a critical point: a connection nearby is gauge equivalent to one coclosed
relative to the point and close to it with one derivative.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.CoulombTerm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.FixedPoint
import Canon.InstantonFloer.Closed.Proofs.Compact.HessianInverse

/-!
# The Coulomb slice at a critical point

A gauge transformation `g = 1 + u` carries `α + a` into the slice at `α` if the imaginary part of
`u` solves the Laplace equation with the nonlinear part as right hand side and the real part is
minus half of `|u|²`.  That equation contracts a small ball of the fourth order and is tame in
the higher ones, so it has a smooth solution, small in the fourth order.

* `FarTopology.InstantonClosed.gaugeTransform_sub_eq`: the transform by `1 + u`.
* `FarTopology.InstantonClosed.exists_coulombGauge_jetNorm`: the slice by a small gauge.
* `FarTopology.InstantonClosed.exists_coulombGauge`: the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Module MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- Half the real part of a quaternion. -/
def halfReCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] - imCLM)

/-- The value of half the real part. -/
theorem halfReCLM_apply (p : ℍ[ℝ]) : halfReCLM p = (1 / 2 : ℝ) • (p - imCLM p) := rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {α A : Form M}

/-- The coderivative of a difference. -/
theorem covAdjoint_sub' (α : Form M) {b c : Form M} (hb : IsConnection b) (hc : IsConnection c) :
    covAdjoint e α (b - c) = covAdjoint e α b - covAdjoint e α c := by
  have hd : ∀ (i : Fin 3) (x : M), e.deriv i (b i - c i) x =
      e.deriv i (b i) x - e.deriv i (c i) x := fun i x => by
    have h1 := e.deriv_fun_add i (x := x) (p := b i - c i) (q := c i)
      (((hb i).1.sub (hc i).1).mdifferentiableAt (by simp)) ((hc i).1.mdifferentiableAt (by simp))
    simp only [Pi.sub_apply, sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  funext x
  simp only [covAdjoint, Pi.sub_apply, hd, smul_sub, neg_sub_neg, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Ring.lie_def]
  noncomm_ring

/-- The imaginary part commutes with the covariant derivative. -/
theorem imCLM_covDeriv (hα : IsConnection α) {u : M → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (i : Fin 3) (x : M) :
    imCLM (covDeriv e α u i x) = covDeriv e α (fun y => imCLM (u y)) i x := by
  have h : e.deriv i (fun y => imCLM (u y)) x = imCLM (e.deriv i u x) :=
    Manifold.frameDeriv_clm_apply e.toFun i imCLM (hu.mdifferentiableAt (by simp))
  simp only [covDeriv, h, map_add, add_right_inj]
  ext <;> simp [imCLM_apply, Ring.lie_def, (hα i).2 x] <;> ring

/-- **The transform by `1 + u`**: the covariant derivative of the imaginary part of `u` and the
nonlinear part. -/
theorem gaugeTransform_sub_eq (hα : IsConnection α) (hA : IsConnection A) {u : M → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hg : (fun x => 1 + u x) ∈ gaugeGroup M) (i : Fin 3)
    (x : M) : gaugeTransform e (fun x => 1 + u x) A i x - α i x =
      covDeriv e α (fun y => imCLM (u y)) i x + coulombTerm e α (A - α) u i x := by
  have hre : (gaugeTransform e (fun x => 1 + u x) A i x - α i x).re = 0 := by
    simp [((isConnection_gaugeTransform e hg hA) i).2 x, (hα i).2 x]
  rw [← imCLM_of_re_eq_zero hre, ← imCLM_covDeriv hα hu, coulombTerm, ← map_add]
  congr 1
  have hd : e.deriv i (fun x => 1 + u x) x = e.deriv i u x := by
    rw [e.deriv_fun_add i mdifferentiableAt_const (hu.mdifferentiableAt (by simp))]
    simp [OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have h1 : (1 + star (u x)) * (1 + u x) = 1 := by
    simpa using star_mul_of_mem_gaugeGroup hg x
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, hd, starMulCLM_apply,
    ContinuousLinearMap.mul_apply', covDeriv, Ring.lie_def, star_add, star_one, Pi.sub_apply]
  rw [← sub_eq_zero]
  have h2 : (1 + star (u x)) * (1 + u x) * α i x - α i x = 0 := by rw [h1, one_mul, sub_self]
  refine Eq.trans ?_ h2
  noncomm_ring

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element}

/-- Half the squared norm of a map, as a real quaternion. -/
def halfReSq (u : M → ℍ[ℝ]) (x : M) : ℍ[ℝ] := halfReCLM (starMulCLM (u x) (u x))

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Half the squared norm of a smooth map is smooth. -/
theorem contMDiff_halfReSq {u : M → ℍ[ℝ]} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (halfReSq u) :=
  (ContinuousLinearMap.contMDiff (E := ℍ[ℝ]) (F := ℍ[ℝ]) halfReCLM).comp
    (Manifold.contMDiff_bilin starMulCLM hu hu)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A map and its negative have the same jet norms. -/
theorem jetNorm_neg_eq (m : ℕ) {u : M → ℍ[ℝ]} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) :
    jetNorm e.toFun m (-u) = jetNorm e.toFun m u := by
  have h := jetNorm_const_smul (-1 : ℝ) m hu e.isFrame
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- The map whose fixed points solve the equation of the slice. -/
def coulombStep (e : OrientedFrame o) (S : Form M → M → ℍ[ℝ]) (α a : Form M) (u : M → ℍ[ℝ]) :
    M → ℍ[ℝ] :=
  -S (coulombTerm e α a u) - halfReSq u

variable {S : Form M → M → ℍ[ℝ]}

/-- **The map contracts small balls** of the fourth order. -/
theorem exists_coulombStep_sub_le (hα : IsConnection α)
    (hS : ∀ W, IsConnection W → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (S W))
    (hSsub : ∀ W W', IsConnection W → IsConnection W' → S (W - W') = S W - S W')
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hCsb : ∀ W, IsConnection W →
      jetNorm e.toFun 4 (S W) ≤ Cs * ∑ i, jetNorm e.toFun 3 (W i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a, IsConnection a → ∀ r, r ≤ 1 / 2 →
      ∑ i, jetNorm e.toFun 3 (a i) ≤ r → ∀ u v, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → jetNorm e.toFun 4 u ≤ r → jetNorm e.toFun 4 v ≤ r →
          jetNorm e.toFun 4 (coulombStep e S α a u - coulombStep e S α a v) ≤
            L * r * jetNorm e.toFun 4 (u - v) := by
  obtain ⟨C₃, hC₃, hC₃b⟩ := exists_jetNorm_coulombTerm_sub_le (e := e) hα
  obtain ⟨A₄, hA₄, hA₄b⟩ :=
    exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin starMulCLM 4 (by norm_num)
  set H := ‖halfReCLM‖
  have hH : 0 ≤ H := by positivity
  refine ⟨Cs * C₃ * 4 + H * A₄ * 2, by positivity, fun a ha r hr1 has u v hu hv hub hvb => ?_⟩
  have hsubc : ∀ {b c : Form M}, IsConnection b → IsConnection c → IsConnection (b - c) :=
    fun hb hc => by simpa [sub_eq_add_neg] using hb.add (hc.smul (-1))
  have ha0 : 0 ≤ ∑ i, jetNorm e.toFun 3 (a i) := Finset.sum_nonneg fun i _ => jetNorm_nonneg _ _
  set W := coulombTerm e α a
  have hW : ∀ {u}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → IsConnection (W u) := fun hu =>
    isConnection_coulombTerm hα ha hu
  set q := halfReSq (M := M)
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u - v) := hu.sub hv
  have e1 : coulombStep e S α a u - coulombStep e S α a v =
      -S (W u - W v) - (q u - q v) := by
    show -S (W u) - q u - (-S (W v) - q v) = _
    rw [hSsub _ _ (hW hu) (hW hv)]; abel
  have hWd := hsubc (hW hu) (hW hv)
  rw [e1]
  refine (jetNorm_sub_le e.isFrame 4 (u := -S (W u - W v)) (v := q u - q v)
    (hS _ hWd).neg ((contMDiff_halfReSq hu).sub (contMDiff_halfReSq hv))).trans ?_
  rw [jetNorm_neg_eq 4 (hS _ hWd)]
  have e2 : q u - q v = fun x => halfReCLM
      (starMulCLM ((u - v) x) (u x) + starMulCLM (v x) ((u - v) x)) := by
    funext x
    simp only [q, halfReSq, Pi.sub_apply, ← map_sub]
    congr 1
    simp only [map_sub, sub_apply]
    abel
  have c1 := Manifold.contMDiff_bilin starMulCLM hd hu
  have c2 := Manifold.contMDiff_bilin starMulCLM hv hd
  have h1 : jetNorm e.toFun 4 (q u - q v) ≤
      H * (A₄ * 2) * r * jetNorm e.toFun 4 (u - v) := by
    rw [e2]
    refine (jetNorm_clm_le e.isFrame halfReCLM 4 (c1.add c2)).trans
      ((mul_le_mul_of_nonneg_left ((jetNorm_add_le e.isFrame 4 c1 c2).trans
        (add_le_add (hA₄b _ hd _ hu) (hA₄b _ hv _ hd))) hH).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hub
        (jetNorm_nonneg (e := e.toFun) 4 (u - v))) (mul_nonneg hH hA₄),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvb
        (jetNorm_nonneg (e := e.toFun) 4 (u - v))) (mul_nonneg hH hA₄)]
  have h2 := (hCsb _ hWd).trans (mul_le_mul_of_nonneg_left (hC₃b a ha u v hu hv) hCs)
  set U := jetNorm e.toFun 4 u
  set V := jetNorm e.toFun 4 v
  set d := jetNorm e.toFun 4 (u - v)
  have hd0 : 0 ≤ d := jetNorm_nonneg _ _
  have hU : 0 ≤ U := jetNorm_nonneg _ _
  have hV : 0 ≤ V := jetNorm_nonneg _ _
  have h3 : U + V + (1 + U + V) * ∑ i, jetNorm e.toFun 3 (a i) ≤ 4 * r := by
    nlinarith [mul_le_mul (show 1 + U + V ≤ 2 by linarith) has ha0 (by norm_num : (0 : ℝ) ≤ 2)]
  have h4 : Cs * (C₃ * (U + V + (1 + U + V) * ∑ i, jetNorm e.toFun 3 (a i)) * d) ≤
      Cs * C₃ * 4 * r * d := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg hCs hC₃)) hd0
    linarith
  linarith

/-- **The map is tame** in the higher orders. -/
theorem exists_coulombStep_growth (hα : IsConnection α)
    (hS : ∀ W, IsConnection W → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (S W)) {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsConnection W → jetNorm e.toFun (m + 2) (S W) ≤
      K * ∑ i, jetNorm e.toFun (m + 1) (W i) + C * ∑ i, jetNorm e.toFun m (W i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a, IsConnection a → ∀ j, 4 ≤ j → ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ,
      ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → jetNorm e.toFun j u ≤ B →
        jetNorm e.toFun (j + 1) (coulombStep e S α a u) ≤
          L * jetNorm e.toFun 4 u * jetNorm e.toFun (j + 1) u + C := by
  obtain ⟨A₁, hA₁, hA₁b⟩ := exists_jetNorm_coulombTerm_tame (e := e) hα
  obtain ⟨A₀, hA₀, hA₀b⟩ :=
    exists_jetNorm_bilin_tame e.isFrame finrank_euclideanSpace_fin starMulCLM
  set H := ‖halfReCLM‖
  have hH : 0 ≤ H := by positivity
  refine ⟨K * A₁ + H * A₀ * 2, by positivity, fun a ha j hj B hB => ?_⟩
  set W := coulombTerm e α a
  have hW : ∀ {u}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → IsConnection (W u) := fun hu =>
    isConnection_coulombTerm hα ha hu
  set q := halfReSq (M := M)
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
  obtain ⟨C, hCb⟩ := hA₁b a ha k B hB
  obtain ⟨C', hC', hC'b⟩ := hKb (k + 3) (by omega)
  obtain ⟨C₅, hC₅, hC₅b⟩ :=
    exists_jetNorm_coulombTerm_le (e := e) hα (m := k + 3) (by omega)
  obtain ⟨C₆, hC₆, hC₆b⟩ := hA₀b (k + 1)
  refine ⟨K * C + C' * (C₅ * (B ^ 2 + (1 + B) ^ 2 * ∑ i, jetNorm e.toFun (k + 3) (a i))) +
    H * (C₆ * (B * B)), fun u hu huB => ?_⟩
  have hsm := hS _ (hW hu)
  refine (jetNorm_sub_le e.isFrame _ (u := -S (W u)) (v := q u) hsm.neg
    (contMDiff_halfReSq hu)).trans ?_
  rw [jetNorm_neg_eq _ hsm]
  set T := jetNorm e.toFun (k + 5) u
  set U := jetNorm e.toFun 3 u
  have hU : 0 ≤ U := jetNorm_nonneg _ _
  have hT : 0 ≤ T := jetNorm_nonneg _ _
  have h1 : jetNorm e.toFun (k + 5) (q u) ≤ H * (A₀ * 2 * (U * T) + C₆ * (B * B)) :=
    (jetNorm_clm_le e.isFrame halfReCLM _ (Manifold.contMDiff_bilin starMulCLM hu hu)).trans
      (mul_le_mul_of_nonneg_left ((hC₆b _ hu _ hu).trans (add_le_add (by nlinarith)
        (mul_le_mul_of_nonneg_left (mul_le_mul huB huB (jetNorm_nonneg _ _) hB) hC₆))) hH)
  have h2 : ∑ i, jetNorm e.toFun (k + 3) (W u i) ≤
      C₅ * (B ^ 2 + (1 + B) ^ 2 * ∑ i, jetNorm e.toFun (k + 3) (a i)) :=
    (hC₅b a ha u hu).trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (jetNorm_nonneg _ _) huB 2) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (add_nonneg zero_le_one (jetNorm_nonneg _ _))
          (add_le_add le_rfl ((jetNorm_mono (by omega) u).trans huB)) 2)
        (Finset.sum_nonneg fun i _ => jetNorm_nonneg _ _))) hC₅)
  have h3 : jetNorm e.toFun (k + 5) (S (W u)) ≤ K * (A₁ * (U * T) + C) +
      C' * (C₅ * (B ^ 2 + (1 + B) ^ 2 * ∑ i, jetNorm e.toFun (k + 3) (a i))) :=
    (hC'b _ (hW hu)).trans (add_le_add (mul_le_mul_of_nonneg_left (hCb u hu huB) hK)
      (mul_le_mul_of_nonneg_left h2 hC'))
  have hUr : U ≤ jetNorm e.toFun 4 u := jetNorm_mono (by norm_num) u
  show _ ≤ (K * A₁ + H * A₀ * 2) * jetNorm e.toFun 4 u * T + _
  nlinarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hUr (show 0 ≤ K * A₁ + H * A₀ * 2 by positivity)) hT]

/-- **The equation of the slice has small smooth solutions.** -/
theorem exists_coulombSolution (hα : α ∈ criticalSet P π) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, IsConnection a → (∀ i, jetNorm e.toFun 3 (a i) ≤ ρ) →
      ∃ u v, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧
        (∀ x, (v x).re = 0) ∧ (∀ x, u x = -v x - halfReCLM (starMulCLM (u x) (u x))) ∧
        covAdjoint e α (covDeriv e α v) = covAdjoint e α (coulombTerm e α a u) ∧
        jetNorm e.toFun 4 u ≤ ε ∧ jetNorm e.toFun 4 v ≤ ε ∧
        ∑ i, jetNorm e.toFun 3 (coulombTerm e α a u i) ≤ ε := by
  obtain ⟨S, hS, hSsub, hSgain, K, hK, hKb⟩ := exists_coclosing P π hα
  have hSs := fun W hW => (hS W hW).1
  obtain ⟨Cs, hCs, hCsb⟩ := hSgain 3 (by norm_num)
  obtain ⟨C₂, hC₂, hC₂b⟩ := exists_jetNorm_coulombTerm_le (e := e) hα.1 (m := 3) (by norm_num)
  obtain ⟨L₁, hL₁, hlip⟩ := exists_coulombStep_sub_le hα.1 hSs hSsub hCs hCsb
  obtain ⟨L₂, hL₂, hgrow⟩ := exists_coulombStep_growth hα.1 hSs hK hKb
  set L := L₁ + L₂
  set X := (1 + Cs) * (C₂ * 5)
  have hL : 0 ≤ L := by positivity
  have hX : 0 ≤ X := by positivity
  set r := min (1 / 2) (min (1 / (2 * (L + 1))) (ε / (X + 1)))
  have hrε : r ≤ ε :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (div_le_self hε.le (by linarith))
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hrL : L * r ≤ 1 / 2 := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_left (1 / (2 * (L + 1))) (ε / (X + 1)))
    calc L * r ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left h hL
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hrX : X * r ≤ ε := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (1 / (2 * (L + 1))) (ε / (X + 1)))
    calc X * r ≤ X * (ε / (X + 1)) := mul_le_mul_of_nonneg_left h hX
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set s := r / (2 * (Cs * C₂ + 1))
  have hs : 0 < s := by positivity
  have hsr : s ≤ r := div_le_self hr.le (by nlinarith [mul_nonneg hCs hC₂])
  have hs2 : Cs * C₂ * s ≤ r / 2 := by
    rw [show r / 2 = (Cs * C₂ + 1) * s by simp only [s]; field_simp]
    nlinarith
  refine ⟨s / 3, by positivity, fun a ha hnear => ?_⟩
  have has : ∑ i, jetNorm e.toFun 3 (a i) ≤ s :=
    (Finset.sum_le_sum fun i _ => hnear i).trans_eq (by simp; ring)
  have ha0 : 0 ≤ ∑ i, jetNorm e.toFun 3 (a i) := Finset.sum_nonneg fun i _ => jetNorm_nonneg _ _
  set W := coulombTerm e α a
  have hW : ∀ {u}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → IsConnection (W u) := fun hu =>
    isConnection_coulombTerm hα.1 ha hu
  set q := halfReSq (M := M)
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : M → ℍ[ℝ]) := contMDiff_const
  have hz0 : ∀ j, jetNorm e.toFun j (0 : M → ℍ[ℝ]) = 0 := fun j => by
    have h := jetNorm_const_smul (0 : ℝ) j hz e.isFrame
    rwa [zero_smul, abs_zero, zero_mul] at h
  obtain ⟨u, hu, hur, hfix⟩ := exists_fixedPoint_jetNorm e.isFrame
    (Φ := coulombStep e S α a) (fun u hu => ((hSs _ (hW hu)).neg).sub (contMDiff_halfReSq hu))
    (N := 4) hr.le
    (by
      show jetNorm e.toFun 4 (-S (W 0) - q 0) ≤ _
      have h1 : q 0 = 0 := funext fun x => by simp [q, halfReSq]
      rw [h1, sub_zero, jetNorm_neg_eq 4 (hSs _ (hW hz))]
      refine (hCsb _ (hW hz)).trans ?_
      have h := mul_le_mul_of_nonneg_left (hC₂b a ha 0 hz) hCs
      rw [hz0, hz0] at h
      nlinarith [mul_le_mul_of_nonneg_left has (mul_nonneg hCs hC₂)])
    (fun u v hu hv hub hvb =>
      (hlip a ha r hr1 (has.trans hsr) u v hu hv hub hvb).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL₂) hr.le).trans hrL)
        (jetNorm_nonneg _ _)))
    (fun j hj B hB => (hgrow a ha j hj B hB).imp fun C hC u hu hub huB =>
      (hC u hu huB).trans (add_le_add (mul_le_mul_of_nonneg_right
        ((mul_le_mul (le_add_of_nonneg_left hL₁) hub (jetNorm_nonneg _ _) hL).trans hrL)
        (jetNorm_nonneg _ _)) le_rfl))
  have hWu : ∑ i, jetNorm e.toFun 3 (W u i) ≤ C₂ * 5 * r := by
    refine (hC₂b a ha u hu).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have hU := (jetNorm_mono (show 3 ≤ 4 by norm_num) u).trans hur
    have hU0 := jetNorm_nonneg (e := e.toFun) 3 u
    nlinarith [mul_le_mul (pow_le_pow_left₀ (by linarith) (show 1 + jetNorm e.toFun 3 u ≤ 2 by
      linarith) 2) (has.trans hsr) ha0 (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      pow_le_pow_left₀ (jetNorm_nonneg (e := e.toFun) (3 + 1) u) hur 2]
  refine ⟨u, S (W u), hu, (hS _ (hW hu)).1, (hS _ (hW hu)).2.1,
    fun x => (congrFun hfix x).symm, (hS _ (hW hu)).2.2, hur.trans hrε, ?_, ?_⟩
  · refine ((hCsb _ (hW hu)).trans (mul_le_mul_of_nonneg_left hWu hCs)).trans (le_trans ?_ hrX)
    nlinarith [mul_nonneg hC₂ hr.le]
  · refine hWu.trans (le_trans ?_ hrX)
    nlinarith [mul_nonneg (mul_nonneg hCs hC₂) hr.le]

/-- **The Coulomb slice at a critical point**, by a small gauge: the gauge `1 + u` has `u` small
in the fourth order and moves `A` into the slice, near `α` in the third order. -/
theorem exists_coulombGauge_jetNorm (hα : α ∈ criticalSet P π) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ A, IsConnection A → (∀ i, jetNorm e.toFun 3 (A i - α i) ≤ ρ) →
      ∃ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (fun x => 1 + u x) ∈ gaugeGroup M ∧
        jetNorm e.toFun 4 u ≤ ε ∧
        covAdjoint e α (gaugeTransform e (fun x => 1 + u x) A - α) = 0 ∧
        ∀ i, jetNorm e.toFun 3 ((gaugeTransform e (fun x => 1 + u x) A - α) i) ≤ ε := by
  obtain ⟨D, hD, hDb⟩ := exists_jetNorm_covDeriv_le (e := e) hα.1 (m := 3) (by norm_num)
  obtain ⟨ρ, hρ, hsol⟩ :=
    exists_coulombSolution hα (ε := ε / (2 + D)) (by positivity)
  refine ⟨ρ, hρ, fun A hA hnear => ?_⟩
  have hsubc : ∀ {b c : Form M}, IsConnection b → IsConnection c → IsConnection (b - c) :=
    fun hb hc => by simpa [sub_eq_add_neg] using hb.add (hc.smul (-1))
  have ha : IsConnection (A - α) := hsubc hA hα.1
  obtain ⟨u, v, hu, hv, hvre, hux, hlap, hu4, hv4, hWu⟩ := hsol _ ha hnear
  have hW := isConnection_coulombTerm (e := e) hα.1 ha hu
  have him : (fun x => imCLM (u x)) = -v := funext fun x => by
    conv_lhs => rw [hux x]
    simp only [map_sub, map_neg, halfReCLM_apply, map_smul, imCLM_of_re_eq_zero (hvre x),
      imCLM_of_re_eq_zero (re_imCLM _), sub_self, smul_zero, sub_zero]
    rfl
  have hg : (fun x => 1 + u x) ∈ gaugeGroup M := ⟨contMDiff_const.add hu, fun x => by
    have h1 := congrArg QuaternionAlgebra.re (hux x)
    simp only [halfReCLM_apply, starMulCLM_apply, Quaternion.re_sub, Quaternion.re_neg,
      Quaternion.re_smul, re_imCLM, hvre x, Quaternion.star_mul_self, Quaternion.re_coe,
      smul_eq_mul] at h1
    have h2 : ‖1 + u x‖ * ‖1 + u x‖ = 1 * 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      rw [Quaternion.normSq_def'] at h1
      simp
      nlinarith
    exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).1 h2⟩
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : M → ℍ[ℝ]) := contMDiff_const
  have hT : gaugeTransform e (fun x => 1 + u x) A - α =
      coulombTerm e α (A - α) u - fun i => covDeriv e α v i := by
    funext i x
    simp only [Pi.sub_apply]
    rw [gaugeTransform_sub_eq hα.1 hA hu hg, him,
      show -v = (0 : M → ℍ[ℝ]) - v from (zero_sub _).symm, covDeriv_sub' α hz hv]
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    abel
  have hcd : IsConnection (fun i => covDeriv e α v i) := fun i =>
    ⟨contMDiff_covDeriv e hα.1 hv i, fun x => by
      have h := imCLM_covDeriv (e := e) hα.1 hv i x
      rw [show (fun y => imCLM (v y)) = v from
        funext fun y => imCLM_of_re_eq_zero (hvre y)] at h
      show (covDeriv e α v i x).re = 0
      rw [← h]
      exact re_imCLM _⟩
  refine ⟨u, hu, hg, hu4.trans (div_le_self hε.le (by linarith)), ?_, fun i => ?_⟩
  · rw [hT, covAdjoint_sub' α hW hcd, sub_eq_zero]
    exact hlap.symm
  · rw [hT, Pi.sub_apply]
    refine (jetNorm_sub_le e.isFrame 3 (hW i).1 (hcd i).1).trans ?_
    have h1 : jetNorm e.toFun 3 (coulombTerm e α (A - α) u i) ≤ _ := (Finset.single_le_sum
      (f := fun j => jetNorm e.toFun 3 (coulombTerm e α (A - α) u j))
      (fun j _ => jetNorm_nonneg _ _) (Finset.mem_univ i)).trans hWu
    have h2 := (hDb _ hv i).trans (add_le_add hv4
      (mul_le_mul_of_nonneg_left ((jetNorm_mono (show 3 ≤ 4 by norm_num) _).trans hv4) hD))
    have h3 : (2 + D) * (ε / (2 + D)) = ε := by field_simp
    linarith

/-- **The Coulomb slice at a critical point.** -/
theorem exists_coulombGauge (hα : α ∈ criticalSet P π) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ A, IsConnection A → (∀ i, jetNorm e.toFun 3 (A i - α i) ≤ ρ) →
      ∃ g ∈ gaugeGroup M, covAdjoint e α (gaugeTransform e g A - α) = 0 ∧
        HasCBound e 1 ε (gaugeTransform e g A - α) := by
  obtain ⟨S₂, hS₂, hS₂b⟩ :=
    exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  obtain ⟨ρ, hρ, h⟩ := exists_coulombGauge_jetNorm hα (ε := ε / (S₂ + 1)) (by positivity)
  refine ⟨ρ, hρ, fun A hA hnear => ?_⟩
  obtain ⟨u, -, hg, -, hco, hb⟩ := h A hA hnear
  refine ⟨_, hg, hco, ?_⟩
  have hsm : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      ((gaugeTransform e (fun x => 1 + u x) A - α) i) := fun i =>
    (isConnection_gaugeTransform e hg hA i).1.sub (hα.1 i).1
  intro w hw i x
  have key : ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      jetNorm e.toFun 2 f ≤ ε / (S₂ + 1) → ‖f x‖ ≤ ε := fun f hf hle => by
    refine ((hS₂b f hf x).trans (mul_le_mul_of_nonneg_left hle hS₂)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  match w, hw with
  | [], _ => exact key _ (hsm i) ((jetNorm_mono (by norm_num) _).trans (hb i))
  | [j], _ =>
    exact key _ (e.contMDiff_deriv j (hsm i)) ((jetNorm_frameDeriv_le 2 _ j).trans (hb i))
  | _ :: _ :: _, hw => simp at hw

end FarTopology.InstantonClosed

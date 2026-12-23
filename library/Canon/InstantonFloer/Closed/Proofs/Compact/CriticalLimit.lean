/-
Compactness of the critical points of converging perturbations, up to gauge.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.UniformGauge
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# Compactness up to gauge

A sequence of connections of bounded curvature whose curvature is, in each order, of sublinear
growth in the next order of the connection has a subsequence converging in every order up to
gauge.  The curvature of a critical point is the negative of the gradient, so the critical points
of converging perturbations have this property, and their limits are critical.

* `FarTopology.InstantonClosed.exists_subseq_gauge_tendsto_of_curvature`: the general criterion.
* `FarTopology.InstantonClosed.exists_subseq_gauge_tendsto`: the critical points.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Compactness up to gauge**: bounded curvature, of sublinear growth in every order. -/
theorem exists_subseq_gauge_tendsto_of_curvature (e : OrientedFrame o) {A : ℕ → Form M}
    (hA : ∀ n, IsConnection (A n)) {C : ℝ} (hC : ∀ n a x, ‖starCurvature e (A n) a x‖ ≤ C)
    (hF : ∀ k, 1 ≤ k → ∀ R, ∃ T, ∀ n, ∀ g ∈ gaugeGroup M,
      formJet e k (gaugeTransform e g (A n)) ≤ R →
      formJet e k (starCurvature e (gaugeTransform e g (A n))) ≤
        T * (1 + formJet e (k + 1) (gaugeTransform e g (A n)) ^ (3 / 4 : ℝ))) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℍ[ℝ]) (α : Form M),
      StrictMono φ ∧ (∀ n, g n ∈ gaugeGroup M) ∧ IsConnection α ∧
        ∀ m a, Tendsto
          (fun n => jetNorm e.toFun m (gaugeTransform e (g n) (A (φ n)) a - α a)) atTop (𝓝 0) := by
  obtain ⟨K, Φ, hKΦ⟩ := exists_gauge_jetNorm_bounds e C
  choose g hg hK hΦ using fun n => hKΦ (hA n) (hC n)
  set B : ℕ → Form M := fun n => gaugeTransform e (g n) (A n)
  have hB : ∀ n, IsConnection (B n) := fun n => isConnection_gaugeTransform e (hg n) (hA n)
  have hbd : ∀ k, 1 ≤ k → ∃ R, ∀ n, formJet e k (B n) ≤ R := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨∑ _ : Fin 3, K, fun n => Finset.sum_le_sum fun a _ => hK n a⟩
    | succ k hk ih =>
      obtain ⟨R, hR⟩ := ih
      obtain ⟨T, hT⟩ := hF k hk R
      set b : ℝ := 3 * |Φ k R| * (1 + |T|)
      refine ⟨4 * b + b ^ 4, fun n => le_of_le_add_mul_rpow (formJet_nonneg _ _) (by positivity) ?_⟩
      set X := formJet e (k + 1) (B n)
      have hX : (0 : ℝ) ≤ X ^ (3 / 4 : ℝ) := Real.rpow_nonneg (formJet_nonneg _ _) _
      have h0 : 0 ≤ formJet e k (starCurvature e (B n)) := formJet_nonneg _ _
      have h1 : formJet e k (starCurvature e (B n)) ≤ |T| * (1 + X ^ (3 / 4 : ℝ)) :=
        (hT n (g n) (hg n) (hR n)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self T) (add_nonneg zero_le_one hX))
      have h2 : ∀ a, jetNorm e.toFun (k + 1) (B n a) ≤
          |Φ k R| * (1 + |T| * (1 + X ^ (3 / 4 : ℝ))) := fun a =>
        (hΦ n k hk R (fun c => (jetNorm_le_formJet k (B n) c).trans (hR n)) a).trans
          (mul_le_mul (le_abs_self _) (add_le_add le_rfl h1) (add_nonneg zero_le_one h0)
            (abs_nonneg _))
      refine (Finset.sum_le_sum fun a _ => h2 a).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b]
      nlinarith [mul_nonneg (abs_nonneg (Φ k R)) hX, mul_nonneg (abs_nonneg (Φ k R)) (abs_nonneg T)]
  set f : ℕ → M → PairValue := fun n => pairVec ((0, B n) : Pair M)
  have hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ (f n) := fun n =>
    contMDiff_pairVec contMDiff_const fun i => (hB n i).1
  set π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ])
  have hsucc : ∀ n a, (fun x => π₀ (Fin.succ a) (f n x)) = B n a := fun n a => funext fun x => by
    fin_cases a <;> simp [π₀, f, pairVec]
  have hfb : ∀ k, ∃ R, ∀ n, jetNorm e.toFun k (f n) ≤ R := fun k => by
    obtain ⟨R, hR⟩ := hbd (k + 1) (Nat.le_add_left 1 k)
    refine ⟨∑ l, ‖valueSlot l‖ * |R|, fun n => (jetNorm_le_sum_components (hf n) k).trans
      (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_
        (ContinuousLinearMap.opNorm_nonneg _))⟩
    have hRn : ∀ a, jetNorm e.toFun k (B n a) ≤ |R| := fun a => ((jetNorm_mono k.le_succ _).trans
      ((jetNorm_le_formJet _ (B n) a).trans (hR n))).trans (le_abs_self R)
    refine Fin.cases ?_ (fun a => (congrArg _ (hsucc n a)).trans_le (hRn a)) l
    rw [show (fun x => f n x 0) = fun x => (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (B n 0 x) from
      funext fun x => by simp [f, pairVec]]
    refine (jetNorm_clm_le e.isFrame _ k (hB n 0).1).trans ?_
    simp
  obtain ⟨φ, F, hφ, hFs, hlim⟩ := exists_subseq_tendsto_jetNorm e.isFrame hf hfb
  set α : Form M := fun a x => π₀ a.succ (F x)
  have hαs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (α a) := fun a => (π₀ _).contMDiff.comp hFs
  have hjets : ∀ m a, Tendsto (fun n => jetNorm e.toFun m (B (φ n) a - α a)) atTop (𝓝 0) :=
    fun m a => squeeze_zero
      (g := fun n => ‖π₀ a.succ‖ * jetNorm e.toFun m (f (φ n) - F))
      (fun n => jetNorm_nonneg _ _) (fun n => by
      rw [show B (φ n) a - α a = fun x => π₀ a.succ ((f (φ n) - F) x) from funext fun x => by
        rw [Pi.sub_apply, Pi.sub_apply, map_sub, ← congrFun (hsucc (φ n) a) x]]
      exact jetNorm_clm_le e.isFrame (π₀ a.succ) m ((hf (φ n)).sub hFs))
      (by simpa using (hlim m).const_mul ‖π₀ a.succ‖)
  refine ⟨φ, g ∘ φ, α, hφ, fun n => hg _, fun a => ⟨hαs a, fun x => ?_⟩, hjets⟩
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  have hp : Tendsto (fun n => B (φ n) a x) atTop (𝓝 (α a x)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (g := fun n => D * jetNorm e.toFun 2 (B (φ n) a - α a)) (fun n => norm_nonneg _)
      (fun n => hD _ ((hB (φ n) a).1.sub (hαs a)) x) (by simpa using (hjets 2 a).const_mul D))
  exact tendsto_nhds_unique (((Quaternion.continuous_re.tendsto _).comp hp).congr
    fun n => (hB (φ n) a).2 x) tendsto_const_nhds

variable (P : PerturbationFamily e)

/-- **The critical points of converging perturbations are compact up to gauge.** -/
theorem exists_subseq_gauge_tendsto (π : ℕ → P.Element) (π₀ : P.Element) (A : ℕ → Form M)
    (hπ : Tendsto π atTop (𝓝 π₀)) (hA : ∀ n, A n ∈ criticalSet P (π n)) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℍ[ℝ]) (α : Form M),
      StrictMono φ ∧ (∀ n, g n ∈ gaugeGroup M) ∧ α ∈ criticalSet P π₀ ∧
        ∀ m a, Tendsto
          (fun n => jetNorm e.toFun m (gaugeTransform e (g n) (A (φ n)) a - α a)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := hπ.norm.bddAbove_range
  have hπn : ∀ n, P.norm (π n) ≤ N := fun n => hN ⟨n, rfl⟩
  obtain ⟨K₁, hK₁⟩ := P.exists_norm_gradient_le
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : P.Element) {B : Form M}, IsConnection B →
      ∀ a x, ‖P.gradient ρ B a x‖ ≤ K * P.norm ρ := ⟨|K₁|, abs_nonneg _, fun ρ _ hB a x =>
    (hK₁ ρ _ hB a x).trans (mul_le_mul_of_nonneg_right (le_abs_self K₁)
      (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)))⟩
  have hcrit : ∀ {n} {B : Form M}, B ∈ criticalSet P (π n) →
      starCurvature e B = -P.gradient (π n) B := fun {n B} hB => eq_neg_of_add_eq_zero_left hB.2
  have hneg : ∀ {n} {B : Form M}, B ∈ criticalSet P (π n) → ∀ k,
      formJet e k (starCurvature e B) ≤ formJet e k (P.gradient (π n) B) := fun {n B} hB k => by
    rw [hcrit hB]
    refine Finset.sum_le_sum fun a _ => ?_
    refine ((jetNorm_clm_le e.isFrame (-ContinuousLinearMap.id ℝ ℍ[ℝ]) k
      (P.isConnection_gradient (π n) hB.1 a).1).trans (mul_le_of_le_one_left
        (jetNorm_nonneg _ _) ?_))
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  have hgA : ∀ n {g}, g ∈ gaugeGroup M → gaugeTransform e g (A n) ∈ criticalSet P (π n) :=
    fun n _ hg => gaugeTransform_mem_criticalSet P _ hg (hA n)
  obtain ⟨φ, g, α, hφ, hg, hα, hjets⟩ := exists_subseq_gauge_tendsto_of_curvature e
    (A := A) (fun n => (hA n).1) (C := K * N) (fun n a x => by
      rw [hcrit (hA n), Pi.neg_apply, Pi.neg_apply, norm_neg]
      exact (hK _ (hA n).1 a x).trans (mul_le_mul_of_nonneg_left (hπn n) hK0)) fun k hk R => by
    have hnn : ∀ n, 0 ≤ P.norm (π n) := fun n =>
      tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
    rcases eq_or_lt_of_le hk with rfl | hk2
    · obtain ⟨C, hC0, hC⟩ := exists_formJet_one_gradient_le P
      refine ⟨C * N * (2 + √|R|), fun n g hg hR => (hneg (hgA n hg) 1).trans
        ((hC _ _ (hgA n hg).1).trans ?_)⟩
      set X := formJet e 2 (gaugeTransform e g (A n))
      have hX : (0 : ℝ) ≤ X := formJet_nonneg _ _
      have h1 : √(formJet e 1 (gaugeTransform e g (A n)) * X) ≤ √|R| * √X := by
        rw [Real.sqrt_mul (formJet_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hR.trans (le_abs_self R)))
          (Real.sqrt_nonneg X)
      have h2 : √X ≤ 1 + X ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        rcases le_total X 1 with h | h
        · exact (Real.rpow_le_one hX h (by norm_num)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hX _))
        · exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num)).trans
            (le_add_of_nonneg_left zero_le_one)
      calc C * P.norm (π n) * (1 + √(formJet e 1 (gaugeTransform e g (A n)) * X))
          ≤ C * N * (1 + √|R| * (1 + X ^ (3 / 4 : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hπn n) hC0) (add_le_add le_rfl
              (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)))) (by positivity)
              (mul_nonneg hC0 ((hnn n).trans (hπn n)))
        _ ≤ _ := by
            rw [mul_assoc _ (2 + √|R|)]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 ((hnn n).trans (hπn n)))
            nlinarith [Real.rpow_nonneg hX (3 / 4 : ℝ), Real.sqrt_nonneg |R|]
    · obtain ⟨C, hC0, hC⟩ := exists_formJet_gradient_le P (m := k) hk2
      refine ⟨C * N * (1 + |R|) ^ k, fun n g hg hR => (hneg (hgA n hg) k).trans
        ((hC _ _ (hgA n hg).1).trans ?_)⟩
      have h0 := formJet_nonneg (e := e) k (gaugeTransform e g (A n))
      refine le_trans ?_ (le_mul_of_one_le_right (by
        have := (hnn n).trans (hπn n); positivity) (le_add_of_nonneg_right
          (Real.rpow_nonneg (formJet_nonneg _ _) _)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hπn n) hC0) (pow_le_pow_left₀ (by linarith)
        (by linarith [hR.trans (le_abs_self R)]) k) (by positivity)
        (mul_nonneg hC0 ((hnn n).trans (hπn n)))
  set B : ℕ → Form M := fun n => gaugeTransform e (g n) (A (φ n))
  have hB : ∀ n, B n ∈ criticalSet P (π (φ n)) := fun n => hgA _ (hg n)
  refine ⟨φ, g, α, hφ, hg, ⟨hα, funext fun a => funext fun x => ?_⟩, hjets⟩
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  have hsm : ∀ n i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B n i - α i) := fun n i =>
    ((hB n).1 i).1.sub (hα i).1
  have hd : ∀ i j, Tendsto (fun n => e.deriv i (B n j) x) atTop (𝓝 (e.deriv i (α j) x)) :=
    fun i j => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (g := fun n => D * jetNorm e.toFun (2 + [i].length) (B n j - α j)) (fun n => by
        show ‖e.iteratedDeriv [i] (B n j) x - e.iteratedDeriv [i] (α j) x‖ ≤ _
        rw [← iteratedDeriv_sub_apply e [i] ((hB n).1 j).1 (hα j).1]
        exact (hD _ (e.contMDiff_iteratedDeriv [i] (hsm n j)) x).trans
          (mul_le_mul_of_nonneg_left (jetNorm_iteratedDeriv_le_add [i] 2 _) hD0))
      (by simpa using (hjets (2 + [i].length) j).const_mul D))
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖B n i x - α i x‖ ≤ ε := fun ε hε => by
    refine eventually_all.2 fun i => ?_
    filter_upwards [((hjets 2 i).const_mul D).eventually
      (ge_mem_nhds (show D * 0 < ε by rwa [mul_zero]))] with n hn y
    exact (hD _ (hsm n i) y).trans hn
  have hv := tendsto_vectorField (P := P) (π := π₀) (fun n => (hB n).1) hα x hd hunif a
  refine tendsto_nhds_unique hv (tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero
    (fun n => norm_nonneg _) (fun n => ?_) (g := fun n => K * ‖π₀ - π (φ n)‖) ?_))
  · have h := gradient_add_element P (π₀ - π (φ n)) (π (φ n)) (hB n).1
    rw [sub_add_cancel] at h
    rw [show vectorField P π₀ (B n) a x = P.gradient (π₀ - π (φ n)) (B n) a x by
      simp only [vectorField, Pi.add_apply, hcrit (hB n), h, Pi.neg_apply]
      abel]
    exact hK _ (hB n).1 a x
  · simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hπ.comp hφ.tendsto_atTop)).congr
      fun n => norm_sub_rev _ _).const_mul K

end FarTopology.InstantonClosed

/-
The gradients of holonomy perturbations of the trivial bundle at connections of Sobolev class.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation.Witnesses.SmoothLimit
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation.Witnesses.SobolevBound
import Canon.Lemmas.FurtherTheory.EmptyLink.ConnectionApproximation
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# Gradients at continuous connections

On a closed framed three-manifold the gradients of the cylinder functions of a family of holonomy
perturbations are Lipschitz for uniform convergence, so they extend to continuous forms.  Along
lines the cylinder functions and the extended gradients are smooth, with the bounds of the family,
and the gradients preserve the Sobolev classes.

* `InstantonFloer.exists_gradientExtension`: the extension.
* `InstantonFloer.IsGradientExtension.line`: lines of connections.
* `InstantonFloer.IsGradientExtension.exists_hasSobolevBound`: Sobolev bounds.
-/

open Set MeasureTheory Manifold InstantonFloer.Closed Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Continuous imaginary forms are uniform limits of sequences of smooth ones. -/
theorem exists_seq_isConnection {b : Form M} (hb : ∀ a, Continuous (b a))
    (hbre : ∀ a x, (b a x).re = 0) : ∃ A : ℕ → Form M, (∀ n, IsConnection (A n)) ∧
      ∀ a, TendstoUniformly (fun n => A n a) (b a) atTop := by
  choose A hA hAb using fun n : ℕ => FurtherTheory.EmptyLink.exists_isConnection_dist_le hb hbre
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨A, hA, fun a => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn x
  rw [dist_comm, dist_eq_norm]
  exact (hAb n a x).trans_lt hn

open FurtherTheory.EmptyLink FurtherProofs.PropertyP in
/-- Connections with bounds in `L²_k`, `3 ≤ k`, are uniform limits of smooth ones with almost the
same bounds. -/
theorem exists_bounded_approximation {k : ℕ} (hk : 3 ≤ k) {K : ℝ≥0} {B b : Form M}
    (hB : ∀ a, HasSobolevBound e.isFrame K k (B a)) (hb : ∀ a, Continuous (b a))
    (hbre : ∀ a x, (b a x).re = 0) (hBb : ∀ a, B a =ᵐ[frameVolume e.toFun] b a) :
    ∃ A : ℕ → Form M, (∀ n, IsConnection (A n)) ∧
      (∀ a, TendstoUniformly (fun n => A n a) (b a) atTop) ∧
      ∀ n a (l : List (Fin 3)), l.length ≤ k →
        eLpNorm (l.foldr (frameDeriv e.toFun) (A n a)) 2 (frameVolume e.toFun) ≤ (K + 1 : ℝ≥0) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have := isOpenPosMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hm : ∀ {u : M → ℍ[ℝ]}, Continuous u → MemLp u 2 (frameVolume e.toFun) := fun hu =>
    hu.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨L, hL0, hL1, -⟩ := exists_clm_im
  choose w hw using fun a => exists_isApproximation (isCompact_univ (X := M))
    (hB a).memFrameL2Sobolev (by simp)
  set A : ℕ → Form M := fun n a x => L (w a n x)
  have hA : ∀ n, IsConnection (A n) := fun n a =>
    ⟨L.contMDiff.comp ((hw a).contMDiff n), fun x => hL0 _⟩
  have hAB : ∀ a, IsApproximation e.toFun k (fun x => L (B a x)) fun n => A n a := fun a =>
    (hw a).clm_comp e.isFrame L
  have hLB : ∀ a, B a =ᵐ[frameVolume e.toFun] fun x => L (B a x) := fun a =>
    (hBb a).mono fun x hx => by simp only [hx, hL1 _ (hbre a x)]
  have hBL : ∀ a, HasSobolevBound e.isFrame K k fun x => L (B a x) := fun a =>
    (hB a).congr_ae (hLB a)
  have hu : ∀ a, TendstoUniformly (fun n => A n a) (b a) atTop := fun a => by
    obtain ⟨C, hC⟩ := FurtherProofs.MonopoleKnot.exists_enorm_le_sobolevSize (V := ℍ[ℝ]) e.isFrame
      (isCompact_univ (X := M)) (L := univ) (by simp)
    rw [finrank_euclideanSpace_fin] at hC
    obtain ⟨b', hb', hu⟩ := exists_tendstoUniformly_of_cauchy
      (fun n => (hA n a).1.continuous) fun ε hε => by
        have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (tendsto_sobolevSize_sub (e := e) 3
          (fun n => (hA n a).1) fun l hl => (hAB a).exists_tendsto l (hl.trans hk)) (.inr (by simp))
        rw [mul_zero, prod_atTop_atTop_eq] at h
        obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_const (ENNReal.ofReal_pos.2 hε))
        refine ⟨max N.1 N.2, fun n hn n' hn' x => ?_⟩
        have h1 := (hC _ ((hA n a).1.sub (hA n' a).1) x (mem_univ x)).trans
          (hN (n, n') ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn'⟩)
        rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h1
    have h1 := ae_eq_of_tendsto_eLpNorm (fun n => hm (hA n a).1.continuous) (hm hb')
      (hBL a).memLp_and_le.1 (tendsto_eLpNorm_of_tendstoUniformly hu) (hAB a).tendsto
    rwa [(hb'.ae_eq_iff_eq (frameVolume e.toFun) (hb a)).1
      (h1.trans ((hLB a).symm.trans (hBb a)))] at hu
  have hev : ∀ᶠ n in atTop, ∀ a, ∀ l ∈ {l : List (Fin 3) | l.length ≤ k},
      eLpNorm (l.foldr (frameDeriv e.toFun) (A n a)) 2 (frameVolume e.toFun) ≤ (K + 1 : ℝ≥0) := by
    refine eventually_all.2 fun a => (eventually_all_finite (List.finite_length_le (Fin 3) k)).2
      fun l hl => ?_
    obtain ⟨g, hg, hlim⟩ := (hAB a).exists_tendsto l hl
    filter_upwards [hlim.eventually_le_const one_pos] with n hn
    have h1 := (contMDiff_foldr_frameDeriv e.isFrame (hA n a).1 l).continuous
    calc _ = eLpNorm (g + (l.foldr (frameDeriv e.toFun) (A n a) - g)) 2 (frameVolume e.toFun) := by
          rw [add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le hg.1 ((hm h1).sub hg).1 one_le_two
      _ ≤ _ := by
          push_cast
          exact add_le_add ((hBL a).eLpNorm_le_of_isApproximation (hAB a) hl hg hlim) hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨fun n => A (n + N), fun n => hA _, fun a =>
    Metric.tendstoUniformly_iff.2 fun ε hε => (tendsto_add_atTop_nat N).eventually
      (Metric.tendstoUniformly_iff.1 (hu a) ε hε),
    fun n a l hl => hN _ (Nat.le_add_left N n) a l hl⟩

/-- The maps `G i` extend the gradients of the family `P` to continuous imaginary forms, by limits
that are uniform on the manifold. -/
def IsGradientExtension (P : PerturbationFamily e) (K : ℝ) (G : ℕ → Form M → Form M) : Prop :=
  ∀ i b, (∀ a, Continuous (b a)) → (∀ a x, (b a x).re = 0) → ∀ A, IsConnection A → ∀ R : ℝ, 0 < R →
    (∀ a x, ‖A a x - b a x‖ ≤ R) → ∀ a x, ‖P.grad i A a x - G i b a x‖ ≤ K * P.weight i * R

/-- The gradients extend to continuous imaginary forms. -/
theorem exists_gradientExtension (P : PerturbationFamily e) :
    ∃ (K : ℝ) (G : ℕ → Form M → Form M), 0 ≤ K ∧ IsGradientExtension P K G := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  have hlip : ∀ i A A' (R : ℝ), IsConnection A → IsConnection A' → 0 < R →
      (∀ a x, ‖A' a x - A a x‖ ≤ R) →
        ∀ a x, ‖P.grad i A' a x - P.grad i A a x‖ ≤ K * P.weight i * R :=
      fun i A A' R hA hA' hR h a x => by
    have hb : IsConnection (A' - A) := fun a =>
      ⟨(hA' a).1.sub (hA a).1, fun x => by simp [(hA' a).2, (hA a).2]⟩
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (C := K * R * P.weight i)
      (fun y _ => ((P.smooth_along i A _ hA hb).2 a x).differentiable (by simp) y) (fun y _ => by
        simpa [iteratedDeriv_one] using hK i A _ R hA hb hR h y a x)
      convex_univ (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    simpa [mul_right_comm] using h1
  have key : ∀ i (b : Form M), ∃ V : Form M, (∀ a, Continuous (b a)) → (∀ a x, (b a x).re = 0) →
      ∀ A, IsConnection A → ∀ R : ℝ, 0 < R → (∀ a x, ‖A a x - b a x‖ ≤ R) →
        ∀ a x, ‖P.grad i A a x - V a x‖ ≤ K * P.weight i * R := fun i b => by
    by_cases h : (∀ a, Continuous (b a)) ∧ ∀ a x, (b a x).re = 0
    · choose A hA hAb using fun n : ℕ => FurtherTheory.EmptyLink.exists_isConnection_dist_le h.1 h.2
        (ε := 1 / ((n : ℝ) + 1)) (by positivity)
      have hw := (P.weight_pos i).le
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hle : ∀ B, IsConnection B → ∀ R : ℝ, 0 < R → (∀ a x, ‖B a x - b a x‖ ≤ R) → ∀ n a x,
          ‖P.grad i B a x - P.grad i (A n) a x‖ ≤ K * P.weight i * (R + 1 / ((n : ℝ) + 1)) :=
        fun B hB R hR h n => hlip i _ _ _ (hA n) hB (by positivity) fun a x => by
          rw [← sub_sub_sub_cancel_right _ _ (b a x)]
          exact (norm_sub_le _ _).trans (add_le_add (h a x) (hAb n a x))
      have hlim : ∀ a x, ∃ v, Tendsto (fun n => P.grad i (A n) a x) atTop (𝓝 v) := fun a x => by
        refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
          (fun n : ℕ => K * P.weight i * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)))
            (fun n m hnm => ?_) ?_)
        · rw [dist_eq_norm]
          refine (hle (A n) (hA n) _ (by positivity) (hAb n) m a x).trans ?_
          gcongr
        · simpa using (h0.add h0).const_mul (K * P.weight i)
      choose V hV using hlim
      refine ⟨V, fun _ _ B hB R hR hBb a x => ?_⟩
      refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub (hV a x)).norm)
        (((h0.const_add R).const_mul (K * P.weight i)).trans_eq (by rw [add_zero]))
          fun n => hle B hB R hR hBb n a x
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose G hG using key
  exact ⟨K, G, hK0, hG⟩

namespace IsGradientExtension

variable {P : PerturbationFamily e} {K : ℝ} {G : ℕ → Form M → Form M}
  (hG : IsGradientExtension P K G) {b v B : Form M}
include hG

omit [T2Space M] [CompactSpace M] in
theorem eq_grad (i : ℕ) {A : Form M} (hA : IsConnection A) : G i A = P.grad i A := by
  refine funext fun a => funext fun x => (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  refine ge_of_tendsto' (x := atTop) (f := fun n : ℕ => K * P.weight i * (1 / ((n : ℝ) + 1)))
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).trans_eq (by rw [mul_zero])) fun n =>
      hG i A (fun a => (hA a).1.continuous) (fun a => (hA a).2) A hA _ (by positivity)
        (fun a x => by rw [sub_self, norm_zero]; positivity) a x

omit [T2Space M] [CompactSpace M] in
theorem tendstoUniformly {A : ℕ → Form M} (hb : ∀ a, Continuous (b a))
    (hbre : ∀ a x, (b a x).re = 0) (hA : ∀ n, IsConnection (A n))
    (hAb : ∀ a, TendstoUniformly (fun n => A n a) (b a) atTop) (i : ℕ) (a : Fin 3) :
    TendstoUniformly (fun n => P.grad i (A n) a) (G i b a) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  set R := ε / (|K| * P.weight i + 1)
  have hw := P.weight_pos i
  have hR : 0 < R := by positivity
  filter_upwards [eventually_all.2 fun a => Metric.tendstoUniformly_iff.1 (hAb a) R hR] with n hn x
  rw [dist_comm, dist_eq_norm]
  refine (hG i b hb hbre _ (hA n) R hR (fun a x => ?_) a x).trans_lt ?_
  · rw [← dist_eq_norm, dist_comm]
    exact (hn a x).le
  · have h1 : |K| * P.weight i * R < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hw.le)
      hR.le).trans_lt h1

/-- The extensions are continuous and imaginary. -/
theorem continuous_and_re (hb : ∀ a, Continuous (b a)) (hbre : ∀ a x, (b a x).re = 0) (i : ℕ)
    (a : Fin 3) : Continuous (G i b a) ∧ ∀ x, (G i b a x).re = 0 := by
  obtain ⟨A, hA, hAb⟩ := exists_seq_isConnection hb hbre
  have h := hG.tendstoUniformly hb hbre hA hAb i a
  refine ⟨h.continuous (.of_forall fun n => ((P.isGradient i _ (hA n)).1 a).1.continuous),
    fun x => tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp (h.tendsto_at x))
      (tendsto_const_nhds.congr fun n => (((P.isGradient i _ (hA n)).1 a).2 x).symm)⟩

/-- **Cylinder functions and gradients along lines** of continuous forms: they are smooth, with the
bounds of the family, and the gradient gives the derivative. -/
theorem line (hb : ∀ a, Continuous (b a)) (hbre : ∀ a x, (b a x).re = 0)
    (hBb : ∀ a, B a =ᵐ[frameVolume e.toFun] b a) (hv : IsConnection v) {i : ℕ} {μ : DiscDensity}
    {q : CylinderData (𝓡 3) M}
    (hq : ∀ A, IsConnection A →
      cylinderFunction e.isFrame (fun _ _ => 0) μ q A = (P.data i).eval e A) {C C' : ℕ → ℝ}
    (hC : ∀ j A, IsConnection A → ∀ s : ℝ,
      |iteratedDeriv j (fun r : ℝ => (P.data i).eval e (A + r • v)) s| ≤ C j)
    (hC' : ∀ j A, IsConnection A → ∀ (s : ℝ) a x,
      ‖iteratedDeriv j (fun r : ℝ => P.grad i (A + r • v) a x) s‖ ≤ C' j) :
    (ContDiff ℝ ∞ (fun s : ℝ => cylinderFunction e.isFrame (fun _ _ => 0) μ q (B + s • v)) ∧
      ∀ j s, |iteratedDeriv j
        (fun s : ℝ => cylinderFunction e.isFrame (fun _ _ => 0) μ q (B + s • v)) s| ≤ C j) ∧
    (∀ a x, ContDiff ℝ ∞ (fun s : ℝ => G i (b + s • v) a x) ∧
      ∀ j s, ‖iteratedDeriv j (fun s : ℝ => G i (b + s • v) a x) s‖ ≤ C' j) ∧
    HasDerivAt (fun s : ℝ => cylinderFunction e.isFrame (fun _ _ => 0) μ q (B + s • v))
      (l2Inner e (G i b) v) 0 := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨A, hA, hu⟩ := exists_seq_isConnection hb hbre
  have hAv : ∀ n (s : ℝ), IsConnection (A n + s • v) := fun n s => (hA n).add (hv.smul s)
  have hbv : ∀ (s : ℝ) a, Continuous ((b + s • v) a) := fun s a =>
    (hb a).add ((hv a).1.continuous.const_smul s)
  have hbvre : ∀ (s : ℝ) a x, ((b + s • v) a x).re = 0 := fun s a x => by simp [hbre, (hv a).2]
  have hus : ∀ (s : ℝ) a, TendstoUniformly (fun n => (A n + s • v) a) ((b + s • v) a) atTop :=
    fun s a => by
      simpa only [add_comm, one_smul] using
        FurtherTheory.EmptyLink.tendstoUniformly_add_smul hu (s • v) 1 a
  have hf : ∀ s : ℝ, Tendsto (fun n => (P.data i).eval e (A n + s • v)) atTop
      (𝓝 (cylinderFunction e.isFrame (fun _ _ => 0) μ q (B + s • v))) := fun s =>
    (FurtherTheory.EmptyLink.tendsto_cylinderFunction e.isFrame q (θ := fun _ _ => 0)
      (A := fun n => A n + s • v) (b := b + s • v) (fun _ => continuous_const)
      (fun n a => (hAv n s a).1.continuous) (fun n a => (hAv n s a).2) (hbv s) (hbvre s)
      (fun n a => ae_eq_refl _) (fun a => (hBb a).mono fun x hx => by simp [hx]) (hus s) μ).congr
        fun n => hq _ (hAv n s)
  have hg : ∀ a x (s : ℝ), Tendsto (fun n => P.grad i (A n + s • v) a x) atTop
      (𝓝 (G i (b + s • v) a x)) := fun a x s =>
    (hG.tendstoUniformly (hbv s) (hbvre s) (fun n => hAv n s) (hus s) i a).tendsto_at x
  have hsm := fun n => P.smooth_along i (A n) v (hA n) hv
  refine ⟨contDiff_of_tendsto (fun n => (hsm n).1) (fun j n => hC j _ (hA n)) hf,
    fun a x => contDiff_of_tendsto (fun n => (hsm n).2 a x) (fun j n s => hC' j _ (hA n) s a x)
      (hg a x), ?_⟩
  obtain ⟨g', hg', hlim⟩ := hasDerivAt_of_tendsto
    (fun n => (hsm n).1.of_le (WithTop.coe_le_coe.2 le_top)) (fun n => hC 2 _ (hA n)) hf 0
  refine hg'.congr_deriv (tendsto_nhds_unique hlim ?_)
  have hl : ∀ {ν : Form M}, (∀ a x, (ν a x).re = 0) →
      l2Inner e ν v = 8⁻¹ * formPairing e.toFun v ν := fun hν => by
    rw [FurtherTheory.EmptyLink.formPairing_eq hν, l2Inner, inv_mul_cancel_left₀ (by norm_num)]
    simp only [real_inner_comm]
  have hgr := fun n => (P.isGradient i _ (hA n)).1
  have h0 := fun a => hG.continuous_and_re hb hbre i a
  rw [hl fun a => (h0 a).2]
  refine ((FurtherTheory.EmptyLink.tendsto_formPairing (fun a =>
    (hv a).1.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
      (fun n a => (hgr n a).1.continuous) (fun n a => (hgr n a).2) (fun a => (h0 a).1)
      (fun a => (h0 a).2) (hG.tendstoUniformly hb hbre hA hu i)).const_mul 8⁻¹).congr fun n => ?_
  rw [← hl fun a => (hgr n a).2]
  exact ((P.isGradient i _ (hA n)).2 v hv fun _ => .of_compactSpace _).deriv.symm

open FurtherTheory.EmptyLink in
/-- **The gradients preserve the Sobolev classes**, with bounds. -/
theorem exists_hasSobolevBound {k : ℕ} (hk : 3 ≤ k) (K₁ : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (i : ℕ) {B b : Form M}, (∀ a, HasSobolevBound e.isFrame K₁ k (B a)) →
      (∀ a, Continuous (b a)) → (∀ a x, (b a x).re = 0) → (∀ a, B a =ᵐ[frameVolume e.toFun] b a) →
        ∀ a, HasSobolevBound e.isFrame (D * (P.weight i).toNNReal) k (G i b a) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hm : ∀ {u : M → ℍ[ℝ]}, Continuous u → MemLp u 2 (frameVolume e.toFun) := fun hu =>
    hu.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨K', hK'⟩ := P.exists_sobolevNorm_smul_grad_le k 2 le_rfl (by omega)
  simp only [Nat.cast_ofNat] at hK'
  obtain ⟨N, hN0, hN1⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ A : Form M, IsConnection A →
      (∀ a (l : List (Fin 3)), l.length ≤ k →
        eLpNorm (l.foldr (frameDeriv e.toFun) (A a)) 2 (frameVolume e.toFun) ≤ (K₁ + 1 : ℝ≥0)) →
          Closed.sobolevNorm e k 2 A ≤ N := by
    refine ⟨√(∑ j ∈ Finset.range (k + 1), ∑ _w : Fin j → Fin 3, ∑ _a : Fin 3,
      ((K₁ + 1 : ℝ≥0) : ℝ) ^ 2), Real.sqrt_nonneg _, fun A hA hK => Real.le_sqrt_of_sq_le ?_⟩
    rw [FarTopology.InstantonClosed.sobolevNorm_two_sq hA]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_coe_of_le_coe (hK a _ ?_)) 2
    simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine ⟨(|K'| * (1 + N) ^ k).toNNReal, fun i B b hB hb hbre hBb a => ?_⟩
  obtain ⟨A, hA, hAb, hAK⟩ := exists_bounded_approximation hk hB hb hbre hBb
  have hgr := fun n => (P.isGradient i _ (hA n)).1
  have hu := hG.tendstoUniformly hb hbre hA hAb i a
  have hN := fun n => hN1 _ (hA n) (hAK n)
  have hbd : ∀ l : List (Fin 3), l.length ≤ k → ∀ n,
      eLpNorm (l.foldr (frameDeriv e.toFun) (P.grad i (A n) a)) 2 (frameVolume e.toFun) ≤
        ((|K'| * (1 + N) ^ k).toNNReal * (P.weight i).toNNReal : ℝ≥0) := fun l hl n => by
    have hw := (P.weight_pos i).le
    have hS := FarTopology.InstantonClosed.sobolevNorm_two_nonneg (e := e) k (A n)
    have h1 := FarTopology.InstantonClosed.meanNorm_iteratedDeriv_le_sobolevNorm (e := e) (hgr n)
      hl a
    have h2 := hK' i 1 _ (hA n)
    rw [one_smul, abs_one, mul_one] at h2
    have h3 : K' * P.weight i * (1 + Closed.sobolevNorm e k 2 (A n)) ^ k ≤
        |K'| * (1 + N) ^ k * P.weight i := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K') (pow_le_pow_left₀
        (by positivity) (by linarith [hN n]) k) (by positivity) (abs_nonneg _)) hw
    refine (ENNReal.toReal_le_toReal (hm (contMDiff_foldr_frameDeriv e.isFrame (hgr n a).1
      l).continuous).eLpNorm_ne_top ENNReal.coe_ne_top).1 ((h1.trans (h2.trans h3)).trans_eq ?_)
    rw [ENNReal.coe_toReal, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hw]
  refine hasSobolevBound_of_weak e.isFrame (fun n => (hgr n a).1) hbd
    (FurtherProofs.PropertyP.memFrameL2Sobolev_of_tendsto e.isFrame k (fun n => (hgr n a).1)
      (fun l hl => ⟨_, hbd l hl⟩) (hG.continuous_and_re hb hbre i a).1.aestronglyMeasurable
        (tendsto_eLpNorm_of_tendstoUniformly hu)) fun φ hφ =>
    tendsto_integral_smul_of_eLpNorm hφ.continuous (.of_compactSpace _)
      (fun n => hm (hgr n a).1.continuous) (hm (hG.continuous_and_re hb hbre i a).1)
        (tendsto_eLpNorm_of_tendstoUniformly hu)

end IsGradientExtension

end InstantonFloer

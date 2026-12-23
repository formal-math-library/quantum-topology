/-
A gauge in which connections of bounded curvature gain one order in every Sobolev norm.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.Bootstrap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.HodgeLimit

/-!
# The uniform gauge of a connection of bounded curvature

The connections whose curvature is bounded by a given constant lie, up to gauge and almost
parallel sections, near finitely many of them.  Near a fixed connection the almost parallel section
gives a gauge in which the first order is bounded and each order is gained linearly in the
curvature, so the same holds uniformly.

* `FarTopology.InstantonClosed.exists_finset_almostGauge`: finitely many centres suffice.
* `FarTopology.InstantonClosed.exists_gauge_jetNorm_bounds`: the uniform gauge.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Finitely many centres suffice**: with thresholds depending on the bound of the connections,
every connection of bounded curvature is, up to gauge, almost parallel to one of finitely many. -/
theorem exists_finset_almostGauge (e : OrientedFrame o) (C : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ T : Finset (ℕ × Form M),
      (∀ t ∈ T, IsConnection t.2 ∧ ∀ a x, ‖starCurvature e t.2 a x‖ ≤ C) ∧
      ∀ A, IsConnection A → (∀ a x, ‖starCurvature e A a x‖ ≤ C) → ∃ t ∈ T,
        ∃ g ∈ gaugeGroup M, ∃ h ∈ gaugeGroup M,
          (∀ a x, ‖gaugeTransform e g A a x‖ ≤ t.1) ∧
          (∀ a x, ‖gaugeTransform e h t.2 a x‖ ≤ t.1) ∧
          ∃ q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧
            meanNorm e.toFun (fun x => q x - 1) ≤ ε t.1 ∧
            ∀ i, meanNorm e.toFun (fun x => e.deriv i q x + gaugeTransform e g A i x * q x -
              q x * gaugeTransform e h t.2 i x) ≤ ε t.1 := by
  classical
  by_contra hT
  push Not at hT
  let P : ℕ × Form M → Prop := fun y =>
    IsConnection y.2 ∧ ∀ a x, ‖starCurvature e y.2 a x‖ ≤ C
  let r : ℕ × Form M → ℕ × Form M → Prop := fun y z => y.1 < z.1 ∧ ∀ n ≤ z.1,
    ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M,
      (∀ a x, ‖gaugeTransform e g z.2 a x‖ ≤ (n : ℝ)) →
      (∀ a x, ‖gaugeTransform e h y.2 a x‖ ≤ (n : ℝ)) →
      ∀ q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
        meanNorm e.toFun (fun x => q x - 1) ≤ ε n →
        ∃ i, ε n < meanNorm e.toFun (fun x => e.deriv i q x + gaugeTransform e g z.2 i x * q x -
          q x * gaugeTransform e h y.2 i x)
  obtain ⟨f, hfP, hfr⟩ := exists_seq_of_forall_finset_exists P r fun s hs => by
    set N := s.sup Prod.fst + 1
    obtain ⟨A, hA, hAC, hfar⟩ := hT (Finset.range (N + 1) ×ˢ s.image Prod.snd) fun t ht => by
      obtain ⟨-, ht⟩ := Finset.mem_product.1 ht
      obtain ⟨x, hx, hxt⟩ := Finset.mem_image.1 ht
      rw [← hxt]
      exact hs x hx
    refine ⟨(N, A), ⟨hA, hAC⟩, fun x hx => ⟨Nat.lt_succ_of_le (Finset.le_sup hx), fun n hn => ?_⟩⟩
    exact hfar (n, x.2) (Finset.mem_product.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hn), Finset.mem_image.2 ⟨x, hx, rfl⟩⟩)
  obtain ⟨φ, hφ, g, hg, K, hK, hq⟩ :=
    exists_subseq_almostGauge e (fun j => (hfP j).1) fun j => (hfP j).2
  set n := ⌈|K|⌉₊
  obtain ⟨N, hN⟩ := hq (ε n) (hε n)
  set m := max (N + 1) n
  obtain ⟨q, hqs, hq1, hqi⟩ := hN m (le_trans N.le_succ (le_max_left _ _))
  have hmono : StrictMono fun j => (f j).1 := fun i j hij => (hfr i j hij).1
  have hn : ∀ j a x, ‖gaugeTransform e (g j) (f (φ j)).2 a x‖ ≤ (n : ℝ) := fun j a x =>
    ((hK j a x).trans (le_abs_self K)).trans (Nat.le_ceil _)
  obtain ⟨i, hi⟩ := (hfr (φ N) (φ m) (hφ (Nat.lt_of_succ_le (le_max_left _ _)))).2 n
    (((le_max_right (N + 1) n).trans (hφ.id_le m)).trans (hmono.id_le (φ m))) (g m) (hg m) (g N)
    (hg N) (hn m) (hn N) q hqs hq1
  exact (hqi i).not_gt hi

/-- Near a fixed connection: a gauge with a bound in the first order and one order gained. -/
theorem exists_gauge_near_centre (e : OrientedFrame o) {A₀ : Form M} (hA₀ : IsConnection A₀)
    {C : ℝ} (hF : ∀ a x, ‖starCurvature e A₀ a x‖ ≤ C) {N ε R : ℝ} (hN : 0 ≤ N)
    (hpair : ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ 3 * N) → (∀ i x, ‖B i x‖ ≤ 3 * N) →
      (∀ a x, ‖starCurvature e A a x‖ ≤ C) → (∀ a x, ‖starCurvature e B a x‖ ≤ C) →
      ∀ q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
        meanNorm e.toFun (fun x => q x - 1) ≤ ε →
        (∀ i, meanNorm e.toFun (fun x => e.deriv i q x + A i x * q x - q x * B i x) ≤ ε) →
        ∃ p : QuatPairs e, (∀ x, |‖p x 0‖ ^ 2 - 1| ≤ 1 / 2) ∧ (∀ x, ‖p x‖ ≤ R) ∧
          (∀ k : ℕ, ‖(twistedEnd hA hB ^ k) p‖ ≤ R) ∧
          ∀ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑p) ≤ R) :
    ∃ (K : ℝ) (Φ : ℕ → ℝ → ℝ), ∀ A, IsConnection A → (∀ a x, ‖starCurvature e A a x‖ ≤ C) →
      ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, (∀ a x, ‖gaugeTransform e g A a x‖ ≤ N) →
      (∀ a x, ‖gaugeTransform e h A₀ a x‖ ≤ N) →
      ∀ q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
        meanNorm e.toFun (fun x => q x - 1) ≤ ε →
        (∀ i, meanNorm e.toFun (fun x => e.deriv i q x + gaugeTransform e g A i x * q x -
          q x * gaugeTransform e h A₀ i x) ≤ ε) →
        ∃ k ∈ gaugeGroup M, (∀ a, jetNorm e.toFun 1 (gaugeTransform e k A a) ≤ K) ∧
          ∀ m, 1 ≤ m → ∀ S, (∀ a, jetNorm e.toFun m (gaugeTransform e k A a) ≤ S) →
            ∀ a, jetNorm e.toFun (m + 1) (gaugeTransform e k A a) ≤
              Φ m S * (1 + ∑ b, jetNorm e.toFun m (starCurvature e (gaugeTransform e k A) b)) := by
  by_cases hh : ∃ h ∈ gaugeGroup M, ∀ a x, ‖gaugeTransform e h A₀ a x‖ ≤ N
  swap
  · exact ⟨0, 0, fun _ _ _ _ _ h hg' _ hb => (hh ⟨h, hg', hb⟩).elim⟩
  obtain ⟨h₀, hh₀, hb₀⟩ := hh
  set B := gaugeTransform e h₀ A₀ with hBdef
  have hB : IsConnection B := isConnection_gaugeTransform e hh₀ hA₀
  have hFB : ∀ a x, ‖starCurvature e B a x‖ ≤ C := fun a x => by
    rw [hBdef, starCurvature_gaugeTransform e hh₀ hA₀, norm_mul, norm_mul, norm_star, hh₀.2 x,
      one_mul, mul_one]
    exact hF a x
  obtain ⟨R', hR'⟩ := exists_gauge_of_pair e (3 * N) R
  have hΦ : ∀ (m : ℕ) (S : ℝ), ∃ Φ : ℝ, 0 ≤ Φ ∧ (1 ≤ m → ∀ {A : Form M} (hA : IsConnection A)
      (v : QuatPairs e), (∀ x, v x 0 = (((v x 0).re : ℝ) : ℍ[ℝ]) ∧ 1 / 2 ≤ (v x 0).re) →
      (∀ n : ℕ, ‖(twistedEnd hA hB ^ n) v‖ ≤ |R| + S) →
      (∀ i, jetNorm e.toFun m (A i - B i) ≤ |R| + S) →
      ∀ i, jetNorm e.toFun (m + 1) (A i - B i) ≤
        Φ * (1 + ∑ b, jetNorm e.toFun m (starCurvature e A b))) := fun m S => by
    by_cases hm : 1 ≤ m
    · obtain ⟨Φ, h0, h⟩ := exists_jetNorm_sub_succ_le e hB hm (|R| + S)
      exact ⟨Φ, h0, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => (hm h).elim⟩
  choose Φ hΦ0 hΦ using hΦ
  let σ : ℕ → ℝ := fun m => ∑ a, jetNorm e.toFun m (B a)
  have hσ : ∀ m, 0 ≤ σ m := fun m => Finset.sum_nonneg fun a _ => jetNorm_nonneg _ _
  have hσa : ∀ m a, jetNorm e.toFun m (B a) ≤ σ m := fun m a =>
    Finset.single_le_sum (f := fun a => jetNorm e.toFun m (B a))
      (fun a _ => jetNorm_nonneg _ _) (Finset.mem_univ a)
  refine ⟨R' + σ 1, fun m S => σ (m + 1) + Φ m (|S| + σ m),
    fun A hA hAC g hg h hh hgA hhA q hqs hq1 hqi => ?_⟩
  set a := gaugeTransform e g A with hadef
  set b := gaugeTransform e h A₀ with hbdef
  have ha : IsConnection a := isConnection_gaugeTransform e hg hA
  obtain ⟨u, hudef⟩ : ∃ u : M → ℍ[ℝ], u = fun x => star (h x) * h₀ x := ⟨_, rfl⟩
  have hu : u ∈ gaugeGroup M := hudef ▸ mul_mem_gaugeGroup (star_mem_gaugeGroup hh) hh₀
  have hBb : B = gaugeTransform e u b := by
    rw [hbdef, hBdef, ← gaugeTransform_mul e hh hu]
    congr 1
    funext x
    rw [hudef, ← mul_assoc, ← inv_eq_star_of_mem_gaugeGroup hh x,
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [hh.2 x]; exact one_ne_zero)), one_mul]
  have hu1 : ∀ x, u x * star (u x) = 1 := fun x => by
    rw [← inv_eq_star_of_mem_gaugeGroup hu x,
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [hu.2 x]; exact one_ne_zero))]
  have hdu : ∀ i x, e.deriv i u x = u x * B i x - b i x * u x := fun i x => by
    rw [hBb]
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hu, mul_add, ← mul_assoc, hu1 x,
      one_mul, add_sub_cancel_left]
  have hua : IsConnection (gaugeTransform e u a) := isConnection_gaugeTransform e hu ha
  have hA3 : ∀ i x, ‖gaugeTransform e u a i x‖ ≤ 3 * N := fun i x => by
    have h1 : ‖e.deriv i u x‖ ≤ N + N := by
      rw [hdu]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, hu.2 x]
      · rw [one_mul]; exact hb₀ i x
      · rw [mul_one]; exact hhA i x
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_star, hu.2 x, one_mul, mul_one, one_mul]
    linarith [hgA i x]
  have hFa : ∀ c x, ‖starCurvature e (gaugeTransform e u a) c x‖ ≤ C := fun c x => by
    rw [starCurvature_gaugeTransform e hu ha, norm_mul, norm_mul, norm_star, hu.2 x, one_mul,
      mul_one, hadef, starCurvature_gaugeTransform e hg hA, norm_mul, norm_mul, norm_star, hg.2 x,
      one_mul, mul_one]
    exact hAC c x
  set q' : M → ℍ[ℝ] := fun x => star (u x) * q x * u x
  have hus := (star_mem_gaugeGroup hu).1
  have hq's : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q' :=
    Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hus hqs) hu.1
  have hq'1 : meanNorm e.toFun (fun x => q' x - 1) ≤ ε := by
    refine ((meanNorm_le_mul e.isFrame (hqs.continuous.sub continuous_const) zero_le_one
      fun x => ?_).trans_eq (one_mul _)).trans hq1
    rw [one_mul, show q' x - 1 = star (u x) * (q x - 1) * u x by
      rw [mul_sub, sub_mul, mul_one, show star (u x) * u x = 1 by
        rw [← inv_eq_star_of_mem_gaugeGroup hu x,
          inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hu.2 x]; exact one_ne_zero))]]]
    rw [norm_mul, norm_mul, norm_star, hu.2 x, one_mul, mul_one]
    exact le_rfl
  have hq'i : ∀ i, meanNorm e.toFun (fun x => e.deriv i q' x +
      gaugeTransform e u a i x * q' x - q' x * B i x) ≤ ε := fun i => by
    have hb : IsConnection b := isConnection_gaugeTransform e hh hA₀
    refine ((meanNorm_le_mul e.isFrame (((e.contMDiff_deriv i hqs).continuous.add
      ((ha i).1.continuous.mul hqs.continuous)).sub (hqs.continuous.mul (hb i).1.continuous))
      zero_le_one fun x => ?_).trans_eq (one_mul _)).trans (hqi i)
    have hum := mdifferentiableAt_of_mem_gaugeGroup hu x
    have hsm := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hu) x
    have hqm := hqs.mdifferentiableAt (x := x) (by simp)
    rw [one_mul, show e.deriv i q' x + gaugeTransform e u a i x * q' x - q' x * B i x =
      star (u x) * (e.deriv i q x + a i x * q x - q x * b i x) * u x by
        rw [e.deriv_fun_mul i (p := fun y => star (u y) * q y) (hsm.mul hqm) hum,
          e.deriv_fun_mul i hsm hqm,
          deriv_star_of_mem_gaugeGroup e hu, hBb]
        simp only [q', gaugeTransform, inv_eq_star_of_mem_gaugeGroup hu, mul_add, add_mul,
          mul_sub, sub_mul, neg_mul, mul_assoc]
        simp only [← mul_assoc (u x) (star (u x)), hu1 x, one_mul]
        abel]
    rw [norm_mul, norm_mul, norm_star, hu.2 x, one_mul, mul_one]
    exact le_rfl
  obtain ⟨p, hp1, hpR, hpk, hpd⟩ := hpair hua hB hA3
    (fun i x => (hb₀ i x).trans (by linarith)) hFa hFB q' hq's hq'1 hq'i
  obtain ⟨k, hk, v, hv, hvk, hjet⟩ := hR' hua hB hA3
    (fun i x => (hb₀ i x).trans (by linarith)) p hp1 hpR hpk hpd
  have hka : gaugeTransform e k (gaugeTransform e u a) =
      gaugeTransform e (fun x => g x * u x * k x) A := by
    rw [gaugeTransform_mul e (mul_mem_gaugeGroup hg hu) hk, gaugeTransform_mul e hg hu]
  set A' := gaugeTransform e k (gaugeTransform e u a) with hA'def
  have hA' : IsConnection A' := isConnection_gaugeTransform e hk hua
  refine ⟨_, mul_mem_gaugeGroup (mul_mem_gaugeGroup hg hu) hk, ?_⟩
  rw [← hka]
  have hsplit : ∀ m c, jetNorm e.toFun m (A' c) ≤
      jetNorm e.toFun m (A' c - B c) + jetNorm e.toFun m (B c) := fun m c => by
    conv_lhs => rw [← sub_add_cancel (A' c) (B c)]
    exact jetNorm_add_le e.isFrame m ((hA' c).1.sub (hB c).1) (hB c).1
  refine ⟨fun c => (hsplit 1 c).trans (add_le_add (hjet c) (hσa 1 c)), fun m hm S hS c => ?_⟩
  set T := ∑ b, jetNorm e.toFun m (starCurvature e A' b)
  have hT : 0 ≤ T := Finset.sum_nonneg fun b _ => jetNorm_nonneg _ _
  have hd := hΦ m (|S| + σ m) hm hA' v (fun x => ⟨(hv x).1, (hv x).2.1⟩)
    (fun j => (hvk j).trans (by linarith [le_abs_self R, abs_nonneg S, hσ m]))
    (fun i => (jetNorm_sub_le e.isFrame m (hA' i).1 (hB i).1).trans (by
      linarith [(hS i).trans (le_abs_self S), hσa m i, abs_nonneg R])) c
  refine (hsplit (m + 1) c).trans ?_
  nlinarith [hσa (m + 1) c, mul_nonneg (hσ (m + 1)) hT]

/-- **The uniform gauge**: a bound on the curvature gives a gauge in which the connection is
bounded in the first order and gains each order, linearly in the curvature. -/
theorem exists_gauge_jetNorm_bounds (e : OrientedFrame o) (C : ℝ) :
    ∃ (K : ℝ) (Φ : ℕ → ℝ → ℝ), ∀ {A : Form M}, IsConnection A →
      (∀ a x, ‖starCurvature e A a x‖ ≤ C) → ∃ g ∈ gaugeGroup M,
        (∀ a, jetNorm e.toFun 1 (gaugeTransform e g A a) ≤ K) ∧
        ∀ k, 1 ≤ k → ∀ R, (∀ a, jetNorm e.toFun k (gaugeTransform e g A a) ≤ R) →
          ∀ a, jetNorm e.toFun (k + 1) (gaugeTransform e g A a) ≤
            Φ k R * (1 + ∑ b, jetNorm e.toFun k (starCurvature e (gaugeTransform e g A) b)) := by
  have hC : (0 : ℝ) ≤ |C| := abs_nonneg C
  choose ε hε R hR using fun n : ℕ => exists_pair_near_unit e
    (K := 3 * (n : ℝ)) (C := |C|) (τ := 1 / 2) (by positivity) hC (by norm_num)
  obtain ⟨T, hTc, hT⟩ := exists_finset_almostGauge e |C| hε
  choose K Φ hKΦ using fun t : T => exists_gauge_near_centre e (hTc t t.2).1 (hTc t t.2).2
    (N := (t.1.1 : ℝ)) (Nat.cast_nonneg _) (hR t.1.1)
  refine ⟨∑ t, |K t|, fun k S => ∑ t, |Φ t k S|, fun {A} hA hAC => ?_⟩
  have hAC' : ∀ a x, ‖starCurvature e A a x‖ ≤ |C| := fun a x =>
    (hAC a x).trans (le_abs_self C)
  obtain ⟨t, ht, g, hg, h, hh, hgA, hhA, q, hqs, hq1, hqi⟩ := hT A hA hAC'
  obtain ⟨k, hk, hk1, hkm⟩ := hKΦ ⟨t, ht⟩ A hA hAC' g hg h hh hgA hhA q hqs hq1 hqi
  have hle : ∀ f : T → ℝ, f ⟨t, ht⟩ ≤ ∑ s, |f s| := fun f => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun s => |f s|) (fun s _ => abs_nonneg _) (Finset.mem_univ _))
  refine ⟨k, hk, fun a => (hk1 a).trans (hle K), fun m hm S hS a => (hkm m hm S hS a).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hle fun s => Φ s m S)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun b _ => jetNorm_nonneg _ _))

end FarTopology.InstantonClosed

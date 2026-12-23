/-
The sign of the moduli space at a glued end.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ReadingForm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CompositeEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# The sign at a glued end

At a point of index one, the equation of a framing by one equation has on the oriented kernel
vector the sign of that framing.  Near a broken solution the kernel vector is, on the window of
the trajectory, a multiple of its velocity, so the phase along the oriented curve changes with
the sign of the glued framing, which is the product of the signs of the pieces.  Hence a
half-line along which the phase grows has this sign before a solution and the opposite one after
it.

* `FarTopology.InstantonClosed.sign_apply_of_isPathSign`: the equation on the oriented vector.
* `FarTopology.InstantonClosed.eventually_sign_of_growing_neckPhase`: the sign along a half-line.
* `FarTopology.InstantonClosed.eventually_sign_before_of_growing_neckPhase`,
  `FarTopology.InstantonClosed.eventually_sign_after_of_growing_neckPhase`: the product of the
  signs of the pieces, reversed after a solution.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The equation of a framing has on the oriented kernel vector the sign of the framing.** -/
theorem sign_apply_of_isPathSign {H : Homotopy P π P' π'}
    {fα fβ b : Border (PairPath M) (PairPath M)} {A : ℝ → Form M} {k : PairPath M}
    (h : IsSwitchable e (fun t => H.operatorAt t (A t)) fα fβ) (hk : k ∈ orientationSubmodule e)
    (hne : k ≠ 0) (hker : H.linearizedOperator A k = 0) (hks : IsIndexOneSign H fα fβ A k 1)
    (hm : b.m = 0) (hn : b.n = 1) (hb : IsPathFraming e (fun t => H.operatorAt t (A t)) b)
    {τ : ℤ} (hτ : IsPathSign e (fun t => H.operatorAt t (A t)) b fα fβ τ) (i : Fin b.n) :
    τ = 1 ∧ 0 < b.Q k i ∨ τ = -1 ∧ b.Q k i < 0 := by
  have hτu := h.isUnit_of_isPathSign hb hτ
  obtain ⟨b₀, c₀, hpair₀, -⟩ := id hks
  have huniq := h.existsUnique_isIndexOneSign hk hker ⟨b₀, c₀, hpair₀⟩
  obtain ⟨c, hc, R, hseg⟩ := hτ
  have hone : ∀ j : Fin b.n, j = i := fun j => Fin.ext (by
    have h₁ : (j : ℕ) < b.n := j.isLt
    have h₂ : (i : ℕ) < b.n := i.isLt
    omega)
  have hfr := hb.2
  rw [pathOperator_operatorAt_zero, coe_orientationSubmodule] at hfr
  have hsign : ∀ v, IsPositiveOn b v → IsIndexOneSign H fα fβ A v τ := fun v hv =>
    isIndexOneSign_of_segments ⟨hm, hn, hfr, hv, by
      rw [← coe_orientationSubmodule]; exact hc⟩ hseg
  have hQ : b.Q k i ≠ 0 := fun h0 => hne (congrArg Prod.fst
    ((hfr.2.2.2.2 0 (by rw [← coe_orientationSubmodule]; exact zero_mem _) 0).unique
      (y₁ := (k, 0)) (y₂ := (0, 0))
      ⟨by rw [← coe_orientationSubmodule]; exact hk, Prod.ext (by
          simp [Border.extend, hker]) (funext fun j => by
          simp [Border.extend, hone j, h0])⟩
      ⟨by rw [← coe_orientationSubmodule]; exact zero_mem _, Prod.ext (by
          rw [← pathOperator_operatorAt_zero]
          simpa [Border.extend] using h.linear.map_zero) (by
          simp [Border.extend, hb.2.Q_zero (zero_mem _)])⟩))
  rcases lt_or_gt_of_ne hQ with hQ | hQ
  · refine .inr ⟨?_, hQ⟩
    have hk' : (-1 : ℝ) • k ∈ orientationSubmodule e := Submodule.smul_mem _ _ hk
    have h' := (hsign ((-1 : ℝ) • k) fun j => by
      rw [hb.2.2.2.2.1 (-1) k hk, hone j]
      simpa using hQ).smul (by rw [← coe_orientationSubmodule]; exact hk')
        (r := -1) (by norm_num)
    rw [smul_smul, sign_neg (by norm_num : (-1 : ℝ) < 0)] at h'
    simp only [mul_neg, mul_one, neg_neg, one_smul, SignType.coe_neg_one, neg_mul, one_mul] at h'
    exact neg_eq_iff_eq_neg.1 (huniq.unique ⟨hks, isUnit_one⟩ ⟨h', hτu.neg⟩).symm
  · exact .inl ⟨(huniq.unique ⟨hks, isUnit_one⟩ ⟨hsign k fun j => hone j ▸ hQ, hτu⟩).symm, hQ⟩

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M] in
/-- A form that evaluates paths, positive on `v`, has near a multiple of `v` the sign of the
multiple. -/
theorem exists_pos_mul_evalForm {q : PairPath M → ℝ} (hq : q ∈ evalForms M) {v : PairPath M}
    (hv : 0 < q v) : ∃ R, ∃ ε > 0, ∀ (u : PairPath M) (l : ℝ), l ≠ 0 →
      (∀ s ∈ Icc (-R) R, ∀ x, ‖(u s).1 x - l • (v s).1 x‖ ≤ ε * |l| ∧
        ∀ a, ‖(u s).2 a x - l • (v s).2 a x‖ ≤ ε * |l|) → 0 < l * q u := by
  obtain ⟨p, w, rfl⟩ := hq
  set W := ‖w.1‖ + ∑ a, ‖w.2 a‖
  set qv := ⟪(v p.1).1 p.2, w.1⟫ + ∑ a, ⟪(v p.1).2 a p.2, w.2 a⟫
  refine ⟨|p.1|, qv / (W + 1), by positivity, fun u l hl hu => ?_⟩
  obtain ⟨h₁, h₂⟩ := hu p.1 ⟨neg_abs_le _, le_abs_self _⟩ p.2
  have key : |(⟪(u p.1).1 p.2, w.1⟫ + ∑ a, ⟪(u p.1).2 a p.2, w.2 a⟫) - l * qv| ≤
      qv / (W + 1) * |l| * W := by
    rw [show (⟪(u p.1).1 p.2, w.1⟫ + ∑ a, ⟪(u p.1).2 a p.2, w.2 a⟫) - l * qv =
        ⟪(u p.1).1 p.2 - l • (v p.1).1 p.2, w.1⟫ +
          ∑ a, ⟪(u p.1).2 a p.2 - l • (v p.1).2 a p.2, w.2 a⟫ by
      simp only [qv, inner_sub_left, real_inner_smul_left, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring, mul_add, Finset.mul_sum]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => ?_)))
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (h₂ a) (norm_nonneg _))
  have hlt : qv / (W + 1) * |l| * W < |l| * qv := by
    rw [show qv / (W + 1) * |l| * W = |l| * qv * (W / (W + 1)) by ring]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (lt_add_one W))
  have hd := abs_lt.1 (key.trans_lt hlt)
  rcases lt_or_gt_of_ne hl with hl | hl
  · rw [abs_of_neg hl] at hd
    exact mul_pos_of_neg_of_neg hl (by linarith)
  · rw [abs_of_pos hl] at hd
    exact mul_pos hl (by linarith)

variable {f : OrientedFrame o} {ρ : ℝ → ℝ} {κ R : ℝ} {V : ℝ → ℝ → Form M}

/-- On the window a path near a multiple of `v` has with a field near `v` a weighted product of
the sign of the multiple. -/
theorem exists_pos_mul_windowProduct (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2) {v : ℝ → Form M}
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2)
    (hpos : 0 < ∫ s, ρ s * l2Inner f (v s) (v s))
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖V T (κ * T + s) a x - v s a x‖ ≤ ε) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ (u : ℝ → Form M) (l : ℝ), l ≠ 0 →
      (∀ a, Continuous fun p : ℝ × M => u p.1 a p.2) →
      (∀ s ∈ Icc (-R) R, ∀ a x, ‖u (κ * T + s) a x - l • v s a x‖ ≤ ε * |l|) →
      0 < l * ∫ s, ρ s * l2Inner f (u (κ * T + s)) (V T (κ * T + s)) := by
  set vol := (Manifold.frameVolume f.toFun).real univ
  set m := ∫ s, ρ s * l2Inner f (v s) (v s)
  choose C hC using fun a => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hv a).continuousOn
  set K := ∑ a, |C a|
  have hK : ∀ s ∈ Icc (-R) R, ∀ a x, ‖v s a x‖ ≤ K := fun s hs a x =>
    (hC a (s, x) ⟨hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ a)))
  have hsupp : ∀ {φ : ℝ → ℝ}, Continuous φ → Integrable fun s => ρ s * φ s := fun hφ =>
    (hρ.mul hφ).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc
      (K := Icc (-R) R) fun s hs => by simp [hρs s (lt_of_not_ge fun h => hs (abs_le.1 h))])
  have hint : Integrable fun s => |ρ s| := by
    simpa using (hsupp (continuous_const (y := (1 : ℝ)))).abs
  set B := (∫ s, |ρ s|) * (3 * (2 * (K + 1)) * vol)
  have hB : 0 ≤ B := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  set ε := min 1 (m / (2 * (B + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεm : B * ε < m := by
    have h := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (m / (2 * (B + 1))))
    nlinarith
  refine ⟨ε, hε, (hVv ε hε).mono fun T hT u l hl hu hul => ?_⟩
  have hkey : ∀ s, |ρ s * l2Inner f (u (κ * T + s)) (V T (κ * T + s)) -
      l * (ρ s * l2Inner f (v s) (v s))| ≤ |ρ s| * (3 * (2 * (K + 1) * ε * |l|) * vol) := by
    intro s
    rcases lt_or_ge R |s| with hs | hs
    · simp [hρs s hs]
    rw [mul_left_comm, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_l2Inner_sub_mul_le
      (continuous_form_slice hu _) (continuous_form_slice hv s) (continuous_form_slice (hV T) _)
      fun a x => abs_inner_sub_smul_le (hul s (abs_le.1 hs) a x) (hK s (abs_le.1 hs) a x)
        (hT s (abs_le.1 hs) a x) (min_le_left _ _)) (abs_nonneg _)
  have h₁ := hsupp ((continuous_l2Inner_family (f := f) hu (hV T)).comp
    ((continuous_const (y := κ * T)).add continuous_id))
  have herr := norm_integral_le_of_norm_le (hint.mul_const _)
    (ae_of_all _ fun s => (Real.norm_eq_abs _).trans_le (hkey s))
  simp only [Function.comp_def, Pi.add_apply, id] at h₁
  rw [integral_sub h₁ ((hsupp (continuous_l2Inner_family hv hv)).const_mul _), integral_const_mul,
    integral_mul_const, Real.norm_eq_abs] at herr
  have hd := abs_lt.1 (herr.trans_lt (show (∫ s, |ρ s|) * (3 * (2 * (K + 1) * ε * |l|) * vol) <
      |l| * m by
    rw [show (∫ s, |ρ s|) * (3 * (2 * (K + 1) * ε * |l|) * vol) = |l| * (B * ε) by
      simp only [B]; ring]
    exact mul_lt_mul_of_pos_left hεm (abs_pos.2 hl)))
  rcases lt_or_gt_of_ne hl with hl | hl
  · rw [abs_of_neg hl] at hd
    exact mul_pos_of_neg_of_neg hl (by linarith)
  · rw [abs_of_pos hl] at hd
    exact mul_pos hl (by linarith)

variable {H : Homotopy P π P' π'} {d : OrientationData P π}
  {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
  {c : IrreducibleCriticalClass P' π'}

/-- **The sign along a half-line on which the phase grows.**  Let `q` be positive on the field
`v`, let the framings `b T` at the points have the equation `q` moved to the window and the sign
`τ`, and let the kernel vectors be near multiples of `v` there.  Then the reading has along the
half-line the sign `τ` of these framings times that of `-κ`. -/
theorem eventually_sign_of_growing_neckPhase
    {pos : moduliSpace H d d' a c → PairPath M → Prop}
    {G : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c}
    {g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ}
    (hg : ∀ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (ℓ : ℝ → moduliSpace H d d' a c → ℝ)
        (σ : ℤ), ContinuousOn E (Ici T₀) →
      (∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T) < ℓ T (E T')) →
      (∀ᶠ T in atTop, ∃ q, HasDerivAt (fun s => ℓ T (G (E T) s)) q 0 ∧
        (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) →
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0)
    (hker : ∀ x k, pos x k → k ∈ sections e ∧ k ≠ 0 ∧
      H.linearizedOperator (pathForm x.1) k = 0)
    {fα : Border (PairPath M) (PairPath M)}
    {fγ : moduliSpace H d d' a c → Border (PairPath M) (PairPath M)}
    (hsign : ∀ x k, pos x k → IsIndexOneSign H fα (fγ x) (pathForm x.1) k 1)
    (hswitch : ∀ x, IsSwitchable e (fun t => H.operatorAt t (pathForm x.1 t)) fα (fγ x))
    (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2) {v : ℝ → Form M}
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2)
    (hpos : 0 < ∫ s, ρ s * l2Inner f (v s) (v s))
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖V T (κ * T + s) a x - v s a x‖ ≤ ε)
    {E : ℝ → moduliSpace H d d' a c} {T₁ : ℝ} (hEc : ContinuousOn E (Ici T₁))
    (hGphase : ∀ᶠ T in atTop, ∃ k, pos (E T) k ∧
      HasDerivAt (fun r => neckPhase f ρ κ V T (G (E T) r).1)
        (-κ * ∫ s, ρ s * l2Inner f (k (κ * T + s)).2 (V T (κ * T + s))) 0)
    (hgrow : ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      neckPhase f ρ κ V T (E T).1 < neckPhase f ρ κ V T (E T').1)
    {q : PairPath M → ℝ} (hq : q ∈ evalForms M) (hqv : 0 < q fun t => (0, v t)) {τ : ℤ}
    {b : ℝ → Border (PairPath M) (PairPath M)}
    (hb : ∀ T, (b T).m = 0 ∧ (b T).n = 1 ∧
      ∀ u i, (b T).Q u i = q (shift (-(κ * T)) u))
    (hnear : ∀ᶠ T in atTop,
      IsPathFraming e (fun t => H.operatorAt t (pathForm (E T).1 t)) (b T) ∧
      IsPathSign e (fun t => H.operatorAt t (pathForm (E T).1 t)) (b T) fα (fγ (E T)) τ)
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (pathForm (E T).1) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ s ∈ Icc (-r) r, ∀ x, ‖(k (κ * T + s)).1 x‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (κ * T + s)).2 i x - l • v s i x‖ ≤ ε * |l|)
    {σ : ℤ} (hσ : κ < 0 ∧ σ = τ ∨ 0 < κ ∧ σ = -τ) :
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  obtain ⟨Rq, εq, hεq, hqsign⟩ := exists_pos_mul_evalForm hq hqv
  obtain ⟨εw, hεw, hwin⟩ := exists_pos_mul_windowProduct hρ hρs hV hv hpos hVv
  refine hg E T₁ (fun T x => neckPhase f ρ κ V T x.1) σ hEc hgrow ?_
  filter_upwards [hGphase, hnear, hconc (max Rq R) (min εq εw) (lt_min hεq hεw), hwin] with
    T ⟨k, hk, hd⟩ ⟨hfr, hτ⟩ hc hw
  obtain ⟨hks, hkne, hk0⟩ := hker _ k hk
  have hko : k ∈ orientationSubmodule e := sectionsSubmodule_le_orientationSubmodule (by
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact hks)
  obtain ⟨l, hl, hkl⟩ := hc k hks hkne hk0
  have hle : ∀ {r : ℝ}, r ≤ max Rq R → ∀ s ∈ Icc (-r) r, s ∈ Icc (-max Rq R) (max Rq R) :=
    fun hr s hs => ⟨(neg_le_neg hr).trans hs.1, hs.2.trans hr⟩
  have hlq : 0 < l * q (shift (-(κ * T)) k) := hqsign _ l hl fun s hs x => by
    have hsh : shift (-(κ * T)) k s = k (κ * T + s) := by
      simp only [shift]; congr 1; ring
    obtain ⟨h₁, h₂⟩ := hkl s (hle (le_max_left _ _) s hs) x
    rw [hsh]
    exact ⟨by simpa using h₁.trans (by gcongr; exact min_le_left _ _),
      fun i => (h₂ i).trans (by gcongr; exact min_le_left _ _)⟩
  have hlI := hw (fun t => (k t).2) l hl (fun i => (hks.2.1 i).continuous) fun s hs i x =>
    ((hkl s (hle (le_max_right _ _) s hs) x).2 i).trans (by gcongr; exact min_le_right _ _)
  obtain ⟨hm, hn, hQ⟩ := hb T
  have hsgn := sign_apply_of_isPathSign (hswitch (E T)) hko hkne hk0 (hsign _ k hk) hm hn hfr hτ
    ⟨0, by omega⟩
  rw [hQ] at hsgn
  refine ⟨_, hd, ?_⟩
  rcases hsgn with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have hl' : 0 < l := pos_of_mul_pos_left hlq hp.le
    have hI := pos_of_mul_pos_right hlI hl'.le
    rcases hσ with ⟨hκ, rfl⟩ | ⟨hκ, rfl⟩
    · exact .inl ⟨rfl, mul_pos (neg_pos.2 hκ) hI⟩
    · exact .inr ⟨rfl, mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) hI⟩
  · have hl' : l < 0 := neg_of_mul_pos_left hlq hp.le
    have hI := neg_of_mul_pos_right hlI hl'.le
    rcases hσ with ⟨hκ, rfl⟩ | ⟨hκ, rfl⟩
    · exact .inr ⟨rfl, mul_neg_of_pos_of_neg (neg_pos.2 hκ) hI⟩
    · exact .inl ⟨neg_neg 1, mul_pos_of_neg_of_neg (neg_neg_of_pos hκ) hI⟩

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M] in
/-- A border without unknowns and equations glued before one with one equation. -/
theorem gluedBorder_row {x y : Border (PairPath M) (PairPath M)} (hxm : x.m = 0) (hxn : x.n = 0)
    (hym : y.m = 0) (hyn : y.n = 1) (p : ℝ × ℝ) :
    (gluedBorder x y p).m = 0 ∧ (gluedBorder x y p).n = 1 ∧
      ∀ u i j, (gluedBorder x y p).Q u i = y.Q (shift (-p.2) u) j := by
  obtain ⟨m, n, ψ, Q, N⟩ := x
  obtain ⟨m', n', ψ', Q', N'⟩ := y
  change m = 0 at hxm
  change n = 0 at hxn
  change m' = 0 at hym
  change n' = 1 at hyn
  subst hxm hxn hym hyn
  refine ⟨rfl, rfl, fun u (i : Fin (0 + 1)) (j : Fin 1) => ?_⟩
  obtain rfl : i = Fin.natAdd 0 j := Fin.ext (by simp)
  exact Fin.append_right (Q (shift (-p.1) u)) (Q' (shift (-p.2) u)) j

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M] in
/-- A border with one equation glued before one without unknowns and equations. -/
theorem gluedBorder_row_left {x y : Border (PairPath M) (PairPath M)} (hxm : x.m = 0)
    (hxn : x.n = 1) (hym : y.m = 0) (hyn : y.n = 0) (p : ℝ × ℝ) :
    (gluedBorder x y p).m = 0 ∧ (gluedBorder x y p).n = 1 ∧
      ∀ u i j, (gluedBorder x y p).Q u i = x.Q (shift (-p.1) u) j := by
  obtain ⟨m, n, ψ, Q, N⟩ := x
  obtain ⟨m', n', ψ', Q', N'⟩ := y
  change m = 0 at hxm
  change n = 1 at hxn
  change m' = 0 at hym
  change n' = 0 at hyn
  subst hxm hxn hym hyn
  refine ⟨rfl, rfl, fun u (i : Fin (1 + 0)) (j : Fin 1) => ?_⟩
  obtain rfl : i = Fin.castAdd 0 j := Fin.ext (by simp)
  exact Fin.append_left (Q (shift (-p.1) u)) (Q' (shift (-p.2) u)) j

/-- The vector field at a connection is orthogonal to all covariant derivatives. -/
theorem l2Inner_covDeriv_vectorField [T2Space M] {f : OrientedFrame o} {Q : PerturbationFamily f}
    (ν : Q.Element) {A : Form M} (hA : IsConnection A) {ψ : M → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    l2Inner f (covDeriv f A ψ) (vectorField Q ν A) = 0 :=
  l2Inner_covDeriv_eq_zero f hA (isConnection_vectorField Q ν hA)
    (covAdjoint_eq_zero_of_forall_l2Inner hA (isConnection_vectorField Q ν hA)
      fun _ hξ hre => l2Inner_vectorField_covDeriv Q ν hA hξ hre) hψ

variable [T2Space M] {pos : moduliSpace H d d' a c → PairPath M → Prop}
  {G : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c}
  {g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ}
  (hg : ∀ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (ℓ : ℝ → moduliSpace H d d' a c → ℝ)
      (σ : ℤ), ContinuousOn E (Ici T₀) →
    (∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T) < ℓ T (E T')) →
    (∀ᶠ T in atTop, ∃ q, HasDerivAt (fun s => ℓ T (G (E T) s)) q 0 ∧
      (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) →
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0)
  (hker : ∀ x k, pos x k → k ∈ sections e ∧ k ≠ 0 ∧
    H.linearizedOperator (pathForm x.1) k = 0)
  {fγ : moduliSpace H d d' a c → Border (PairPath M) (PairPath M)}
  (hsign : ∀ x k, pos x k → IsIndexOneSign H (d.framing a) (fγ x) (pathForm x.1) k 1)
  (hswitch : ∀ x, IsSwitchable e (fun t => H.operatorAt t (pathForm x.1 t)) (d.framing a) (fγ x))
  (hG : ∀ x, ∃ k, pos x k ∧ ∀ (f : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M)
    (T : ℝ), Continuous ρ → (∀ r, R < |r| → ρ r = 0) →
    (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
    (∀ r, |r| ≤ R → IsConnection (V T (κ * T + r)) ∧
      ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner f (fun i y =>
        covDeriv (H.frame (κ * T + r)) (pathForm x.1 (κ * T + r)) ψ i y) (V T (κ * T + r)) = 0) →
    HasDerivAt (fun r => neckPhase f ρ κ V T (G x r).1)
      (-κ * ∫ r, ρ r * l2Inner f (k (κ * T + r)).2 (V T (κ * T + r))) 0)
  {E : ℝ → moduliSpace H d d' a c} {T₁ : ℝ} (hEc : ContinuousOn E (Ici T₁))
include hg hker hsign hswitch hG hEc

/-- **The sign at the end with a trajectory before.**  The hypotheses `hnear` and `hconc` say that
glued framings keep their sign at the points and that the kernel vectors concentrate on the
velocity. -/
theorem eventually_sign_before_of_growing_neckPhase {b : IrreducibleCriticalClass P π}
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b)
    {p : ℝ → Form M} {k₁ : M → ℍ[ℝ]} (hp : (p, k₁) ∈ H.indexZeroSolutions d d' b c)
    (hswA : IsSwitchable e (fun t => hessian P π (A t)) (d.framing a)
      ((d.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)))
    (hswp : IsSwitchable e (fun t => H.operatorAt t (p t)) (d.framing b)
      ((d'.framing c).transport (gaugeConj k₁) (gaugeConj k₁⁻¹)))
    {x : Border (PairPath M) (PairPath M)} (hm : x.m = 0) (hn : x.n = 0)
    (hx : IsPathFraming e (fun t => H.operatorAt t (p t)) x) {s t : ℤ}
    (hs : IsTrajectorySign P π (d.framing a)
      ((d.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)) A s)
    (ht : ∀ σ, H.IsSolutionSign d d' b c p σ → σ = t)
    (hglue : IsGluedPath e atTop (fun r => hessian P π (A r))
      (fun r => H.operatorAt r (gaugeTransform (H.frame r) h (p r)))
      (fun T r => H.operatorAt r (preglue (gaugeTransform e h (d.rep b)) A
        (fun r => gaugeTransform (H.frame r) h (p r)) T (r + 1 * T)))
      (fun T : ℝ => -T - 1 * T) (fun T : ℝ => T - 1 * T) (d.framing a)
      ((gaugeBorderEquiv e hA.1).push (d.framing b))
      ((gaugeBorderEquiv e hA.1).push ((d'.framing c).transport (gaugeConj k₁) (gaugeConj k₁⁻¹))))
    (hnear : ∀ bA τ, bA.m = 0 → bA.n = 1 → IsPositiveOn bA (velocity A) →
      IsPathFraming e (fun r => hessian P π (A r)) bA →
      (∀ᶠ T : ℝ in atTop,
        IsPathFraming e (fun r => H.operatorAt r (preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (H.frame r) h (p r)) T (r + 1 * T)))
          (gluedBorder ((gaugeBorderEquiv e hA.1).push x) bA (T - 1 * T, -T - 1 * T)) ∧
        IsPathSign e (fun r => H.operatorAt r (preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (H.frame r) h (p r)) T (r + 1 * T)))
          (gluedBorder ((gaugeBorderEquiv e hA.1).push x) bA (T - 1 * T, -T - 1 * T)) (d.framing a)
          ((gaugeBorderEquiv e hA.1).push
            ((d'.framing c).transport (gaugeConj k₁) (gaugeConj k₁⁻¹))) τ) →
      ∀ᶠ T : ℝ in atTop,
        IsPathFraming e (fun r => H.operatorAt r (pathForm (E T).1 r))
          (gluedBorder ((gaugeBorderEquiv e hA.1).push x) bA (T - 1 * T, -T - 1 * T)) ∧
        IsPathSign e (fun r => H.operatorAt r (pathForm (E T).1 r))
          (gluedBorder ((gaugeBorderEquiv e hA.1).push x) bA (T - 1 * T, -T - 1 * T)) (d.framing a)
          (fγ (E T)) τ)
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (pathForm (E T).1) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (-2 * T + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (-2 * T + r')).2 i y - l • vectorField P π (A r') i y‖ ≤ ε * |l|)
    (hVv : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ r' ∈ Icc (-r) r, ∀ i y,
      ‖vectorField P π (pathForm (E T).1 (-2 * T + r')) i y - vectorField P π (A r') i y‖ ≤ ε)
    {χ : ℝ → ℝ} {R : ℝ} {V : ℝ → ℝ → Form M} {T₂ : ℝ} (hχ : Continuous χ)
    (hχs : ∀ r, R < |r| → χ r = 0)
    (hpos : 0 < ∫ r, χ r * l2Inner e (vectorField P π (A r)) (vectorField P π (A r)))
    (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVE : ∀ T, T₂ ≤ T → ∀ r ≤ 0, V T r = vectorField P π (pathForm (E T).1 r))
    (hgrow : ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      neckPhase e χ (-2) V T (E T).1 < neckPhase e χ (-2) V T (E T').1) :
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      s * t = 1 ∧ 0 < g (E T) (E T') ∨ s * t = -1 ∧ g (E T) (E T') < 0 := by
  obtain ⟨hsu, ⟨bA, _, ⟨hmA, hnA, hfA, hposA, -⟩, -⟩, -⟩ := id hs
  have hbA : IsPathFraming e (fun r => hessian P π (A r)) bA :=
    ⟨by simp [hmA], by rw [pathOperator_hessian_zero, coe_orientationSubmodule]; exact hfA⟩
  obtain ⟨s', -, hs'⟩ := hswA.exists_isPathSign hbA
  obtain rfl := hswA.eq_of_isTrajectorySign hs hmA hnA hbA hposA hs'
  obtain ⟨t', htu, ht'⟩ := hswp.exists_isPathSign hx
  obtain rfl := ht t' (isSolutionSign_of_isPathSign hp hm hn hx ht')
  have hcov := operatorAt_gaugeConj H hA.1 hp.2.1.1
  have hx₂ := hx.gaugeConj_of_covariant hA.1 hcov
  rw [← push_gaugeBorderEquiv (e := e) hA.1] at hs'
  have key := hnear bA (s' * t') hmA hnA hposA hbA (hglue.eventually_isPathSign hbA hx₂ hs'
    (ht'.gaugeConj_of_covariant hA.1 hcov) hsu htu)
  let i : Fin bA.n := ⟨0, by omega⟩
  obtain ⟨hxm, hxn⟩ := (gaugeBorderEquiv e hA.1).push_levels x
  have hvel : velocity A = fun r => ((0 : M → ℍ[ℝ]), vectorField P π (A r)) :=
    funext fun r => Prod.ext rfl (funext fun j => funext fun y => hA.2.1.2.2.1 r j y)
  have hT : ∀ᶠ T : ℝ in atTop, ∀ r ∈ Icc (-R) R, -2 * T + r ≤ 0 ∧ T₂ ≤ T := by
    filter_upwards [eventually_ge_atTop (max T₂ (R / 2))] with T hT r hr
    exact ⟨by linarith [hr.2, le_max_right T₂ (R / 2)], (le_max_left _ _).trans hT⟩
  refine eventually_sign_of_growing_neckPhase hg hker hsign hswitch hχ hχs hV
    (continuous_vectorField_path P π hA.2.1.2.1 hA.2.1.1) hpos (fun ε hε => ?_) hEc ?_ hgrow
    (hbA.2.2.1 i) (hvel ▸ hposA i) (fun T => ?_) key hconc (.inl ⟨by norm_num, rfl⟩)
  · filter_upwards [hT, hVv R ε hε] with T hT hv r hr
    rw [hVE T (hT r hr).2 _ (hT r hr).1]
    exact hv r hr
  · filter_upwards [hT] with T hT
    obtain ⟨k, hk, hd⟩ := hG (E T)
    refine ⟨k, hk, hd e χ R (-2) V T hχ hχs (hV T) fun r hr => ?_⟩
    obtain ⟨h0, h₂⟩ := hT r (abs_le.1 hr)
    have hc := isConnection_pathForm_of_mem H d d' _ (E T).2 (-2 * T + r)
    rw [hVE T h₂ _ h0, H.frame_left _ h0]
    exact ⟨isConnection_vectorField P π hc, fun ψ hψ => l2Inner_covDeriv_vectorField π hc hψ⟩
  · obtain ⟨h₁, h₂, h₃⟩ :=
      gluedBorder_row (hxm.trans hm) (hxn.trans hn) hmA hnA (T - 1 * T, -T - 1 * T)
    refine ⟨h₁, h₂, fun u j => (h₃ u j i).trans ?_⟩
    show bA.Q (shift (-(-T - 1 * T)) u) i = bA.Q (shift (-(-2 * T)) u) i
    ring_nf

/-- **The sign at the end with a trajectory after**: the product of the signs reversed. -/
theorem eventually_sign_after_of_growing_neckPhase {b : IrreducibleCriticalClass P' π'}
    {p : ℝ → Form M} {k₀ : M → ℍ[ℝ]} (hp : (p, k₀) ∈ H.indexZeroSolutions d d' a b)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' b c)
    (hswp : IsSwitchable e (fun t => H.operatorAt t (p t)) (d.framing a)
      ((d'.framing b).transport (gaugeConj k₀) (gaugeConj k₀⁻¹)))
    (hswA : IsSwitchable e' (fun t => hessian P' π' (A t)) (d'.framing b)
      ((d'.framing c).transport (gaugeConj h) (gaugeConj h⁻¹)))
    {x : Border (PairPath M) (PairPath M)} (hm : x.m = 0) (hn : x.n = 0)
    (hx : IsPathFraming e (fun t => H.operatorAt t (p t)) x) {s t : ℤ}
    (hs : IsTrajectorySign P' π' (d'.framing b)
      ((d'.framing c).transport (gaugeConj h) (gaugeConj h⁻¹)) A s)
    (ht : ∀ σ, H.IsSolutionSign d d' a b p σ → σ = t)
    (hglue : IsGluedPath e atTop (fun r => H.operatorAt r (p r))
      (fun r => hessian P' π' (gaugeTransform e' k₀ (A r)))
      (fun T r => H.operatorAt r (preglue (gaugeTransform e' k₀ (d'.rep b)) p
        (fun r => gaugeTransform e' k₀ (A r)) T (r + -1 * T)))
      (fun T : ℝ => -T - -1 * T) (fun T : ℝ => T - -1 * T) (d.framing a)
      ((d'.framing b).transport (gaugeConj k₀) (gaugeConj k₀⁻¹))
      ((gaugeBorderEquiv e hp.1).push ((d'.framing c).transport (gaugeConj h) (gaugeConj h⁻¹))))
    (hnear : ∀ bA τ, bA.m = 0 → bA.n = 1 → IsPositiveOn bA (velocity A) →
      IsPathFraming e' (fun r => hessian P' π' (A r)) bA →
      (∀ᶠ T : ℝ in atTop,
        IsPathFraming e (fun r => H.operatorAt r (preglue (gaugeTransform e' k₀ (d'.rep b)) p
          (fun r => gaugeTransform e' k₀ (A r)) T (r + -1 * T)))
          (gluedBorder ((gaugeBorderEquiv e hp.1).push bA) x (T - -1 * T, -T - -1 * T)) ∧
        IsPathSign e (fun r => H.operatorAt r (preglue (gaugeTransform e' k₀ (d'.rep b)) p
          (fun r => gaugeTransform e' k₀ (A r)) T (r + -1 * T)))
          (gluedBorder ((gaugeBorderEquiv e hp.1).push bA) x (T - -1 * T, -T - -1 * T))
          (d.framing a)
          ((gaugeBorderEquiv e hp.1).push
            ((d'.framing c).transport (gaugeConj h) (gaugeConj h⁻¹))) τ) →
      ∀ᶠ T : ℝ in atTop,
        IsPathFraming e (fun r => H.operatorAt r (pathForm (E T).1 r))
          (gluedBorder ((gaugeBorderEquiv e hp.1).push bA) x (T - -1 * T, -T - -1 * T)) ∧
        IsPathSign e (fun r => H.operatorAt r (pathForm (E T).1 r))
          (gluedBorder ((gaugeBorderEquiv e hp.1).push bA) x (T - -1 * T, -T - -1 * T))
          (d.framing a) (fγ (E T)) τ)
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ k ∈ sections e, k ≠ 0 →
      H.linearizedOperator (pathForm (E T).1) k = 0 → ∃ l : ℝ, l ≠ 0 ∧
        ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (2 * T + r')).1 y‖ ≤ ε * |l| ∧
          ∀ i, ‖(k (2 * T + r')).2 i y -
            l • vectorField P' π' (gaugeTransform e' k₀ (A r')) i y‖ ≤ ε * |l|)
    (hVv : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ r' ∈ Icc (-r) r, ∀ i y,
      ‖vectorField P' π' (pathForm (E T).1 (2 * T + r')) i y -
        vectorField P' π' (gaugeTransform e' k₀ (A r')) i y‖ ≤ ε)
    {χ : ℝ → ℝ} {R : ℝ} {V : ℝ → ℝ → Form M} {T₂ : ℝ} (hχ : Continuous χ)
    (hχs : ∀ r, R < |r| → χ r = 0)
    (hpos : 0 < ∫ r, χ r * l2Inner e' (vectorField P' π' (gaugeTransform e' k₀ (A r)))
      (vectorField P' π' (gaugeTransform e' k₀ (A r))))
    (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVE : ∀ T, T₂ ≤ T → ∀ r, 1 ≤ r → V T r = vectorField P' π' (pathForm (E T).1 r))
    (hgrow : ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      neckPhase e' χ 2 V T (E T).1 < neckPhase e' χ 2 V T (E T').1) :
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      -(s * t) = 1 ∧ 0 < g (E T) (E T') ∨ -(s * t) = -1 ∧ g (E T) (E T') < 0 := by
  obtain ⟨hsu, ⟨bA, _, ⟨hmA, hnA, hfA, hposA, -⟩, -⟩, -⟩ := id hs
  have hbA : IsPathFraming e' (fun r => hessian P' π' (A r)) bA :=
    ⟨by simp [hmA], by rw [pathOperator_hessian_zero, coe_orientationSubmodule]; exact hfA⟩
  obtain ⟨s', -, hs'⟩ := hswA.exists_isPathSign hbA
  obtain rfl := hswA.eq_of_isTrajectorySign hs hmA hnA hbA hposA hs'
  obtain ⟨t', htu, ht'⟩ := hswp.exists_isPathSign hx
  obtain rfl := ht t' (isSolutionSign_of_isPathSign hp hm hn hx ht')
  have hcov := hessian_gaugeConj (P := P') (π := π') hp.1 hA.2.1.1
  have hx₂ := (isPathFraming_frame hbA e).gaugeConj_of_covariant hp.1 hcov
  have hs₂ := (isPathSign_frame hs' e).gaugeConj_of_covariant hp.1 hcov
  rw [push_gaugeBorderEquiv (e := e) hp.1 (d'.framing b)] at hs₂
  have key := hnear bA (t' * s') hmA hnA hposA hbA
    (hglue.eventually_isPathSign hx hx₂ ht' hs₂ htu hsu)
  let i : Fin bA.n := ⟨0, by omega⟩
  obtain ⟨hbm, hbn⟩ := (gaugeBorderEquiv e hp.1).push_levels bA
  have hq : 0 < bA.Q (gaugeConj k₀⁻¹
      fun r => ((0 : M → ℍ[ℝ]), vectorField P' π' (gaugeTransform e' k₀ (A r)))) i := by
    rw [show gaugeConj k₀⁻¹
        (fun r => ((0 : M → ℍ[ℝ]), vectorField P' π' (gaugeTransform e' k₀ (A r)))) = velocity A
      from funext fun r => Prod.ext (funext fun y => by simp [gaugeConj, velocity])
        (funext fun j => funext fun y => ?_)]
    · exact hposA i
    · have hne : k₀ y ≠ 0 := fun h0 => by simpa [h0] using hp.1.2 y
      show (k₀⁻¹ y)⁻¹ * vectorField P' π' (gaugeTransform e' k₀ (A r)) j y * k₀⁻¹ y =
        deriv (fun r => A r j y) r
      rw [vectorField_gaugeTransform_apply P' π' (hA.2.1.1 r) hp.1,
        ← inv_eq_star_of_mem_gaugeGroup hp.1, hA.2.1.2.2.1 r j y]
      simp [vectorField, mul_assoc, hne]
  have hT : ∀ᶠ T : ℝ in atTop, ∀ r ∈ Icc (-R) R, 1 ≤ 2 * T + r ∧ T₂ ≤ T := by
    filter_upwards [eventually_ge_atTop (max T₂ ((R + 1) / 2))] with T hT r hr
    exact ⟨by linarith [hr.1, le_max_right T₂ ((R + 1) / 2)], (le_max_left _ _).trans hT⟩
  rw [mul_comm s' t']
  have hA₂ := isFlowLine_gaugeTransform hp.1 (isConnection_rep d' b)
    (isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)) hA.2.1
  refine eventually_sign_of_growing_neckPhase hg hker hsign hswitch hχ hχs hV
    (continuous_vectorField_path P' π' hA₂.2.1 hA₂.1) hpos (fun ε hε => ?_) hEc ?_
    hgrow (q := fun u => bA.Q (gaugeConj k₀⁻¹ u) i) (hx₂.2.2.1 i) hq (fun T => ?_) key hconc
    (.inr ⟨two_pos, rfl⟩)
  · filter_upwards [hT, hVv R ε hε] with T hT hv r hr
    rw [hVE T (hT r hr).2 _ (hT r hr).1]
    exact hv r hr
  · filter_upwards [hT] with T hT
    obtain ⟨k, hk, hd⟩ := hG (E T)
    refine ⟨k, hk, hd e' χ R 2 V T hχ hχs (hV T) fun r hr => ?_⟩
    obtain ⟨h1, h₂⟩ := hT r (abs_le.1 hr)
    have hc := isConnection_pathForm_of_mem H d d' _ (E T).2 (2 * T + r)
    rw [hVE T h₂ _ h1, H.frame_right _ h1]
    exact ⟨isConnection_vectorField P' π' hc, fun ψ hψ => l2Inner_covDeriv_vectorField π' hc hψ⟩
  · obtain ⟨h₁, h₂, h₃⟩ :=
      gluedBorder_row_left (hbm.trans hmA) (hbn.trans hnA) hm hn (T - -1 * T, -T - -1 * T)
    refine ⟨h₁, h₂, fun u j => (h₃ u j i).trans ?_⟩
    show bA.Q (gaugeConj k₀⁻¹ (shift (-(T - -1 * T)) u)) i =
      bA.Q (gaugeConj k₀⁻¹ (shift (-(2 * T)) u)) i
    ring_nf

end FarTopology.InstantonClosed

end

/-
A class made of two twists which reverses a curve.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandFixed

/-!
# The twists along two curves crossing once reverse either of them

The twist of each curve along a band about the other makes, up to isotopy, one curve. Counting the
turns of a map to the circle along these curves shows that this exchange carries the first curve
to the second in the direction given, whatever the directions are. The exchange for the first
curve with its direction reversed, followed by the inverse of the exchange, reverses it.

## Main results

* `Surface.Transitivity.exists_orientedExchange`;
* `Surface.Transitivity.exists_reversing_bands`: the reversing class, with its bands.
* `Surface.Transitivity.exists_reversing`: for the positive twists about the two curves.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology Real

namespace Surface.Transitivity

/-- The map to the circle turns `k` times along one period. -/
private def HasTurns (c : ℝ → Circle) (k : ℤ) : Prop :=
  ∃ L : C(ℝ, ℝ), (∀ t, Circle.exp (L t) = c t) ∧ ∀ t, L (t + 1) = L t + 2 * π * k

private theorem HasTurns.unique {c : ℝ → Circle} {k k' : ℤ} (h : HasTurns c k)
    (h' : HasTurns c k') : k = k' := by
  obtain ⟨L, hL, hk⟩ := h
  obtain ⟨L', hL', hk'⟩ := h'
  have hint : ∀ t ∈ (univ : Set ℝ), ∃ m : ℤ, L t / (2 * π) = L' t / (2 * π) + m := fun t _ => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hL t).trans (hL' t).symm)
    exact ⟨m, by rw [hm]; field_simp⟩
  have h := eq_add_of_exists_int isPreconnected_univ (L.continuous.div_const _).continuousOn
    (L'.continuous.div_const _).continuousOn hint (mem_univ (0 : ℝ)) (mem_univ (0 + 1))
  rw [hk, hk'] at h
  field_simp at h
  have h2 : (k : ℝ) = k' := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  exact_mod_cast h2

/-- A map of the plane to the circle, periodic in the first variable, lifts with one shift. -/
private theorem exists_plane_lift (c : C(ℝ × ℝ, Circle)) (hc : ∀ x s, c (x + 1, s) = c (x, s)) :
    ∃ (L : C(ℝ × ℝ, ℝ)) (k : ℤ), (∀ q, Circle.exp (L q) = c q) ∧
      ∀ x s, L (x + 1, s) = L (x, s) + 2 * π * k := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (c (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c (0, 0) a ha
  have hL' : ∀ q, Circle.exp (L q) = c q := congrFun hL
  have hint : ∀ q : ℝ × ℝ, ∃ m : ℤ, (L (q.1 + 1, q.2) - L q) / (2 * π) = m := fun q => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      ((hL' (q.1 + 1, q.2)).trans ((hc q.1 q.2).trans (hL' q).symm))
    exact ⟨m, by rw [hm]; field_simp; ring⟩
  obtain ⟨k, hk⟩ := hint (0, 0)
  refine ⟨L, k, hL', fun x s => ?_⟩
  have hconst := (isPreconnected_univ (α := ℝ × ℝ)).constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    (f := fun q : ℝ × ℝ => (L (q.1 + 1, q.2) - L q) / (2 * π)) (by fun_prop)
    (fun q _ => (hint q).imp fun m hm => hm.symm) (mem_univ (x, s)) (mem_univ (0, 0))
  rw [hk] at hconst
  field_simp at hconst
  linarith

private theorem exists_hasTurns_slice (c : C(ℝ × ℝ, Circle))
    (hc : ∀ x s, c (x + 1, s) = c (x, s)) : ∃ k, ∀ s, HasTurns (fun x => c (x, s)) k := by
  obtain ⟨L, k, hL, hk⟩ := exists_plane_lift c hc
  exact ⟨k, fun s => ⟨⟨fun x => L (x, s), by fun_prop⟩, fun x => hL _, fun x => hk x s⟩⟩

/-- A loop which stands still does not turn. -/
private theorem hasTurns_zero {c : ℝ → Circle} {θ : ℝ} (h : ∀ t, c t = Circle.exp θ) :
    HasTurns c 0 :=
  ⟨⟨fun _ => θ, continuous_const⟩, fun t => (h t).symm, fun t => by simp⟩

/-- Turns under a change of parameter. -/
private theorem HasTurns.comp {c : ℝ → Circle} {k : ℤ} (h : HasTurns c k) {u : ℝ → ℝ}
    (hu : Continuous u) {d : ℤ} (hd : d = 1 ∨ d = -1) (hud : ∀ t, u (t + 1) = u t + d) :
    HasTurns (fun t => c (u t)) (d * k) := by
  obtain ⟨L, hL, hk⟩ := h
  refine ⟨⟨fun t => L (u t), L.continuous.comp hu⟩, fun t => hL _, fun t => ?_⟩
  simp only [ContinuousMap.coe_mk, hud]
  rcases hd with rfl | rfl
  · rw [Int.cast_one, hk, one_mul]
  · have := hk (u t + -1)
    rw [neg_add_cancel_right] at this
    push_cast
    linarith

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Isotopies do not change the turns along a curve. -/
private theorem hasTurns_of_isotopy {h : F → F} {U : Set F} (hh : IsIsotopicToIdIn (𝓡 2) U h)
    (χ : C(F, Circle)) (γ : SimpleClosedCurve (𝓡 2) F) {k : ℤ}
    (hγ : HasTurns (fun t => χ (γ t)) k) : HasTurns (fun t => χ (h (γ t))) k := by
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := hh
  let c : C(ℝ × ℝ, Circle) := ⟨fun q => χ (Φ q.2 (γ q.1)),
    χ.continuous.comp (hΦ.continuous.comp
      (continuous_snd.prodMk (γ.contMDiff_toFun.continuous.comp continuous_fst)))⟩
  obtain ⟨m, hm⟩ := exists_hasTurns_slice c fun x s => congrArg (χ ∘ Φ s) (γ.periodic x)
  have hm0 := hm 0
  simp only [c, ContinuousMap.coe_mk, h0] at hm0
  have hm1 := hm 1
  simp only [c, ContinuousMap.coe_mk, congrFun h1] at hm1
  exact hγ.unique hm0 ▸ hm1

/-- The dual map of a band, as a continuous map. -/
private def dual {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) : C(F, Circle) :=
  ⟨IsAnnularBand.dualMap e, continuous_induced_rng.2 he.contMDiff_dualMap.continuous⟩

/-- A twist adds to the turns of a map along a curve those along the core, as many times as the
curve crosses the band. -/
private theorem hasTurns_twist {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (χ : C(F, Circle))
    (γ : SimpleClosedCurve (𝓡 2) F) {i j k : ℤ} (hcore : HasTurns (fun x => χ (e (x, 0))) k)
    (hγ : HasTurns (fun t => χ (γ t)) i) (hγe : HasTurns (fun t => dual he (γ t)) j) :
    HasTurns (fun t => χ (Band.twist e 1 (γ t))) (i + k * j) := by
  obtain ⟨Λ, m, hΛ, hm⟩ := exists_plane_lift
    ⟨fun q => χ (e q), χ.continuous.comp he.contMDiff.continuous⟩
    fun x s => congrArg χ (he.periodic x s)
  obtain rfl : m = k :=
    HasTurns.unique ⟨⟨fun x => Λ (x, 0), by fun_prop⟩, fun x => hΛ _, fun x => hm x 0⟩ hcore
  -- the real function by which the twist moves the map
  set θ₀ : ℝ × ℝ → ℝ := fun q =>
    Λ (q.1 + Band.step q.2, q.2) - Λ q - 2 * π * m * Band.step q.2 with hθ₀
  have hstep : Continuous Band.step := Band.contDiff_step.continuous
  have hθc : Continuous θ₀ := by fun_prop
  have hper : ∀ x s (n : ℤ), θ₀ (x + n, s) = θ₀ (x, s) := fun x s n => by
    have h1 : ∀ y, Λ (y + n, s) = Λ (y, s) + 2 * π * m * n := fun y => by
      induction n with
      | zero => simp
      | succ l ih =>
        push_cast at ih ⊢
        rw [← add_assoc, hm, ih]; ring
      | pred l ih =>
        push_cast at ih ⊢
        have := hm (y + (-(l : ℝ) - 1)) s
        rw [show y + (-(l : ℝ) - 1) + 1 = y + -(l : ℝ) by ring, ih] at this
        linarith
    simp only [hθ₀, add_right_comm x (n : ℝ), h1]
    ring
  set θf : F → ℝ := extend e θ₀ fun _ => 0
  have hθe : ∀ q, θf (e q) = θ₀ q := fun q =>
    (he.factorsThrough (g := θ₀) fun x s n => hper x s n).extend_apply _ q
  have hzero : ∀ q : ℝ × ℝ, q.2 ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → θ₀ q = 0 := fun q hq => by
    obtain h | h : q.2 < -(1 / 2) ∨ 1 / 2 < q.2 := by
      simp only [mem_Icc, not_and_or, not_le] at hq; exact hq
    · have h0 : Band.step q.2 = 0 := by
        rw [Band.step, Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp [hθ₀, h0]
    · have h0 : Band.step q.2 = 1 := by
        rw [Band.step, Real.smoothTransition.one_of_one_le (by linarith)]
      simp only [hθ₀, h0, hm]
      ring
  have hθcont : Continuous θf := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range e
    · obtain ⟨q, rfl⟩ := hy
      refine Tendsto.mono_left ?_ ((Band.isOpenMap_band he).nhds_le q)
      rw [Filter.tendsto_map'_iff, hθe]
      exact (hθc.tendsto q).congr fun q' => (hθe q').symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(Band.isClosed_image_strip he).isOpen_compl.mem_nhds
        fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩] with z hz
      by_cases hzr : z ∈ range e
      · obtain ⟨q, rfl⟩ := hzr
        exact ((hθe q).trans (hzero q fun h => hz ⟨q, ⟨trivial, h⟩, rfl⟩)).symm
      · exact (extend_apply' θ₀ (fun _ => (0 : ℝ)) z hzr).symm
  have hmove : ∀ y, Circle.exp (θf y) * χ y * dual he y ^ m = χ (Band.twist e 1 y) := fun y => by
    by_cases hy : y ∈ range e
    · obtain ⟨q, rfl⟩ := hy
      rw [hθe, Band.twist_apply he, show dual he (e q) = Band.phase q.2 from he.dualMap_apply q,
        Band.phase, ← Circle.exp_zsmul, ← show Circle.exp (Λ q) = χ (e q) from hΛ q,
        ← Circle.exp_add, ← Circle.exp_add,
        ← show Circle.exp (Λ (Band.shear 1 q)) = χ (e (Band.shear 1 q)) from hΛ _]
      congr 1
      simp only [hθ₀, Band.shear, zsmul_eq_mul, Int.cast_one, one_mul]
      ring
    · have h1 : θf y = 0 := extend_apply' _ _ _ hy
      have h2 : dual he y = 1 :=
        extend_apply' (fun q : ℝ × ℝ => Band.phase q.2) (fun _ => 1) y hy
      rw [Band.twist_of_notMem hy, h1, h2, Circle.exp_zero, one_mul, one_zpow, mul_one]
  obtain ⟨L, hL, hLi⟩ := hγ
  obtain ⟨M, hM, hMj⟩ := hγe
  refine ⟨⟨fun t => θf (γ t) + L t + m • M t,
    ((hθcont.comp γ.contMDiff_toFun.continuous).add L.continuous).add
      (M.continuous.const_smul m)⟩, fun t => ?_, fun t => ?_⟩
  · simp only [ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_zsmul, hL, hM, hmove]
  · simp only [ContinuousMap.coe_mk, show γ (t + 1) = γ t from γ.periodic t, hLi, hMj,
      zsmul_eq_mul, Int.cast_add, Int.cast_mul]
    ring

omit [IsManifold (𝓡 2) ∞ F] in
/-- A curve meeting the core of a band once, along the fibre over zero, crosses it once. -/
private theorem hasTurns_dual_of_fibre {β : ℝ × ℝ → F} (hβ : IsAnnularBand (𝓡 2) β)
    {a b : SimpleClosedCurve (𝓡 2) F} {r : ℝ} (hr : 0 < r) (hcore : ∀ x, β (x, 0) = b x)
    (hfib : ∀ s, β (0, s) = a (squeezeLine r s))
    (h1 : ∀ s t, a s = b t → ∃ m : ℤ, s = m) :
    HasTurns (fun t => dual hβ (a t)) 1 := by
  let c : C(ℝ × ℝ, Circle) := ⟨fun q => dual hβ (a q.1),
    (dual hβ).continuous.comp (a.contMDiff_toFun.continuous.comp continuous_fst)⟩
  obtain ⟨k, hk⟩ := exists_hasTurns_slice c fun x _ => congrArg (dual hβ) (a.periodic x)
  obtain ⟨L, hL, hLk⟩ := hk 0
  have hL' : ∀ t, Circle.exp (L t) = dual hβ (a t) := hL
  -- the lift normalised to `π` at the crossing
  have h00 : Circle.exp (L 0) = Circle.exp π := by
    rw [hL', show a 0 = β (0, 0) by rw [hfib, squeezeLine_zero]]
    exact hβ.dualMap_eq_exp_pi_iff.2 ⟨0, rfl⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h00
  set K : C(ℝ, ℝ) := ⟨fun t => L t - m * (2 * π), by fun_prop⟩ with hK
  have hK0 : K 0 = π := by simp [hK, hm]
  have hKexp : ∀ t, Circle.exp (K t) = dual hβ (a t) := fun t =>
    (Circle.exp_eq_exp.2 ⟨-m, by simp [hK]; ring⟩).trans (hL' t)
  have hKk : ∀ t, K (t + 1) = K t + 2 * π * k := fun t => by simp [hK, hLk]; ring
  obtain rfl | hk1 := eq_or_ne k 1
  · exact ⟨K, hKexp, hKk⟩
  exfalso
  have hq : Continuous (squeezeLine r) := (contDiff_squeezeLine r).continuous
  have hstepc : Continuous Band.step := Band.contDiff_step.continuous
  have hnear : ∀ s, K (squeezeLine r s) = 2 * π * Band.step s := by
    intro s
    have h := eq_add_of_exists_int (isPreconnected_univ (α := ℝ))
      (u := fun s => K (squeezeLine r s) / (2 * π)) (v := Band.step)
      (by fun_prop) (by fun_prop) (fun s _ => ?_) (mem_univ 0) (mem_univ s)
    · rw [squeezeLine_zero, hK0, Band.step_eq_half_iff.2 rfl] at h
      field_simp at h
      linarith
    · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
        (show Circle.exp (K (squeezeLine r s)) = Circle.exp (2 * π * Band.step s) by
          rw [hKexp, ← hfib]; exact hβ.dualMap_apply (0, s))
      exact ⟨n, by rw [hn]; field_simp⟩
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((hq.tendsto 0).eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num)))
  simp only [squeezeLine_zero, dist_zero_right, Real.norm_eq_abs] at hsmall
  have hp : squeezeLine r 0 < squeezeLine r (ε / 2) :=
    strictMono_squeezeLine hr (by linarith)
  have hn : squeezeLine r (-(ε / 2)) < squeezeLine r 0 :=
    strictMono_squeezeLine hr (by linarith)
  rw [squeezeLine_zero] at hp hn
  have hps := abs_lt.1 (hsmall (y := ε / 2) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hns := abs_lt.1 (hsmall (y := -(ε / 2)) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hmono : Monotone Band.step := fun x y h => Real.smoothTransition.monotone (by linarith)
  have hhalf : Band.step 0 = 1 / 2 := Band.step_eq_half_iff.2 rfl
  have hsp : 1 / 2 < Band.step (ε / 2) := lt_of_le_of_ne
    (hhalf.symm.trans_le (hmono (show (0 : ℝ) ≤ ε / 2 by linarith)))
    fun h => by linarith [Band.step_eq_half_iff.1 h.symm]
  have hsn : Band.step (-(ε / 2)) < 1 / 2 := lt_of_le_of_ne
    ((hmono (show -(ε / 2) ≤ (0 : ℝ) by linarith)).trans_eq hhalf)
    fun h => by linarith [Band.step_eq_half_iff.1 h]
  have hsp1 : Band.step (ε / 2) ≤ 1 := Real.smoothTransition.le_one _
  have hsn0 : 0 ≤ Band.step (-(ε / 2)) := Real.smoothTransition.nonneg _
  have hend : K (squeezeLine r (-(ε / 2)) + 1) = 2 * π * Band.step (-(ε / 2)) + 2 * π * k := by
    rw [hKk, hnear]
  -- no value `π` or `3 π` strictly between two crossings
  have hno : ∀ z ∈ Icc (squeezeLine r (ε / 2)) (squeezeLine r (-(ε / 2)) + 1),
      ∀ n : ℤ, K z ≠ π + n * (2 * π) := fun z hz n hn' => by
    have he : dual hβ (a z) = Circle.exp π := by
      rw [← hKexp]; exact Circle.exp_eq_exp.2 ⟨n, hn'⟩
    obtain ⟨x, hx⟩ := hβ.dualMap_eq_exp_pi_iff.1 he
    obtain ⟨l, rfl⟩ := h1 z x (by rw [← hcore, hx])
    have u : ((0 : ℤ) : ℝ) < l := by push_cast; linarith [hz.1]
    have v : (l : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hz.2]
    have u' : 0 < l := Int.cast_lt.1 u
    have v' : l < 1 := Int.cast_lt.1 v
    omega
  have hle : squeezeLine r (ε / 2) ≤ squeezeLine r (-(ε / 2)) + 1 := by linarith
  rcases lt_or_gt_of_ne hk1 with h | h
  · have h' : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc' hle K.continuous.continuousOn
      (show π ∈ Icc (K (squeezeLine r (-(ε / 2)) + 1)) (K (squeezeLine r (ε / 2))) from
        ⟨by rw [hend]; nlinarith [Real.pi_pos], by rw [hnear]; nlinarith [Real.pi_pos]⟩)
    exact hno z hz 0 (by simpa using hz')
  · have h' : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hle K.continuous.continuousOn
      (show 3 * π ∈ Icc (K (squeezeLine r (ε / 2))) (K (squeezeLine r (-(ε / 2)) + 1)) from
        ⟨by rw [hnear]; nlinarith [Real.pi_pos], by rw [hend]; nlinarith [Real.pi_pos]⟩)
    exact hno z hz 1 (by push_cast; linarith)

variable {o : ManifoldOrientation (𝓡 2) F}

/-- Of two curves crossing once at parameter zero the twists along bands about them, each running
along the other curve, carry the first onto the second in the given directions. -/
theorem exists_orientedExchange (o : ManifoldOrientation (𝓡 2) F) {a b : SimpleClosedCurve (𝓡 2) F}
    (h0 : a 0 = b 0) (ht : a.IsTransverse b)
    (h1 : ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m) :
    ∃ (β β' : ℝ × ℝ → F) (hβ : IsAnnularBand (𝓡 2) β) (hβ' : IsAnnularBand (𝓡 2) β') (r : ℝ),
      0 < r ∧ (∀ x, β (x, 0) = b x) ∧ (∀ s, β (0, s) = a (squeezeLine r s)) ∧
      (∀ x, β' (x, 0) = a x) ∧ (∀ s, β' (0, s) = b (squeezeLine r s)) ∧
      ∃ (f : markedDiffeomorphismGroup o (∅ : Set F)) (u : ℝ → ℝ),
        MappingClassGroup.mk o ∅ f = (Band.twistClass o hβ' 1)⁻¹ * Band.twistClass o hβ 1 ∧
        Surjective u ∧ StrictMono u ∧ ∀ t, (f : F ≃ₜ F) (a t) = b (u t) := by
  obtain ⟨β, β', r, k, k', hr, hβ, -, hβb, hβa, hβ', -, hβ'a, hβ'b, hk, hk', heq⟩ :=
    exists_bands_twist_eq o isOpen_univ (subset_univ _) (subset_univ _) h0 ht h1
  obtain ⟨p, hp, -⟩ :=
    a.exists_map ((IsTwistGenerated.of_isotopy hk.isCompactlyIsotopicToId).comp (.twist 1 hβ))
  obtain ⟨q, hq, -⟩ :=
    b.exists_map ((IsTwistGenerated.of_isotopy hk'.isCompactlyIsotopicToId).comp (.twist 1 hβ'))
  obtain ⟨u, hu, hup⟩ := SimpleClosedCurve.exists_eq_reparam (γ := p) (δ := q) (by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hp, hq, range_comp, range_comp,
      image_comp, image_comp]
    exact heq.le)
  have hpu : ∀ t, k (Band.twist β 1 (a t)) = k' (Band.twist β' 1 (b (u t))) := fun t => by
    have h := congrFun hup t
    change q.toFun (u t) = p.toFun t at h
    rw [hp, hq] at h
    exact h.symm
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  -- the turns of the dual map of `β` along both curves
  have hA : HasTurns (fun t => dual hβ (a t)) 1 :=
    hasTurns_dual_of_fibre hβ hr hβb hβa fun s t h => (h1 s t h).1
  have hB : HasTurns (fun x => dual hβ (b x)) 0 :=
    hasTurns_zero fun x => hβ.dualMap_eq_exp_pi_iff.2 ⟨x, hβb x⟩
  have hj : HasTurns (fun t => dual hβ' (b t)) 1 :=
    hasTurns_dual_of_fibre hβ' hr hβ'a hβ'b fun s t h => (h1 t s h.symm).2
  obtain ⟨a₁, ha₁, -⟩ := a.exists_map (IsTwistGenerated.twist (I := 𝓡 2) 1 hβ)
  obtain ⟨b₁, hb₁, -⟩ := b.exists_map (IsTwistGenerated.twist (I := 𝓡 2) 1 hβ')
  have hleft := hasTurns_of_isotopy hk (dual hβ) a₁ (k := 1 + 0 * 1) (by
    simp only [ha₁, comp_apply]
    exact hasTurns_twist hβ (dual hβ) a (by simpa [hβb] using hB) hA hA)
  have hright := hasTurns_of_isotopy hk' (dual hβ) b₁ (k := 0 + 1 * 1) (by
    simp only [hb₁, comp_apply]
    exact hasTurns_twist hβ' (dual hβ) b (by simpa [hβ'a] using hA) hB hj)
  simp only [ha₁, hb₁, comp_apply] at hleft hright
  have hd1 := HasTurns.unique hleft
    (by simp only [hpu]; exact hright.comp hu.contDiff.continuous hd hud)
  obtain rfl : d = 1 := by simpa using hd1.symm
  have hmono : StrictMono u := (hu.contDiff.continuous.strictMono_of_inj hu.injective).resolve_right
    fun h => by
      have := h (show (0 : ℝ) < 0 + 1 by norm_num)
      rw [hud] at this
      push_cast at this
      linarith
  obtain ⟨κ, hκ, hκ1⟩ := exists_mk_eq_one_of_isIsotopicToIdIn o hk
  obtain ⟨κ', hκ', hκ'1⟩ := exists_mk_eq_one_of_isIsotopicToIdIn o hk'
  refine ⟨β, β', hβ, hβ', r, hr, hβb, hβa, hβ'a, hβ'b,
    (Band.twistDiffeo o hβ' 1)⁻¹ * κ'⁻¹ * κ * Band.twistDiffeo o hβ 1, u, ?_, fun w => ?_, hmono,
    fun t => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, hκ1, hκ'1, inv_one, mul_one, mul_one]
    rfl
  · obtain ⟨t, n, rfl⟩ := hu.exists_eq_add_int w
    refine ⟨t + n, ?_⟩
    obtain ⟨d, -, hd'⟩ := hu.apply_add_int
    have h := hud t
    have h' := hd' t 1
    push_cast at h h'
    obtain rfl : d = 1 := by exact_mod_cast (show (d : ℝ) = 1 by linarith)
    simpa using hd' t n
  · show (Band.twistDiffeo o hβ' 1 : F ≃ₜ F).symm
      ((κ' : F ≃ₜ F).symm ((κ : F ≃ₜ F) (Band.twist β 1 (a t)))) = b (u t)
    rw [hκ, hpu, ← hκ', Homeomorph.symm_apply_apply]
    exact (Band.twistDiffeo o hβ' 1 : F ≃ₜ F).symm_apply_apply (b (u t))

/-- Of two curves crossing once the exchanges for the two directions of the first differ by a
class reversing it, made of the twists along the bands of both. -/
theorem exists_reversing_bands (o : ManifoldOrientation (𝓡 2) F) {a b : SimpleClosedCurve (𝓡 2) F}
    (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) :
    ∃ (a' a'' b' : SimpleClosedCurve (𝓡 2) F) (β₁ β₁' β₂ β₂' : ℝ × ℝ → F)
      (hβ₁ : IsAnnularBand (𝓡 2) β₁) (hβ₁' : IsAnnularBand (𝓡 2) β₁')
      (hβ₂ : IsAnnularBand (𝓡 2) β₂) (hβ₂' : IsAnnularBand (𝓡 2) β₂') (r₁ r₂ : ℝ),
      0 < r₁ ∧ 0 < r₂ ∧ a'.range = a.range ∧ b'.range = b.range ∧ (∀ t, a'' t = a' (-t)) ∧
      ((∀ x, β₁ (x, 0) = b' x) ∧ (∀ s, β₁ (0, s) = a' (squeezeLine r₁ s)) ∧
        (∀ x, β₁' (x, 0) = a' x) ∧ ∀ s, β₁' (0, s) = b' (squeezeLine r₁ s)) ∧
      ((∀ x, β₂ (x, 0) = b' x) ∧ (∀ s, β₂ (0, s) = a'' (squeezeLine r₂ s)) ∧
        (∀ x, β₂' (x, 0) = a'' x) ∧ ∀ s, β₂' (0, s) = b' (squeezeLine r₂ s)) ∧
      ∃ (r : markedDiffeomorphismGroup o (∅ : Set F)) (v : ℝ → ℝ),
        MappingClassGroup.mk o ∅ r = ((Band.twistClass o hβ₁' 1)⁻¹ * Band.twistClass o hβ₁ 1)⁻¹ *
          ((Band.twistClass o hβ₂' 1)⁻¹ * Band.twistClass o hβ₂ 1) ∧
        StrictAnti v ∧ ∀ t, (r : F ≃ₜ F) (a t) = a (v t) := by
  -- both curves shifted to cross at parameter zero
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a.range ∩ b.range := by rw [hp]; exact mem_singleton p
  obtain ⟨a', ha', hra, -⟩ := a.exists_shift s₀
  obtain ⟨b', hb', hrb, -⟩ := b.exists_shift t₀
  have hneg := SimpleClosedCurve.isParameterChange_neg
  set a'' := a'.reparam _ hneg
  have ha'' : ∀ t, a'' t = a' (-t) := fun t => rfl
  have hra' : a''.range = a'.range := a'.range_reparam hneg
  have hzero : a' 0 = b' 0 := by rw [ha', hb', zero_add, zero_add, hs₀, ht₀]
  have hone : ∀ s t, a' s = b' t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := fun s t h => by
    have hmem : a' s ∈ a.range ∩ b.range := ⟨hra ▸ ⟨s, rfl⟩, hrb ▸ ⟨t, h.symm⟩⟩
    rw [hp, mem_singleton_iff] at hmem
    obtain ⟨m, hm⟩ := a.injective_mod s₀ (s + s₀) (by rw [hs₀, ← ha', hmem])
    obtain ⟨n, hn⟩ := b.injective_mod t₀ (t + t₀) (by rw [ht₀, ← hb', ← h, hmem])
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩
  obtain ⟨β₁, β₁', hβ₁, hβ₁', r₁, hr₁, e1, e2, e3, e4, f, u, hf, hfs, hu, hfu⟩ :=
    exists_orientedExchange o hzero (SimpleClosedCurve.IsTransverse.of_range_eq ht hra hrb) hone
  obtain ⟨β₂, β₂', hβ₂, hβ₂', r₂, hr₂, d1, d2, d3, d4, f', u', hf', hfs', hu', hfu'⟩ :=
    exists_orientedExchange o (a := a'') (b := b') (by rw [ha'', neg_zero, hzero])
    (SimpleClosedCurve.IsTransverse.of_range_eq ht (hra'.trans hra) hrb)
    (fun s t h => by
      obtain ⟨⟨m, hm⟩, hn⟩ := hone (-s) t ((ha'' s).symm.trans h)
      exact ⟨⟨-m, by push_cast; linarith⟩, hn⟩)
  -- the composite carries the curve onto itself
  set r := f⁻¹ * f'
  have hrf : ∀ x, (f : F ≃ₜ F) ((r : F ≃ₜ F) x) = (f' : F ≃ₜ F) x := fun x =>
    (f : F ≃ₜ F).apply_symm_apply _
  have huc := hu.monotone.continuous_of_surjective hfs
  have huc' := hu'.monotone.continuous_of_surjective hfs'
  have hrange : ((r : F ≃ₜ F) '' a'.range) ⊆ a'.range := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hfs (u' (-t))
    refine ⟨y, (f : F ≃ₜ F).injective ?_⟩
    rw [hrf, hfu, hy, ← hfu', ha'', neg_neg]
  obtain ⟨v, hv, hva⟩ := SimpleClosedCurve.exists_eq_reparam
    (γ := a'.mapDiffeomorph (toDiffeomorph r)) (δ := a')
    (by rw [a'.range_mapDiffeomorph, coe_toDiffeomorph]; exact hrange)
  have hrv : ∀ t, (r : F ≃ₜ F) (a' t) = a' (v t) := fun t => (congrFun hva t).symm
  -- it cannot keep the direction
  have hanti : StrictAnti v :=
    (hv.contDiff.continuous.strictMono_of_inj hv.injective).resolve_left fun hmono => by
      have hint : ∀ t ∈ (univ : Set ℝ), ∃ m : ℤ, u' (-t) = u (v t) + m := fun t _ => by
        refine b'.injective_mod _ _ ?_
        show b' (u (v t)) = b' (u' (-t))
        rw [← hfu, ← hrv, hrf, ← hfu', ha'', neg_neg]
      have h := eq_add_of_exists_int isPreconnected_univ
        (huc'.comp continuous_neg).continuousOn (huc.comp hv.contDiff.continuous).continuousOn hint
        (mem_univ (0 : ℝ)) (mem_univ 1)
      simp only [comp_apply, neg_zero] at h
      linarith [hu' (show (-1 : ℝ) < 0 by norm_num), hu (hmono (show (0 : ℝ) < 1 by norm_num))]
  refine ⟨a', a'', b', β₁, β₁', β₂, β₂', hβ₁, hβ₁', hβ₂, hβ₂', r₁, r₂, hr₁, hr₂, hra, hrb, ha'',
    ⟨e1, e2, e3, e4⟩, ⟨d1, d2, d3, d4⟩, r, fun t => v (t - s₀) + s₀,
    by rw [map_mul, map_inv, hf, hf'], fun x y h => by simpa using hanti (sub_lt_sub_right h s₀),
    fun t => ?_⟩
  have h := hrv (t - s₀)
  rw [ha', ha', sub_add_cancel] at h
  exact h

/-- The twists about two curves crossing once give a class which reverses the first. -/
theorem exists_reversing (H : Subgroup (MappingClassGroup o (∅ : Set F)))
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1)
    (hH : ∀ (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation o e →
      range (fun x => e (x, 0)) = a.range ∨ range (fun x => e (x, 0)) = b.range →
        Band.twistClass o he 1 ∈ H) :
    ∃ (r : markedDiffeomorphismGroup o (∅ : Set F)) (v : ℝ → ℝ),
      MappingClassGroup.mk o ∅ r ∈ H ∧ StrictAnti v ∧ ∀ t, (r : F ≃ₜ F) (a t) = a (v t) := by
  obtain ⟨a', a'', b', β₁, β₁', β₂, β₂', hβ₁, hβ₁', hβ₂, hβ₂', r₁, r₂, -, -, hra, hrb, ha'',
    ⟨e1, -, e3, -⟩, ⟨d1, -, d3, -⟩, r, v, hr, hv, hrv⟩ := exists_reversing_bands o ht h1
  have hA : ∀ (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e),
      range (fun x => e (x, 0)) = a.range → Band.twistClass o he 1 ∈ H := fun e he =>
    twistClass_mem_of_positive H (fun e he hp hC => hH e he hp (.inl hC)) he
  have hB : ∀ (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e),
      range (fun x => e (x, 0)) = b.range → Band.twistClass o he 1 ∈ H := fun e he =>
    twistClass_mem_of_positive H (fun e he hp hC => hH e he hp (.inr hC)) he
  have ha''r : a''.range = a'.range := by
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨-t, (ha'' t).symm.trans ht⟩,
      fun ⟨t, ht⟩ => ⟨-t, (ha'' _).trans (by rw [neg_neg, ht])⟩⟩
  refine ⟨r, v, hr ▸ mul_mem (inv_mem ?_) ?_, hv, hrv⟩
  · exact mul_mem (inv_mem (hA _ hβ₁' ((congrArg range (funext e3)).trans hra)))
      (hB _ hβ₁ ((congrArg range (funext e1)).trans hrb))
  · exact mul_mem (inv_mem (hA _ hβ₂' ((congrArg range (funext d3)).trans (ha''r.trans hra))))
      (hB _ hβ₂ ((congrArg range (funext d1)).trans hrb))

end Surface.Transitivity

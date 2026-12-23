/-
Half-cylinders near the cylinder over a closed orbit are ends of curves.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HalfCylinder
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartOrbit
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Half-cylinders in fibred charts

A holomorphic half-cylinder in a fibred chart is an end of a holomorphic map of the punctured disc,
at a cover of the closed orbit.

## Main result

* `EmbeddedContact.Ends.IsFibredChart.exists_isEnd`
-/

open Complex Filter Topology Function Metric Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M} {u : ℝ × ℝ → ℝ × ℝ × ℂ}
  {d : ℕ} {s₀ : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map that is holomorphic near each point is holomorphic. -/
theorem isHolomorphicMap_of_forall {U : Set ℂ} {φ : ℂ → ℝ × M}
    (h : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∃ φ', IsHolomorphicMap X V φ' ∧ EqOn φ φ' V) :
    IsHolomorphicMap X U φ := by
  refine ⟨fun z hz => ?_, fun z hz v => ?_⟩
  · obtain ⟨V, hV, φ', h1, h2⟩ := h z hz
    have h3 := (h1.1.contMDiffAt hV).congr_of_eventuallyEq (h2.eventuallyEq_of_mem hV)
    exact h3.contMDiffWithinAt
  · obtain ⟨V, hV, φ', h1, h2⟩ := h z hz
    have h3 := h2.eventuallyEq_of_mem hV
    have h4 (v : ℂ) : curveDeriv (planeMap ∅ φ) z v = curveDeriv (planeMap ∅ φ') z v :=
      Prod.ext (DFunLike.congr_fun (h3.fun_comp Prod.fst).mfderiv_eq v)
        (DFunLike.congr_fun (h3.fun_comp Prod.snd).mfderiv_eq v)
    rw [h4, h4, h2 (mem_of_mem_nhds hV)]
    exact h1.2 z (mem_of_mem_nhds hV) v

namespace Ends

theorem IsFibredChart.map_add_int (hΦ : IsFibredChart α X σ C K Φ) (p : ℝ × ℝ × ℂ) (k : ℤ) :
    Φ (p + (0, (k : ℝ), 0)) = Φ p := by
  have h1 : Function.Periodic Φ (0, 1, 0) := hΦ.map_add_one
  simpa using h1.zsmul k p

/-- **Half-cylinders** in a fibred chart as holomorphic maps of the punctured disc. -/
theorem IsFibredChart.exists_isHolomorphicMap (hΦ : IsFibredChart α X σ C K Φ) (hd : 0 < d)
    (hu : IsHalfCylinder (pulledBack d K) s₀ u) (h1 : ∀ z : ℝ × ℝ, s₀ < z.1 → ‖(u z).2.2‖ < 1) :
    ∃ ψ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1 \ {0}) ψ ∧ ∀ s t : ℝ, 0 < s →
      ψ (Complex.exp (-(2 * Real.pi * (s + t * I)))) = Φ (stretch d (u (s + s₀, t))) := by
  let ψ (ζ : ℂ) : ℝ × M := Φ (stretch d
    (u (-(Complex.log ζ).re / (2 * Real.pi) + s₀, -(Complex.log ζ).im / (2 * Real.pi))))
  have hπ := Real.two_pi_pos.ne'
  have h2 (s t : ℝ) (hs : 0 < s) :
      ψ (Complex.exp (-(2 * Real.pi * (s + t * I)))) = Φ (stretch d (u (s + s₀, t))) := by
    obtain ⟨k, hk⟩ := Complex.log_exp_exists (-(2 * Real.pi * (s + t * I)))
    have h3 :
        -(Complex.log (Complex.exp (-(2 * Real.pi * (s + t * I))))).re / (2 * Real.pi) = s := by
      rw [hk]
      simp
    have h4 : -(Complex.log (Complex.exp (-(2 * Real.pi * (s + t * I))))).im / (2 * Real.pi) =
        t - k := by
      rw [hk]
      simp
      field_simp
      exact neg_add_eq_sub _ _
    have h5 : ((s + s₀, t - k) : ℝ × ℝ) = (s + s₀, t) + (0, ((-k : ℤ) : ℝ)) := by
      ext <;> simp [sub_eq_add_neg]
    simp only [ψ]
    rw [h3, h4, h5, hu.map_add_int _ _ (by simpa using hs), map_add]
    have h6 : stretch d ((0, ((-k : ℤ) : ℝ), 0) : ℝ × ℝ × ℂ) = (0, ((d * -k : ℤ) : ℝ), 0) := by
      simp [stretch_apply]
    rw [h6, hΦ.map_add_int]
  refine ⟨ψ, isHolomorphicMap_of_forall fun ζ₀ hζ₀ => ?_, h2⟩
  obtain ⟨s, t, hs, hst⟩ := exists_exp_eq hζ₀
  have h0 : ζ₀ ≠ 0 := hζ₀.2
  let w (ζ : ℂ) : ℂ := s + t * I - Complex.log (ζ / ζ₀) / (2 * Real.pi)
  have hw {ζ : ℂ} (h : ζ / ζ₀ ∈ slitPlane) : DifferentiableAt ℂ w ζ :=
    (differentiableAt_const _).sub (((differentiableAt_id.div_const ζ₀).clog h).div_const _)
  have h3 : ζ₀ / ζ₀ ∈ slitPlane := by simp [h0]
  have h4 : ∀ᶠ ζ in 𝓝 ζ₀, ζ / ζ₀ ∈ slitPlane ∧ 0 < (w ζ).re := by
    refine ((continuousAt_id.div_const ζ₀).eventually (isOpen_slitPlane.mem_nhds h3)).and ?_
    refine (Complex.continuous_re.continuousAt.comp (hw h3).continuousAt).eventually_const_lt ?_
    simpa [w, h0] using hs
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have h6 (ζ : ℂ) (hζ : ζ ∈ ball ζ₀ ε) : ζ ≠ 0 := by
    rintro rfl
    simpa using (h5 0 hζ).1
  have h7 (ζ : ℂ) (hζ : ζ ∈ ball ζ₀ ε) :
      Complex.exp (-(2 * Real.pi * ((w ζ).re + (w ζ).im * I))) = ζ := by
    rw [Complex.re_add_im, show -(2 * Real.pi * w ζ) =
      -(2 * Real.pi * (s + t * I)) + Complex.log (ζ / ζ₀) by simp only [w]; field_simp; ring,
      Complex.exp_add, hst, Complex.exp_log (div_ne_zero (h6 ζ hζ) h0), mul_div_cancel₀ _ h0]
  obtain ⟨h8, h9⟩ := hu.comp_holomorphic hΦ.toIsTubeStructure hd isOpen_ball
    (w := fun ζ => w ζ + s₀) (fun ζ hζ => ((hw (h5 ζ hζ).1).add_const _).differentiableWithinAt)
    (fun ζ hζ => by simpa using (h5 ζ hζ).2) fun ζ => rfl
  refine ⟨ball ζ₀ ε, ball_mem_nhds _ hε, _, hΦ.isHolomorphicMap isOpen_ball h8 (fun ζ hζ => ?_) h9,
    fun ζ hζ => ?_⟩
  · exact h1 _ (by simpa using (h5 ζ hζ).2)
  · conv_lhs => rw [← h7 ζ hζ]
    rw [h2 _ _ (h5 ζ hζ).2]
    simp

/-- **Half-cylinders** in a fibred chart are ends at covers of the orbit. -/
theorem IsFibredChart.exists_isEnd (hΦ : IsFibredChart α X σ C K Φ) (hd : 0 < d)
    (hu : IsHalfCylinder (pulledBack d K) s₀ u)
    (h1 : Tendsto (fun z => (u z).1) (comap Prod.fst atTop) atTop) (s₁ : ℝ) :
    ∃ s₂, s₀ < s₂ ∧ s₁ < s₂ ∧ ∃ ψ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1 \ {0}) ψ ∧
      (planeMap {0} ψ).IsEnd α (0 : ℂ) σ C d ∧ ∀ s t : ℝ, 0 < s →
        ψ (Complex.exp (-(2 * Real.pi * (s + t * I)))) = Φ (stretch d (u (s + s₂, t))) := by
  have h2 : ∀ᶠ z in comap Prod.fst atTop, ‖(u z).2.2‖ < 1 := by
    have h3 := (continuous_snd.norm.tendsto _).comp hu.tendsto
    exact h3.eventually_lt_const (by simp)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.1 h2)
  have h3 := lt_add_one (max (max s₀ s₁) S)
  refine ⟨max (max s₀ s₁) S + 1, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h3,
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h3, ?_⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = max (max s₀ s₁) S + 1 := ⟨_, rfl⟩
  rw [← hs₂] at h3 ⊢
  have h4 (z : ℝ × ℝ) (hz : s₂ < z.1) : ‖(u z).2.2‖ < 1 :=
    hS z.1 ((le_max_right _ _).trans (h3.trans hz).le) z rfl
  obtain ⟨ψ, hψ, hψu⟩ := hΦ.exists_isHolomorphicMap hd
    (hu.mono (((le_max_left _ _).trans (le_max_left _ _)).trans h3.le)) h4
  refine ⟨ψ, hψ, ⟨hd, ?_⟩, hψu⟩
  have h5 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
      ψ ((planeMap {0} ψ).endPoint (0 : ℂ) σ (r, t)) =
        Φ (stretch d (u (-Real.log r / (2 * Real.pi) + s₂, (σ : ℤ) * t))) := by
    rw [← hψu _ _ (div_pos (neg_pos.2 (Real.log_neg hr.1 hr.2)) Real.two_pi_pos)]
    refine congrArg ψ (Eq.trans (b := r * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * I))
      (zero_add _) ?_)
    nth_rewrite 1 [← Real.exp_log hr.1]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    have := Real.pi_ne_zero
    field_simp
    ring
  have h6 : Tendsto (fun q : ℝ × ℝ => ((-Real.log q.1 / (2 * Real.pi) + s₂, (σ : ℤ) * q.2) : ℝ × ℝ))
      (𝓝[>] (0 : ℝ) ×ˢ ⊤) (comap Prod.fst atTop) := by
    refine tendsto_comap_iff.2 (tendsto_atTop_add_const_right _ _ ?_)
    exact ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const
      Real.two_pi_pos).comp tendsto_fst
  obtain ⟨γ, T, hγ, hC, h7, h8⟩ := hΦ.exists_isReebOrbit
  refine ⟨γ, T, 0, hγ, hC, ?_, fun W hW => ?_⟩
  · obtain ⟨T', hT', B, hB⟩ := hΦ.exists_abs_sub_le
    have h9 := tendsto_atTop_add_const_right _ (-B) ((((h1.comp h6).const_mul_atTop
      (Nat.cast_pos.2 hd : (0 : ℝ) < d))).const_mul_atTop hT')
    refine tendsto_atTop_mono' _ ?_ h9
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT one_pos) univ_mem] with q hq
    have h10 : 0 < -Real.log q.1 / (2 * Real.pi) :=
      div_pos (neg_pos.2 (Real.log_neg hq.1.1 hq.1.2)) Real.two_pi_pos
    let z : ℝ × ℝ := (-Real.log q.1 / (2 * Real.pi) + s₂, (σ : ℤ) * q.2)
    have h11 := (abs_le.1 (hB (d * (u z).1) (d * (u z).2.1) _ (h4 z (lt_add_of_pos_left _ h10)))).1
    refine (le_sub_iff_add_le'.1 h11).trans_eq ?_
    exact congrArg (fun p : ℝ × M => ((σ : ℤ) : ℝ) * p.1) (h5 hq.1 q.2).symm
  · let g (p : ℝ × ℂ) : M := (Φ (0, p)).2
    have hg : Continuous g := hΦ.contMDiff.continuous.snd.comp (by fun_prop)
    have hg1 (z : ℂ) : Function.Periodic (fun t => g (t, z)) 1 := fun t => by
      simpa using congrArg Prod.snd (hΦ.map_add_one (0, t, z))
    have hg2 (p : ℝ × ℝ × ℂ) : (Φ p).2 = g p.2 := by
      have h9 := congrArg Prod.snd (h8 p.1 (0, p.2))
      simpa [raise, Prod.mk_zero_zero] using h9
    have h9 : ∀ᶠ e in 𝓝 (0 : ℝ × ℂ), ∀ t ∈ Icc (0 : ℝ) 1, (g (t + e.1, e.2), g (t, 0)) ∈ W := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have h10 : Continuous fun z : (ℝ × ℂ) × ℝ => (g (z.2 + z.1.1, z.1.2), g (z.2, 0)) := by
        fun_prop
      refine h10.continuousAt (mem_nhdsSet_iff_forall.1 hW _ ?_)
      simp
    have h10 : Tendsto (fun p : ℝ × ℂ => (d * p.1, p.2)) (𝓝 0) (𝓝 0) := by
      simpa [Prod.mk_zero_zero] using
        (by fun_prop : Continuous fun p : ℝ × ℂ => (d * p.1, p.2)).tendsto 0
    have h11 := (h10.comp (hu.tendsto.comp h6)).eventually h9
    rw [← principal_univ, eventually_prod_principal_iff] at h11
    filter_upwards [h11, Ioo_mem_nhdsGT one_pos] with r h11 hr t
    have h12 : Function.Periodic (fun t (e : ℝ × ℂ) => g (t + e.1, e.2)) 1 := fun t => by
      funext e
      simpa [add_right_comm] using hg1 e.2 (t + e.1)
    obtain ⟨t', ht', h13⟩ := h12.exists_mem_Ico₀ one_pos ((σ : ℤ) * (d * t))
    have h14 := h11 t (mem_univ _) t' (Ico_subset_Icc_self ht')
    have h15 (e : ℝ × ℂ) : g (t' + e.1, e.2) = g ((σ : ℤ) * (d * t) + e.1, e.2) :=
      (congrFun h13 e).symm
    have h16 := h15 0
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at h16
    rw [h15, h16] at h14
    have h17 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    have h18 : g ((σ : ℤ) * (d * t), 0) = γ (0 + d * T * t) := by
      refine (congrArg Prod.snd (h7 0 _)).trans (congrArg γ ?_)
      linear_combination (T * d * t) * h17
    have h19 : ((planeMap {0} ψ).map ((planeMap {0} ψ).endPoint (0 : ℂ) σ (r, t))).2 = g _ :=
      (congrArg Prod.snd (h5 hr t)).trans (hg2 _)
    rw [h19, ← h18]
    convert h14 using 3
    refine Prod.ext ?_ rfl
    simp only [stretch_apply, Function.comp_apply]
    ring

end Ends

end EmbeddedContact

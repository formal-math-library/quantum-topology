/-
Regular paths near a fold event.
-/
import Canon.Lemmas.Reidemeister.EventSlide
import Canon.Lemmas.Reidemeister.CyclicPolygon
import Canon.Lemmas.Reidemeister.RegularStability
import Canon.Lemmas.Reidemeister.VertexIncidence
import Mathlib.Topology.Compactness.Compact

/-!
# Regular paths near a fold event

Near a fold event a configuration is regular as soon as the end of the folded edge is off the
line of the edge before it.  The side of that vertex depends affinely on it, so two configurations
with the same side are joined by a path on which the side is interpolated.

## Main results

* `LowDimensionalTopology.Tower.exists_regular_path_of_fold`.
-/

open Set Filter Topology Reidemeister Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- **Configurations on one side of a fold event are joined by regular ones.** -/
theorem exists_regular_path_of_fold [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {g : Fin k × ZMod m} (hm : 4 ≤ m)
    (hev : IsVertexEvent shadowL (cyclicNext (Fin k) m) v (cyclicNext (Fin k) m g) g) :
    ∃ δ > 0, ∀ w w' : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
      (∀ a, ‖w a - v a‖ < δ) → (∀ a, ‖w' a - v a‖ < δ) →
      0 < lineSide shadowL (cyclicNext (Fin k) m) w g
            (cyclicNext (Fin k) m (cyclicNext (Fin k) m g)) *
          lineSide shadowL (cyclicNext (Fin k) m) w' g
            (cyclicNext (Fin k) m (cyclicNext (Fin k) m g)) →
      ∃ γ : ℝ → Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
        (∀ a, ContinuousOn (fun τ => γ τ a) (Icc 0 1)) ∧ γ 0 = w ∧ γ 1 = w' ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded (cyclicNext (Fin k) m) (γ τ) ∧
          Regular (cyclicNext (Fin k) m) (γ τ) := by
  classical
  set next := cyclicNext (Fin k) m
  have hinj : Function.Injective next := cyclicNext_injective _ _
  set c := next (next g) with hc
  obtain ⟨s₀, hs₀, hms⟩ := hev.exists_param hinj
  have h3 : g ≠ next (next (next g)) := fun h => by
    have h3 : ((3 : ℕ) : ZMod m) = 0 := by
      have h2 : g.2 = g.2 + 1 + 1 + 1 := congrArg Prod.snd h
      push_cast
      linear_combination -h2
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 m).1 h3)
    omega
  have hρ := hev.lineSide_ne_zero_out hinj h3
  have hst : ∀ a b, ¬ FoldExc next g a b → PairStable shadowL next v a b := fun a b hE =>
    hev.pairStable hinj fun hx => hE (by
      rcases hx with hx | hx | hx | hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx)))
  obtain ⟨hge, hge', -⟩ := ne_of_fold hs₀ hms hρ
  have hcg : g ≠ c := hge'
  have hcn : next g ≠ c := fun e => hev.next_ne (next g) e.symm
  -- good configurations
  have hgood : ∀ᶠ x in 𝓝 v, IsEmbedded next x ∧
      (lineSide shadowL next x g c ≠ 0 → Regular next x) := by
    have E := eventually_foldNear (z := heightL) (v := fun x => x) (x₀ := v)
      (fun a => (continuous_apply a).continuousAt)
      (fun _ _ => eq_of_shadowL_eq_of_heightL_eq) hev.emb hs₀ hms hρ hst
    filter_upwards [E, (isOpen_setOf_isEmbedded hinj).mem_nhds hev.emb] with x hx he
    exact ⟨he, fun hσ => regular_iff_projRegular.2 (hx.projRegular hs₀ hms hρ hst
      (fun a b d hb hd hbd heq => hev.of_xParam_eq hinj hb hd hbd heq) hσ)⟩
  -- the direction in which the side is adjusted
  set d := pdir shadowL next v g
  set n : EuclideanSpace ℝ (Fin 3) := !₂[-(d 1), d 0, 0]
  have hn : planeDet d (shadowL n) ≠ 0 := by
    have hd : d ≠ 0 := hev.pdir_ne_zero g
    have e : planeDet d (shadowL n) = d 0 ^ 2 + d 1 ^ 2 := by simp [planeDet, n]; ring
    rw [e]
    intro h0
    refine hd ?_
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  let lin : (Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) →
      (Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) → ℝ →
      Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) := fun w w' τ => (1 - τ) • w + τ • w'
  let S : (Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => lineSide shadowL next x g c
  let D : (Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) → ℝ := fun x =>
    planeDet (pdir shadowL next x g) (shadowL n)
  let Φ : ((Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) ×
      (Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))) × ℝ →
      Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) := fun q =>
    lin q.1.1 q.1.2 q.2 + Pi.single c ((((1 - q.2) * S q.1.1 + q.2 * S q.1.2 -
      S (lin q.1.1 q.1.2 q.2)) / D (lin q.1.1 q.1.2 q.2)) • n)
  have hside : ∀ x a, S (x + Pi.single c (a • n)) = S x + a * D x := fun x a => by
    simp only [S, D, lineSide, pdir, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hcg,
      Pi.single_eq_of_ne hcn, add_zero, map_add, map_smul, ← planeDet_smul_right,
      ← planeDet_add_right]
    congr 1
    abel
  have hScont : Continuous S := continuous_iff_continuousAt.2 fun x =>
    continuousAt_lineSide (fun a => (continuous_apply a).continuousAt) g c
  have hDcont : Continuous D := by
    simp only [D, pdir, planeDet]
    fun_prop
  have hlin : Continuous fun q : ((Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) ×
      (Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))) × ℝ => lin q.1.1 q.1.2 q.2 := by
    simp only [lin]
    fun_prop
  have hlinv : ∀ τ, lin v v τ = v := fun τ => by
    simp only [lin, ← add_smul, sub_add_cancel, one_smul]
  have hΦ : ∀ τ, ContinuousAt Φ ((v, v), τ) := fun τ => by
    refine hlin.continuousAt.add (ContinuousAt.comp
      (continuous_single (A := fun _ => EuclideanSpace ℝ (Fin 3)) c).continuousAt
      ((ContinuousAt.div ?_ (hDcont.comp hlin).continuousAt ?_).smul continuousAt_const))
    · exact (((continuous_const.sub continuous_snd).mul
        (hScont.comp (continuous_fst.comp continuous_fst))).add (continuous_snd.mul
          (hScont.comp (continuous_snd.comp continuous_fst)))).sub
          (hScont.comp hlin) |>.continuousAt
    · show D (lin v v τ) ≠ 0
      rw [hlinv]
      exact hn
  have hΦv : ∀ τ, Φ ((v, v), τ) = v := fun τ => by
    simp only [Φ, hlinv]
    ring_nf
    simp
  -- one neighbourhood for all times
  have hall : ∀ᶠ q in 𝓝 (v, v), ∀ τ ∈ Icc (0 : ℝ) 1,
      (IsEmbedded next (Φ (q, τ)) ∧ (S (Φ (q, τ)) ≠ 0 → Regular next (Φ (q, τ)))) ∧
        D (lin q.1 q.2 τ) ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    refine Eventually.and ((hΦ τ).eventually
      (p := fun x => IsEmbedded next x ∧ (S x ≠ 0 → Regular next x)) ?_)
      ((hDcont.comp hlin).continuousAt.eventually_ne (y := (0 : ℝ)) ?_)
    · rw [hΦv]
      exact hgood
    · show D (lin v v τ) ≠ 0
      rw [hlinv]
      exact hn
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨δ, hδ, fun w w' hw hw' hsign => ⟨fun τ => Φ ((w, w'), τ), ?_, ?_, ?_, ?_⟩⟩
  all_goals
    have hq : dist (w, w') (v, v) < δ := by
      rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
      exact ⟨fun a => by simpa [dist_eq_norm] using hw a,
        fun a => by simpa [dist_eq_norm] using hw' a⟩
    have hgoodq := hball hq
  · have hc' : ContinuousOn (fun τ => Φ ((w, w'), τ)) (Icc 0 1) := by
      refine ContinuousOn.add (Continuous.continuousOn (by simp only [lin]; fun_prop)) ?_
      refine Continuous.comp_continuousOn
        (continuous_single (A := fun _ => EuclideanSpace ℝ (Fin 3)) c)
        ((ContinuousOn.div ?_ ?_ fun τ hτ => (hgoodq τ hτ).2).smul continuousOn_const)
      · have := hScont.comp (hlin.comp (Continuous.prodMk (continuous_const (y := (w, w')))
          continuous_id))
        exact ((((continuous_const (y := (1 : ℝ))).sub continuous_id).mul
          (continuous_const (y := S w))).add
          (continuous_id.mul (continuous_const (y := S w')))).sub this |>.continuousOn
      · exact (hDcont.comp (hlin.comp (Continuous.prodMk (continuous_const (y := (w, w')))
          continuous_id))).continuousOn
    exact fun a => (continuous_apply a).comp_continuousOn hc'
  · simp [Φ, lin]
  · simp [Φ, lin]
  · intro τ hτ
    obtain ⟨⟨he, hr⟩, hD⟩ := hgoodq τ hτ
    refine ⟨he, hr ?_⟩
    show S (Φ ((w, w'), τ)) ≠ 0
    simp only [Φ]
    rw [hside, div_mul_cancel₀ _ hD, add_sub_cancel]
    obtain ⟨h0, h1⟩ := hτ
    rcases mul_pos_iff.1 hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ne_of_gt ?_
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · simpa using ha
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos h0' hb)
    · refine ne_of_lt ?_
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · simpa using ha
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) ha.le)
          (mul_neg_of_pos_of_neg h0' hb)

end LowDimensionalTopology.Tower

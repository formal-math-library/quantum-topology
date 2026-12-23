/-
The fibre product of a flat projection and a periodic map of the plane is simply connected.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Step
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreRing
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FlatTube
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PlugMap

/-!
# The fibre product is simply connected

## Main results

* `KirbySiebenmann.IsPlug.simplyConnectedSpace`: the fibre product with a map that has a plug at
  each lattice point.
* `KirbySiebenmann.IsFlatProjection.simplyConnectedSpace_fibreProduct`: the fibre product with
  `plugMap`.
-/

open Set Filter Topology

namespace KirbySiebenmann

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
  {r : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)} {a b s q ε R : ℝ}

/-- **The fibre product is simply connected.** -/
theorem IsPlug.simplyConnectedSpace (hφ : IsPlug φ r a b s q ε) (h : ∀ z, f (1, z) = z)
    (hf : Continuous f) (hM : ∀ u, ‖f u‖ < s * a ↔ ‖u.2‖ < s * a)
    (hR : ∀ u, R ≤ ‖f u‖ ∨ R ≤ ‖u.2‖ → f u = u.2) (hRM : R < s * a)
    [PathConnectedSpace {x | f x = 0}]
    (e : {x | f x = 0} × Metric.ball (0 : Fin 2 → ℝ) ε ≃ₜ {x | ‖f x‖ < ε})
    (he : ∀ p, f (e p) = p.2) (hq : 0 ≤ q) (hqε : q < ε) (hε : ε ≤ s * a) :
    SimplyConnectedSpace
      {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2} := by
  have hrank : 1 < Module.rank ℝ (Fin 2 → ℝ) := by simp
  obtain ⟨δ, hδ, hδ'⟩ := exists_forall_ring (isOpen_lt continuous_const hφ.continuous.norm) hφ.pos
    fun t ht => by
      rw [mem_ofPred_eq, hφ.eq_smul t ht.le, norm_smul, Real.norm_of_nonneg hφ.scale_pos.le, ht]
      exact hRM
  obtain ⟨c, hc, hc'⟩ := hφ.exists_outer
  -- the four kinds of pieces
  let I : Fin 3 → Set ℝ := ![Iio a, Ioo (a - δ) (a + δ), Ioo a b]
  let C : Option (Fin 3 × (Fin 2 → ℤ)) → Set (Fin 2 → ℝ) := fun i =>
    i.elim {t | ∃ i, c < |t i - round (t i)|} fun x => {t | ‖t - fun i => (x.2 i : ℝ)‖ ∈ I x.1}
  have hlarge : ∀ v : Fin 2 → ℤ, ∀ t ∈ C (some (1, v)), R ≤ ‖φ t‖ := fun v t ht => by
    rw [← hφ.sub_intCast t v]
    exact (hδ' _ ht).le
  have hring := hφ.loopsDieOver_ring hf h hM e he hq hqε hε
  have hC : ∀ i, LoopsDieOver (toPlane f φ) (C i) := by
    rintro (_ | ⟨k, v⟩)
    · have h1 : round ((c + b) / 2) = 0 := round_eq_of_abs_sub_lt <| by
        rw [Int.cast_zero, sub_zero, abs_lt]
        constructor <;> linarith [hc.1, hc.2, hφ.pos, hφ.lt_half]
      have h2 : |(c + b) / 2| = (c + b) / 2 := abs_of_pos (by linarith [hc.1, hc.2, hφ.pos])
      refine loopsDieOver_of_lt h hφ.continuous e he (isPathConnected_outer (hc.2.trans hφ.lt_half))
        hc' (hring 0) ⟨fun _ => (c + b) / 2, ⟨0, ?_⟩, ?_⟩
      · rw [h1, Int.cast_zero, sub_zero, h2]
        linarith [hc.2]
      · simp only [Pi.zero_apply, Int.cast_zero, mem_ofPred_eq]
        rw [show ((fun _ => (c + b) / 2) - fun _ => 0 : Fin 2 → ℝ) = fun _ => (c + b) / 2 by
          ext; simp, pi_norm_const, Real.norm_eq_abs, h2]
        constructor <;> linarith [hc.1, hc.2]
    · fin_cases k
      · exact hφ.loopsDieOver_disc hf hM v
      · exact loopsDieOver_of_le h hφ.continuous hR
          (isPathConnected_ring hrank (sub_nonneg.2 hδ.2) (by linarith [hδ.1]) _) (hlarge v)
      · exact hring v
  refine .of_section_of_cover (p := toPlane f φ) (by unfold toPlane; fun_prop)
    (farSection h hφ.continuous).continuous (fun _ => rfl) (C := C) ?_ ?_ (fun i => (hC i).1)
    (fun i => (hC i).2) ?_
  · rintro (_ | ⟨k, v⟩)
    · simp only [C, Option.elim_none, ofPred_exists]
      exact isOpen_iUnion fun i => isOpen_lt continuous_const
        (PuncturedTorus.continuous_abs_sub_round.comp (continuous_apply i))
    · have : IsOpen (I k) := by
        fin_cases k
        exacts [isOpen_Iio, isOpen_Ioo, isOpen_Ioo]
      exact this.preimage (by fun_prop)
  · intro t
    let v : Fin 2 → ℤ := fun i => round (t i)
    rcases lt_trichotomy ‖t - fun i => (v i : ℝ)‖ a with ht | ht | ht
    · exact ⟨some (0, v), ht⟩
    · exact ⟨some (1, v), by constructor <;> linarith [hδ.1]⟩
    · by_cases ht' : ‖t - fun i => (v i : ℝ)‖ < b
      · exact ⟨some (2, v), ht, ht'⟩
      · refine ⟨none, ?_⟩
        by_contra! h'
        exact ht' (((pi_norm_le_iff_of_nonneg (hφ.pos.le.trans hc.1)).2 fun i =>
          not_lt.1 fun hi => h' ⟨i, hi⟩).trans_lt hc.2)
  · intro i j hij t hi hj
    have key : ‖φ t‖ < ε ∨ R ≤ ‖φ t‖ := by
      have hlt (k) (hk : k ≠ 1) (v) (ht : t ∈ C (some (k, v))) :
          ‖t - fun i => (v i : ℝ)‖ < 1 / 2 := by
        fin_cases k
        · exact (lt_trans ht hφ.lt).trans hφ.lt_half
        · exact absurd rfl hk
        · exact ht.2.trans hφ.lt_half
      rcases i with _ | ⟨k, v⟩
      · exact .inl (hc' t hi)
      rcases j with _ | ⟨l, w⟩
      · exact .inl (hc' t hj)
      rcases eq_or_ne k 1 with rfl | hk
      · exact .inr (hlarge v t hi)
      rcases eq_or_ne l 1 with rfl | hl
      · exact .inr (hlarge w t hj)
      obtain rfl := (round_eq_of_norm_sub_lt (hlt k hk v hi)).symm.trans
        (round_eq_of_norm_sub_lt (hlt l hl w hj))
      fin_cases k <;> fin_cases l
      all_goals first | exact absurd rfl hij | exact absurd rfl hk | exact absurd rfl hl | skip
      · exact absurd hj.1 (lt_asymm hi)
      · exact absurd hi.1 (lt_asymm hj)
    rcases key with ht | ht
    · exact (loopsDieOver_of_lt h hφ.continuous e he (isPathConnected_singleton t) (by simpa)
        (hC i) ⟨t, rfl, hi⟩).1
    · exact (loopsDieOver_of_le h hφ.continuous hR (isPathConnected_singleton t) (by simpa)).1

/-- The map `plugMap` has a plug at each lattice point. -/
theorem isPlug_plugMap {p n : ℝ} (hp : 0 < p) (hn : p < n) (hε : p / 5 < ε) :
    IsPlug (plugMap p n) (plugRing hp hn) (1 / 10) (1 / 5) (p + n) (p / 5) ε where
  continuous := continuous_plugMap p n
  add_intCast := plugMap_add p n
  pos := by norm_num
  lt := by norm_num
  lt_half := by norm_num
  scale_pos := by linarith
  eq_smul t ht := plugMap_eq_smul (hp.trans hn).le ht
  ring_eq t _ := rfl
  source_eq := rfl
  target_eq := by rw [mul_one_div]; rfl
  norm_lt := fun t ⟨i, hi⟩ =>
    (norm_plugCell_le hp.le (hi.trans (norm_le_pi_norm (fun i => t i - round (t i)) i))).trans_lt hε

/-- **The fibre product is simply connected**, for all small `p` and all large `n`. -/
theorem IsFlatProjection.simplyConnectedSpace_fibreProduct (hf : IsFlatProjection f)
    [PathConnectedSpace {x | f x = 0}] : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      SimplyConnectedSpace (fibreProduct f (plugMap p n)) := by
  obtain ⟨ε, hε, e, he, -⟩ := hf.exists_tube
  obtain ⟨R, hR0, hRM, hR⟩ := hf.exists_norm_lt_iff
  obtain ⟨R', hR'⟩ := hf.exists_eq
  filter_upwards [Ioo_mem_nhdsGT hε] with p hp
  filter_upwards [eventually_gt_atTop p, eventually_gt_atTop (10 * R), eventually_gt_atTop (10 * ε)]
    with n hn hnR hnε
  have hφ := isPlug_plugMap hp.1 hn (show p / 5 < ε by linarith [hp.1, hp.2])
  have := hφ.simplyConnectedSpace (fun z => hR' 1 z (.inl ⟨0, by simp⟩)) hf.continuous
    (hRM _ (by linarith [hp.1])) hR (by linarith [hp.1]) e he (by linarith [hp.1])
    (by linarith [hp.1, hp.2]) (by linarith [hp.1])
  exact (fibreProductHomeo hφ.continuous).toHomotopyEquiv.simplyConnectedSpace

end KirbySiebenmann

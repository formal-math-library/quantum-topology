import Canon.Lemmas.FurtherTheorems.TopologicalOrder.Bands
import Canon.FurtherTheorems.TopologicalOrder.Proofs.GroundBand

/-!
# Spectral bands of perturbed topologically ordered models: proof

The levels of the perturbed model are near those of the unperturbed one up to a common shift, with
an error proportional to the strength of the perturbation and to one plus the unperturbed level.
For sizes above a bound this is `FurtherTheorems.TopologicalOrder.exists_torus_energyLevel_near`, for
the others the perturbation is small in norm.
-/

open Filter Quantum LatticeDynamics

namespace FurtherTheorems.TopologicalOrder

/-- **The levels up to a shift.** Each level of the perturbed model is near the same level of the
unperturbed one, up to a common shift, with an error proportional to the strength of the
perturbation and to one plus the unperturbed level. -/
theorem exists_shift_energyLevel_near (D d r : ℕ) {c α J μ : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hJ : 0 < J) (hμ : 0 < μ) :
    ∃ A > (0 : ℝ), ∀ (L : ℕ) [NeZero L],
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * (L : ℝ) ^ α ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ J * Real.exp (-(μ * s))) →
          ∀ ε : ℝ, 4 * A * |ε| < 1 →
            ∃ E : ℝ, ∀ i, |energyLevel ((∑ u, Q u) +
                (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s) i - (E + energyLevel (∑ u, Q u) i)| ≤
              A * |ε| * (energyLevel (∑ u, Q u) i + 1) := by
  obtain ⟨B, CE, hB, hbd⟩ := exists_torus_energyLevel_near D r hμ
  set m := ⌈(D : ℝ) / α⌉₊ with hm
  have hm' : ((D + 0 : ℕ) : ℝ) ≤ α * m := by
    rw [add_zero, hm, mul_comm, ← div_le_iff₀ hα]
    exact Nat.le_ceil _
  set CE' := |CE m| * (4 / c) ^ m with hCE'
  have hCE'0 : 0 ≤ CE' := by positivity
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((((tendsto_rpow_atTop hα).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc).eventually_ge_atTop (8 * (r : ℝ) + 4))
  set A := J * (1 + B + CE' + (L₀ : ℝ) ^ D * L₀) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A, hA0, ?_⟩
  intro L _ Q Lstar hLs hT V hV ε hε
  have h := hT.1
  have h₀ : IsSelfAdjoint (∑ u, Q u) :=
    isSelfAdjoint_sum_operator _ fun u _ => (h.isStarProjection u).isSelfAdjoint
  have hE₀ : ∀ i, 0 ≤ energyLevel (∑ u, Q u) i := fun i => by
    obtain ⟨n, hn⟩ := exists_nat_eq_energyLevel Finset.univ h.isStarProjection h.commute i
    rw [hn]
    exact n.cast_nonneg
  have hε0 := abs_nonneg ε
  have hJA : J * (1 + B + CE') ≤ A :=
    mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (L₀ : ℝ) ^ D * L₀ by positivity]) hJ.le
  rcases le_or_gt L₀ L with hL | hL
  · rcases le_or_gt 2 d with hd | hd
    · -- large sizes
      have hx : 8 * (r : ℝ) + 4 ≤ c * (L : ℝ) ^ α := hL₀ L hL
      obtain ⟨M, hM, hML, hMx⟩ := exists_radius hx
      set η := |ε| * J with hη
      have hη0 : 0 ≤ η := mul_nonneg hε0 hJ.le
      have hηA : η * (1 + B + CE') ≤ A * |ε| := by
        rw [hη, mul_assoc, mul_comm A]
        exact mul_le_mul_of_nonneg_left hJA hε0
      have hηB : 0 ≤ η * B := mul_nonneg hη0 hB
      have hηC : 0 ≤ η * CE' := mul_nonneg hη0 hCE'0
      have hη3 : η * (1 + B + CE') = η + η * B + η * CE' := by ring
      set w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) :=
        fun u s => if s ∈ Finset.Icc 1 L then (ε : ℂ) • V u s else 0 with hw
      have hH : (∑ u, Q u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s =
          (∑ u, Q u) + ∑ u, ∑ s ∈ Finset.range (L + 1), w u s := by
        simp only [Finset.smul_sum, hw, ← Finset.sum_filter]
        refine congrArg _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun s _ => rfl)
        ext s
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      have hwb : ∀ u, ∀ s < L + 1, IsSelfAdjoint (w u s) ∧
          w u s ∈ operatorNet _ (fun _ => Fin d) (torusBall u s) ∧
          ‖w u s‖ ≤ η * Real.exp (-(μ * s)) := fun u s _ => by
        simp only [hw]
        split_ifs with hs
        · obtain ⟨h1, h2, h3⟩ := hV u s hs
          refine ⟨isSelfAdjoint_ofReal_smul ε h1,
            SMulMemClass.smul_mem _ (mem_operatorNet_iff_support_subset.2 h2), ?_⟩
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hη, mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 hε0
        · exact ⟨IsSelfAdjoint.zero (EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)), zero_mem _, by rw [norm_zero]; positivity⟩
      obtain ⟨E, hE⟩ := hbd L d Q h hT.2.1 (finrank_localGroundSpace_lt_card hd hT
        (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) r]) hLs)) Lstar hT M hM (hML.trans hLs)
        (L + 1) w η hη0 (by linarith) hwb (η * CE') hηC
        (fun x hx' => (hx' m).trans <|
          calc (L : ℝ) ^ D * (η * CE m) / (1 + M : ℝ) ^ m
              ≤ (L : ℝ) ^ D * (η * |CE m|) / (1 + M : ℝ) ^ m := by
                gcongr
                exact le_abs_self _
            _ = η * |CE m| * ((L : ℝ) ^ D / (1 + M : ℝ) ^ m) := by ring
            _ ≤ η * |CE m| * ((4 / c) ^ m / (L : ℝ) ^ 0) :=
                mul_le_mul_of_nonneg_left
                  (pow_div_one_add_pow_le (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) hc hm' hMx)
                  (mul_nonneg hη0 (abs_nonneg _))
            _ = _ := by rw [hCE']; ring)
        (by linarith) _ hH
      refine ⟨E, fun i => (hE i).trans ?_⟩
      nlinarith [hE₀ i]
    · -- at most one state at a site
      have hcard : Fintype.card ((Fin D → ZMod L) → Fin d) ≤ 1 := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact pow_le_one₀ (Nat.zero_le _) (Nat.lt_succ_iff.1 hd)
      have hsub : Subsingleton (Fin (Fintype.card ((Fin D → ZMod L) → Fin d))) :=
        Fin.subsingleton_iff_le_one.2 hcard
      rcases isEmpty_or_nonempty (Fin (Fintype.card ((Fin D → ZMod L) → Fin d))) with hemp | ⟨⟨k⟩⟩
      · exact ⟨0, fun i => isEmptyElim i⟩
      · refine ⟨energyLevel ((∑ u, Q u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s) k -
          energyLevel (∑ u, Q u) k, fun i => ?_⟩
        rw [Subsingleton.elim i k, sub_add_cancel, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hA0.le hε0) (by linarith [hE₀ k])
  · -- small sizes
    have hVsa : IsSelfAdjoint (∑ u, ∑ s ∈ Finset.Icc 1 L, V u s) :=
      isSelfAdjoint_sum_operator _ fun u _ => isSelfAdjoint_sum_operator _ fun s hs => (hV u s hs).1
    have hVn : ‖∑ u, ∑ s ∈ Finset.Icc 1 L, V u s‖ ≤ A := by
      have hu : ∀ u, ‖∑ s ∈ Finset.Icc 1 L, V u s‖ ≤ L₀ * J := fun u => by
        refine (norm_sum_le_of_le _ fun s hs => (hV u s hs).2.2.trans <|
          mul_le_of_le_one_right hJ.le <| Real.exp_le_one_iff.2 <|
            neg_nonpos.2 (by positivity)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        gcongr
      refine (norm_sum_le_of_le _ fun u _ => hu u).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_pow, hA]
      calc (L : ℝ) ^ D * (L₀ * J) ≤ (L₀ : ℝ) ^ D * (L₀ * J) := by gcongr
        _ = J * ((L₀ : ℝ) ^ D * L₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hJ.le
    refine ⟨0, fun i => ?_⟩
    rw [zero_add]
    have hHsa : IsSelfAdjoint ((∑ u, Q u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s) :=
      IsSelfAdjoint.add (R := EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) h₀ (isSelfAdjoint_ofReal_smul ε hVsa)
    refine (Checks.EnergyLevel.abs_energyLevel_sub_le h₀ hHsa i).trans ?_
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_right hVn hε0).trans
      (le_mul_of_one_le_right (mul_nonneg hA0.le hε0) (by linarith [hE₀ i]))

/-- The levels that vanish are those below the dimension of the ground space. -/
theorem lt_finrank_of_energyLevel_eq_zero {D L d r : ℕ} [NeZero L] {Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    (h : IsCommutingLocalProjectors (torusBall · r) Q)
    {i : Fin (Fintype.card ((Fin D → ZMod L) → Fin d))} (hi : energyLevel (∑ u, Q u) i = 0) :
    (i : ℕ) < Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ) := by
  obtain ⟨U, hU, hU₀⟩ := (Checks.EnergyLevel.energyLevel_le_iff (isSelfAdjoint_sum_operator _
    fun u _ => (h.isStarProjection u).isSelfAdjoint) i 0).1 hi.le
  refine hU.trans_le (Submodule.finrank_mono fun v hv => ?_)
  set G := localGroundSpace (torusBall · r) Q Finset.univ
  have h1 := re_inner_le_of_le (sum_mul_starProjection_localGroundSpace h).2 v
  rw [re_inner_projection_apply (isStarProjection_starProjection (U := G)).one_sub, sub_apply,
    one_apply_eq_self] at h1
  have h2 := h1.trans (hU₀ v hv)
  rw [zero_mul] at h2
  have h3 : ‖v - G.starProjection v‖ = 0 := by nlinarith [norm_nonneg (v - G.starProjection v)]
  rw [norm_eq_zero, sub_eq_zero] at h3
  rw [h3]
  exact G.starProjection_apply_mem v

/-- **Spectral bands separated by constant gaps** (Bravyi, Hastings, Michalakis).

Route: the two steps of Bravyi, Hastings and Michalakis, a unitary to a block diagonal form and
relative boundedness of the block diagonal perturbation. The unitary and the relative bound, with
the use of TQO-1 and TQO-2, are `LatticeDynamics.exists_flow_decomposition`; their lemma on the
spectrum under a relatively bounded perturbation is
`FurtherTheorems.TopologicalOrder.abs_energyLevel_sub_le_of_relBound`, and the distances between the
bands follow from `FurtherTheorems.TopologicalOrder.exists_nat_eq_energyLevel`. Departures: the flow
equations are replaced by the quasi-adiabatic evolution along the segment of Hamiltonians, whose
gap is `LatticeDynamics.exists_torus_energyLevel_bounds`; the relative bound is one of quadratic
forms in place of squares of operators, and the min-max principle
(`Checks.EnergyLevel.energyLevel_le_iff`) matches the levels one by one; small sizes are covered by
`Checks.EnergyLevel.abs_energyLevel_sub_le`. The width of the lowest band is
`FurtherTheorems.TopologicalOrder.torusModel_groundBand_le_exp_proved`. -/
theorem torusModel_spectralBands_proved (D d r : ℕ) (c α J μ : ℝ) (hc : 0 < c) (hα : 0 < α)
    (hJ : 0 < J) (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ C : ℝ, ∀ (L : ℕ) [NeZero L],
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * (L : ℝ) ^ α ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ J * Real.exp (-(μ * s))) →
          ∀ (m : ℕ) (ε : ℝ), (m + 1) * |ε| < ε₀ →
            let H₀ := ∑ u, Q u
            let H := H₀ + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            (∃ E : ℝ, ∀ i, energyLevel H₀ i ≤ m →
              |energyLevel H i - (E + energyLevel H₀ i)| ≤ C * (m + 1) * |ε| ∧
                ∀ j, energyLevel H₀ i < energyLevel H₀ j →
                  energyLevel H i + 1 / 2 ≤ energyLevel H j) ∧
            (c * L ≤ Lstar → ∀ i j, energyLevel H₀ i = 0 → energyLevel H₀ j = 0 →
              energyLevel H j - energyLevel H i ≤ C * Real.exp (-(κ * L))) := by
  obtain ⟨A, hA, hnear⟩ := exists_shift_energyLevel_near D d r hc hα hJ hμ
  obtain ⟨ε₁, hε₁, κ, hκ, L₀, hband⟩ := torusModel_groundBand_le_exp_proved D d r c J μ hc hJ hμ
  refine ⟨min (1 / (6 * A)) ε₁, lt_min (by positivity) hε₁, κ, hκ, max A (Real.exp (κ * L₀)), ?_⟩
  intro L _ Q Lstar hLs hT V hV m ε hε H₀ H
  obtain ⟨hε, hε'⟩ := lt_min_iff.1 hε
  have hε0 := abs_nonneg ε
  have hm := m.cast_nonneg (α := ℝ)
  rw [lt_div_iff₀ (by positivity)] at hε
  have hAε : 0 ≤ A * |ε| := mul_nonneg hA.le hε0
  have hAm : 6 * (A * |ε| * (m + 1)) < 1 := by linarith
  have hAm' : A * |ε| ≤ A * |ε| * (m + 1) := le_mul_of_one_le_right hAε (by linarith)
  obtain ⟨E, hE⟩ := hnear L Q Lstar hLs hT V hV ε (by linarith)
  refine ⟨⟨E, fun i hi => ⟨(hE i).trans ?_, fun j hij => ?_⟩⟩, fun hcL i j hi hj => ?_⟩
  · calc A * |ε| * (energyLevel (∑ u, Q u) i + 1) ≤ A * |ε| * (m + 1) := by gcongr
      _ = A * (m + 1) * |ε| := mul_right_comm _ _ _
      _ ≤ max A (Real.exp (κ * L₀)) * (m + 1) * |ε| := by
        gcongr
        exact le_max_left _ _
  · have hnat := exists_nat_eq_energyLevel Finset.univ hT.1.isStarProjection hT.1.commute
    obtain ⟨a, ha⟩ := hnat i
    obtain ⟨b, hb⟩ := hnat j
    have hi' := (abs_le.1 (hE i)).2
    have hj' := (abs_le.1 (hE j)).1
    simp only [H₀, ha, hb, H] at hi hij hi' hj' ⊢
    have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hij
    have h1 : A * |ε| * (a + 1) ≤ A * |ε| * (m + 1) := by gcongr
    have h2 := mul_le_mul_of_nonneg_left hab (show 0 ≤ 1 - A * |ε| by linarith)
    nlinarith
  · have hexp : Real.exp (κ * L₀) * Real.exp (-(κ * L)) ≤
        max A (Real.exp (κ * L₀)) * Real.exp (-(κ * L)) := by
      gcongr
      exact le_max_right _ _
    refine le_trans ?_ hexp
    rcases le_or_gt L₀ L with hL | hL
    · refine (hband L hL Q Lstar hcL hT V hV ε (by nlinarith) i j
        (lt_finrank_of_energyLevel_eq_zero hT.1 hi)
        (lt_finrank_of_energyLevel_eq_zero hT.1 hj)).trans ?_
      exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by positivity))
    · have hi' := (abs_le.1 (hE i)).1
      have hj' := (abs_le.1 (hE j)).2
      rw [hi] at hi'
      rw [hj] at hj'
      have h1 : (1 : ℝ) ≤ Real.exp (κ * L₀) * Real.exp (-(κ * L)) := by
        rw [← Real.exp_add, ← sub_eq_add_neg, ← mul_sub]
        exact Real.one_le_exp (mul_nonneg hκ.le (sub_nonneg.2 (by exact_mod_cast hL.le)))
      simp only [H₀, H]
      linarith

end FurtherTheorems.TopologicalOrder

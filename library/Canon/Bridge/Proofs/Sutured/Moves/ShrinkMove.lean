/-
Compactly supported moves that carry a ball of the model near a point of its level zero.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Move
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Lemmas.Manifold.InteriorFlatChart

/-!
# Shrinking and sliding in the model

In the model without critical points the contraction, followed by a translation in the
coordinates `(flat, v, w)`, is the end of an isotopy with compact support which keeps the signs
of the model and carries a closed ball into any neighbourhood of a point of level zero near the
origin, multiplying the model by a small constant there.  Such isotopies extend from a chart of
the interior of a manifold with boundary.

## Main results

* `Sutured.Moves.exists_centreMove`: the isotopy of the model;
* `Sutured.Moves.exists_diffeomorph_family_flat`: its extension.
-/

open Set Metric Filter Function Real Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

/-- An isotopy of space with compact support in the target of a flat chart extends by the
identity. -/
theorem exists_diffeomorph_family_flat {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
    (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞) {C : Set Space} (hC : IsCompact C)
    (hCt : C ⊆ Φ.target) {k l : ℝ → Space → Space} (hk : ContDiff ℝ ∞ (uncurry k))
    (hl : ContDiff ℝ ∞ (uncurry l)) (hkl : ∀ s z, k s (l s z) = z)
    (hlk : ∀ s z, l s (k s z) = z) (h0 : ∀ z, k 0 z = z) (hfix : ∀ s, ∀ z ∉ C, k s z = z) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧
      (∀ s, ∀ z ∈ Φ.target, k s z ∈ Φ.target ∧ H s (Φ.symm z) = Φ.symm (k s z)) ∧
      ∀ s, ∀ q ∉ Φ.symm '' C, H s q = q := by
  classical
  have hlfix : ∀ s, ∀ z ∉ C, l s z = z := fun s z hz => by
    conv_lhs => rw [← hfix s z hz]
    exact hlk s z
  have hmem : ∀ {k l : ℝ → Space → Space}, (∀ s z, l s (k s z) = z) →
      (∀ s, ∀ z ∉ C, l s z = z) → (∀ s, ∀ z ∉ C, k s z = z) →
      ∀ s, ∀ z ∈ Φ.target, k s z ∈ Φ.target := fun {k l} hlk hl' hk' s z hz => by
    by_cases hzC : z ∈ C
    · refine hCt (by_contra fun hn => hn ?_)
      have h := hlk s z
      rw [hl' s _ hn] at h
      rwa [h]
    · rwa [hk' s z hzC]
  have hKc : IsClosed (Φ.symm '' C) :=
    (hC.image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono hCt)).isClosed
  set ext : (ℝ → Space → Space) → ℝ → M → M :=
    fun k s q => if q ∈ Φ.source then Φ.symm (k s (Φ q)) else q
  have hext : ∀ {k : ℝ → Space → Space}, ContDiff ℝ ∞ (uncurry k) →
      (∀ s, ∀ z ∈ Φ.target, k s z ∈ Φ.target) → (∀ s, ∀ z ∉ C, k s z = z) →
      (∀ s, ∀ q ∉ Φ.symm '' C, ext k s q = q) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => ext k a.1 a.2) := by
    intro k hk hkt hk'
    have hout : ∀ s, ∀ q ∉ Φ.symm '' C, ext k s q = q := fun s q hq => by
      simp only [ext]
      split_ifs with hs
      · rw [hk' s _ fun hzC => hq ⟨Φ q, hzC, Φ.left_inv' hs⟩]
        exact Φ.left_inv' hs
      · rfl
    refine ⟨hout, fun a => ?_⟩
    by_cases ha : a.2 ∈ Φ.source
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (f := fun b : ℝ × M => Φ.symm (k b.1 (Φ b.2))) ?_
      · refine (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds
          (hkt a.1 _ (Φ.map_source' ha)))).comp a ?_
        exact ContMDiffAt.comp a (g := fun b : ℝ × Space => k b.1 b.2)
          (f := fun b : ℝ × M => (b.1, Φ b.2)) hk.contMDiff.contMDiffAt
          (contMDiffAt_fst.prodMk_space ((Φ.contMDiffOn.contMDiffAt
            (Φ.open_source.mem_nhds ha)).comp a contMDiffAt_snd))
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (Φ.open_source.mem_nhds ha)] with b hb
        exact if_pos hb
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds
        fun ⟨z, hz, hzq⟩ => ha (hzq ▸ Φ.map_target' (hCt hz)))] with b hb
      exact hout _ _ hb
  obtain ⟨hkout, hks⟩ := hext hk (hmem hlk hlfix hfix) hfix
  obtain ⟨-, hls⟩ := hext hl (hmem hkl hfix hlfix) hlfix
  have happ : ∀ (k : ℝ → Space → Space) s, ∀ z ∈ Φ.target,
      ext k s (Φ.symm z) = Φ.symm (k s z) := fun k s z hz => by
    simp only [ext, if_pos (show Φ.symm z ∈ Φ.source from Φ.map_target' hz)]
    rw [show Φ (Φ.symm z) = z from Φ.right_inv' hz]
  have hinv : ∀ {k l : ℝ → Space → Space}, (∀ s z, l s (k s z) = z) →
      (∀ s, ∀ z ∈ Φ.target, k s z ∈ Φ.target) → ∀ s q, ext l s (ext k s q) = q := by
    intro k l hlk hkt s q
    by_cases hq : q ∈ Φ.source
    · have e : ext k s q = Φ.symm (k s (Φ q)) := if_pos hq
      rw [e, happ l s _ (hkt s _ (Φ.map_source' hq)), hlk]
      exact Φ.left_inv' hq
    · simp only [ext, if_neg hq]
  refine ⟨fun s => ⟨⟨ext k s, ext l s, hinv hlk (hmem hlk hlfix hfix) s,
    hinv hkl (hmem hkl hfix hlfix) s⟩, hks.comp (contMDiff_const.prodMk contMDiff_id),
    hls.comp (contMDiff_const.prodMk contMDiff_id)⟩, hks, fun q => ?_,
    fun s z hz => ⟨hmem hlk hlfix hfix s z hz, happ k s z hz⟩, hkout⟩
  show ext k 0 q = q
  simp only [ext, h0]
  split_ifs with hq
  · exact Φ.left_inv' hq
  · rfl

/-- **The move of the model.**  Near the origin every point of level zero has an isotopy with
compact support in a given open set about the ball of radius `128` that keeps the signs of the
model and ends carrying the ball of radius `90` next to the point, the model multiplied there by
an arbitrarily small constant. -/
theorem exists_centreMove {O : Set Space} (hO : IsOpen O) (hball : closedBall (0 : Space) 128 ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ (∀ x : Space, ‖x‖ < r → (flatCoord 1 (-1)).symm x ∈ O) ∧
      ∀ x : Space, x 0 = 0 → ‖x‖ < r → ∀ N ∈ 𝓝 ((flatCoord 1 (-1)).symm x), ∀ δ > (0 : ℝ),
        ∃ (k l : ℝ → Space → Space) (C : Set Space), IsCompact C ∧ C ⊆ O ∧
          ContDiff ℝ ∞ (uncurry k) ∧ ContDiff ℝ ∞ (uncurry l) ∧ (∀ z, k 0 z = z) ∧
          (∀ s z, k s (l s z) = z) ∧ (∀ s z, l s (k s z) = z) ∧
          (∀ s, ∀ z ∉ C, k s z = z) ∧
          (∀ s z, (flat 1 (-1) (k s z) < 0 ↔ flat 1 (-1) z < 0) ∧
            (flat 1 (-1) (k s z) = 0 ↔ flat 1 (-1) z = 0)) ∧
          ∃ κ : ℝ, 0 < κ ∧ κ < δ ∧ ∀ z ∈ closedBall (0 : Space) 90,
            k 1 z ∈ N ∧ flat 1 (-1) (k 1 z) = κ * flat 1 (-1) z := by
  set T := flatCoord 1 (-1)
  have hT := contDiff_flatCoord 1 (-1)
  have hT' := contDiff_flatCoord_symm 1 (-1)
  have hOT : IsOpen (T.symm ⁻¹' O) := hO.preimage T.symm.continuous
  have h0T : (0 : Space) ∈ T.symm ⁻¹' O := by
    show T.symm 0 ∈ O
    rw [show T.symm 0 = 0 from T.symm_apply_eq.2 (flatCoord_zero 1 (-1)).symm]
    exact hball (mem_closedBall_self (by norm_num))
  obtain ⟨ρ, hρ, hρO⟩ := nhds_basis_closedBall.mem_iff.1 (hOT.mem_nhds h0T)
  obtain ⟨χ₂, hχ₂, hχ₂c, -, hχ₂1, hχ₂s⟩ :=
    Bridge.Stable.exists_cutoff_ball hOT (r := ρ) hρO
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχs⟩ :=
    Bridge.Stable.exists_cutoff_ball hO (r := 90) ((closedBall_subset_closedBall
      (by norm_num)).trans hball)
  refine ⟨ρ / 2, half_pos hρ, fun x hx => hρO (mem_closedBall_zero_iff.2 (by linarith)),
    fun x hx0 hx N hN δ hδ => ?_⟩
  -- the slide
  set w₂ : Space → Space := fun p => χ₂ p • x
  have hw₂ : ContDiff ℝ ∞ w₂ := hχ₂.smul contDiff_const
  have hw₂s : tsupport w₂ ⊆ tsupport χ₂ := closure_mono fun p hp h => hp (by simp [w₂, h])
  have hw₂c : HasCompactSupport w₂ := hχ₂c.of_isClosed_subset (isClosed_tsupport w₂) hw₂s
  obtain ⟨g₂, hg₂, hg₂0, hg₂a, hg₂d, hg₂fix, hg₂uniq⟩ :=
    FurtherProofs.SmallFacts.exists_fieldFlow hw₂ hw₂c
  have hg₂1 : ∀ y : Space, ‖y‖ < ρ / 2 → g₂ 1 y = y + x := fun y hy => by
    have h := hg₂uniq (fun s => y + s • x) 1 zero_le_one fun s hs => by
      have h1 : χ₂ (y + s • x) = 1 := hχ₂1 _ (mem_closedBall_zero_iff.2 (by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg x]))
      simpa [w₂, h1] using ((hasDerivAt_id s).smul_const x).const_add y
    simpa using h
  have hg₂t : ∀ y s, g₂ s y 0 = y 0 := fun y s => by
    have hd : ∀ u, HasDerivAt (fun u => g₂ u y 0) 0 u := fun u =>
      ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
        (hg₂d y u)).congr_deriv (by simp [w₂, hx0])
    have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) s 0
    simpa [hg₂0] using h
  -- the size of the contraction
  have hNT : (fun y => T.symm (y + x)) ⁻¹' N ∈ 𝓝 (0 : Space) :=
    (T.symm.continuous.comp (continuous_add_const x)).continuousAt (by
      show N ∈ 𝓝 (T.symm (0 + x))
      rw [zero_add]; exact hN)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem (T.continuous.continuousAt
    (show _ ∈ 𝓝 (T 0) by rw [flatCoord_zero]; exact hNT)) (T.continuous.continuousAt
      (show ball (0 : Space) (ρ / 2) ∈ 𝓝 (T 0) by
        rw [flatCoord_zero]; exact ball_mem_nhds _ (half_pos hρ))))
  obtain ⟨S, hS, hSε, hSδ⟩ : ∃ S : ℝ, 0 ≤ S ∧ 8100 < exp (4 / 3 * S) * ε ^ 2 ∧
      exp (-2 * S) < δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (8100 / ε ^ 2 + 1 / δ)
    have h1 : 8100 / ε ^ 2 < n := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hn
    have h2 : 1 / δ < n := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hn
    refine ⟨n, n.cast_nonneg, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)] at h1
      refine h1.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (by linarith [n.cast_nonneg (α := ℝ)] : (n : ℝ) ≤ 4 / 3 * n + 1).trans
        (add_one_le_exp _)
    · rw [show (-2 : ℝ) * n = -(2 * n) by ring, exp_neg, inv_lt_comm₀ (exp_pos _) hδ]
      rw [one_div] at h2
      exact h2.trans_le ((by linarith [n.cast_nonneg (α := ℝ)] :
        (n : ℝ) ≤ 2 * n + 1).trans (add_one_le_exp _))
  set w : Space → Space := fun p => (S * χ p) • Bridge.Stable.contraction p
  have hw : ContDiff ℝ ∞ w := (contDiff_const.mul hχ).smul Bridge.Stable.contDiff_contraction
  have hws : tsupport w ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [w, h])
  have hwc : HasCompactSupport w := hχc.of_isClosed_subset (isClosed_tsupport w) hws
  obtain ⟨g, hg, hg0, hga, hgd, hgfix, -⟩ := FurtherProofs.SmallFacts.exists_fieldFlow hw hwc
  have hder : ∀ y s, HasDerivAt (fun s => ‖g s y‖ ^ 2)
      (2 * (S * χ (g s y) * inner ℝ (g s y) (Bridge.Stable.contraction (g s y)))) s :=
    fun y s => ((hgd y s).norm_sq).congr_deriv (by simp only [w, real_inner_smul_right])
  have hball' : ∀ y ∈ closedBall (0 : Space) 90, ∀ s, 0 ≤ s → g s y ∈ closedBall 0 90 :=
    fun y hy s hs => by
    have hanti : Antitone fun s => ‖g s y‖ ^ 2 :=
      antitone_of_hasDerivAt_nonpos (hder y) fun s => by
        have h1 := Bridge.Stable.inner_contraction_le (g s y)
        have h2 : inner ℝ (g s y) (Bridge.Stable.contraction (g s y)) ≤ 0 := by
          nlinarith [norm_nonneg (g s y)]
        exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hS (hχ0 _)) h2)
    rw [mem_closedBall_zero_iff] at hy ⊢
    have h1 : ‖g s y‖ ^ 2 ≤ ‖g 0 y‖ ^ 2 := hanti hs
    rw [hg0] at h1
    nlinarith [norm_nonneg (g s y), norm_nonneg y]
  have hLd : ∀ y s, HasDerivAt (fun s => flat 1 (-1) (g s y))
      (-2 * (S * χ (g s y)) * flat 1 (-1) (g s y)) s := fun y s =>
    HasDerivAt.congr_deriv (((contDiff_flat 1 (-1)).differentiable (by simp)
      (g s y)).hasFDerivAt.comp_hasDerivAt (f := fun s => g s y) s (hgd y s)) (by
        simp only [w, map_smul, Bridge.Stable.fderiv_flat_contraction, smul_eq_mul]; ring)
  have hgc : ∀ y, Continuous fun s => g s y := fun y =>
    continuous_iff_continuousAt.2 fun s => (hgd y s).continuousAt
  have hsign : ∀ s y, (flat 1 (-1) (g s y) < 0 ↔ flat 1 (-1) y < 0) ∧
      (flat 1 (-1) (g s y) = 0 ↔ flat 1 (-1) y = 0) := fun s y => by
    obtain ⟨hp, hz⟩ := FurtherProofs.SmallFacts.sign_eq_of_hasDerivAt_mul
      (u := fun s => flat 1 (-1) (g s y))
      (a := fun s => -2 * (S * χ (g s y)))
      (continuous_const.mul (continuous_const.mul (hχ.continuous.comp (hgc y)))) (hLd y) s
    simp only [hg0] at hp hz
    refine ⟨?_, hz⟩
    constructor <;> intro h <;> by_contra! hn <;> rcases hn.lt_or_eq with h' | h'
    · exact (hp.2 h').not_gt h
    · exact h.ne (hz.2 h'.symm)
    · exact (hp.1 h').not_gt h
    · exact h.ne (hz.1 h'.symm)
  set k : ℝ → Space → Space := fun s z => T.symm (g₂ s (T (g s z)))
  set l : ℝ → Space → Space := fun s z => g (-s) (T.symm (g₂ (-s) (T z)))
  have hTflat : ∀ y, flat 1 (-1) (T.symm y) = y 0 := fun y =>
    (flatCoord_apply_zero _).symm.trans (by rw [T.apply_symm_apply])
  refine ⟨k, l, tsupport w ∪ T ⁻¹' tsupport w₂, hwc.isCompact.union
    (T.isCompact_preimage.2 hw₂c.isCompact), union_subset (hws.trans hχs) ?_, ?_, ?_,
    fun z => by simp [k, hg0, hg₂0], fun s z => ?_, fun s z => ?_, fun s z hz => ?_,
    fun s z => ?_, exp (-2 * S), exp_pos _, hSδ, fun z hz => ?_⟩
  · intro z hz
    have h := hw₂s.trans hχ₂s hz
    rwa [mem_preimage, T.symm_apply_apply] at h
  · exact hT'.comp (hg₂.comp (contDiff_fst.prodMk (hT.comp hg)))
  · exact hg.comp (contDiff_fst.neg.prodMk
      (hT'.comp (hg₂.comp (contDiff_fst.neg.prodMk (hT.comp contDiff_snd)))))
  · simp [k, l, ← hga, ← hg₂a, hg0, hg₂0]
  · simp [k, l, ← hga, ← hg₂a, hg0, hg₂0]
  · simp only [mem_union, not_or, mem_preimage] at hz
    simp [k, hgfix s z hz.1, hg₂fix s (T z) hz.2]
  · simp only [k, hTflat, hg₂t]
    rw [show T (g s z) 0 = flat 1 (-1) (g s z) from flatCoord_apply_zero _]
    exact hsign s z
  · have hexp : AntitoneOn (fun s => exp (4 / 3 * S * s) * ‖g s z‖ ^ 2) (Ici 0) := by
      have hd : ∀ s, HasDerivAt (fun s => exp (4 / 3 * S * s) * ‖g s z‖ ^ 2)
          (exp (4 / 3 * S * s) * (4 / 3 * S) * ‖g s z‖ ^ 2 + exp (4 / 3 * S * s) *
            (2 * (S * χ (g s z) * inner ℝ (g s z) (Bridge.Stable.contraction (g s z))))) s :=
        fun s => ((((hasDerivAt_id s).const_mul (4 / 3 * S)).exp).mul (hder z s)).congr_deriv
          (by simp)
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
        fun s hs => ?_
      rw [interior_Ici] at hs
      rw [hχ1 _ (hball' z hz s hs.le), mul_one]
      have h1 := Bridge.Stable.inner_contraction_le (g s z)
      have h2 : 4 / 3 * S * ‖g s z‖ ^ 2 +
          2 * (S * inner ℝ (g s z) (Bridge.Stable.contraction (g s z))) ≤ 0 := by nlinarith
      nlinarith [exp_pos (4 / 3 * S * s)]
    have h1 := hexp self_mem_Ici (mem_Ici.2 zero_le_one) zero_le_one
    simp only [mul_one, mul_zero, exp_zero, one_mul, hg0] at h1
    have hsmall : g 1 z ∈ ball (0 : Space) ε := by
      rw [mem_ball_zero_iff]
      by_contra! hge
      have h3 : ‖z‖ ^ 2 ≤ 90 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz) 2
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hge 2)
        (exp_pos (4 / 3 * S)).le]
    obtain ⟨hN', hρ'⟩ := hεN hsmall
    have hslide : g₂ 1 (T (g 1 z)) = T (g 1 z) + x := hg₂1 _ (mem_ball_zero_iff.1 hρ')
    refine ⟨by simp only [k, hslide]; exact hN', ?_⟩
    simp only [k, hslide, hTflat]
    rw [PiLp.add_apply, hx0, add_zero, show T (g 1 z) 0 = flat 1 (-1) (g 1 z) from
      flatCoord_apply_zero _]
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => exp (2 * S * s) * flat 1 (-1) (g s z)) 0 s := fun s hs => by
      refine ((((hasDerivAt_id s).const_mul (2 * S)).exp).mul (hLd z s)).congr_deriv ?_
      rw [hχ1 _ (hball' z hz s hs.1)]
      simp
      ring
    have h2 := constant_of_has_deriv_right_zero
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
      (right_mem_Icc.2 zero_le_one)
    simp only [mul_one, mul_zero, exp_zero, one_mul, hg0] at h2
    rw [← h2, ← mul_assoc, ← exp_add]
    simp

end Sutured.Moves

end

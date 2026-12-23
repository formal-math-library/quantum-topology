/-
Fingers: crossings on every circle of a reaching rim, and notches at prescribed places.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerSides

/-!
# Fingers over the rim of a sheet

The sutures of a piece are moved along finger families, never the sheet: first until every circle
of a reaching rim has a crossing, then so that the sign changes on prescribed small intervals of
the rim and nowhere else.  Places with disjoint neighbourhoods are notched together.

## Main results

* `Canon.Sutured.Piece.IsSheet.isCrossingSign`
* `Canon.Sutured.Piece.HasReachingRim.exists_fingerMove_crossings`
* `Canon.Sutured.Piece.IsSheet.exists_notch`, `Canon.Sutured.Piece.IsSheet.exists_notches`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The sign of a piece crosses the rim of a sheet. -/
theorem IsSheet.isCrossingSign (hφ : P.IsSheet φ) : P.IsCrossingSign φ P.sign :=
  ⟨P.contMDiff_sign, fun x hx h0 => P.transverse x hx (by simp [h0]),
    fun x hx h0 => hφ.transverse_sutures x hx.1 h0 hx.2⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [T2Space N] in
/-- About each point of the rim a neighbourhood meets it only in the circle of the point. -/
private theorem IsSheet.exists_nhds_subset_circle (hφ : P.IsSheet φ) {x : N} (hx : x ∈ P.rim φ) :
    ∃ O ∈ 𝓝 x, O ∩ P.rim φ ⊆ connectedComponentIn (P.rim φ) x := by
  obtain ⟨O, hO, hxO, -, -, hpre, -⟩ := hφ.exists_rimBox hx (U := univ) univ_mem
  exact ⟨O, hO.mem_nhds hxO, hpre.subset_connectedComponentIn ⟨hxO, hx⟩ inter_subset_right⟩

/-- **Crossings on every circle.** If the rim reaches the sutures, a finger move from the sign of
the piece, which changes it near the rim only at circles without crossings, makes every circle
cross. -/
theorem HasReachingRim.exists_fingerMove_crossings (hreach : P.HasReachingRim φ)
    (hφ : P.IsSheet φ) :
    ∃ s, P.IsFingerMove φ {x | ∀ y ∈ connectedComponentIn (P.rim φ) x, P.sign y ≠ 0} P.sign s ∧
      ∀ x ∈ P.rim φ, ∃ z ∈ connectedComponentIn (P.rim φ) x, s z = 0 := by
  classical
  set U₀ : Set N := {x | ∀ y ∈ connectedComponentIn (P.rim φ) x, P.sign y ≠ 0}
  choose O hO hOsub using fun x (hx : x ∈ P.rim φ) => hφ.exists_nhds_subset_circle hx
  obtain ⟨T, hT⟩ := hφ.isCompact_rim.elim_nhds_subcover' O
    (fun x hx => hO x hx)
  let bad : (N → ℝ) → Finset (P.rim φ) := fun s =>
    T.filter fun x => ∀ y ∈ connectedComponentIn (P.rim φ) x.1, s y ≠ 0
  suffices ∀ n, ∀ s, (bad s).card = n → P.IsFingerMove φ U₀ P.sign s →
      (∀ x ∈ P.rim φ, (∀ y ∈ connectedComponentIn (P.rim φ) x, s y ≠ 0) →
        ∀ y ∈ connectedComponentIn (P.rim φ) x, s y = P.sign y) →
      ∃ s', P.IsFingerMove φ U₀ P.sign s' ∧
        ∀ x ∈ P.rim φ, ∃ z ∈ connectedComponentIn (P.rim φ) x, s' z = 0 from
    this _ P.sign rfl ((hφ.isCrossingSign.isFingerMove_refl hφ.contMDiff_im).mono (by simp))
      fun _ _ _ _ _ => rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hm hkeep
    by_cases hall : ∀ x ∈ P.rim φ, ∃ z ∈ connectedComponentIn (P.rim φ) x, s z = 0
    · exact ⟨s, hm, hall⟩
    push Not at hall
    obtain ⟨x, a, ha, hx, hpos, hev⟩ := hreach.exists_pushable hφ hm hφ.isCrossingSign hkeep hall
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
    obtain ⟨e, c, R, C, hxs, hex, heO⟩ := hφ.exists_rimChart hx ha0 (hO x hx)
    have hsx : ∀ y ∈ connectedComponentIn (P.rim φ) x, s y ≠ 0 := fun y hy h => by
      simpa [h] using hpos y hy
    have hlim : Tendsto (fun t => e.symm ((0 : ℝ), t, c)) (𝓝[<] (0 : ℝ))
        (𝓝[{y ∈ P.edge | a * (φ y).im < 0}] x) := by
      have h0 : Tendsto (fun t : ℝ => ((0 : ℝ), t, c)) (𝓝[<] (0 : ℝ))
          (𝓝 ((0 : ℝ), (0 : ℝ), c)) :=
        ((by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t, c)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := e.continuousAt_symm (C.ball_subset (mem_ball_self C.pos))
        rw [← e.left_inv hxs, hex]
        exact h.tendsto.comp h0
      · filter_upwards [h0.eventually (e.open_target.mem_nhds
          (C.ball_subset (mem_ball_self C.pos))), self_mem_nhdsWithin] with t ht htneg
        have h1 := C.fst_eq _ (e.map_target ht)
        have h2 := C.snd_eq _ (e.map_target ht)
        rw [e.right_inv ht] at h1 h2
        exact ⟨h1.symm, h2 ▸ htneg⟩
    obtain ⟨s', α, β, hmove, hα, hαβ, hβ, hpat⟩ := C.exists_move_push hφ hm.isCrossingSign C.pos
      (fun η hη => hpos _ (hOsub x hx
        ⟨heO (e.map_target (C.ball_subset (C.symm_mem_rim hη).1)), (C.symm_mem_rim hη).2⟩))
      (hlim.eventually hev)
    have hcirc : ∀ y ∈ e.source ∩ P.rim φ, y ∈ connectedComponentIn (P.rim φ) x := fun y hy =>
      hOsub x hx ⟨heO hy.1, hy.2⟩
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ connectedComponentIn (P.rim φ) x, s' z = 0 := by
      have hα' : |α - c| < R := abs_lt.2 ⟨by linarith, by linarith⟩
      exact ⟨_, hcirc _ ⟨e.map_target (C.ball_subset (C.symm_mem_rim hα').1),
        (C.symm_mem_rim hα').2⟩, (hpat α hα').2.2 (Or.inl rfl)⟩
    have hother : ∀ p ∈ P.rim φ, x ∉ connectedComponentIn (P.rim φ) p →
        ∀ y ∈ connectedComponentIn (P.rim φ) p, s' y = s y := fun p hp hpx y hy =>
      (hmove.eventuallyEq y (connectedComponentIn_subset _ _ hy) fun hyO => hpx (by
        have h := hcirc y ⟨hyO.1, connectedComponentIn_subset _ _ hy⟩
        rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq h]
        exact mem_connectedComponentIn hx)).self_of_nhds
    have hbadx : ∀ p ∈ P.rim φ, (∀ y ∈ connectedComponentIn (P.rim φ) p, s' y ≠ 0) →
        x ∉ connectedComponentIn (P.rim φ) p := fun p hp h hxp =>
      h z (connectedComponentIn_eq hxp ▸ hz) hz0
    have hsub : bad s' ⊆ bad s := fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun y hy => hother p p.2 (hbadx p p.2 hp.2) y hy ▸ hp.2 y hy⟩
    have hlt : (bad s').card < n := hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨hsub, fun heq => by
        obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.1 (hT hx)
        have hxp' := hOsub p.1 p.2 ⟨hxp, hx⟩
        have hps : p ∈ bad s := Finset.mem_filter.2 ⟨hpT, fun y hy =>
          hsx y (connectedComponentIn_eq hxp' ▸ hy)⟩
        exact hbadx p p.2 (Finset.mem_filter.1 (heq ▸ hps)).2 hxp'⟩)
    refine ih _ hlt s' rfl ((hm.trans hmove).mono ?_) fun p hp h y hy => ?_
    · rintro y ⟨hy | hy, hyr⟩
      · exact hy
      · intro v hv
        have h := hcirc y ⟨hy.1, hyr⟩
        rw [← connectedComponentIn_eq h] at hv
        rw [← hkeep x hx hsx v hv]
        exact hsx v hv
    · rw [hother p hp (hbadx p hp h) y hy]
      exact hkeep p hp (fun v hv => hother p hp (hbadx p hp h) v hv ▸ h v hv) y hy

variable {a c R : ℝ} {e : OpenPartialHomeomorph N (ℝ × ℝ × ℝ)}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A rim chart read with the opposite second coordinate is one. -/
private theorem IsRimChart.neg (C : P.IsRimChart φ a e c R) :
    P.IsRimChart φ (-a) (e.transHomeomorph (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) :
        (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ).toHomeomorph)) c R := by
  set f : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  refine ⟨C.pos, neg_ne_zero.2 C.ne_zero, f.contDiff.contMDiff.comp_contMDiffOn C.contMDiffOn,
    C.contMDiffOn_symm.comp f.symm.contDiff.contMDiff.contMDiffOn fun v hv => hv,
    fun x hx => C.fst_eq x hx, fun x hx => ?_, fun x hx => ?_, fun v hv => ?_⟩
  · show -((e x).2.1) = -a * (φ x).im
    rw [C.snd_eq x hx, neg_mul]
  · rw [C.mem_rim_iff x hx]
    exact and_congr_right fun _ => neg_eq_zero.symm
  · refine C.ball_subset ?_
    simp only [mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] at hv ⊢
    simpa [f] using hv

/-- Along the axis of a chart the sign `a * s` is negative exactly on one interval. -/
private def HasInterval (a : ℝ) (e : OpenPartialHomeomorph N (ℝ × ℝ × ℝ)) (c R : ℝ) (s : N → ℝ)
    (p : ℝ × ℝ) : Prop :=
  ∀ η, |η - c| < R → (a * s (e.symm ((0 : ℝ), (0 : ℝ), η)) < 0 ↔ η ∈ Ioo p.1 p.2) ∧
    (s (e.symm ((0 : ℝ), (0 : ℝ), η)) = 0 ↔ η = p.1 ∨ η = p.2)

/-- An interval on which the sign was turned is slid to any other in the chart. -/
private theorem IsRimChart.exists_move_interval (C : P.IsRimChart φ a e c R) (hφ : P.IsSheet φ)
    {s : N → ℝ} (hs : P.IsCrossingSign φ s) {p q : ℝ × ℝ}
    (hp : c - R < p.1 ∧ p.1 < p.2 ∧ p.2 < c + R) (hq : c - R < q.1 ∧ q.1 < q.2 ∧ q.2 < c + R)
    (h : HasInterval a e c R s p) :
    ∃ s', P.IsFingerMove φ (e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R) s s' ∧
      HasInterval a e c R s' q := by
  set O : Set N := e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R
  set D : Set (ℝ × ℝ) := {p | c - R < p.1 ∧ p.1 < p.2 ∧ p.2 < c + R}
  have hD : IsPreconnected D := by
    refine Convex.isPreconnected ?_
    intro u hu v hv x y hx hy hxy
    simp only [D, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hu hv ⊢
    obtain rfl : y = 1 - x := by linarith
    rcases hx.eq_or_lt with rfl | hx'
    · simpa using hv
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos hx' (sub_pos.2 hu.1), mul_pos hx' (sub_pos.2 hu.2.1),
      mul_pos hx' (sub_pos.2 hu.2.2), mul_nonneg hy (sub_pos.2 hv.1).le,
      mul_nonneg hy (sub_pos.2 hv.2.1).le, mul_nonneg hy (sub_pos.2 hv.2.2).le]
  let Reach : ℝ × ℝ → Prop := fun p => ∃ s', P.IsFingerMove φ O s s' ∧ HasInterval a e c R s' p
  have hstart : Reach p := ⟨s, (hs.isFingerMove_refl hφ.contMDiff_im).mono (by simp), h⟩
  -- one endpoint is slid, the other stays
  have hslide : ∀ {u₀ r δ : ℝ}, 0 < r → |u₀ - c| + r < R →
      (∀ u u', |u - u₀| < δ → |u' - u₀| < δ → ∀ s, P.IsCrossingSign φ s →
        ∃ (s' : N → ℝ) (ψ : ℝ → ℝ), P.IsFingerMove φ O s s' ∧ StrictMono ψ ∧ ψ u' = u ∧
          (∀ η, r ≤ |η - u₀| → ψ η = η) ∧ ∀ η, |η - c| < R →
            s' (e.symm ((0 : ℝ), (0 : ℝ), η)) = s (e.symm ((0 : ℝ), (0 : ℝ), ψ η))) →
      ∀ {p p' : ℝ × ℝ}, ((|p.1 - u₀| < δ ∧ |p'.1 - u₀| < δ ∧ p'.2 = p.2 ∧ r ≤ |p.2 - u₀|) ∨
        (|p.2 - u₀| < δ ∧ |p'.2 - u₀| < δ ∧ p'.1 = p.1 ∧ r ≤ |p.1 - u₀|)) →
      Reach p → Reach p' := by
    rintro u₀ r δ hr hu₀ hsl p p' hpp ⟨s₁, hm₁, hI₁⟩
    obtain ⟨ψ, s₂, hm₂, hψ, hψ1, hψ2, hfix, hval⟩ : ∃ (ψ : ℝ → ℝ) (s₂ : N → ℝ),
        P.IsFingerMove φ O s₁ s₂ ∧ StrictMono ψ ∧ ψ p'.1 = p.1 ∧ ψ p'.2 = p.2 ∧
        (∀ η, r ≤ |η - u₀| → ψ η = η) ∧ ∀ η, |η - c| < R →
          s₂ (e.symm ((0 : ℝ), (0 : ℝ), η)) = s₁ (e.symm ((0 : ℝ), (0 : ℝ), ψ η)) := by
      rcases hpp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · obtain ⟨s₂, ψ, hm, hψ, hψu, hfix, hval⟩ := hsl _ _ h1 h2 s₁ hm₁.isCrossingSign
        exact ⟨ψ, s₂, hm, hψ, hψu, h3.symm ▸ hfix _ h4, hfix, hval⟩
      · obtain ⟨s₂, ψ, hm, hψ, hψu, hfix, hval⟩ := hsl _ _ h1 h2 s₁ hm₁.isCrossingSign
        exact ⟨ψ, s₂, hm, hψ, h3.symm ▸ hfix _ h4, hψu, hfix, hval⟩
    refine ⟨s₂, (hm₁.trans hm₂).mono (by simp), fun η hη => ?_⟩
    have hψη : |ψ η - c| < R := by
      by_cases hfar : r ≤ |η - u₀|
      · rwa [hfix η hfar]
      · have hlo := hψ (show u₀ - r < η by linarith [(abs_lt.1 (not_le.1 hfar)).1])
        have hhi := hψ (show η < u₀ + r by linarith [(abs_lt.1 (not_le.1 hfar)).2])
        rw [hfix (u₀ - r) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr])] at hlo
        rw [hfix (u₀ + r) (by rw [add_sub_cancel_left, abs_of_pos hr])] at hhi
        have := abs_le.1 (le_refl |u₀ - c|)
        exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [hval η hη, (hI₁ (ψ η) hψη).1, (hI₁ (ψ η) hψη).2, ← hψ1, ← hψ2]
    exact ⟨by simp only [mem_Ioo, hψ.lt_iff_lt], by simp only [hψ.injective.eq_iff]⟩
  refine hD.induction₂' (fun u v => Reach u → Reach v) (fun u hu => ?_)
    (fun _ _ _ _ _ _ h1 h2 h3 => h2 (h1 h3)) hp hq hstart
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r > 0, 4 * r < u.2 - u.1 ∧
      4 * r < u.1 - (c - R) ∧ 4 * r < (c + R) - u.2 := by
    set ν := min (u.2 - u.1) (min (u.1 - (c - R)) ((c + R) - u.2))
    have hν : 0 < ν := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    exact ⟨ν / 8, by linarith, by linarith [min_le_left (u.2 - u.1) (min (u.1 - (c - R)) ((c + R) - u.2))],
      by linarith [((min_le_right _ _).trans (min_le_left _ _) : ν ≤ u.1 - (c - R))],
      by linarith [((min_le_right _ _).trans (min_le_right _ _) : ν ≤ (c + R) - u.2)]⟩
  have hc1 : |u.1 - c| + r < R := by
    rcases abs_cases (u.1 - c) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hc2 : |u.2 - c| + r < R := by
    rcases abs_cases (u.2 - c) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  obtain ⟨δ₁, hδ₁, hsl₁⟩ := C.exists_move_slide hφ hr hc1
  obtain ⟨δ₂, hδ₂, hsl₂⟩ := C.exists_move_slide hφ hr hc2
  set δ := min (min δ₁ δ₂) r
  have hstep : ∀ v w : ℝ × ℝ, dist v u < δ → dist w u < δ → Reach v → Reach w := by
    intro v w hv hw hRv
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hv hw
    have hd1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hd2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hdr : δ ≤ r := min_le_right _ _
    have h1 : Reach (w.1, v.2) := hslide hr hc1 hsl₁ (p := v) (p' := (w.1, v.2)) (Or.inl ⟨by linarith, by linarith, rfl, by
      linarith [(abs_lt.1 hv.2).1, le_abs_self (v.2 - u.1)]⟩) hRv
    exact hslide hr hc2 hsl₂ (p := (w.1, v.2)) (p' := w) (Or.inr ⟨show |v.2 - u.2| < δ₂ by linarith, by linarith, rfl,
      show r ≤ |w.1 - u.2| by linarith [(abs_lt.1 hw.1).2, neg_le_abs (w.1 - u.2)]⟩) h1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hδ)] with v hv
  exact ⟨hstep u v (mem_ball_self hδ) hv, hstep v u hv (mem_ball_self hδ)⟩

/-- **A notch at a prescribed place.** About every point `q` of the rim there are a neighbourhood
and a parametrised interval of the rim in it such that from any crossing sign that crosses the
circle of `q` but not this interval a finger move makes the opposite sign exactly on any smaller
interval. -/
theorem IsSheet.exists_notch (hφ : P.IsSheet φ) {q : N} (hq : q ∈ P.rim φ) {U : Set N}
    (hU : U ∈ 𝓝 q) :
    ∃ (O : Set N) (ρ : ℝ → N), IsOpen O ∧ q ∈ O ∧ O ⊆ U ∧ InjOn ρ (Ioo (-1) 1) ∧
      ContinuousOn ρ (Ioo (-1) 1) ∧ ρ 0 = q ∧ ρ '' Ioo (-1) 1 = O ∩ P.rim φ ∧
      ∀ s, P.IsCrossingSign φ s → (∃ z ∈ connectedComponentIn (P.rim φ) q, s z = 0) →
        (∀ x ∈ O ∩ P.rim φ, s x ≠ 0) → ∀ α β, -1 < α → α < β → β < 1 →
        ∃ s', P.IsFingerMove φ O s s' ∧ ∀ τ ∈ Ioo (-1 : ℝ) 1,
          (s q * s' (ρ τ) < 0 ↔ τ ∈ Ioo α β) ∧ (s' (ρ τ) = 0 ↔ τ = α ∨ τ = β) := by
  obtain ⟨e, c, R, C, hqs, heq, heU⟩ := hφ.exists_rimChart hq one_ne_zero hU
  have hR := C.pos
  set ρ : ℝ → N := fun τ => e.symm ((0 : ℝ), (0 : ℝ), c + R * τ)
  have hin : ∀ τ ∈ Ioo (-1 : ℝ) 1, |c + R * τ - c| < R := fun τ hτ => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hR]
    exact mul_lt_of_lt_one_right hR (abs_lt.2 hτ)
  refine ⟨e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R, ρ, e.isOpen_inter_preimage isOpen_ball,
    ⟨hqs, by rw [mem_preimage, heq]; exact mem_ball_self hR⟩, fun x hx => heU hx.1,
    fun t ht u hu h => ?_, ?_, by simp [ρ, ← heq, e.left_inv hqs], ?_, ?_⟩
  · have h' := congrArg (fun x => (e x).2.2) h
    simp only [ρ, e.right_inv (C.ball_subset (C.symm_mem_rim (hin t ht)).1),
      e.right_inv (C.ball_subset (C.symm_mem_rim (hin u hu)).1)] at h'
    exact mul_left_cancel₀ hR.ne' (add_left_cancel h')
  · exact e.continuousOn_symm.comp (by fun_prop)
      fun τ hτ => C.ball_subset (C.symm_mem_rim (hin τ hτ)).1
  · refine Subset.antisymm ?_ fun x ⟨⟨hxs, hxB⟩, hxr⟩ => ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      have hv := (C.symm_mem_rim (hin τ hτ)).1
      exact ⟨⟨e.map_target (C.ball_subset hv),
        by rw [mem_preimage, e.right_inv (C.ball_subset hv)]; exact hv⟩,
        (C.symm_mem_rim (hin τ hτ)).2⟩
    · obtain ⟨h1, h2⟩ := (C.mem_rim_iff x hxs).1 hxr
      simp only [mem_preimage, mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] at hxB
      refine ⟨((e x).2.2 - c) / R, abs_lt.1 ?_, ?_⟩
      · rw [abs_div, abs_of_pos hR, div_lt_one hR]; exact hxB.2.2
      · show e.symm ((0 : ℝ), (0 : ℝ), c + R * (((e x).2.2 - c) / R)) = x
        rw [mul_div_cancel₀ _ hR.ne', add_sub_cancel, show ((0 : ℝ), (0 : ℝ), (e x).2.2) = e x from
          Prod.ext h1.symm (Prod.ext h2.symm rfl), e.left_inv hxs]
  intro s hs ⟨z, hz, hz0⟩ hfree α β hα hαβ hβ
  set O : Set N := e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R with hOdef
  have haxis : ∀ η, |η - c| < R → e.symm ((0 : ℝ), (0 : ℝ), η) ∈ O ∩ P.rim φ := fun η hη => by
    have hv := (C.symm_mem_rim hη).1
    exact ⟨⟨e.map_target (C.ball_subset hv),
      by rw [mem_preimage, e.right_inv (C.ball_subset hv)]; exact hv⟩, (C.symm_mem_rim hη).2⟩
  have hq0 : e.symm ((0 : ℝ), (0 : ℝ), c) = q := by rw [← heq, e.left_inv hqs]
  have hsq : s q ≠ 0 := hfree q ⟨⟨hqs, by rw [mem_preimage, heq]; exact mem_ball_self hR⟩, hq⟩
  have hline : ∀ η, |η - c| < R → 0 < s q * s (e.symm ((0 : ℝ), (0 : ℝ), η)) := fun η hη => by
    have hcont : ContinuousOn (fun u => s q * s (e.symm ((0 : ℝ), (0 : ℝ), u))) {u | |u - c| < R} :=
      continuousOn_const.mul (hs.contMDiff.continuous.comp_continuousOn
        (e.continuousOn_symm.comp (by fun_prop) fun u hu => C.ball_subset (C.symm_mem_rim hu).1))
    have hpre : IsPreconnected {u : ℝ | |u - c| < R} := by
      convert isPreconnected_Ioo (a := c - R) (b := c + R) using 1
      ext u
      simp only [Set.mem_ofPred_eq, mem_Ioo, abs_lt]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    by_contra hle
    obtain ⟨u, hu, hu0⟩ := hpre.intermediate_value (a := η) (b := c) hη (by simpa using hR) hcont
      ⟨not_lt.1 hle, by simpa [hq0] using (mul_self_pos.2 hsq).le⟩
    exact hfree _ (haxis u hu) ((mul_eq_zero.1 hu0).resolve_left hsq)
  obtain ⟨a, e', C', hsign, hsymm, hsub, htend⟩ : ∃ (a : ℝ)
      (e' : OpenPartialHomeomorph N (ℝ × ℝ × ℝ)), P.IsRimChart φ a e' c R ∧ 0 < a * s q ∧
      (∀ η, e'.symm ((0 : ℝ), (0 : ℝ), η) = e.symm ((0 : ℝ), (0 : ℝ), η)) ∧
      e'.source ∩ e' ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R ⊆ O ∧ q ∈ e'.source := by
    rcases lt_or_gt_of_ne hsq with h | h
    · refine ⟨-1, _, C.neg, by linarith, fun η => ?_, ?_, hqs⟩
      · simp
      · rintro y ⟨hy, hyB⟩
        refine ⟨hy, ?_⟩
        simp only [mem_preimage, mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] at hyB ⊢
        simpa using hyB
    · exact ⟨1, e, C, by linarith, fun η => rfl, Subset.rfl, hqs⟩
  have hasign : ∀ r : ℝ, (a * r < 0 ↔ s q * r < 0) := fun r => by
    constructor <;> intro h <;> by_contra hcon <;>
      nlinarith [mul_pos hsign (mul_self_pos.2 (show r ≠ 0 by rintro rfl; simp at h))]
  have hne : ∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ)
      (e'.symm ((0 : ℝ), t, c)), a * s w < 0 := by
    have ha0 : a ≠ 0 := C'.ne_zero
    have h0 : Tendsto (fun t : ℝ => ((0 : ℝ), t, c)) (𝓝[<] (0 : ℝ))
        (𝓝 ((0 : ℝ), (0 : ℝ), c)) :=
      ((by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t, c)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have htgt := C'.ball_subset (mem_ball_self C'.pos)
    have hlim : Tendsto (fun t => e'.symm ((0 : ℝ), t, c)) (𝓝[<] (0 : ℝ))
        (𝓝[P.edge \ P.rim φ] q) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hq0, ← hsymm]
        exact (e'.continuousAt_symm htgt).tendsto.comp h0
      · filter_upwards [h0.eventually (e'.open_target.mem_nhds htgt), self_mem_nhdsWithin]
          with t ht htneg
        have h1 := C'.fst_eq _ (e'.map_target ht)
        rw [e'.right_inv ht] at h1
        refine ⟨h1.symm, fun h => ?_⟩
        have h2 := ((C'.mem_rim_iff _ (e'.map_target ht)).1 h).2
        rw [e'.right_inv ht] at h2
        exact (ne_of_lt htneg) h2
    exact hlim.eventually (hs.eventually_exists_sign hφ hz hz0 ha0)
  obtain ⟨s₁, α₁, β₁, hm₁, hα₁, h₁, hβ₁, hpat⟩ := C'.exists_move_push hφ hs hR
    (fun η hη => by
      have h := hline η hη
      rw [hsymm]
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with hc | hc
      · exact absurd ((hasign _).1 hc) h.not_gt
      · exact (mul_ne_zero C'.ne_zero (right_ne_zero_of_mul h.ne')) hc) hne
  obtain ⟨s', hm₂, hI⟩ := C'.exists_move_interval hφ hm₁.isCrossingSign (p := (α₁, β₁))
    (q := (c + R * α, c + R * β)) ⟨hα₁, h₁, hβ₁⟩
    ⟨by nlinarith, by nlinarith, by nlinarith⟩ hpat
  refine ⟨s', (hm₁.trans hm₂).mono ?_, fun τ hτ => ?_⟩
  · exact inter_subset_left.trans (union_subset hsub hsub)
  · obtain ⟨h1, h2⟩ := hI (c + R * τ) (hin τ hτ)
    rw [hsymm] at h1 h2
    refine ⟨((hasign _).symm.trans h1).trans ?_, h2.trans ?_⟩
    · simp only [mem_Ioo, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left hR]
    · simp only [add_right_inj, mul_right_inj' hR.ne']

/-- **Notches at prescribed places.** Finitely many points of the rim with disjoint neighbourhoods
have parametrised intervals on which a crossing sign that crosses every circle, but none of them,
gets the opposite sign exactly on prescribed smaller intervals by one finger move, and then still
crosses every circle. -/
theorem IsSheet.exists_notches (hφ : P.IsSheet φ) {ι : Type*} [Finite ι] {q : ι → N}
    (hq : ∀ i, q i ∈ P.rim φ) {U : ι → Set N} (hU : ∀ i, U i ∈ 𝓝 (q i))
    (hdisj : Pairwise (Disjoint on U)) :
    ∃ (O : ι → Set N) (ρ : ι → ℝ → N), (∀ i, IsOpen (O i) ∧ q i ∈ O i ∧ O i ⊆ U i ∧
        InjOn (ρ i) (Ioo (-1) 1) ∧ ContinuousOn (ρ i) (Ioo (-1) 1) ∧ ρ i 0 = q i ∧
        ρ i '' Ioo (-1) 1 = O i ∩ P.rim φ) ∧
      ∀ s, P.IsCrossingSign φ s →
        (∀ x ∈ P.rim φ, ∃ z ∈ connectedComponentIn (P.rim φ) x, s z = 0) →
        (∀ i, ∀ x ∈ O i ∩ P.rim φ, s x ≠ 0) →
        ∀ α β : ι → ℝ, (∀ i, -1 < α i ∧ α i < β i ∧ β i < 1) →
        ∃ s', P.IsFingerMove φ (⋃ i, O i) s s' ∧
          (∀ i, ∀ τ ∈ Ioo (-1 : ℝ) 1, (s (q i) * s' (ρ i τ) < 0 ↔ τ ∈ Ioo (α i) (β i)) ∧
            (s' (ρ i τ) = 0 ↔ τ = α i ∨ τ = β i)) ∧
          ∀ x ∈ P.rim φ, ∃ z ∈ connectedComponentIn (P.rim φ) x, s' z = 0 := by
  classical
  choose O ρ hO hqO hOU hinj hcont hρ0 hρ hnotch using fun i => hφ.exists_notch (hq i) (hU i)
  refine ⟨O, ρ, fun i => ⟨hO i, hqO i, hOU i, hinj i, hcont i, hρ0 i, hρ i⟩,
    fun s hs hall hfree α β hαβ => ?_⟩
  have hsep : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    (hdisj hij).mono (hOU i) (hOU j)
  have := Fintype.ofFinite ι
  suffices ∀ T : Finset ι, ∃ s', P.IsFingerMove φ (⋃ i ∈ T, O i) s s' ∧
      (∀ i ∈ T, ∀ τ ∈ Ioo (-1 : ℝ) 1, (s (q i) * s' (ρ i τ) < 0 ↔ τ ∈ Ioo (α i) (β i)) ∧
        (s' (ρ i τ) = 0 ↔ τ = α i ∨ τ = β i)) ∧
      ∀ x ∈ P.rim φ, ∃ z ∈ connectedComponentIn (P.rim φ) x, s' z = 0 by
    obtain ⟨s', h1, h2, h3⟩ := this Finset.univ
    exact ⟨s', h1.mono (by simp), fun i => h2 i (Finset.mem_univ i), h3⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    exact ⟨s, (hs.isFingerMove_refl hφ.contMDiff_im).mono (by simp), by simp, hall⟩
  | @insert j T hj ih =>
    obtain ⟨s₁, hm₁, hpat, hall₁⟩ := ih
    have hsame : ∀ x ∈ O j ∩ P.rim φ, s₁ x = s x := fun x hx =>
      (hm₁.eventuallyEq x hx.2 (by
        simp only [mem_iUnion, not_exists]
        exact fun i hi h => disjoint_left.1 (hsep j i fun hji => hj (hji ▸ hi)) hx.1 h)
        ).self_of_nhds
    have hfree₁ : ∀ x ∈ O j ∩ P.rim φ, s₁ x ≠ 0 := fun x hx => hsame x hx ▸ hfree j x hx
    obtain ⟨s', hm', hpat'⟩ := hnotch j s₁ hm₁.isCrossingSign (hall₁ _ (hq j)) hfree₁
      (α j) (β j) (hαβ j).1 (hαβ j).2.1 (hαβ j).2.2
    refine ⟨s', (hm₁.trans hm').mono ?_, fun i hi => ?_, fun x hx => ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union, mem_inter_iff] at hx ⊢
      tauto
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hsame _ ⟨hqO i, hq i⟩]
        exact hpat'
      · intro τ hτ
        have hmem : ρ i τ ∈ O i ∩ P.rim φ := hρ i ▸ mem_image_of_mem _ hτ
        rw [(hm'.eventuallyEq _ hmem.2 fun h =>
          disjoint_left.1 (hsep i j fun hij => hj (hij ▸ hi)) hmem.1 h).self_of_nhds]
        exact hpat i hi τ hτ
    · obtain ⟨z, hz, hz0⟩ := hall₁ x hx
      have hzr := connectedComponentIn_subset _ _ hz
      refine ⟨z, hz, ?_⟩
      rw [(hm'.eventuallyEq z hzr fun h => hfree₁ z ⟨h, hzr⟩ hz0).self_of_nhds]
      exact hz0

end Canon.Sutured.Piece

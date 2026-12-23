/-
The chord of a limit sheet is the composite of the chords of the late sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.ChordsAtHeight
import Canon.Lemmas.BorderedFloer.Strips.East.LimitSheets

/-!
# The chord of a limit sheet

Let sheets of simple curves converge to a sheet of a simple curve that meets the puncture at most
at the centre, their punctures running to the centre.  Along a subsequence they carry there
constant composable chords, none exactly if the limit sheet misses the puncture, and otherwise the
chord of the limit begins where the first of them begins and ends where the last of them ends.

## Main results

* `BorderedFloer.Strips.East.chord_eq_of_forms`: the normal form determines the chord.
* `BorderedFloer.Strips.East.exists_sheet_chords`: the chords of a converging sheet.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Equal exponentials have equal arguments. -/
theorem exp_im_eq_of_exp_eq {W W' : ℂ} (h : Complex.exp W = Complex.exp W') :
    Complex.exp ((W.im : ℂ) * Complex.I) = Complex.exp ((W'.im : ℂ) * Complex.I) := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  have him : W.im = W'.im + m * (2 * π) := by simpa [mul_assoc] using congrArg Complex.im hm
  rw [him]
  push_cast
  ring

/-- **The normal form determines the chord.**  Two normal forms that agree on the axis near the
origin have the same initial and the same final angle. -/
theorem chord_eq_of_forms {c : Fin (4 * k) × Fin (4 * k)} {a b : Fin (4 * k)} {g g₀ : ℂ → ℂ}
    {r : ℝ} (hr : 0 < r) (hg : ∀ s : ℝ, |s| < r → (g s).im = 0 ∧ (g₀ s).im = 0)
    (he : ∀ s : ℝ, |s| < r → s ≠ 0 →
      Complex.exp ((H.angle c.2 : ℂ) * Complex.I + (exponent H c : ℂ) * upperLog s + g s) =
        Complex.exp ((H.angle b : ℂ) * Complex.I +
          (((H.angle a - H.angle b) / π : ℝ) : ℂ) * upperLog s + g₀ s)) :
    c = (a, b) := by
  have hrange : ∀ p, H.angle p ∈ Ioc (-(2 * π)) 0 := fun p =>
    ⟨(H.angle_spec.2 p).1, (H.angle_spec.2 p).2.le⟩
  have harg : ∀ s : ℝ, |s| < r → s ≠ 0 → ∀ l, (upperLog (s : ℂ)).im = l →
      Complex.exp (((H.angle c.2 + exponent H c * l : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((H.angle b + (H.angle a - H.angle b) / π * l : ℝ) : ℂ) * Complex.I) :=
    fun s hs hs0 l hl => by
      have h := exp_im_eq_of_exp_eq (he s hs hs0)
      simpa [(hg s hs).1, (hg s hs).2, hl] using h
  have hpos := harg (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith) (half_pos hr).ne' 0
    (upperLog_im_of_pos (by simp) (by simp; linarith))
  have hneg := harg (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
    (neg_ne_zero.2 (half_pos hr).ne') π (upperLog_im_of_neg (by simp) (by simp; linarith))
  simp only [mul_zero, add_zero] at hpos
  rw [exponent, div_mul_cancel₀ _ Real.pi_pos.ne', div_mul_cancel₀ _ Real.pi_pos.ne',
    add_sub_cancel, add_sub_cancel] at hneg
  exact Prod.ext (H.angle_spec.1.injective (EastInfinity.eq_angle_of_exp_eq (hrange _) hneg))
    (H.angle_spec.1.injective (EastInfinity.eq_angle_of_exp_eq (hrange _) hpos))

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {J : H.StructureFamily}
  {x y : ℕ → H.Generator} {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : ∀ n, Set (X n)} {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ}
  {X₀ : Type} [TopologicalSpace X₀] [ChartedSpace (EuclideanHalfSpace 2) X₀]
  {x₀ y₀ : H.Generator} {ρs₀ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm₀ Pp₀ E₀ : Set X₀}
  {u₀ : X₀ → H.Surface} {v₀ : X₀ → ℂ}

/-- **The chords of a converging sheet.** -/
theorem exists_sheet_chords
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀) {t R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    {σ : ∀ n, ℂ → X n} (hσ : ∀ n, IsSheet (Pm n) (Pp n) (v n) t R (σ n)) {σ₀ : ℂ → X₀}
    (hσ₀ : IsSheet Pm₀ Pp₀ v₀ t R σ₀)
    (hne : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, σ₀ ζ ∈ E₀ → ζ = 0)
    (hlim : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Tendsto
      (fun a : ℕ × ℂ => u a.1 (σ a.1 a.2))
      (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}] ζ) (𝓝 (u₀ (σ₀ ζ))))
    (hE : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s : ℝ, |s| < R → σ n s ∈ E n → |s| < ε)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    ∃ (ψ : ℕ → ℕ) (r : ℝ) (m : ℕ) (c : Fin m → Fin (4 * k) × Fin (4 * k))
      (q : ℕ → Fin m → ℝ), StrictMono ψ ∧ 0 < r ∧ r ≤ R ∧
      (∀ n, StrictMono (q n) ∧ (∀ j, |q n j| < r ∧
        H.HasChord (u (ψ n)) (σ (ψ n) (q n j)) (c j)) ∧
        ∀ s : ℝ, |s| < r → (σ (ψ n) s ∈ E (ψ n) ↔ ∃ j, q n j = s)) ∧
      (∀ j j' : Fin m, (j : ℕ) + 1 = j' → (c j).2 = (c j').1) ∧
      (σ₀ 0 ∈ E₀ ↔ 0 < m) ∧
      (∀ hm : 0 < m, H.HasChord u₀ (σ₀ 0) ((c ⟨0, hm⟩).1, (c ⟨m - 1, by omega⟩).2)) ∧
      (0 < m → ∀ n, ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im},
        u (ψ n) (σ (ψ n) ζ) ∈ V ∩ H.endChart.source) := by
  classical
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im} with hD
  have h0D : (0 : ℂ) ∈ D := ⟨mem_ball_self hR0, le_refl (0 : ℝ)⟩
  have huc : ContinuousOn (fun ζ => u₀ (σ₀ ζ)) D :=
    h₀.continuous.1.comp_continuousOn hσ₀.continuousOn
  by_cases hp : σ₀ 0 ∈ E₀
  · -- the sheets lie in the chart
    have hU0 : u₀ (σ₀ 0) = H.puncture := (h₀.eq_puncture_iff _).2 hp
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ((hlim 0 h0D).eventually
      (show V ∩ H.endChart.source ∈ 𝓝 (u₀ (σ₀ 0)) by
        rw [hU0]; exact inter_mem hV (H.endChart.open_source.mem_nhds H.endChart_spec.1)))
    obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhdsWithin_iff.1 hQ
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hP
    set R' := min δ R
    have hR'0 : 0 < R' := lt_min hδ hR0
    have hsub : ball (0 : ℂ) R' ∩ {ζ : ℂ | 0 ≤ ζ.im} ⊆ D :=
      inter_subset_inter_left _ (ball_subset_ball (min_le_right _ _))
    obtain ⟨r, ψ, m, c, q, g₀, hr, hrR, hψ, hq, hlink, -, -, hg₀s, hform⟩ :=
      exists_limit_log (X := fun n => X (n₁ + n)) (σ := fun n => σ (n₁ + n))
        (U := fun ζ => u₀ (σ₀ ζ)) (fun n => hc (n₁ + n)) hR'0 ((min_le_right _ _).trans hR)
        (fun n => (hσ (n₁ + n)).mono (min_le_right δ R)) (huc.mono hsub) hU0
        (fun ζ hζ hζ0 e => hζ0 (hne ζ (hsub hζ) ((h₀.eq_puncture_iff _).1 e)))
        (fun ζ hζ => by
          exact (hlim ζ (hsub hζ)).comp (f := fun a : ℕ × ℂ => (n₁ + a.1, a.2))
            (((tendsto_atTop_mono (fun n => Nat.le_add_left n n₁) tendsto_id).comp
              tendsto_fst).prodMk ((tendsto_id.mono_left (nhdsWithin_mono _ hsub)).comp
                tendsto_snd)))
        (fun ε hε => ((tendsto_atTop_mono (fun n => Nat.le_add_left n n₁) tendsto_id).eventually
          (hE ε hε)).mono fun n hn s hs hs' => hn s (hs.trans_le (min_le_right _ _)) hs') hV hJ
    obtain ⟨t', lab, -, -, hlab⟩ := h₀.chords
    set d := (lab ⟨_, hp⟩).2
    have hd : H.HasChord u₀ (σ₀ 0) d := (hlab ⟨_, hp⟩).2
    obtain ⟨r', hr', -, g, -, hgre, hlog⟩ := hσ₀.exists_log_at h₀.toIsCurveData hR0 hR hV hJ hp hd
    have hr₂ := lt_min hr hr'
    have hmem : ∀ s : ℝ, |s| < min r r' → (s : ℂ) ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im} ∧
        (s : ℂ) ∈ ball (0 : ℂ) r' ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun s hs =>
      ⟨⟨by simpa using hs.trans_le (min_le_left _ _), show (0 : ℝ) ≤ (s : ℂ).im by simp⟩,
        by simpa using hs.trans_le (min_le_right _ _), show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    have hdc : d = ((c 0).1, (c (Fin.last m)).2) := chord_eq_of_forms (g := g) (g₀ := g₀) hr₂
      (fun s hs => ⟨hgre _ (hmem s hs).2.1 (by simp), Complex.conj_eq_iff_im.1 (by
        have := hg₀s _ (hmem s hs).1.1
        rwa [Complex.conj_ofReal, eq_comm] at this)⟩) fun s hs hs0 => by
        rw [← ((hlog _ (hmem s hs).2).2 (by simpa using hs0)),
          (hform _ (hmem s hs).1).2 (by simpa using hs0)]
    refine ⟨fun n => n₁ + ψ n, r, m + 1, c, q, fun a b hab => Nat.add_lt_add_left (hψ hab) n₁,
      hr, hrR.trans (min_le_right _ _), hq, fun j j' hjj => ?_, iff_of_true hp (Nat.succ_pos m),
      fun _ => ?_, fun _ n ζ hζ => hPQ (hn₁ _ (Nat.le_add_right _ _))
        (hδQ ⟨ball_subset_ball (hrR.trans (min_le_left _ _)) hζ.1,
          hsub ⟨ball_subset_ball hrR hζ.1, hζ.2⟩⟩)⟩
    · have hj : (j : ℕ) < m := by omega
      have := hlink ⟨j, hj⟩
      rwa [show (⟨j, hj⟩ : Fin m).castSucc = j from rfl,
        show (⟨j, hj⟩ : Fin m).succ = j' from Fin.ext hjj] at this
    · rw [hdc] at hd
      exact hd
  · have hnp : u₀ (σ₀ 0) ≠ H.puncture := fun e => hp ((h₀.eq_puncture_iff _).1 e)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
      ((hlim 0 h0D).eventually (isClosed_singleton.isOpen_compl.mem_nhds hnp))
    obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhdsWithin_iff.1 hQ
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hP
    refine ⟨fun n => n₁ + n, min δ R, 0, Fin.elim0, fun _ => Fin.elim0,
      fun a b hab => Nat.add_lt_add_left hab n₁, lt_min hδ hR0, min_le_right _ _,
      fun n => ⟨fun j => j.elim0, fun j => j.elim0, fun s hs =>
        ⟨fun he => ?_, fun ⟨j, _⟩ => j.elim0⟩⟩, fun j => j.elim0, iff_of_false hp (lt_irrefl 0),
      fun hm => absurd hm (lt_irrefl 0), fun hm => absurd hm (lt_irrefl 0)⟩
    refine absurd (((hc (n₁ + n)).eq_puncture_iff _).2 he) (hPQ (hn₁ _ (Nat.le_add_right _ _))
      (hδQ ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_,
        show (0 : ℝ) ≤ (s : ℂ).im by simp⟩))
    · show ‖((s : ℝ) : ℂ)‖ < δ
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs.trans_le (min_le_left _ _)
    · show ‖((s : ℝ) : ℂ)‖ < R
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs.trans_le (min_le_right _ _)

end BorderedFloer.Strips.East

end

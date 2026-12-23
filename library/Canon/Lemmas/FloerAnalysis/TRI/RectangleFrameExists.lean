/-
Frames along the strip of a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrames

/-!
# Frames with four boundary conditions

A smooth field of idempotents on the strip that is constant at both ends and near the punctures
`0` and `(0, h)`, with subspaces preserved along the four edges, has a frame on the strip without
the punctures that carries the four subspaces to the real vectors, does not depend on the time
far out, near either puncture depends only on a given function of the position relative to it,
and is prescribed at the upper end.  One step does both punctures: a frame valid on the whole
strip is switched at a puncture and continued below it by another such frame; the second step
starts from what the first leaves below `(0, h)`.

## Main definitions

* `FloerAnalysis.IsRectangleFrame`: the properties of the frame.

## Main results

* `FloerAnalysis.exists_switchedStep`: the step at one puncture.
* `FloerAnalysis.exists_rectangleFrame`: the frame.
-/

open Set Filter Metric
open scoped ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A frame `Λ` on the open set `Ω` around the strip without the punctures for the field `N` that
is `Pv` high up, `Px` low down and `Py`, `Pz` near the punctures: injective on the fixed vectors,
also a little off the strip at the ends, static beyond `R + 1`, within `ε` of a puncture
depending only on `κ` of the position relative to it, and carrying the four subspaces to the
real vectors along the four edges. -/
structure IsRectangleFrame (h : ℝ) (N : ℝ × ℝ → V →L[ℝ] V) (Px Py Pz Pv : V →L[ℝ] V)
    (Wa Wb Wc Wd : Submodule ℝ V) (κ : ℝ × ℝ → ℝ) (R δ ε : ℝ) (Ω : Set (ℝ × ℝ))
    (Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)) : Prop where
  delta_pos : 0 < δ
  eps_pos : 0 < ε
  isOpen : IsOpen Ω
  subset_domain : rectangleStrip h ⊆ Ω
  mem_of_far : ∀ p : ℝ × ℝ, R < |p.2| → p ∈ Ω
  contDiffOn : ContDiffOn ℝ ∞ Λ Ω
  injective : ∀ p ∈ rectangleStrip h, ∀ v, N p v = v → Λ p v = 0 → v = 0
  static_pos : ∀ s t t' : ℝ, R + 1 ≤ t → R + 1 ≤ t' → Λ (s, t) = Λ (s, t')
  static_neg : ∀ s t t' : ℝ, t ≤ -(R + 1) → t' ≤ -(R + 1) → Λ (s, t) = Λ (s, t')
  injective_pos : ∀ s ∈ Ioo (-δ) (1 + δ), ∀ t, R + 1 ≤ t →
    ∀ v, Pv v = v → Λ (s, t) v = 0 → v = 0
  injective_neg : ∀ s ∈ Ioo (-δ) (1 + δ), ∀ t, t ≤ -(R + 1) →
    ∀ v, Px v = v → Λ (s, t) v = 0 → v = 0
  injective_first : ∀ p : ℝ × ℝ, ‖p‖ < ε → ∀ v, Py v = v → Λ p v = 0 → v = 0
  injective_second : ∀ p : ℝ × ℝ, ‖p‖ < ε → ∀ v, Pz v = v → Λ (p + (0, h)) v = 0 → v = 0
  static_first : ∀ p q : ℝ × ℝ, ‖p‖ < ε → ‖q‖ < ε → κ p = κ q → Λ p = Λ q
  static_second : ∀ p q : ℝ × ℝ, ‖p‖ < ε → ‖q‖ < ε → κ p = κ q →
    Λ (p + (0, h)) = Λ (q + (0, h))
  mapsTo_one : ∀ t, MapsTo (Λ (1, t)) Wa (CR.realSubspace d)
  mapsTo_lower : ∀ t < (0 : ℝ), MapsTo (Λ (0, t)) Wb (CR.realSubspace d)
  mapsTo_middle : ∀ t : ℝ, 0 < t → t < h → MapsTo (Λ (0, t)) Wc (CR.realSubspace d)
  mapsTo_upper : ∀ t : ℝ, h < t → MapsTo (Λ (0, t)) Wd (CR.realSubspace d)

variable [FiniteDimensional ℝ V] {N : ℝ × ℝ → V →L[ℝ] V}

/-- **The step at a puncture.**  A frame `U` valid on the whole strip, real on `Wα` on the right
and on `Wγ` at the origin, is switched at the origin, where the field is `Py`, to make `Wβ` real
below, and continued downwards by a frame `D` valid on the whole strip: the result is `U` from
`r` on and `D` up to `-r`. -/
theorem exists_switchedStep {O : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} (hO : IsOpen O)
    (hOsub : triangleStrip ⊆ O) (hκ : ContDiffOn ℝ ∞ κ O) (hlow : ∀ t < (0 : ℝ), κ (0, t) = 1)
    (hup : ∀ t > (0 : ℝ), κ (0, t) = 0) (hN : ContDiffOn ℝ ∞ N strip)
    (hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v) {R : ℝ} (hR : 0 ≤ R)
    (hclN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N (s, GLUA.clampTime R t) = N (s, t)) {r : ℝ} (hr : 0 < r)
    {Py : V →L[ℝ] V} (hzero : ∀ p ∈ strip, ‖p‖ < r → N p = Py) {Wα Wβ Wγ : Submodule ℝ V}
    (hNα : ∀ t, MapsTo (N (1, t)) Wα Wα) (hNβ : MapsTo (N (0, 0)) Wβ Wβ)
    {U : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)} (hU : ContDiff ℝ ∞ U)
    {J : Set ℝ} (hJ : Icc (-r) r ⊆ J)
    (hUinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ J, ∀ v, N (s, t) v = v → U (s, t) v = 0 → v = 0)
    (hUN : ∀ v, U (0, 0) v = U (0, 0) (Py v))
    (hUα : ∀ t, MapsTo (U (1, t)) Wα (CR.realSubspace d))
    (hUγ : MapsTo (U (0, 0)) Wγ (CR.realSubspace d))
    {j : (Fin d → ℝ) →ₗ[ℝ] V} (hj : Function.Injective j)
    (hjγ : ∀ a, j a ∈ Wγ ∧ Py (j a) = j a) (hβγ : ∀ v ∈ Wβ, v ∈ Wγ → Py v = v → v = 0) :
    ∃ (D Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)) (Ω : Set (ℝ × ℝ)) (ε : ℝ),
      ContDiff ℝ ∞ D ∧
      (∀ s t t' : ℝ, t ≤ -(R + 1) → t' ≤ -(R + 1) → D (s, t) = D (s, t')) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ (0 : ℝ), ∀ v, N (s, t) v = v → D (s, t) v = 0 → v = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, D (s, t) v = D (s, t) (N (s, t) v)) ∧
      (∀ t, MapsTo (D (1, t)) Wα (CR.realSubspace d)) ∧
      (∀ t, (∀ t' ∈ uIcc (GLUA.clampTime R t) 0, MapsTo (N (0, t')) Wβ Wβ) →
        MapsTo (D (0, t)) Wβ (CR.realSubspace d)) ∧
      0 < ε ∧ ε ≤ r ∧ IsOpen Ω ∧ triangleStrip ⊆ Ω ∧ (∀ p : ℝ × ℝ, r < |p.2| → p ∈ Ω) ∧
      ContDiffOn ℝ ∞ Λ Ω ∧ (∀ p ∈ triangleStrip, p.2 ∈ J ∨ p.2 ≤ -r →
        ∀ v, N p v = v → Λ p v = 0 → v = 0) ∧
      (∀ p : ℝ × ℝ, r ≤ p.2 → Λ p = U p) ∧ (∀ p : ℝ × ℝ, p.2 ≤ -r → Λ p = D p) ∧
      (∀ p : ℝ × ℝ, ‖p‖ < ε → ∀ v, Py v = v → Λ p v = 0 → v = 0) ∧
      (∀ p q : ℝ × ℝ, ‖p‖ < ε → ‖q‖ < ε → κ p = κ q → Λ p = Λ q) ∧
      (∀ t, MapsTo (Λ (1, t)) Wα (CR.realSubspace d)) ∧
      (∀ t < (0 : ℝ), MapsTo (D (0, t)) Wβ (CR.realSubspace d) →
        MapsTo (Λ (0, t)) Wβ (CR.realSubspace d)) ∧
      ∀ t : ℝ, 0 < t → MapsTo (U (0, t)) Wγ (CR.realSubspace d) →
        MapsTo (Λ (0, t)) Wγ (CR.realSubspace d) := by
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, ((s, t) : ℝ × ℝ) ∈ strip :=
    fun hs t => ⟨hs, mem_univ _⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the switch
  have hN0 : N (0, 0) = Py :=
    hzero _ (hmem h0 0) (by rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, norm_zero]; exact hr)
  set U₀ := U (0, 0) with hU₀
  have hU₀inj : ∀ v, Py v = v → U₀ v = 0 → v = 0 := fun v hv =>
    hUinj 0 h0 0 (hJ ⟨neg_nonpos.2 hr.le, hr.le⟩) v (by rw [hN0]; exact hv)
  have hY : Disjoint (Wβ.map (U₀ : V →ₗ[ℝ] (Fin d → ℂ))) (CR.realSubspace d) := by
    rw [Submodule.disjoint_def]
    rintro w ⟨v, hv, rfl⟩ hw
    have hPv : Py (Py v) = Py v := by rw [← hN0]; exact hid _ (hmem h0 0) v
    have hUP : U₀ (Py v) = U₀ v := (hUN v).symm
    have hvβ : Py v ∈ Wβ := by rw [← hN0]; exact hNβ hv
    set re' : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℝ) :=
      LinearMap.pi fun k => Complex.reLm.comp (LinearMap.proj k)
    have hreal : ∀ a, U₀ (j a) ∈ CR.realSubspace d := fun a => hUγ (hjγ a).1
    have hext : ∀ x ∈ CR.realSubspace d, ∀ y ∈ CR.realSubspace d, re' x = re' y → x = y :=
      fun x hx y hy h => funext fun k => Complex.ext (by simpa [re'] using congrFun h k)
        ((hx k).trans (hy k).symm)
    have hbi : Function.Surjective (re' ∘ₗ (U₀ : V →ₗ[ℝ] (Fin d → ℂ)) ∘ₗ j) := by
      refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
      refine hj ((hU₀inj _ (hjγ a).2 (hext _ (hreal a) _ (CR.realSubspace d).zero_mem ?_)).trans
        (map_zero j).symm)
      exact ha.trans (map_zero re').symm
    obtain ⟨a, ha⟩ := hbi (re' (U₀ v))
    have he : U₀ (Py v) = U₀ (j a) := hUP.trans (hext _ hw _ (hreal a) ha.symm)
    have hja : Py v = j a := sub_eq_zero.1 (hU₀inj _ (by simp [hPv, (hjγ a).2]) (by simp [he]))
    show U₀ v = 0
    rw [← hUP, hβγ _ hvβ (hja ▸ (hjγ a).1) hPv, map_zero]
  by_contra hG
  obtain ⟨γ, hγs, hγi, hγ0, hγ1⟩ := exists_switch hY
  have hswitch : ∀ v ∈ Wβ, γ 1 (U₀ v) ∈ CR.realSubspace d := fun v hv => hγ1 _ ⟨v, hv, rfl⟩
  have hγz : ∀ τ x, γ τ x = 0 → x = 0 := fun τ x h => hγi τ (h.trans (map_zero _).symm)
  -- the upper part made constant near the origin
  obtain ⟨U', χ, r₁, hr₁, hr₁r, hU's, hU'eq, hχ1, hχ0, hU'inj'⟩ :=
    exists_constant_near hU (P := Py) hU₀inj (lt_min hr one_pos)
  have hU'inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ J, ∀ v, N (s, t) v = v → U' (s, t) v = 0 → v = 0 :=
    fun s hs t ht v hv => hU'inj' (s, t) v (hUinj s hs t ht v hv) fun h => by
      rwa [← hzero _ (hmem hs t) (h.trans_le (min_le_left _ _))]
  have hU'zero : ∀ p : ℝ × ℝ, ‖p‖ ≤ r₁ → U' p = U₀ := fun p hp =>
    ContinuousLinearMap.ext fun v => by
    simp [hU'eq, hχ1 p hp, hU₀, show ((0, 0) : ℝ × ℝ) = 0 from rfl]
  have hU'far : ∀ p : ℝ × ℝ, min r 1 ≤ ‖p‖ → U' p = U p := fun p hp =>
    ContinuousLinearMap.ext fun v => by simp [hU'eq, hχ0 p hp]
  have hU'α : ∀ t, MapsTo (U' (1, t)) Wα (CR.realSubspace d) := fun t => by
    rw [hU'far (1, t) ((min_le_right _ _).trans (le_trans (by simp) (norm_fst_le ((1 : ℝ), t))))]
    exact hUα t
  -- the lower part
  set σ : ℝ → ℝ := profile (1 / 3) (2 / 3)
  set D' : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p => (γ (σ p.1)).comp (U' p)
  have hD's : ContDiff ℝ ∞ D' :=
    (hγs.comp ((contDiff_profile _ _).comp contDiff_fst)).clm_comp hU's
  have hD'inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, N (s, 0) v = v → D' (s, 0) v = 0 → v = 0 :=
    fun s hs v hv h => hU'inj s hs 0 (hJ ⟨neg_nonpos.2 hr.le, hr.le⟩) v hv (hγz _ _ h)
  obtain ⟨D, hDs, -, hDneg, hDinj', hDmaps, hDN, hD0⟩ :=
    exists_static_frame hN hid hR hclN (a := -(R + 1)) (b := 0) (L₀ := fun s => D' (s, 0))
      (hD's.comp (contDiff_id.prodMk contDiff_const)) hD'inj
  have hcl : ∀ t ≤ (0 : ℝ), GLUA.clampTime R t ∈ Icc (-(R + 1)) 0 := fun t ht => by
    rcases le_total t (-R) with h | h
    · obtain ⟨c₁, c₂⟩ := (GLUA.clampTime_eq hR).2.2.2.1 h
      exact ⟨by linarith, c₂.trans (neg_nonpos.2 hR)⟩
    · rw [(GLUA.clampTime_eq hR).1 (abs_le.2 ⟨h, ht.trans hR⟩)]
      exact ⟨neg_le.2 (le_add_of_le_of_nonneg (neg_le.2 h) zero_le_one), ht⟩
  have hDinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ (0 : ℝ), ∀ v, N (s, t) v = v → D (s, t) v = 0 → v = 0 :=
    fun s hs t ht => hDinj' s hs t (hcl t ht)
  have hcl₀ : GLUA.clampTime R 0 = 0 := (GLUA.clampTime_eq hR).1 (by simpa using hR)
  obtain ⟨η₀, hη₀, hseam⟩ := exists_seam hDs.continuous hD's.continuous hN
    (fun s hs v hv => hD0 s hs 0 v fun t' ht' => by
      rw [hcl₀, uIcc_self, mem_singleton_iff] at ht'
      rwa [ht']) hD'inj
  set η := min (η₀ / 3) (min (1 / 4) (min (r₁ / 2) (r / 2)))
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ r₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₄ : η ≤ r / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη₃ : η ≤ η₀ / 3 := min_le_left _ _
  -- the switched frame
  obtain ⟨τ, Ω, hΩ, hΩsub, hΩfar, hτs, hτ1, hτlow, hτup, hτσ, hτhi, hτc⟩ :=
    exists_switchParameter hO hOsub hκ hlow hup hη hη₁
  set φ : ℝ → ℝ := profile (-(2 * η)) (-η)
  have hφ₁ : ∀ t ≤ -(2 * η), φ t = 1 := fun t ht => profile_of_le
      (neg_lt_neg (lt_mul_of_one_lt_left hη one_lt_two)) ht
  have hφ₀ : ∀ t, -η ≤ t → φ t = 0 := fun t ht => profile_of_ge
      (neg_lt_neg (lt_mul_of_one_lt_left hη one_lt_two)) ht
  set Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p =>
    φ p.2 • D p + (1 - φ p.2) • (γ (τ p)).comp (U' p)
  have hΛv : ∀ s t v, Λ (s, t) v = φ t • D (s, t) v + (1 - φ t) • γ (τ (s, t)) (U' (s, t) v) :=
    fun s t v => rfl
  have hcorner : ∀ p : ℝ × ℝ, ‖p‖ < η / 4 → ∀ v, Λ p v = γ (κ p) (U₀ v) := fun p hp v => by
    have ht := abs_lt.1 ((norm_snd_le p).trans_lt hp)
    rw [hΛv p.1 p.2, hφ₀ p.2 ((neg_le_neg (div_le_self hη.le (by norm_num))).trans ht.1.le), hU'zero
        p (by linarith), hτc p hp]
    simp
  refine hG ⟨D, Λ, Ω, η / 4, hDs, hDneg, hDinj, hDN, fun t => ?_, fun t ht => ?_, div_pos hη
      zero_lt_four,
    by linarith, hΩ, hΩsub, fun p hp => hΩfar p (by linarith), ?_, fun p hp hJp v hv h => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp v hv h => ?_, fun p q hp hq he => ?_, fun t => ?_,
    fun t ht hD v hv => ?_, fun t ht hU v hv => ?_⟩
  · refine hDmaps 1 h1 t (Wα : Set V) (CR.realSubspace d : Set (Fin d → ℂ))
      (fun t' _ => hNα t') fun w hw => ?_
    show γ (σ 1) (U' (1, 0) w) ∈ CR.realSubspace d
    rw [show σ 1 = 0 from profile_of_ge (by norm_num) (by norm_num), hγ0]
    exact hU'α 0 hw
  · refine hDmaps 0 h0 t (Wβ : Set V) (CR.realSubspace d : Set (Fin d → ℂ)) ht fun w hw => ?_
    show γ (σ 0) (U' (0, 0) w) ∈ CR.realSubspace d
    rw [show σ 0 = 1 from profile_of_le (by norm_num) (by norm_num),
      hU'zero (0, 0) (by simp; linarith)]
    exact hswitch w hw
  · have hφs : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.2 :=
      (contDiff_profile _ _).comp contDiff_snd
    exact (hφs.smul hDs).contDiffOn.add ((contDiff_const.sub hφs).contDiffOn.smul
      ((hγs.comp_contDiffOn hτs).clm_comp hU's.contDiffOn))
  · obtain ⟨s, t⟩ := p
    have hs := hp.1.1
    dsimp only at hJp
    rw [hΛv] at h
    rcases le_or_gt t (-(2 * η)) with h₁ | h₁
    · exact hDinj s hs t (h₁.trans (neg_nonpos.2 (mul_nonneg zero_le_two hη.le))) v hv
        (by simpa [hφ₁ t h₁] using h)
    have htJ : t ∈ J := by
      rcases le_or_gt t r with h₂ | h₂
      · exact hJ ⟨by linarith, h₂⟩
      · exact hJp.resolve_right fun h => by linarith
    rcases le_or_gt (-η) t with h₂ | h₂
    · exact hU'inj s hs t htJ v hv (hγz (τ (s, t)) _ (by simpa [hφ₀ t h₂] using h))
    · rw [hτσ s t h₂.le] at h
      exact hseam t (abs_lt.2 ⟨by linarith, by linarith⟩) s hs _ (profile_mem_Icc _ _ _) v hv h
  · obtain ⟨s, t⟩ := p
    refine ContinuousLinearMap.ext fun v => ?_
    dsimp only at hp
    rw [hΛv, hφ₀ t (by linarith), hτhi s t (by linarith), hU'far (s, t) ((min_le_left _ _).trans
      (hp.trans ((le_abs_self t).trans (norm_snd_le ((s, t) : ℝ × ℝ)))))]
    simp [hγ0]
  · obtain ⟨s, t⟩ := p
    dsimp only at hp
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hΛv, hφ₁ t (by linarith)]
    simp
  · rw [hcorner p hp] at h
    exact hU₀inj v hv (hγz _ _ h)
  · exact ContinuousLinearMap.ext fun v => by rw [hcorner p hp, hcorner q hq, he]
  · refine mapsTo_mix (A := D (1, t)) (fun _ => ?_) fun _ w hw => ?_
    · refine hDmaps 1 h1 t (Wα : Set V) (CR.realSubspace d : Set (Fin d → ℂ))
        (fun t' _ => hNα t') fun w hw => ?_
      show γ (σ 1) (U' (1, 0) w) ∈ CR.realSubspace d
      rw [show σ 1 = 0 from profile_of_ge (by norm_num) (by norm_num), hγ0]
      exact hU'α 0 hw
    · show γ (τ (1, t)) (U' (1, t) w) ∈ CR.realSubspace d
      rw [hτ1, hγ0]
      exact hU'α t hw
  · refine mapsTo_mix (A := D (0, t)) (fun _ => hD) (fun hne w hw => ?_) hv
    have h₁ : -(2 * η) < t := not_le.1 fun h => hne (hφ₁ t h)
    show γ (τ (0, t)) (U' (0, t) w) ∈ CR.realSubspace d
    rw [hτlow t ht, hU'zero (0, t) (by
      simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_le_iff, abs_le]
      exact ⟨by linarith, by linarith, by linarith⟩)]
    exact hswitch w hw
  · refine mapsTo_mix (A := D (0, t)) (fun h => absurd (hφ₀ t
      (neg_le_iff_add_nonneg.2 (add_nonneg ht.le hη.le))) h)
      (fun _ w hw => ?_) hv
    show γ (τ (0, t)) (U' (0, t) w) ∈ CR.realSubspace d
    rw [hτup t ht, hγ0, hU'eq]
    exact mapsTo_mix (fun _ => hUγ) (fun _ => hU) hw

variable {Px Py Pz Pv : V →L[ℝ] V} {Wa Wb Wc Wd : Submodule ℝ V} {κ : ℝ × ℝ → ℝ} {R h : ℝ}

/-- **A frame along a rectangle.**  For a smooth field `N` of idempotents on the strip that is
`Pv` from `R` on, `Px` up to `-R` and `Py`, `Pz` near the punctures, preserves the four subspaces
along the four edges, and for `L` injective on the fixed vectors of `Pv` carrying `Wa`, `Wd` to
the real vectors there is a frame that is `L` beyond `R + 1`.  Near each puncture the subspace
above must contain a fixed copy of `ℝ^d` and the one below meet it only in zero. -/
theorem exists_rectangleFrame (hh : 0 < h) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOsub : triangleStrip ⊆ O) (hκ : ContDiffOn ℝ ∞ κ O) (hlow : ∀ t < (0 : ℝ), κ (0, t) = 1)
    (hup : ∀ t > (0 : ℝ), κ (0, t) = 0) (hN : ContDiffOn ℝ ∞ N strip)
    (hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v) (hR : h + 1 ≤ R) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hrh : r ≤ h / 4) (hpos : ∀ p ∈ strip, R ≤ p.2 → N p = Pv)
    (hneg : ∀ p ∈ strip, p.2 ≤ -R → N p = Px) (hfirst : ∀ p ∈ strip, ‖p‖ < r → N p = Py)
    (hsecond : ∀ p ∈ strip, ‖p‖ < r → N (p + (0, h)) = Pz)
    (hWa : ∀ t, MapsTo (N (1, t)) Wa Wa) (hWb : ∀ t ≤ 0, MapsTo (N (0, t)) Wb Wb)
    (hWc : ∀ t : ℝ, 0 ≤ t → t ≤ h → MapsTo (N (0, t)) Wc Wc)
    (hWd : ∀ t : ℝ, h ≤ t → MapsTo (N (0, t)) Wd Wd)
    {L : ℝ → V →L[ℝ] (Fin d → ℂ)} (hL : ContDiff ℝ ∞ L)
    (hLinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Pv v = v → L s v = 0 → v = 0)
    (hLa : MapsTo (L 1) Wa (CR.realSubspace d)) (hLd : MapsTo (L 0) Wd (CR.realSubspace d))
    {jy : (Fin d → ℝ) →ₗ[ℝ] V} (hjy : Function.Injective jy)
    (hjyc : ∀ a, jy a ∈ Wc ∧ Py (jy a) = jy a) (hbc : ∀ v ∈ Wb, v ∈ Wc → Py v = v → v = 0)
    {jz : (Fin d → ℝ) →ₗ[ℝ] V} (hjz : Function.Injective jz)
    (hjzd : ∀ a, jz a ∈ Wd ∧ Pz (jz a) = jz a) (hcd : ∀ v ∈ Wc, v ∈ Wd → Pz v = v → v = 0) :
    ∃ (Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)) (Ω : Set (ℝ × ℝ)) (δ ε : ℝ), ε ≤ r ∧
      IsRectangleFrame h N Px Py Pz Pv Wa Wb Wc Wd κ R δ ε Ω Λ ∧
      ∀ s t : ℝ, R + 1 ≤ t → Λ (s, t) = (L s).comp Pv := by
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, ((s, t) : ℝ × ℝ) ∈ strip :=
    fun hs t => ⟨hs, mem_univ _⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hR0 : 0 ≤ R := by linarith
  set cl := GLUA.clampTime R
  have c₁ : ∀ t, |t| ≤ R → cl t = t := fun t => (GLUA.clampTime_eq hR0).1
  have c₂ : ∀ t, R ≤ t → cl t ∈ Icc R (R + 1) := fun t => (GLUA.clampTime_eq hR0).2.1
  have c₄ : ∀ t, t ≤ -R → cl t ∈ Icc (-R - 1) (-R) := fun t => (GLUA.clampTime_eq hR0).2.2.2.1
  have hclN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N (s, cl t) = N (s, t) := fun s hs t => by
    rcases le_or_gt R t with ht | ht
    · rw [hpos (s, t) (hmem hs t) ht, hpos (s, cl t) (hmem hs _) (c₂ t ht).1]
    rcases le_or_gt t (-R) with ht' | ht'
    · rw [hneg (s, t) (hmem hs t) ht', hneg (s, cl t) (hmem hs _) (c₄ t ht').2]
    · rw [c₁ t (abs_le.2 ⟨ht'.le, ht.le⟩)]
  -- the top frame
  by_contra hG
  obtain ⟨U, hUs, hUpos, -, hUinj', hUmaps, hUN, hUfix⟩ :=
    exists_static_frame hN hid hR0 hclN (a := -(R + 1)) (b := R + 1) hL fun s hs v hv =>
      hLinj s hs v (by rwa [hpos (s, R + 1) (hmem hs _) (show R ≤ R + 1 from le_add_of_nonneg_right
          zero_le_one)] at hv)
  have hclall : ∀ t, cl t ∈ Icc (-(R + 1)) (R + 1) := fun t => by
    rcases le_or_gt R t with ht | ht
    · exact ⟨by linarith [(c₂ t ht).1], (c₂ t ht).2⟩
    rcases le_or_gt t (-R) with ht' | ht'
    · exact ⟨by linarith [(c₄ t ht').1], by linarith [(c₄ t ht').2]⟩
    · rw [c₁ t (abs_le.2 ⟨ht'.le, ht.le⟩)]; exact ⟨by linarith, le_add_of_le_of_nonneg ht.le
        zero_le_one⟩
  have hUinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ v, N (s, t) v = v → U (s, t) v = 0 → v = 0 :=
    fun s hs t => hUinj' s hs t (hclall t)
  have hUd : ∀ t, h ≤ t → MapsTo (U (0, t)) Wd (CR.realSubspace d) := fun t ht => by
    refine hUmaps 0 h0 t (Wd : Set V) (CR.realSubspace d : Set (Fin d → ℂ))
      (fun t' ht' => hWd t' ((le_min ?_ (by linarith)).trans ht'.1)) hLd
    rcases le_or_gt R t with h' | h'
    · exact ((le_add_of_nonneg_right zero_le_one).trans hR).trans (c₂ t h').1
    · rw [show GLUA.clampTime R t = t from c₁ t (abs_le.2 ⟨by linarith, h'.le⟩)]; exact ht
  -- the step at the height `h`
  set R' := R + h
  have hR'0 : 0 ≤ R' := by linarith
  have hshift : ∀ p ∈ strip, p + (0, h) ∈ strip := fun p hp =>
    ⟨by simpa using hp.1, mem_univ _⟩
  set Nh : ℝ × ℝ → V →L[ℝ] V := fun p => N (p + (0, h)) with hNh
  have hNhst : ∀ s t, Nh (s, t) = N (s, t + h) := fun s t => by simp [Nh]
  have hclNh : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Nh (s, GLUA.clampTime R' t) = Nh (s, t) := by
    intro s hs t
    simp only [hNhst]
    rcases le_or_gt R' t with ht | ht
    · rw [hpos (s, t + h) (hmem hs _) (show R ≤ t + h by linarith),
        hpos (s, GLUA.clampTime R' t + h) (hmem hs _) (show R ≤ GLUA.clampTime R' t + h by
          linarith [((GLUA.clampTime_eq hR'0).2.1 ht).1])]
    rcases le_or_gt t (-R') with ht' | ht'
    · rw [hneg (s, t + h) (hmem hs _) (show t + h ≤ -R by linarith),
        hneg (s, GLUA.clampTime R' t + h) (hmem hs _) (show GLUA.clampTime R' t + h ≤ -R by
          linarith [((GLUA.clampTime_eq hR'0).2.2.2.1 ht').2])]
    · rw [(GLUA.clampTime_eq hR'0).1 (abs_le.2 ⟨ht'.le, ht.le⟩)]
  obtain ⟨Dh, Λh, Ωh, εh, hDhs, -, hDhinj, hDhN, hDhα, hDhβ, hεh, hεhr, hΩh, hΩhsub, hΩhfar,
    hΛhs, hΛhinj, hΛhU, hΛhD, hΛhz, hΛhst, hΛhα, hΛhβ, hΛhγ⟩ :=
    exists_switchedStep hO hOsub hκ hlow hup (N := Nh)
      (hN.comp (contDiff_id.add contDiff_const).contDiffOn hshift)
      (fun p hp => hid _ (hshift p hp)) hR'0 hclNh hr (Py := Pz) hsecond (Wα := Wa) (Wβ := Wc)
      (Wγ := Wd) (fun t => by rw [hNhst]; exact hWa _)
      (by rw [hNhst, zero_add]; exact hWc h hh.le le_rfl)
      (U := fun p => U (p + (0, h))) (hUs.comp (contDiff_id.add contDiff_const)) (J := univ)
      (subset_univ _) (fun s hs t _ v hv => hUinj s hs (t + h) v (by rwa [hNhst] at hv) ∘ by simp)
      (fun v => by
        have e := hsecond 0 ⟨by simp, mem_univ _⟩ (by simpa using hr)
        simp only [zero_add] at e
        simp only [Prod.mk_add_mk, add_zero, zero_add]
        rw [hUN 0 h0 h v, e])
      (fun t => by
        simp only [Prod.mk_add_mk, add_zero]
        exact hUmaps 1 h1 _ (Wa : Set V) (CR.realSubspace d : Set (Fin d → ℂ))
          (fun t' _ => hWa t') hLa)
      (by simp only [Prod.mk_add_mk, add_zero, zero_add]; exact hUd h le_rfl) hjz hjzd hcd
  -- the step at the origin
  set U₁ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p => Dh (p + (0, -h))
  have hU₁ : ∀ s t, U₁ (s, t) = Dh (s, t - h) := fun s t => by simp [U₁, sub_eq_add_neg]
  have hU₁c : ∀ t, 0 ≤ t → t ≤ h → MapsTo (U₁ (0, t)) Wc (CR.realSubspace d) := fun t ht ht' => by
    rw [hU₁]
    refine hDhβ _ fun t' ht'' => ?_
    rw [(GLUA.clampTime_eq hR'0).1 (abs_le.2 ⟨by linarith, by linarith⟩),
      uIcc_of_le (sub_nonpos.2 ht')] at ht''
    rw [hNhst]
    exact hWc _ (ht.trans (sub_le_iff_le_add.1 ht''.1)) (add_le_of_nonpos_of_le ht''.2 le_rfl)
  obtain ⟨E, Λ₀, Ω₀, ε₀, hEs, hEneg, hEinj, -, hEα, hEβ, hε₀, hε₀r, hΩ₀, hΩ₀sub, hΩ₀far,
    hΛ₀s, hΛ₀inj, hΛ₀U, hΛ₀D, hΛ₀y, hΛ₀st, hΛ₀α, hΛ₀β, hΛ₀γ⟩ :=
    exists_switchedStep hO hOsub hκ hlow hup hN hid hR0 hclN hr hfirst (Wα := Wa) (Wβ := Wb)
      (Wγ := Wc) hWa (hWb 0 le_rfl) (U := U₁) (hDhs.comp (contDiff_id.add contDiff_const))
      (J := Iic h) (fun t ht => show t ≤ h by linarith [ht.2])
      (fun s hs t ht v hv => by
        rw [hU₁]
        refine hDhinj s hs (t - h) (sub_nonpos.2 (show t ≤ h from ht)) v ?_
        rwa [hNhst, sub_add_cancel])
      (fun v => by
        rw [hU₁, hDhN 0 h0, hNhst, sub_add_cancel]
        exact congrArg _ (congrArg (· v) (hfirst _ ⟨by simp, mem_univ _⟩ (by simpa using hr))))
      (fun t => by rw [hU₁]; exact hDhα _)
      (hU₁c 0 le_rfl hh.le) hjy hjyc hbc
  -- the two steps together
  refine hG ?_
  classical
  set Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p =>
    if p.2 < h / 2 then Λ₀ p else Λh (p + (0, -h))
  have hΛ₀eq : ∀ p : ℝ × ℝ, p.2 < 3 * h / 4 → Λ p = Λ₀ p := fun p hp => by
    by_cases hp' : p.2 < h / 2
    · simp [Λ, hp']
    · simp only [Λ, hp', if_false]
      rw [hΛhD _ (by simp; linarith), hΛ₀U p (by linarith [not_lt.1 hp'])]
  have hΛheq : ∀ p : ℝ × ℝ, h / 4 < p.2 → Λ p = Λh (p + (0, -h)) := fun p hp => by
    by_cases hp' : p.2 < h / 2
    · simp only [Λ, hp', if_true]
      rw [hΛhD _ (by simp; linarith), hΛ₀U p (hrh.trans hp.le)]
    · simp [Λ, hp']
  set Ω : Set (ℝ × ℝ) := (Ω₀ ∩ {p | p.2 < 3 * h / 4}) ∪
    ((fun p : ℝ × ℝ => p + (0, -h)) ⁻¹' Ωh ∩ {p | h / 4 < p.2})
  have hback : ∀ p ∈ rectangleStrip h, p + (0, -h) ∈ triangleStrip := fun p hp =>
    ⟨⟨by simpa using hp.1.1, mem_univ _⟩, fun e => hp.2 (Or.inr (by
      rw [mem_singleton_iff] at e ⊢
      have := congrArg (fun q : ℝ × ℝ => q + (0, h)) e
      simpa [add_assoc, Prod.mk_zero_zero] using this))⟩
  have htri : ∀ p ∈ rectangleStrip h, p ∈ triangleStrip := fun p hp =>
    ⟨hp.1, fun e => hp.2 (Or.inl e)⟩
  have hΛinj : ∀ p ∈ rectangleStrip h, ∀ v, N p v = v → Λ p v = 0 → v = 0 := fun p hp v hv h' => by
    rcases lt_or_ge p.2 (h / 2) with ht | ht
    · rw [hΛ₀eq p (by linarith)] at h'
      exact hΛ₀inj p (htri p hp) (Or.inl (show p.2 ≤ h by linarith)) v hv h'
    · rw [hΛheq p (by linarith)] at h'
      exact hΛhinj _ (hback p hp) (Or.inl (mem_univ _)) v (by simpa [Nh, add_assoc, Prod.mk_zero_zero] using hv) h'
  have htopU : ∀ s t : ℝ, R ≤ t → Λ (s, t) = U (s, t) := fun s t ht => by
    rw [hΛheq _ (show h / 4 < t by linarith), hΛhU _ (by simp only [Prod.snd_add]; linarith)]
    simp [add_assoc]
  have hbot : ∀ s t : ℝ, t ≤ -R → Λ (s, t) = E (s, t) := fun s t ht => by
    rw [hΛ₀eq _ (show t < 3 * h / 4 by linarith), hΛ₀D _ (show t ≤ -r by linarith)]
  -- far up the frame is the prescribed one
  set θ : ℝ → ℝ := profile R (R + 1)
  set Λ' : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ) := fun p =>
    θ p.2 • Λ p + (1 - θ p.2) • (L p.1).comp Pv
  have hθ : ∀ t ≤ R, θ t = 1 := fun t ht => profile_of_le (lt_add_of_pos_right _ zero_lt_one) ht
  have hlowΛ : ∀ p : ℝ × ℝ, p.2 ≤ R → Λ' p = Λ p := fun p hp =>
    ContinuousLinearMap.ext fun v => by simp [Λ', hθ p.2 hp]
  have hstripΛ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, Λ' (s, t) v = Λ (s, t) v := fun s hs t v => by
    rcases le_or_gt t R with ht | ht
    · rw [hlowΛ (s, t) ht]
    · have hN' : N (s, t) = Pv := hpos (s, t) (hmem hs t) ht.le
      have hPP : Pv (Pv v) = Pv v := by rw [← hN']; exact hid _ (hmem hs t) v
      have hU' : Λ (s, t) v = L s (Pv v) := by
        rw [htopU s t ht.le, hUN s hs, hN', hUfix s hs t (Pv v) fun t' ht' => ?_]
        have hle : R ≤ t' := (le_min (c₂ t ht.le).1 (le_add_of_nonneg_right zero_le_one)).trans
            ht'.1
        rw [hpos (s, t') (hmem hs t') hle, hPP]
      show θ t • Λ (s, t) v + (1 - θ t) • L s (Pv v) = Λ (s, t) v
      rw [← hU', ← add_smul, add_sub_cancel, one_smul]
  have htop' : ∀ s t : ℝ, R + 1 ≤ t → Λ' (s, t) = (L s).comp Pv := fun s t ht =>
    ContinuousLinearMap.ext fun v => by simp [Λ', θ, profile_of_ge (lt_add_one R) ht]
  have hbot' : ∀ s t : ℝ, t ≤ -(R + 1) → Λ' (s, t) = E (s, -(R + 1)) := fun s t ht => by
    rw [hlowΛ (s, t) (show t ≤ R by linarith), hbot s t
        (ht.trans (neg_le_neg (le_add_of_nonneg_right zero_le_one))),
      hEneg s t (-(R + 1)) ht le_rfl]
  obtain ⟨δt, hδt, hδti⟩ := exists_injective_nearby (Λ := fun p => (L p.1).comp Pv)
    (t₀ := R + 1) (P := Pv) (hL.continuous.clm_comp continuous_const)
    fun s hs v hv h' => hLinj s hs v hv (by simpa [hv] using h')
  obtain ⟨δb, hδb, hδbi⟩ := exists_injective_nearby (Λ := E) (t₀ := -(R + 1)) (P := Px)
    (hEs.continuous.comp (Continuous.prodMk_left (-(R + 1))))
    fun s hs v hv h' => hEinj s hs (-(R + 1)) (by linarith) v
      (by rw [hneg (s, -(R + 1)) (hmem hs _) (show -(R + 1) ≤ -R from neg_le_neg
          (le_add_of_nonneg_right zero_le_one))]; exact hv) h'
  have hnear0 : ∀ p : ℝ × ℝ, ‖p‖ < ε₀ → Λ' p = Λ₀ p := fun p hp => by
    have ht := abs_lt.1 ((norm_snd_le p).trans_lt hp)
    rw [hlowΛ p (by linarith), hΛ₀eq p (by linarith)]
  have hnearh : ∀ p : ℝ × ℝ, ‖p‖ < εh → Λ' (p + (0, h)) = Λh p := fun p hp => by
    have ht := abs_lt.1 ((norm_snd_le p).trans_lt hp)
    rw [hlowΛ _ (by simp only [Prod.snd_add]; linarith),
      hΛheq _ (by simp only [Prod.snd_add]; linarith)]
    simp [add_assoc, Prod.mk_zero_zero]
  refine ⟨Λ', Ω, min δt δb, min ε₀ εh, (min_le_left _ _).trans hε₀r,
    { delta_pos := lt_min hδt hδb
      eps_pos := lt_min hε₀ hεh
      isOpen := (hΩ₀.inter (isOpen_lt continuous_snd continuous_const)).union
        ((hΩh.preimage (by fun_prop)).inter (isOpen_lt continuous_const continuous_snd))
      subset_domain := fun p hp => ?_
      mem_of_far := fun p hp => ?_
      contDiffOn := ?_
      injective := fun p hp v hv h' =>
        hΛinj p hp v hv ((hstripΛ p.1 hp.1.1 p.2 v).symm.trans h')
      static_pos := fun s t t' ht ht' => by rw [htop' s t ht, htop' s t' ht']
      static_neg := fun s t t' ht ht' => by rw [hbot' s t ht, hbot' s t' ht']
      injective_pos := fun s hs t ht v hv h' => ?_
      injective_neg := fun s hs t ht v hv h' => ?_
      injective_first := fun p hp v hv h' => hΛ₀y p (hp.trans_le (min_le_left _ _)) v hv
        (by rwa [hnear0 p (hp.trans_le (min_le_left _ _))] at h')
      injective_second := fun p hp v hv h' => hΛhz p (hp.trans_le (min_le_right _ _)) v hv
        (by rwa [hnearh p (hp.trans_le (min_le_right _ _))] at h')
      static_first := fun p q hp hq he => by
        rw [hnear0 p (hp.trans_le (min_le_left _ _)), hnear0 q (hq.trans_le (min_le_left _ _))]
        exact hΛ₀st p q (hp.trans_le (min_le_left _ _)) (hq.trans_le (min_le_left _ _)) he
      static_second := fun p q hp hq he => by
        rw [hnearh p (hp.trans_le (min_le_right _ _)), hnearh q (hq.trans_le (min_le_right _ _))]
        exact hΛhst p q (hp.trans_le (min_le_right _ _)) (hq.trans_le (min_le_right _ _)) he
      mapsTo_one := fun t v hv => ?_
      mapsTo_lower := fun t ht v hv => ?_
      mapsTo_middle := fun t ht ht' v hv => ?_
      mapsTo_upper := fun t ht v hv => ?_ }, htop'⟩
  · rcases lt_or_ge p.2 (h / 2) with ht | ht
    · exact Or.inl ⟨hΩ₀sub (htri p hp), show p.2 < 3 * h / 4 by linarith⟩
    · exact Or.inr ⟨hΩhsub (hback p hp), show h / 4 < p.2 by linarith⟩
  · rcases lt_abs.1 hp with ht | ht
    · exact Or.inr ⟨hΩhfar _ (lt_abs.2 (Or.inl (by simp only [Prod.snd_add]; linarith))),
        show h / 4 < p.2 by linarith⟩
    · exact Or.inl ⟨hΩ₀far p (lt_abs.2 (Or.inr (by linarith))),
        show p.2 < 3 * h / 4 by linarith⟩
  · have hθs : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ p.2 :=
      (contDiff_profile _ _).comp contDiff_snd
    refine (hθs.contDiffOn.smul ?_).add
      ((contDiff_const.sub hθs).smul ((hL.comp contDiff_fst).clm_comp contDiff_const)).contDiffOn
    refine ContDiffOn.union_of_isOpen
      ((hΛ₀s.mono inter_subset_left).congr fun p hp => hΛ₀eq p hp.2)
      ((hΛhs.comp (contDiff_id.add contDiff_const).contDiffOn fun p hp => hp.1).congr
        fun p hp => hΛheq p hp.2)
      (hΩ₀.inter (isOpen_lt continuous_snd continuous_const))
      ((hΩh.preimage (by fun_prop)).inter (isOpen_lt continuous_const continuous_snd))
  · rw [htop' s t ht] at h'
    refine hδti s ⟨?_, ?_⟩ v hv h' <;> linarith [hs.1, hs.2, min_le_left δt δb]
  · rw [hbot' s t ht] at h'
    refine hδbi s ⟨?_, ?_⟩ v hv h' <;> linarith [hs.1, hs.2, min_le_right δt δb]
  · rw [hstripΛ 1 h1 t v]
    rcases lt_or_ge t (h / 2) with ht | ht
    · rw [hΛ₀eq (1, t) (show t < 3 * h / 4 by linarith)]
      exact hΛ₀α t hv
    · rw [hΛheq (1, t) (show h / 4 < t by linarith)]
      simpa using hΛhα (t + -h) hv
  · rw [hstripΛ 0 h0 t v, hΛ₀eq (0, t) (show t < 3 * h / 4 by linarith)]
    refine hΛ₀β t ht (hEβ t fun t' ht' => hWb t' ?_) hv
    refine ht'.2.trans (max_le ?_ le_rfl)
    rcases le_total t (-R) with h' | h'
    · linarith [(c₄ t h').2]
    · rw [show GLUA.clampTime R t = t from c₁ t (abs_le.2 ⟨h', by linarith⟩)]; exact ht.le
  · rw [hstripΛ 0 h0 t v]
    rcases lt_or_ge t (h / 2) with h' | h'
    · rw [hΛ₀eq (0, t) (show t < 3 * h / 4 by linarith)]
      exact hΛ₀γ t ht (hU₁c t ht.le ht'.le) hv
    · rw [hΛheq (0, t) (show h / 4 < t by linarith)]
      have hm := hΛhβ (t + -h) (by linarith) (by
        have := hU₁c t ht.le ht'.le
        rwa [hU₁, sub_eq_add_neg] at this)
      simpa using hm hv
  · rw [hstripΛ 0 h0 t v, hΛheq (0, t) (show h / 4 < t by linarith)]
    have hm := hΛhγ (t + -h) (neg_lt_iff_pos_add'.1 (neg_lt_neg ht)) (by
      simpa [add_assoc, Prod.mk_zero_zero] using hUd t ht.le)
    simpa using hm hv

end FloerAnalysis

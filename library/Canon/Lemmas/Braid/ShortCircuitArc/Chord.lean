/-
Straightening, by the Alexander family, an arc of a knot that runs between two stalls of its
projection.
-/
import Canon.Lemmas.Knot.ArcStraighten
import Canon.Lemmas.Knot.OneBridge.Family

/-!
# Straightening an arc of a knot between two stalls

The projection of space to the plane is `(x, y, z) ↦ x + z i`, and the level is the coordinate
`y`.  Suppose that on an arc of parameters the projection of a knot is `α (Λ t)`, for an embedded
regular plane arc `α` and a function `Λ` with values in `[0, 1]` which is `0` near the beginning
and `1` near the end of the arc: the projection stalls at both ends, where only the level moves.
If no other point of the knot has the level of a point of the arc at which `0 < Λ < 1`, the arc
can be replaced by the arc over the chord of `α`, with the same function `Λ` and the same levels.
The isotopy is the Alexander family `Knot.chordFamily` of `α`, read along `Λ`; the displacement
of the projection vanishes near both ends of the arc and is continued periodically by zero.

## Main results

* `Knot.exists_periodization_of_stalls`: the periodic continuation by zero of a smooth family of
  functions vanishing near the two ends of an interval shorter than the period.
* `Knot.Link.exists_isotopic_chord_of_stalls`: the straightening of the arc.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Knot

/-- **Periodic continuation by zero.**  A jointly smooth family of functions `E (u, ·)` which
vanish near the two ends of the interval `[m₀, m₁]`, shorter than `2π`, gives a jointly smooth
family `W (u, ·)` of functions of period `2π` which agree with `E (u, ·)` on `[m₀, m₁]` and
vanish at the other points of the period; `W` vanishes near every point whose parameter is
congruent to no point of the open interval. -/
theorem exists_periodization_of_stalls {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m₀ m₁ : ℝ} (hm' : m₁ < m₀ + 2 * Real.pi) {E : ℝ × ℝ → V} (hE : ContDiff ℝ ∞ E) {ε : ℝ}
    (hε : 0 < ε) (h0 : ∀ u t, |t - m₀| < ε → E (u, t) = 0)
    (h1 : ∀ u t, |t - m₁| < ε → E (u, t) = 0) :
    ∃ W : ℝ × ℝ → V, ContDiff ℝ ∞ W ∧ (∀ u t, W (u, t + 2 * Real.pi) = W (u, t)) ∧
      (∀ u, ∀ t ∈ Icc m₀ m₁, W (u, t) = E (u, t)) ∧
      (∀ u t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc m₀ m₁) → W (u, t) = 0) ∧
      ∀ u t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo m₀ m₁) → ∀ᶠ p in 𝓝 (u, t), W p = 0 := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set c : ℝ := (m₀ + m₁) / 2 - Real.pi with hc
  set κ : ℝ → ℤ := fun t => ⌊(t - c) / (2 * Real.pi)⌋ with hκ
  set ρ : ℝ → ℝ := fun t => t - κ t * (2 * Real.pi) with hρ
  -- the sheet of a parameter is determined by the reduced parameter
  have hκeq : ∀ (t : ℝ) (k : ℤ), c ≤ t - k * (2 * Real.pi) →
      t - k * (2 * Real.pi) < c + 2 * Real.pi → κ t = k := by
    intro t k h1 h2
    apply Int.floor_eq_iff.2
    constructor
    · rw [le_div_iff₀ hpi]
      linarith
    · rw [div_lt_iff₀ hpi]
      linarith
  -- near a point whose reduced parameter is off the open interval the function vanishes
  have hzero : ∀ u₀ t₀ : ℝ, ρ t₀ ∉ Ioo m₀ m₁ → ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀),
      (if ρ p.2 ∈ Icc m₀ m₁ then E (p.1, ρ p.2) else 0) = 0 := by
    intro u₀ t₀ hcase
    set δ : ℝ := min ε (Real.pi - (m₁ - m₀) / 2) with hδ
    have hδ0 : 0 < δ := lt_min hε (by linarith)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδπ : δ ≤ Real.pi - (m₁ - m₀) / 2 := min_le_right _ _
    have hopen : IsOpen {p : ℝ × ℝ | |p.2 - t₀| < δ} :=
      isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const
    have hmem : (u₀, t₀) ∈ {p : ℝ × ℝ | |p.2 - t₀| < δ} := by
      show |t₀ - t₀| < δ
      rw [sub_self, abs_zero]
      exact hδ0
    filter_upwards [hopen.mem_nhds hmem] with p hp
    by_cases hin : ρ p.2 ∈ Icc m₀ m₁
    · rw [if_pos hin]
      have habs := abs_lt.1 (show |p.2 - t₀| < δ from hp)
      have hρp : ρ p.2 = p.2 - κ p.2 * (2 * Real.pi) := rfl
      have hk : κ t₀ = κ p.2 :=
        hκeq t₀ (κ p.2) (by linarith [hin.1]) (by linarith [hin.2])
      have hρ0 : ρ t₀ = t₀ - κ p.2 * (2 * Real.pi) := by
        simp only [hρ, hk]
      rw [mem_Ioo, not_and_or] at hcase
      rcases hcase with h | h
      · apply h0
        rw [abs_lt]
        constructor <;> linarith [hin.1, not_lt.1 h]
      · apply h1
        rw [abs_lt]
        constructor <;> linarith [hin.2, not_lt.1 h]
    · rw [if_neg hin]
  refine ⟨fun p => if ρ p.2 ∈ Icc m₀ m₁ then E (p.1, ρ p.2) else 0, ?_, fun u t => ?_,
    fun u t ht => ?_, fun u t ht => ?_, fun u t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨u₀, t₀⟩
    by_cases hcase : ρ t₀ ∈ Ioo m₀ m₁
    · -- near the point the function is a translate of `E`
      have hopen : IsOpen {p : ℝ × ℝ | p.2 - κ t₀ * (2 * Real.pi) ∈ Ioo m₀ m₁} :=
        isOpen_Ioo.preimage (continuous_snd.sub continuous_const)
      have hev : (fun p : ℝ × ℝ => if ρ p.2 ∈ Icc m₀ m₁ then E (p.1, ρ p.2) else 0)
          =ᶠ[𝓝 (u₀, t₀)] fun p => E (p.1, p.2 - κ t₀ * (2 * Real.pi)) := by
        filter_upwards [hopen.mem_nhds hcase] with p hp
        have hp' : p.2 - κ t₀ * (2 * Real.pi) ∈ Ioo m₀ m₁ := hp
        have hk : κ p.2 = κ t₀ := hκeq p.2 (κ t₀) (by linarith [hp'.1]) (by linarith [hp'.2])
        have hρp : ρ p.2 = p.2 - κ t₀ * (2 * Real.pi) := by
          simp only [hρ, hk]
        rw [hρp, if_pos ⟨hp'.1.le, hp'.2.le⟩]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (hE.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero u₀ t₀ hcase)
  · have hk : κ (t + 2 * Real.pi) = κ t + 1 := by
      simp only [hκ]
      rw [show (t + 2 * Real.pi - c) / (2 * Real.pi) = (t - c) / (2 * Real.pi) + 1 by
        field_simp
        ring, Int.floor_add_one]
    have hρt : ρ (t + 2 * Real.pi) = ρ t := by
      simp only [hρ, hk]
      push_cast
      ring
    simp only [hρt]
  · have hk : κ t = 0 := hκeq t 0 (by rw [Int.cast_zero, zero_mul, sub_zero]; linarith [ht.1])
      (by rw [Int.cast_zero, zero_mul, sub_zero]; linarith [ht.2])
    have hρt : ρ t = t := by
      simp only [hρ, hk, Int.cast_zero, zero_mul, sub_zero]
    simp only [hρt, if_pos ht]
  · have hnot : ρ t ∉ Icc m₀ m₁ := by
      have h := ht (-κ t)
      have e : t + ((-κ t : ℤ) : ℝ) * (2 * Real.pi) = ρ t := by
        simp only [hρ]
        push_cast
        ring
      rwa [e] at h
    simp only [if_neg hnot]
  · have hnot : ρ t ∉ Ioo m₀ m₁ := by
      have h := ht (-κ t)
      have e : t + ((-κ t : ℤ) : ℝ) * (2 * Real.pi) = ρ t := by
        simp only [hρ]
        push_cast
        ring
      rwa [e] at h
    exact hzero u t hnot

/-- **Straightening an arc between two stalls.**  On the parameters `[m₀, m₁]` the projection of
the knot `K` to the plane of the first and third coordinates is `α (Λ t)`, for an embedded regular
plane arc `α` on `[0, 1]` and a smooth function `Λ` with values in `[0, 1]` that is `0` near `m₀`
and `1` near `m₁` (the projection stalls at both ends, where the level moves).  No other point of
the knot has the level of a point of the arc at which `0 < Λ < 1`.  Then `K` is isotopic to the
knot that agrees with `K` off the arc and whose projection on the arc runs along the chord from
`α 0` to `α 1`, with the same function `Λ` and the same levels. -/
theorem Link.exists_isotopic_chord_of_stalls
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {m₀ m₁ : ℝ} (_hm : m₀ < m₁) (hm' : m₁ < m₀ + 2 * Real.pi)
    {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hinj : InjOn α (Icc 0 1))
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, deriv α τ ≠ 0)
    {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (hΛ01 : ∀ t ∈ Icc m₀ m₁, Λ t ∈ Icc (0 : ℝ) 1)
    (hΛ0 : ∀ᶠ t in 𝓝 m₀, Λ t = 0) (hΛ1 : ∀ᶠ t in 𝓝 m₁, Λ t = 1)
    (hproj : ∀ t ∈ Icc m₀ m₁, (⟨K 0 t 0, K 0 t 2⟩ : ℂ) = α (Λ t))
    (hstall : ∀ t ∈ Icc m₀ m₁, deriv Λ t = 0 → deriv (fun s => K 0 s 1) t ≠ 0)
    (hlevel : ∀ t ∈ Icc m₀ m₁, 0 < Λ t → Λ t < 1 →
      ∀ t', (∀ k : ℤ, t' + k * (2 * Real.pi) ∉ Icc m₀ m₁) → K 0 t' 1 ≠ K 0 t 1) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧
      (∀ t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc m₀ m₁) → K' 0 t = K 0 t) ∧
      ∀ t ∈ Icc m₀ m₁,
        K' 0 t = !₂[(α 0 + Λ t * (α 1 - α 0)).re, K 0 t 1, (α 0 + Λ t * (α 1 - α 0)).im] := by
  have h01 : α 1 ≠ α 0 := fun h =>
    one_ne_zero (hinj ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h)
  have hd0 : deriv α 0 ≠ 0 := hreg 0 ⟨le_rfl, zero_le_one⟩
  -- the parameter of the Alexander family runs from the arc to the chord
  obtain ⟨σ, hσs, hσ01, hσ0, hσ1⟩ : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ u, σ u ∈ Icc (0 : ℝ) 1) ∧
      σ 0 = 1 ∧ σ 1 = 0 :=
    ⟨fun u => 1 - Real.smoothTransition u, contDiff_const.sub Real.smoothTransition.contDiff,
      fun u => ⟨by linarith [Real.smoothTransition.le_one u],
        by linarith [Real.smoothTransition.nonneg u]⟩,
      by simp [Real.smoothTransition.zero], by simp [Real.smoothTransition.one]⟩
  -- the curves of the family keep the end points of the arc
  have hc0 : ∀ s, chordFamily α s 0 = α 0 := fun s => by
    simp [chordFamily]
  have hc1 : ∀ s ∈ Icc (0 : ℝ) 1, chordFamily α s 1 = α 1 := fun s hs => by
    have h := meanVelocity_ne_zero hα hinj hreg hs
    rw [chordFamily, mul_one, Complex.ofReal_one, one_mul, div_self h]
    ring
  have hcs : ContDiff ℝ ∞ fun p : ℝ × ℝ => chordFamily α (σ p.1) p.2 :=
    contDiff_chordFamily_comp hα hinj hreg hσs hσ01
  -- the displacement of the projection
  set E : ℝ × ℝ → ℂ := fun p => chordFamily α (σ p.1) (Λ p.2) - α (Λ p.2) with hE
  have hEs : ContDiff ℝ ∞ E := by
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, Λ p.2) :=
      contDiff_fst.prodMk (hΛ.comp contDiff_snd)
    exact (hcs.comp h2).sub (hα.comp (hΛ.comp contDiff_snd))
  obtain ⟨ε₀, hε₀, hε₀'⟩ := Metric.eventually_nhds_iff.1 hΛ0
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.eventually_nhds_iff.1 hΛ1
  have hE0 : ∀ u t, |t - m₀| < min ε₀ ε₁ → E (u, t) = 0 := fun u t ht => by
    have h : Λ t = 0 := hε₀' (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
    simp only [hE, h, hc0, sub_self]
  have hE1 : ∀ u t, |t - m₁| < min ε₀ ε₁ → E (u, t) = 0 := fun u t ht => by
    have h : Λ t = 1 := hε₁' (by rw [Real.dist_eq]; exact ht.trans_le (min_le_right _ _))
    simp only [hE, h, hc1 _ (hσ01 u), sub_self]
  obtain ⟨W, hWs, hWp, hWarc, hWoff, hWnear⟩ :=
    exists_periodization_of_stalls hm' hEs (lt_min hε₀ hε₁) hE0 hE1
  have hWk : ∀ u t (k : ℤ), W (u, t + k * (2 * Real.pi)) = W (u, t) := fun u t k =>
    (show Function.Periodic (fun t => W (u, t)) (2 * Real.pi) from hWp u).int_mul k t
  have hKk : ∀ (j : Fin 3) (t : ℝ) (k : ℤ), K 0 (t + k * (2 * Real.pi)) j = K 0 t j :=
    fun j t k => (OneBridge.periodic_coord K j).int_mul k t
  -- the family of coordinates
  set X : ℝ → ℝ → ℝ := fun u t => K 0 t 0 + (W (u, t)).re with hX
  set Y : ℝ → ℝ → ℝ := fun _ t => K 0 t 1 with hY
  set Z : ℝ → ℝ → ℝ := fun u t => K 0 t 2 + (W (u, t)).im with hZ
  have hXs : ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 p.2 :=
    ((OneBridge.contDiff_coord K 0).comp contDiff_snd).add (Complex.reCLM.contDiff.comp hWs)
  have hYs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 p.2 :=
    (OneBridge.contDiff_coord K 1).comp contDiff_snd
  have hZs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 p.2 :=
    ((OneBridge.contDiff_coord K 2).comp contDiff_snd).add (Complex.imCLM.contDiff.comp hWs)
  have hXp : ∀ u, Function.Periodic (X u) (2 * Real.pi) := fun u t => by
    simp only [hX]
    rw [K.periodic 0 t, hWp]
  have hYp : ∀ u, Function.Periodic (Y u) (2 * Real.pi) := fun u t => by
    simp only [hY]
    rw [K.periodic 0 t]
  have hZp : ∀ u, Function.Periodic (Z u) (2 * Real.pi) := fun u t => by
    simp only [hZ]
    rw [K.periodic 0 t, hWp]
  have hXd : ∀ u, Differentiable ℝ (X u) := fun u =>
    (hXs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (u, t))).differentiable
      (by simp)
  have hZd : ∀ u, Differentiable ℝ (Z u) := fun u =>
    (hZs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (u, t))).differentiable
      (by simp)
  -- on the arc the projection runs along the Alexander family
  have harc : ∀ u, ∀ t ∈ Icc m₀ m₁, (⟨X u t, Z u t⟩ : ℂ) = chordFamily α (σ u) (Λ t) := by
    intro u t ht
    have h3 : (⟨X u t, Z u t⟩ : ℂ) = (⟨K 0 t 0, K 0 t 2⟩ : ℂ) + W (u, t) :=
      Complex.ext (by simp [hX]) (by simp [hZ])
    rw [h3, hproj t ht, hWarc u t ht]
    simp only [hE]
    ring
  -- off the arc nothing moves
  have hoff : ∀ u t, (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc m₀ m₁) →
      X u t = K 0 t 0 ∧ Z u t = K 0 t 2 := by
    intro u t ht
    have h := hWoff u t ht
    simp [hX, hZ, h]
  -- at the points of the arc where the projection stalls nothing moves either
  have hends : ∀ u, ∀ t ∈ Icc m₀ m₁, ¬ (0 < Λ t ∧ Λ t < 1) →
      X u t = K 0 t 0 ∧ Z u t = K 0 t 2 := by
    intro u t ht hΛt
    have h2 : chordFamily α (σ u) (Λ t) = α (Λ t) := by
      rcases eq_or_lt_of_le (hΛ01 t ht).1 with h | h
      · rw [← h, hc0]
      · have h1 : Λ t = 1 := le_antisymm (hΛ01 t ht).2 (not_lt.1 fun h' => hΛt ⟨h, h'⟩)
        rw [h1, hc1 _ (hσ01 u)]
    have h3 := harc u t ht
    rw [h2, ← hproj t ht] at h3
    exact ⟨congrArg Complex.re h3, congrArg Complex.im h3⟩
  -- the first stage of the family is the knot
  have hW0 : ∀ t, W (0, t) = 0 := by
    intro t
    by_cases hon : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc m₀ m₁
    · obtain ⟨k, hk⟩ := hon
      rw [← hWk 0 t k, hWarc 0 _ hk]
      simp only [hE, hσ0, chordFamily_one hα h01, sub_self]
    · exact hWoff 0 t (not_exists.1 hon)
  -- a point of the arc and a point off the arc are not identified
  have hmixed : ∀ u s t, (∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc m₀ m₁) →
      (∀ k : ℤ, t + k * (2 * Real.pi) ∉ Icc m₀ m₁) → X u s = X u t → Y u s = Y u t →
      Z u s = Z u t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    rintro u s t ⟨ks, hks⟩ ht hXst hYst hZst
    have hXs' : X u (s + ks * (2 * Real.pi)) = X u s := (hXp u).int_mul ks s
    have hZs' : Z u (s + ks * (2 * Real.pi)) = Z u s := (hZp u).int_mul ks s
    have hYs' : K 0 (s + ks * (2 * Real.pi)) 1 = K 0 s 1 := hKk 1 s ks
    have hYst' : K 0 s 1 = K 0 t 1 := hYst
    by_cases hΛs : 0 < Λ (s + ks * (2 * Real.pi)) ∧ Λ (s + ks * (2 * Real.pi)) < 1
    · exact absurd (hYst'.symm.trans hYs'.symm) (hlevel _ hks hΛs.1 hΛs.2 t ht)
    · obtain ⟨e0, e2⟩ := hends u _ hks hΛs
      obtain ⟨f0, f2⟩ := hoff u t ht
      obtain ⟨k, hk⟩ := OneBridge.injective_coord K
        (show K 0 (s + ks * (2 * Real.pi)) 0 = K 0 t 0 by rw [← e0, hXs', hXst, f0])
        (show K 0 (s + ks * (2 * Real.pi)) 1 = K 0 t 1 by rw [hYs', hYst'])
        (show K 0 (s + ks * (2 * Real.pi)) 2 = K 0 t 2 by rw [← e2, hZs', hZst, f2])
      refine ⟨k - ks, ?_⟩
      push_cast
      linarith
  have hregF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (X u) t = 0 → deriv (Y u) t = 0 →
      deriv (Z u) t ≠ 0 := by
    intro u hu t hXt hYt hZt
    by_cases hon : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc m₀ m₁
    · obtain ⟨k, hk⟩ := hon
      set t₁ : ℝ := t + k * (2 * Real.pi) with ht₁
      have hXt₁ : deriv (X u) t₁ = 0 := by
        rw [← hXt]
        exact (OneBridge.periodic_deriv (hXp u)).int_mul k t
      have hYt₁ : deriv (Y u) t₁ = 0 := by
        rw [← hYt]
        exact (OneBridge.periodic_deriv (hYp u)).int_mul k t
      have hZt₁ : deriv (Z u) t₁ = 0 := by
        rw [← hZt]
        exact (OneBridge.periodic_deriv (hZp u)).int_mul k t
      by_cases hΛd : deriv Λ t₁ = 0
      · exact hstall t₁ hk hΛd hYt₁
      · have hne0 : t₁ ≠ m₀ := fun h => hΛd (by
          rw [h, (show Λ =ᶠ[𝓝 m₀] fun _ => (0 : ℝ) from hΛ0).deriv_eq]
          exact deriv_const _ _)
        have hne1 : t₁ ≠ m₁ := fun h => hΛd (by
          rw [h, (show Λ =ᶠ[𝓝 m₁] fun _ => (1 : ℝ) from hΛ1).deriv_eq]
          exact deriv_const _ _)
        have hIoo : t₁ ∈ Ioo m₀ m₁ :=
          ⟨lt_of_le_of_ne hk.1 (Ne.symm hne0), lt_of_le_of_ne hk.2 hne1⟩
        have hev : (fun s => chordFamily α (σ u) (Λ s)) =ᶠ[𝓝 t₁]
            fun s => (⟨X u s, Z u s⟩ : ℂ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hIoo] with s hs
          exact (harc u s ⟨hs.1.le, hs.2.le⟩).symm
        have hXd' : HasDerivAt (X u) 0 t₁ := by
          rw [← hXt₁]
          exact (hXd u t₁).hasDerivAt
        have hZd' : HasDerivAt (Z u) 0 t₁ := by
          rw [← hZt₁]
          exact (hZd u t₁).hasDerivAt
        have hL : HasDerivAt (fun s => (⟨X u s, Z u s⟩ : ℂ)) 0 t₁ := by
          have h : HasDerivAt (fun s => ((X u s : ℝ) : ℂ) + ((Z u s : ℝ) : ℂ) * Complex.I)
              (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) t₁ :=
            hXd'.ofReal_comp.add (hZd'.ofReal_comp.mul_const Complex.I)
          have e : (fun s => (⟨X u s, Z u s⟩ : ℂ)) =
              fun s => ((X u s : ℝ) : ℂ) + ((Z u s : ℝ) : ℂ) * Complex.I :=
            funext fun s => Complex.mk_eq_add_mul_I _ _
          rw [e]
          simpa using h
        have hcd : HasDerivAt (chordFamily α (σ u)) (deriv (chordFamily α (σ u)) (Λ t₁))
            (Λ t₁) :=
          ((hcs.comp (contDiff_const.prodMk contDiff_id :
            ContDiff ℝ ∞ fun τ : ℝ => (u, τ))).differentiable (by simp) _).hasDerivAt
        have hΛd' : HasDerivAt Λ (deriv Λ t₁) t₁ := (hΛ.differentiable (by simp) t₁).hasDerivAt
        have hR := (hcd.scomp t₁ hΛd').congr_of_eventuallyEq hev.symm
        have h := hL.unique hR
        exact smul_ne_zero hΛd
          (deriv_chordFamily_ne_zero hα hinj hreg (hσ01 u) (hΛ01 t₁ hk)) h.symm
    · -- near a point off the arc the curve is the knot
      have hnot : ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo m₀ m₁ := fun k hk =>
        hon ⟨k, ⟨hk.1.le, hk.2.le⟩⟩
      have hev : ∀ᶠ s in 𝓝 t, W (u, s) = 0 :=
        (show ContinuousAt (fun s : ℝ => (u, s)) t from
          (continuous_const.prodMk continuous_id).continuousAt).eventually (hWnear u t hnot)
      have hX' : X u =ᶠ[𝓝 t] fun s => K 0 s 0 := by
        filter_upwards [hev] with s hs
        simp [hX, hs]
      have hZ' : Z u =ᶠ[𝓝 t] fun s => K 0 s 2 := by
        filter_upwards [hev] with s hs
        simp [hZ, hs]
      rw [hX'.deriv_eq] at hXt
      rw [hZ'.deriv_eq] at hZt
      exact OneBridge.deriv_coord_ne_zero K t hXt hYt hZt
  have hinjF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, X u s = X u t → Y u s = Y u t → Z u s = Z u t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu s t hXst hYst hZst
    by_cases hs : ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc m₀ m₁
    · by_cases ht : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc m₀ m₁
      · obtain ⟨ks, hks⟩ := hs
        obtain ⟨kt, hkt⟩ := ht
        have hXs' : X u (s + ks * (2 * Real.pi)) = X u s := (hXp u).int_mul ks s
        have hZs' : Z u (s + ks * (2 * Real.pi)) = Z u s := (hZp u).int_mul ks s
        have hXt' : X u (t + kt * (2 * Real.pi)) = X u t := (hXp u).int_mul kt t
        have hZt' : Z u (t + kt * (2 * Real.pi)) = Z u t := (hZp u).int_mul kt t
        have hYst' : K 0 s 1 = K 0 t 1 := hYst
        have h1 := harc u _ hks
        have h2 := harc u _ hkt
        rw [hXs', hZs'] at h1
        rw [hXt', hZt', ← hXst, ← hZst, h1] at h2
        have hΛeq := injOn_chordFamily hα hinj hreg (hσ01 u) (hΛ01 _ hks) (hΛ01 _ hkt) h2
        have h3 := hproj _ hks
        rw [hΛeq, ← hproj _ hkt] at h3
        obtain ⟨k, hk⟩ := OneBridge.injective_coord K (congrArg Complex.re h3)
          (show K 0 (s + ks * (2 * Real.pi)) 1 = K 0 (t + kt * (2 * Real.pi)) 1 by
            rw [hKk 1 s ks, hKk 1 t kt, hYst'])
          (congrArg Complex.im h3)
        refine ⟨k - ks + kt, ?_⟩
        push_cast
        linarith
      · exact hmixed u s t hs (not_exists.1 ht) hXst hYst hZst
    · by_cases ht : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc m₀ m₁
      · obtain ⟨k, hk⟩ := hmixed u t s ht (not_exists.1 hs) hXst.symm hYst.symm hZst.symm
        refine ⟨-k, ?_⟩
        push_cast
        linarith
      · obtain ⟨e0, e2⟩ := hoff u s (not_exists.1 hs)
        obtain ⟨f0, f2⟩ := hoff u t (not_exists.1 ht)
        exact OneBridge.injective_coord K (by rw [← e0, hXst, f0]) hYst (by rw [← e2, hZst, f2])
  have h0F : ∀ t, K 0 t = !₂[X 0 t, Y 0 t, Z 0 t] := by
    intro t
    ext j
    fin_cases j
    · simp [hX, hW0]
    · simp [hY]
    · simp [hZ, hW0]
  obtain ⟨K', hiso, hK'⟩ := OneBridge.exists_isotopic_of_coordFamily K X Y Z hXs hYs hZs
    (fun u _ => hXp u) (fun u _ => hYp u) (fun u _ => hZp u) hregF hinjF h0F
  refine ⟨K', hiso, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨f0, f2⟩ := hoff 1 t ht
    rw [hK' t]
    ext j
    fin_cases j
    · simpa using f0
    · simp [hY]
    · simpa using f2
  · have h := harc 1 t ht
    rw [hσ1, chordFamily_zero hd0] at h
    rw [hK' t]
    ext j
    fin_cases j
    · simpa using congrArg Complex.re h
    · simp [hY]
    · simpa using congrArg Complex.im h

end Knot

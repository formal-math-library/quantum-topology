/-
A body in a box embedded along a box, a column and a second copy of itself.
-/
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.TopManifold.SpunDisc

/-!
# Embedding a body in a box along a finger

A box body is a compact set above the bottom of the box `|x|, |y| ≤ 1`, `-2 ≤ z ≤ 0` which
contains all the points of the box near its bottom and its vertical sides, and which keeps away
from those sides above the box.  The handlebody `V_g` is one.

Let a box and a copy of a box body `V` lie disjointly in a space, joined by a column from the top
of the box to the bottom of the copy.  Then `V` embeds in their union so that its bottom and its
vertical sides keep the places given by the box, while a compact part of its interior keeps the
place given by the copy.  The middle of `V` is squeezed to a thin pillar, which is raised
through the column and spread out again above it.

## Main results

* `FiniteTypeFoundations.isBoxBody_standardHandlebody`.
* `FiniteTypeFoundations.exists_bodyEmbedding`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

/-- A continuous strictly increasing function has a continuous inverse on a compact interval of
its values. -/
theorem exists_intervalInverse {a : ℝ → ℝ} (hc : Continuous a) (hm : StrictMono a) {r η : ℝ}
    (hr : 0 ≤ r) (h₁ : a (-r) ≤ -η) (h₂ : η ≤ a r) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictMonoOn α (Icc (-η) η) ∧
      ∀ x ∈ Icc (-η) η, a (α x) = x ∧ |α x| ≤ r := by
  obtain ⟨α, hαc, hα⟩ :=
    TopManifold.exists_continuous_leftInverse hc.continuousOn (hm.injective.injOn (s := Icc (-r) r))
  have key : ∀ x ∈ Icc (-η) η, a (α x) = x ∧ |α x| ≤ r := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith : -r ≤ r) hc.continuousOn
      ⟨h₁.trans hx.1, hx.2.trans h₂⟩
    rw [hα t ht]
    exact ⟨rfl, abs_le.2 ht⟩
  refine ⟨α, hαc, fun x hx y hy hxy => ?_, key⟩
  rw [← hm.lt_iff_lt, (key x hx).1, (key y hy).1]
  exact hxy

/-- A compact set over the square with the shell of the lower box, narrower above it. -/
structure IsBoxBody (V : Set Space) : Prop where
  isCompact : IsCompact V
  bounds : ∀ v ∈ V, |v 0| ≤ 1 ∧ |v 1| ≤ 1 ∧ -2 ≤ v 2
  shell : ∃ s : ℝ, s < 1 ∧ (∀ v ∈ V, 0 < v 2 → max |v 0| |v 1| ≤ s) ∧
    ∀ v : Space, |v 0| ≤ 1 → |v 1| ≤ 1 → -2 ≤ v 2 → v 2 ≤ 0 →
      (s < max |v 0| |v 1| ∨ v 2 < -(1 + s)) → v ∈ V

/-- The handlebody `V_g` is a box body. -/
theorem isBoxBody_standardHandlebody (g : ℕ) : IsBoxBody (standardHandlebody g) where
  isCompact := isCompact_standardHandlebody g
  bounds v hv := ⟨hv.1, hv.2.1, by rcases hv.2.2 with h | h <;> linarith [h.1]⟩
  shell := by
    refine ⟨max (1 / 2) (1 - 4 / (3 * ((g : ℝ) + 1))), ?_, fun v hv hz => ?_,
      fun v h0 h1 h2 h3 _ => ⟨h0, h1, Or.inl ⟨h2, h3⟩⟩⟩
    · have : (0 : ℝ) < 4 / (3 * ((g : ℝ) + 1)) := by positivity
      exact max_lt (by norm_num) (by linarith)
    obtain ⟨-, -, hz' | ⟨-, i, hi⟩⟩ := hv
    · linarith [hz'.2]
    have hy := (bounds_of_coreDistSq_le hi).2.2
    have hX := abs_le.1 (abs_handleCoord_le_of_coreDistSq_le hi)
    simp only [handleCoord] at hX
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hig : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    refine max_le (le_trans ?_ (le_max_right _ _))
      ((hy.trans (by norm_num)).trans (le_max_left _ _))
    have e : (4 : ℝ) / (3 * ((g : ℝ) + 1)) * ((g : ℝ) + 1) = 4 / 3 := by field_simp
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- A compact part of the interior of a box body and what lies above the box keep away from the
bottom and from the vertical sides, and the rest of the shell lies in the body. -/
theorem IsBoxBody.exists_margin {V : Set Space} (hV : IsBoxBody V) {K : Set Space}
    (hK : IsCompact K) (hKi : K ⊆ interior V) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ (∀ v ∈ K, max |v 0| |v 1| ≤ s ∧ -(1 + s) ≤ v 2) ∧
      (∀ v ∈ V, 0 < v 2 → max |v 0| |v 1| ≤ s) ∧
      ∀ v : Space, |v 0| ≤ 1 → |v 1| ≤ 1 → -2 ≤ v 2 → v 2 ≤ 0 →
        (s < max |v 0| |v 1| ∨ v 2 < -(1 + s)) → v ∈ V := by
  obtain ⟨s₀, hs₀, habove, hshell⟩ := hV.shell
  have hint : ∀ v ∈ interior V, |v 0| < 1 ∧ |v 1| < 1 ∧ -2 < v 2 := by
    intro v hv
    have key : ∀ (j : Fin 3) (σ : ℝ), ∃ u ∈ V, ∃ e : ℝ, 0 < e ∧ u j = v j + σ * e := by
      intro j σ
      have hcont : Continuous fun e : ℝ => v + e • EuclideanSpace.single j σ := by fun_prop
      have hmem : (fun e : ℝ => v + e • EuclideanSpace.single j σ) ⁻¹'
          interior V ∈ 𝓝 (0 : ℝ) :=
        (isOpen_interior.preimage hcont).mem_nhds (by simpa using hv)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
      refine ⟨_, interior_subset (hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)),
        ε / 2, by linarith, by simp [mul_comm]⟩
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨u, hu, e, he, hue⟩ := key 0 (-1); linarith [(abs_le.1 (hV.bounds u hu).1).1]
    · obtain ⟨u, hu, e, he, hue⟩ := key 0 1; linarith [(abs_le.1 (hV.bounds u hu).1).2]
    · obtain ⟨u, hu, e, he, hue⟩ := key 1 (-1); linarith [(abs_le.1 (hV.bounds u hu).2.1).1]
    · obtain ⟨u, hu, e, he, hue⟩ := key 1 1; linarith [(abs_le.1 (hV.bounds u hu).2.1).2]
    · obtain ⟨u, hu, e, he, hue⟩ := key 2 (-1); linarith [(hV.bounds u hu).2.2]
  -- a margin for a compact part
  obtain ⟨a, ha, haK⟩ : ∃ a : ℝ, a < 1 ∧ ∀ v ∈ K, max |v 0| |v 1| ≤ a ∧ -(1 + a) ≤ v 2 := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, by simp⟩
    obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne
      (f := fun v : Space => max (max |v 0| |v 1|) (-1 - v 2)) (by fun_prop)
    obtain ⟨hw0, hw1, hw2⟩ := hint w (hKi hw)
    refine ⟨_, max_lt (max_lt hw0 hw1) (by linarith : -1 - w 2 < 1), fun v hv => ?_⟩
    have h : max (max |v 0| |v 1|) (-1 - v 2) ≤ max (max |w 0| |w 1|) (-1 - w 2) := hmax hv
    exact ⟨(le_max_left _ _).trans h, by linarith [(le_max_right _ _).trans h]⟩
  refine ⟨max (max (1 / 2) s₀) a, (le_max_left _ _).trans (le_max_left _ _),
    max_lt (max_lt (by norm_num) hs₀) ha, fun v hv => ⟨(haK v hv).1.trans (le_max_right _ _),
      by linarith [(haK v hv).2, le_max_right (max (1 / 2 : ℝ) s₀) a]⟩,
    fun v hv hz => (habove v hv hz).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun v h0 h1 h2 h3 h => hshell v h0 h1 h2 h3 ?_⟩
  have hle : s₀ ≤ max (max (1 / 2) s₀) a := (le_max_right _ _).trans (le_max_left _ _)
  exact h.imp hle.trans_lt fun h => by linarith

/-- Squeeze the middle of a box to a thin pillar and raise it by three, keeping the bottom and
the vertical sides. -/
theorem exists_pillarMap {s δ : ℝ} (hs : 1 / 2 ≤ s) (hs₁ : s < 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 4) :
    ∃ P : Space → Space, Continuous P ∧ InjOn P {v | max |v 0| |v 1| ≤ 1} ∧
      ∀ v : Space, max |v 0| |v 1| ≤ 1 → -2 ≤ v 2 →
        (v 2 = -2 ∨ (v 2 ≤ 0 ∧ max |v 0| |v 1| = 1) → P v = v) ∧
        (max |v 0| |v 1| ≤ s → -(1 + s) ≤ v 2 →
          P v = !₂[δ / s * v 0, δ / s * v 1, v 2 + 3]) ∧
        |P v 0| ≤ 1 ∧ |P v 1| ≤ 1 ∧ v 2 ≤ P v 2 ∧ P v 2 ≤ v 2 + 3 ∧
        (max |v 0| |v 1| < 1 → |P v 0| < 1 ∧ |P v 1| < 1) ∧
        (v 2 ≤ 0 → 0 < P v 2 → |P v 0| ≤ 2 * δ ∧ |P v 1| ≤ 2 * δ) := by
  have hs0 : 0 < s := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hδs : δ < s := by linarith
  -- the height at which the bottom is left, and the radial profile
  let β : ℝ → ℝ := fun z => min 1 (max 0 ((z + 2) / (1 - s)))
  have hβ0 : ∀ z, 0 ≤ β z := fun z => le_min zero_le_one (le_max_left _ _)
  have hβ1 : ∀ z, β z ≤ 1 := fun z => min_le_left _ _
  have hβm : Monotone β := fun z z' h => by
    simp only [β]; gcongr
  let h : ℝ → ℝ := fun t => min t s * (δ / s) + max 0 (t - s) * ((1 - δ) / (1 - s))
  let μ : ℝ → ℝ := fun t => (δ + max 0 (t - s) * ((1 - δ) / (1 - s))) / max t s
  have hA : 0 < (1 - δ) / (1 - s) := div_pos (by linarith) h1s
  have hμpos : ∀ t, 0 < μ t := fun t =>
    div_pos (by nlinarith [le_max_left (0 : ℝ) (t - s)]) (hs0.trans_le (le_max_right _ _))
  have hμt : ∀ t, t * μ t = h t := by
    intro t
    rcases le_total t s with ht | ht
    · simp only [μ, h, max_eq_left (sub_nonpos.2 ht), max_eq_right ht, min_eq_left ht]
      field_simp; ring
    · simp only [μ, h, max_eq_left ht, min_eq_right ht]
      field_simp [(hs0.trans_le ht).ne']
  have hμs : ∀ t ≤ s, μ t = δ / s := fun t ht => by
    simp only [μ, max_eq_left (sub_nonpos.2 ht), max_eq_right ht]; ring
  have hmono : StrictMono h := by
    intro t t' htt'
    simp only [h]
    have hd : 0 < δ / s := div_pos hδ hs0
    rcases le_total t' s with ht' | ht'
    · rw [min_eq_left ht', min_eq_left (htt'.le.trans ht'), max_eq_left (sub_nonpos.2 ht'),
        max_eq_left (sub_nonpos.2 (htt'.le.trans ht'))]
      nlinarith
    · rw [min_eq_right ht', max_eq_right (sub_nonneg.2 ht')]
      rcases le_total t s with ht | ht
      · rw [min_eq_left ht, max_eq_left (sub_nonpos.2 ht)]
        rcases ht.lt_or_eq with ht | rfl <;> nlinarith
      · rw [min_eq_right ht, max_eq_right (sub_nonneg.2 ht)]; nlinarith
  have hh1 : h 1 = 1 := by
    simp only [h, min_eq_right hs₁.le, max_eq_right h1s.le]
    field_simp; ring
  have hh0 : h 0 = 0 := by
    simp only [h, min_eq_left hs0.le, max_eq_left (by linarith : (0 : ℝ) - s ≤ 0)]; ring
  let l : ℝ → ℝ → ℝ := fun t z => (1 - β z) + β z * μ t
  have hlpos : ∀ t z, 0 < l t z := fun t z => by
    simp only [l]
    rcases (hβ1 z).lt_or_eq with hb | hb
    · nlinarith [hβ0 z, hμpos t]
    · rw [hb]; linarith [hμpos t]
  have hlt : ∀ t z, t * l t z = (1 - β z) * t + β z * h t := fun t z => by
    rw [← hμt]; simp only [l]; ring
  have hlmono : ∀ z, StrictMono fun t => t * l t z := by
    intro z t t' htt'
    simp only [hlt]
    rcases (hβ1 z).lt_or_eq with hb | hb
    · nlinarith [hβ0 z, hmono htt']
    · rw [hb]; linarith [hmono htt']
  -- the amount of raising
  let T : ℝ → ℝ := fun t => 3 * min 1 (max 0 (2 - t / δ))
  have hT0 : ∀ t, 0 ≤ T t := fun t =>
    mul_nonneg (by norm_num) (le_min zero_le_one (le_max_left _ _))
  have hT3 : ∀ t, T t ≤ 3 := fun t =>
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (mul_one _).le
  let t₀ : Space → ℝ := fun v => max |v 0| |v 1|
  let P : Space → Space := fun v =>
    !₂[l (t₀ v) (v 2) * v 0, l (t₀ v) (v 2) * v 1,
      v 2 + T (t₀ v * l (t₀ v) (v 2)) * β (v 2)]
  have hP0 : ∀ v, P v 0 = l (t₀ v) (v 2) * v 0 := fun v => by simp [P]
  have hP1 : ∀ v, P v 1 = l (t₀ v) (v 2) * v 1 := fun v => by simp [P]
  have hP2 : ∀ v, P v 2 = v 2 + T (t₀ v * l (t₀ v) (v 2)) * β (v 2) := fun v => by simp [P]
  have hnorm : ∀ v, max |P v 0| |P v 1| = t₀ v * l (t₀ v) (v 2) := fun v => by
    rw [hP0, hP1, abs_mul, abs_mul, abs_of_pos (hlpos _ _), ← mul_max_of_nonneg _ _ (hlpos _ _).le]
    exact mul_comm _ _
  refine ⟨P, ?_, ?_, ?_⟩
  · have hmx : ∀ v : Space, max (t₀ v) s ≠ 0 := fun v => (hs0.trans_le (le_max_right _ _)).ne'
    simp only [P, l, μ, β, T, t₀] at hmx ⊢
    fun_prop (disch := assumption)
  · intro v hv v' hv' e
    have hn : t₀ v * l (t₀ v) (v 2) = t₀ v' * l (t₀ v') (v' 2) := by
      rw [← hnorm, ← hnorm, e]
    have h2 : v 2 + T (t₀ v * l (t₀ v) (v 2)) * β (v 2) =
        v' 2 + T (t₀ v * l (t₀ v) (v 2)) * β (v' 2) := by
      conv_rhs => rw [hn]
      rw [← hP2, ← hP2, e]
    have hz : v 2 = v' 2 := by
      rcases lt_trichotomy (v 2) (v' 2) with hlt' | heq | hgt
      · nlinarith [hβm hlt'.le, hT0 (t₀ v * l (t₀ v) (v 2))]
      · exact heq
      · nlinarith [hβm hgt.le, hT0 (t₀ v * l (t₀ v) (v 2))]
    rw [← hz] at hn
    have ht : t₀ v = t₀ v' := (hlmono (v 2)).injective hn
    have hl : l (t₀ v') (v' 2) = l (t₀ v) (v 2) := by rw [ht, hz]
    ext k
    fin_cases k
    · simpa [hP0, hl, (hlpos _ _).ne'] using congrArg (fun q : Space => q 0) e
    · simpa [hP1, hl, (hlpos _ _).ne'] using congrArg (fun q : Space => q 1) e
    · exact hz
  intro v hv hv2
  have hv0 : 0 ≤ t₀ v := (abs_nonneg _).trans (le_max_left _ _)
  have hle1 : t₀ v * l (t₀ v) (v 2) ≤ 1 := by
    rw [hlt]
    nlinarith [hmono.monotone hv, hh1, hβ0 (v 2), hβ1 (v 2)]
  refine ⟨?_, ?_, ((le_max_left _ _).trans (hnorm v).le).trans hle1,
    ((le_max_right _ _).trans (hnorm v).le).trans hle1, ?_, ?_, ?_, ?_⟩
  · rintro (hz | ⟨hz, ht⟩)
    · have hb : β (v 2) = 0 := by simp [β, hz]
      have hl1 : l (t₀ v) (v 2) = 1 := by simp [l, hb]
      ext k; fin_cases k <;> simp [hP0, hP1, hP2, hl1, hb]
    · have hl1 : l (t₀ v) (v 2) = 1 := by
        have := hlt 1 (v 2)
        rw [show t₀ v = 1 from ht]
        rw [hh1] at this; linarith
      have hT1 : T (t₀ v * l (t₀ v) (v 2)) = 0 := by
        rw [hl1, show t₀ v = 1 from ht, mul_one]
        have : (2 : ℝ) - 1 / δ ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hδ]; linarith
        simp only [T, max_eq_left this, min_eq_right zero_le_one, mul_zero]
      simp only [hl1, mul_one] at hT1
      ext k; fin_cases k <;> simp [hP0, hP1, hP2, hl1, hT1]
  · intro ht hz
    have hb : β (v 2) = 1 := min_eq_left (le_max_of_le_right
      ((le_div_iff₀ h1s).2 (by linarith)))
    have hl1 : l (t₀ v) (v 2) = δ / s := by
      simp only [l, hb, sub_self, zero_add, one_mul]
      exact hμs _ ht
    have hT1 : T (t₀ v * l (t₀ v) (v 2)) = 3 := by
      have hle : t₀ v * l (t₀ v) (v 2) ≤ δ := by
        rw [hl1]
        calc t₀ v * (δ / s) ≤ s * (δ / s) := mul_le_mul_of_nonneg_right ht (by positivity)
          _ = δ := by field_simp
      have : (1 : ℝ) ≤ max 0 (2 - t₀ v * l (t₀ v) (v 2) / δ) :=
        le_max_of_le_right (by linarith [(div_le_one hδ).2 hle])
      simp only [T, min_eq_left this, mul_one]
    rw [hl1] at hT1
    ext k; fin_cases k <;> simp [hP0, hP1, hP2, hl1, hT1, hb]
  · rw [hP2]; nlinarith [hT0 (t₀ v * l (t₀ v) (v 2)), hβ0 (v 2)]
  · rw [hP2]
    nlinarith [hT3 (t₀ v * l (t₀ v) (v 2)), hT0 (t₀ v * l (t₀ v) (v 2)), hβ0 (v 2), hβ1 (v 2)]
  · intro ht
    have hlt1 : t₀ v * l (t₀ v) (v 2) < 1 := by
      rw [hlt]
      have := hmono.lt_iff_lt.2 ht
      rcases (hβ1 (v 2)).lt_or_eq with hb | hb
      · nlinarith [hβ0 (v 2)]
      · rw [hb]; linarith
    exact ⟨(le_max_left _ _).trans_lt ((hnorm v).trans_lt hlt1),
      (le_max_right _ _).trans_lt ((hnorm v).trans_lt hlt1)⟩
  · intro hz hp
    have hle : t₀ v * l (t₀ v) (v 2) ≤ 2 * δ := by
      by_contra hgt
      have : T (t₀ v * l (t₀ v) (v 2)) = 0 := by
        have : (2 : ℝ) - t₀ v * l (t₀ v) (v 2) / δ ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hδ]; linarith [not_le.1 hgt]
        simp only [T, max_eq_left this, min_eq_right zero_le_one, mul_zero]
      rw [hP2, this] at hp; linarith
    exact ⟨((le_max_left _ _).trans (hnorm v).le).trans hle,
      ((le_max_right _ _).trans (hnorm v).le).trans hle⟩

/-- A strictly increasing function on a short interval blends, with the height, into a spreading
of the short interval. -/
theorem exists_spreading {b α : ℝ → ℝ} (hbc : Continuous b) (hαc : Continuous α)
    (hbm : StrictMono b) (hb : ∀ u, |b u| < 1) {s δ : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hδ : 0 < δ)
    (hαm : StrictMonoOn α (Icc (-(2 * δ)) (2 * δ))) :
    ∃ Ψ : ℝ → ℝ → ℝ, Continuous (Function.uncurry Ψ) ∧
      (∀ z, StrictMonoOn (fun x => Ψ x z) (Icc (-(2 * δ)) (2 * δ))) ∧
      (∀ z, ∀ x ∈ Icc (-(2 * δ)) (2 * δ), |Ψ x z| < 1) ∧ (∀ x, Ψ x 1 = b (α x)) ∧
      ∀ x z, |x| ≤ δ → 2 - s ≤ z → Ψ x z = s / δ * x := by
  have h1s : 0 < 1 - s := by linarith
  let cl : ℝ → ℝ := fun x => max (-δ) (min δ x)
  let σ : ℝ → ℝ := fun x => s / δ * cl x + (1 - s) / (2 * δ) * (x - cl x)
  let γ : ℝ → ℝ := fun z => min 1 (max 0 ((z - 1) / (1 - s)))
  have hγ0 : ∀ z, 0 ≤ γ z := fun z => le_min zero_le_one (le_max_left _ _)
  have hγ1 : ∀ z, γ z ≤ 1 := fun z => min_le_left _ _
  have hsd : 0 < s / δ := div_pos hs hδ
  have htd : 0 < (1 - s) / (2 * δ) := div_pos h1s (by linarith)
  have hσm : StrictMono σ := by
    intro x y hxy
    have h1 : cl x ≤ cl y := max_le_max le_rfl (min_le_min le_rfl hxy.le)
    have h2 : cl y - cl x ≤ y - x := by
      simp only [cl, max_def, min_def]; split_ifs <;> linarith
    simp only [σ]
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith
    · rw [h1]; nlinarith
  have hσb : ∀ x ∈ Icc (-(2 * δ)) (2 * δ), |σ x| < 1 := by
    intro x hx
    have e1 : s / δ * δ = s := by field_simp
    have e2 : (1 - s) / (2 * δ) * δ = (1 - s) / 2 := by field_simp
    have hhi : σ (2 * δ) = s + (1 - s) / 2 := by
      simp only [σ, cl, min_eq_left (by linarith : δ ≤ 2 * δ),
        max_eq_right (by linarith : -δ ≤ δ)]
      linarith [e1, e2, mul_sub ((1 - s) / (2 * δ)) (2 * δ) δ]
    have hlo : σ (-(2 * δ)) = -(s + (1 - s) / 2) := by
      simp only [σ, cl, min_eq_right (by linarith : -(2 * δ) ≤ δ),
        max_eq_left (by linarith : -(2 * δ) ≤ -δ)]
      linarith [e1, e2, mul_sub ((1 - s) / (2 * δ)) (-(2 * δ)) (-δ)]
    exact abs_lt.2 ⟨by linarith [hσm.monotone hx.1], by linarith [hσm.monotone hx.2]⟩
  refine ⟨fun x z => (1 - γ z) * b (α x) + γ z * σ x, ?_, fun z x hx y hy hxy => ?_,
    fun z x hx => ?_, fun x => by simp [γ], fun x z hx hz => ?_⟩
  · simp only [σ, γ, cl]
    fun_prop
  · show (1 - γ z) * b (α x) + γ z * σ x < (1 - γ z) * b (α y) + γ z * σ y
    have h1 := hbm (hαm hx hy hxy)
    rcases (hγ1 z).lt_or_eq with hg | hg
    · nlinarith [hγ0 z, hσm hxy]
    · rw [hg]; linarith [hσm hxy]
  · show |(1 - γ z) * b (α x) + γ z * σ x| < 1
    obtain ⟨h1, h2⟩ := abs_lt.1 (hb (α x))
    obtain ⟨h3, h4⟩ := abs_lt.1 (hσb x hx)
    rcases (hγ1 z).lt_or_eq with hg | hg
    · exact abs_lt.2 ⟨by nlinarith [hγ0 z], by nlinarith [hγ0 z]⟩
    · rw [hg]; exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have hg : γ z = 1 := min_eq_left (le_max_of_le_right ((le_div_iff₀ h1s).2 (by linarith)))
    have hc : cl x = x := by
      simp only [cl, min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
    simp [hg, σ, hc]

/-- If a box `c`, a copy `e` of a box body `V` and a column `τ` from the top of the box to the
bottom of the copy are embedded, then `V` embeds in their union so that it agrees with `c` on its
bottom and vertical sides and with `e` on a given compact part `K` of its interior. -/
theorem exists_bodyEmbedding {V : Set Space} (hV : IsBoxBody V) {X : Type} [TopologicalSpace X]
    [T2Space X]
    {c e τ : Space → X} {r : ℝ} (hr : 0 < r) {a₀ a₁ b₀ b₁ : ℝ → ℝ}
    (ha₀ : Continuous a₀ ∧ StrictMono a₀ ∧ a₀ 0 = 0 ∧ ∀ u, |a₀ u| < 1)
    (ha₁ : Continuous a₁ ∧ StrictMono a₁ ∧ a₁ 0 = 0 ∧ ∀ u, |a₁ u| < 1)
    (hb₀ : Continuous b₀ ∧ StrictMono b₀ ∧ ∀ u, |b₀ u| < 1)
    (hb₁ : Continuous b₁ ∧ StrictMono b₁ ∧ ∀ u, |b₁ u| < 1)
    {B : Set Space} (hB : B = {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 ∈ Icc (-2 : ℝ) 0})
    (hcc : ContinuousOn c B) (hci : InjOn c B)
    (hec : ContinuousOn e V) (hei : InjOn e V)
    (hce : Disjoint (c '' B) (e '' V))
    (hτc : ContinuousOn τ {q | |q 0| ≤ r ∧ |q 1| ≤ r ∧ q 2 ∈ Icc (0 : ℝ) 1})
    (hτi : InjOn τ {q | |q 0| ≤ r ∧ |q 1| ≤ r ∧ q 2 ∈ Icc (0 : ℝ) 1})
    (hτ : ∀ q : Space, |q 0| ≤ r → |q 1| ≤ r →
      (q 2 = 0 → τ q = c !₂[a₀ (q 0), a₁ (q 1), 0]) ∧
      (q 2 = 1 → τ q = e !₂[b₀ (q 0), b₁ (q 1), -2]) ∧
      (q 2 ∈ Ioo (0 : ℝ) 1 → τ q ∉ c '' B ∧ τ q ∉ e '' V))
    {K : Set Space} (hK : IsCompact K) (hKi : K ⊆ interior V) :
    ∃ G : Space → X, ContinuousOn G V ∧
      InjOn G V ∧
      (∀ v ∈ V, v 2 ≤ 0 → v 2 = -2 ∨ |v 0| = 1 ∨ |v 1| = 1 → G v = c v) ∧
      EqOn G e K ∧
      ∀ v ∈ V, ¬ (v 2 ≤ 0 ∧ (v 2 = -2 ∨ |v 0| = 1 ∨ |v 1| = 1)) →
        G v ∈ c '' {q | |q 0| < 1 ∧ |q 1| < 1 ∧ q 2 ∈ Ioc (-2 : ℝ) 0} ∪
          τ '' {q | |q 0| ≤ r ∧ |q 1| ≤ r ∧ q 2 ∈ Ioo (0 : ℝ) 1} ∪
          e '' V := by
  obtain ⟨ha₀c, ha₀m, ha₀z, -⟩ := ha₀
  obtain ⟨ha₁c, ha₁m, ha₁z, -⟩ := ha₁
  obtain ⟨hb₀c, hb₀m, hb₀b⟩ := hb₀
  obtain ⟨hb₁c, hb₁m, hb₁b⟩ := hb₁
  obtain ⟨s, hs, hs₁, hKs, hhs, hshell⟩ := hV.exists_margin hK hKi
  have hs0 : 0 < s := by linarith
  set η := min (min (a₀ r) (-a₀ (-r))) (min (a₁ r) (-a₁ (-r))) with hη
  have hη0 : 0 < η := by
    have h1 := ha₀m hr; have h2 := ha₀m (neg_lt_zero.2 hr)
    have h3 := ha₁m hr; have h4 := ha₁m (neg_lt_zero.2 hr)
    rw [ha₀z] at h1 h2; rw [ha₁z] at h3 h4
    simp only [hη, lt_min_iff]
    exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩
  set δ := min (1 / 4) (η / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδη : 2 * δ ≤ η := by linarith [min_le_right (1 / 4 : ℝ) (η / 2)]
  have hη₁ : η ≤ a₀ r := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ -a₀ (-r) := (min_le_left _ _).trans (min_le_right _ _)
  have hη₃ : η ≤ a₁ r := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄ : η ≤ -a₁ (-r) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨α₀, hα₀c, hα₀m, hα₀⟩ := exists_intervalInverse ha₀c ha₀m hr.le
    (η := 2 * δ) (by linarith) (hδη.trans hη₁)
  obtain ⟨α₁, hα₁c, hα₁m, hα₁⟩ := exists_intervalInverse ha₁c ha₁m hr.le
    (η := 2 * δ) (by linarith) (hδη.trans hη₃)
  obtain ⟨P, hPc, hPi, hP⟩ := exists_pillarMap hs hs₁ hδ0 (min_le_left _ _)
  obtain ⟨Ψ₀, hΨ₀c, hΨ₀m, hΨ₀b, hΨ₀1, hΨ₀s⟩ :=
    exists_spreading hb₀c hα₀c hb₀m hb₀b hs0 hs₁ hδ0 hα₀m
  obtain ⟨Ψ₁, hΨ₁c, hΨ₁m, hΨ₁b, hΨ₁1, hΨ₁s⟩ :=
    exists_spreading hb₁c hα₁c hb₁m hb₁b hs0 hs₁ hδ0 hα₁m
  have hVP : ∀ v ∈ V, max |v 0| |v 1| ≤ 1 ∧ -2 ≤ v 2 := fun v hv =>
    ⟨max_le (hV.bounds v hv).1 (hV.bounds v hv).2.1, (hV.bounds v hv).2.2⟩
  -- where the pillar map sends the handlebody
  have hhigh : ∀ v ∈ V, max |v 0| |v 1| ≤ s → -(1 + s) ≤ v 2 →
      |P v 0| ≤ δ ∧ |P v 1| ≤ δ ∧ !₂[Ψ₀ (P v 0) (P v 2), Ψ₁ (P v 1) (P v 2), P v 2 - 3] = v := by
    intro v hv ht hz
    have e := (hP v (hVP v hv).1 (hVP v hv).2).2.1 ht hz
    have hb : ∀ u : ℝ, |u| ≤ s → |δ / s * u| ≤ δ := fun u hu => by
      rw [abs_mul, abs_of_pos (div_pos hδ0 hs0)]
      calc δ / s * |u| ≤ δ / s * s := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = δ := by field_simp
    have e0 : P v 0 = δ / s * v 0 := by simp [e]
    have e1 : P v 1 = δ / s * v 1 := by simp [e]
    have e2 : P v 2 = v 2 + 3 := by simp [e]
    have b0 := e0 ▸ hb _ ((le_max_left _ _).trans ht)
    have b1 := e1 ▸ hb _ ((le_max_right _ _).trans ht)
    refine ⟨b0, b1, ?_⟩
    rw [hΨ₀s _ _ b0 (by linarith), hΨ₁s _ _ b1 (by linarith), e0, e1, e2]
    ext k; fin_cases k <;> simp <;> field_simp
  have hcol : ∀ v ∈ V, 0 < P v 2 → |P v 0| ≤ 2 * δ ∧ |P v 1| ≤ 2 * δ := by
    intro v hv hp
    by_cases hz : v 2 ≤ 0
    · exact (hP v (hVP v hv).1 (hVP v hv).2).2.2.2.2.2.2.2 hz hp
    · obtain ⟨h0, h1, -⟩ := hhigh v hv (hhs v hv (not_le.1 hz)) (by linarith [not_le.1 hz])
      exact ⟨by linarith, by linarith⟩
  have hbox : ∀ v ∈ V, P v 2 ≤ 0 → P v ∈ B := fun v hv hp => by
    obtain ⟨-, -, h0, h1, h2, -, -, -⟩ := hP v (hVP v hv).1 (hVP v hv).2
    rw [hB]; exact ⟨h0, h1, by linarith [(hVP v hv).2], hp⟩
  let Q : Space → Space := fun w => !₂[Ψ₀ (w 0) (w 2), Ψ₁ (w 1) (w 2), w 2 - 3]
  have hQc : Continuous Q :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun k => by
      fin_cases k
      · exact hΨ₀c.comp (f := fun w : Space => (w 0, w 2)) (by fun_prop)
      · exact hΨ₁c.comp (f := fun w : Space => (w 1, w 2)) (by fun_prop)
      · exact (by fun_prop : Continuous fun w : Space => w 2 - 3)
  have hQV : ∀ v ∈ V, 1 ≤ P v 2 → Q (P v) ∈ V := by
    intro v hv hp
    by_cases hz : v 2 ≤ 0
    · obtain ⟨h0, h1⟩ := hcol v hv (by linarith)
      obtain ⟨-, -, -, -, -, h5, -, -⟩ := hP v (hVP v hv).1 (hVP v hv).2
      have hq2 : Q (P v) 2 = P v 2 - 3 := by simp [Q]
      have hq0 : Q (P v) 0 = Ψ₀ (P v 0) (P v 2) := by simp [Q]
      have hq1 : Q (P v) 1 = Ψ₁ (P v 1) (P v 2) := by simp [Q]
      by_cases hm : s < max |Q (P v) 0| |Q (P v) 1| ∨ Q (P v) 2 < -(1 + s)
      · exact hshell _ (hq0 ▸ (hΨ₀b _ _ (abs_le.1 h0)).le) (hq1 ▸ (hΨ₁b _ _ (abs_le.1 h1)).le)
          (by linarith) (by linarith) hm
      obtain ⟨hm, hm2⟩ := not_or.1 hm
      rw [not_lt] at hm hm2
      -- otherwise the point is the image of itself in the raised middle
      have hz2 : 2 - s ≤ P v 2 := by linarith
      have hmid : ∀ {Ψ : ℝ → ℝ → ℝ} {x : ℝ},
          StrictMonoOn (fun x => Ψ x (P v 2)) (Icc (-(2 * δ)) (2 * δ)) →
          (∀ x, |x| ≤ δ → Ψ x (P v 2) = s / δ * x) → |x| ≤ 2 * δ → |Ψ x (P v 2)| ≤ s →
          |x| ≤ δ := by
        intro Ψ x hmo hlin hx hb
        refine abs_le.2 ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
        · have := hmo (abs_le.1 hx) ⟨by linarith, by linarith⟩ hlt
          simp only [hlin (-δ) (by rw [abs_neg, abs_of_pos hδ0]), mul_neg,
            div_mul_cancel₀ _ hδ0.ne'] at this
          linarith [(abs_le.1 hb).1]
        · have := hmo ⟨by linarith, by linarith⟩ (abs_le.1 hx) hlt
          simp only [hlin δ (abs_of_pos hδ0).le, div_mul_cancel₀ _ hδ0.ne'] at this
          linarith [(abs_le.1 hb).2]
      have b0 := hmid (hΨ₀m _) (fun x hx => hΨ₀s x _ hx hz2) h0
        (hq0 ▸ (le_max_left _ _).trans hm)
      have b1 := hmid (hΨ₁m _) (fun x hx => hΨ₁s x _ hx hz2) h1
        (hq1 ▸ (le_max_right _ _).trans hm)
      have hu : max |Q (P v) 0| |Q (P v) 1| ≤ 1 := hm.trans hs₁.le
      have e := (hP _ hu (by linarith)).2.1 hm hm2
      have heq : P (Q (P v)) = P v := by
        rw [e, hq0, hq1, hq2, hΨ₀s _ _ b0 hz2, hΨ₁s _ _ b1 hz2]
        ext k; fin_cases k <;> simp <;> field_simp
      rw [hPi hu (hVP v hv).1 heq]
      exact hv
    · have e := (hhigh v hv (hhs v hv (not_le.1 hz)) (by linarith [not_le.1 hz])).2.2
      show !₂[Ψ₀ (P v 0) (P v 2), Ψ₁ (P v 1) (P v 2), P v 2 - 3] ∈ V
      rw [e]; exact hv
  let M : Space → Space := fun w => !₂[α₀ (w 0), α₁ (w 1), w 2]
  have hMc : Continuous M :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <| continuous_pi fun k => by
      fin_cases k
      · exact hα₀c.comp (by fun_prop)
      · exact hα₁c.comp (by fun_prop)
      · exact (by fun_prop : Continuous fun w : Space => w 2)
  have hMr : ∀ v ∈ V, 0 ≤ P v 2 → P v 2 ≤ 1 → |P v 0| ≤ 2 * δ ∧ |P v 1| ≤ 2 * δ →
      M (P v) ∈ {q : Space | |q 0| ≤ r ∧ |q 1| ≤ r ∧ q 2 ∈ Icc (0 : ℝ) 1} := by
    intro v _ h0 h1 hc
    exact ⟨by simpa [M] using (hα₀ _ (abs_le.1 hc.1)).2,
      by simpa [M] using (hα₁ _ (abs_le.1 hc.2)).2, by simpa [M] using And.intro h0 h1⟩
  let G : Space → X := fun v =>
    if P v 2 ≤ 0 then c (P v) else if P v 2 < 1 then τ (M (P v)) else e (Q (P v))
  -- the three closed pieces
  have hG₂ : ∀ v ∈ V, 0 ≤ P v 2 → P v 2 ≤ 1 → |P v 0| ≤ 2 * δ ∧ |P v 1| ≤ 2 * δ →
      G v = τ (M (P v)) := by
    intro v hv h0 h1 hc
    have hm := hMr v hv h0 h1 hc
    rcases h0.lt_or_eq with h0 | h0
    · rcases h1.lt_or_eq with h1 | h1
      · simp [G, not_le.2 h0, h1]
      · rw [(hτ _ hm.1 hm.2.1).2.1 (by simp [M, h1])]
        simp [G, M, Q, h1, hΨ₀1, hΨ₁1]
        norm_num
    · rw [(hτ _ hm.1 hm.2.1).1 (by simp [M, ← h0])]
      simp only [G, ← h0, le_refl, if_true]
      congr 1
      ext k
      fin_cases k <;>
        simp [M, (hα₀ _ (abs_le.1 hc.1)).1, (hα₁ _ (abs_le.1 hc.2)).1, ← h0]
  have hVcl : IsClosed V := hV.isCompact.isClosed
  have hp2 : Continuous fun v => P v 2 := (by fun_prop : Continuous fun w : Space => w 2).comp hPc
  have hp0 : Continuous fun v => |P v 0| :=
    (by fun_prop : Continuous fun w : Space => |w 0|).comp hPc
  have hp1 : Continuous fun v => |P v 1| :=
    (by fun_prop : Continuous fun w : Space => |w 1|).comp hPc
  let S₁ := V ∩ {v | P v 2 ≤ 0}
  let S₂ := V ∩ {v | 0 ≤ P v 2 ∧ P v 2 ≤ 1 ∧ |P v 0| ≤ 2 * δ ∧ |P v 1| ≤ 2 * δ}
  let S₃ := V ∩ {v | 1 ≤ P v 2}
  have hS₁ : IsClosed S₁ := hVcl.inter (isClosed_le hp2 continuous_const)
  have hS₂ : IsClosed S₂ := hVcl.inter ((isClosed_le continuous_const hp2).inter
    ((isClosed_le hp2 continuous_const).inter
      ((isClosed_le hp0 continuous_const).inter (isClosed_le hp1 continuous_const))))
  have hS₃ : IsClosed S₃ := hVcl.inter (isClosed_le continuous_const hp2)
  have hcover : V ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro v hv
    rcases le_or_gt (P v 2) 0 with h | h
    · exact Or.inl (Or.inl ⟨hv, h⟩)
    rcases le_or_gt 1 (P v 2) with h' | h'
    · exact Or.inr ⟨hv, h'⟩
    · exact Or.inl (Or.inr ⟨hv, h.le, h'.le, hcol v hv h⟩)
  refine ⟨G, ContinuousOn.mono ?_ hcover, ?_, ?_, ?_, ?_⟩
  · refine ((ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂).union_of_isClosed ?_
      (hS₁.union hS₂) hS₃)
    · exact (hcc.comp hPc.continuousOn fun v hv => hbox v hv.1 hv.2).congr
        fun v hv => if_pos hv.2
    · exact (hτc.comp (hMc.comp hPc).continuousOn fun v hv =>
        hMr v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2).congr
          fun v hv => hG₂ v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    · exact (hec.comp (hQc.comp hPc).continuousOn fun v hv => hQV v hv.1 hv.2).congr
        fun v hv => by
          have h : (1 : ℝ) ≤ P v 2 := hv.2
          simp [G, not_le.2 (show (0 : ℝ) < P v 2 by linarith), not_lt.2 h]
  · -- injectivity
    have inc : ∀ v ∈ V, ∀ v' ∈ V, P v = P v' → v = v' :=
      fun v hv v' hv' h => hPi (hVP v hv).1 (hVP v' hv').1 h
    have kind : ∀ v ∈ V, (P v 2 ≤ 0 ∧ G v = c (P v) ∧ G v ∈ c '' B) ∨
        (P v 2 ∈ Ioo 0 1 ∧ G v = τ (M (P v)) ∧ G v ∉ c '' B ∧ G v ∉ e '' V) ∨
        (1 ≤ P v 2 ∧ G v = e (Q (P v)) ∧ G v ∈ e '' V) := by
      intro v hv
      rcases le_or_gt (P v 2) 0 with h | h
      · have e' : G v = c (P v) := if_pos h
        exact Or.inl ⟨h, e', e' ▸ mem_image_of_mem c (hbox v hv h)⟩
      rcases le_or_gt 1 (P v 2) with h' | h'
      · have e' : G v = e (Q (P v)) := by simp [G, not_le.2 h, not_lt.2 h']
        exact Or.inr (Or.inr ⟨h', e', e' ▸ mem_image_of_mem e (hQV v hv h')⟩)
      · have e' : G v = τ (M (P v)) := by simp [G, not_le.2 h, h']
        have hm := hMr v hv h.le h'.le (hcol v hv h)
        have := (hτ _ hm.1 hm.2.1).2.2 (by simpa [M] using And.intro h h')
        exact Or.inr (Or.inl ⟨⟨h, h'⟩, e', e' ▸ this.1, e' ▸ this.2⟩)
    intro v hv v' hv' hG
    rcases kind v hv with ⟨p, ev, mv⟩ | ⟨p, ev, nv, nv'⟩ | ⟨p, ev, mv⟩ <;>
      rcases kind v' hv' with ⟨q, ew, mw⟩ | ⟨q, ew, nw, nw'⟩ | ⟨q, ew, mw⟩
    · exact inc v hv v' hv' (hci (hbox v hv p) (hbox v' hv' q) (ev.symm.trans (hG.trans ew)))
    · exact absurd (hG ▸ mv) nw
    · exact absurd (hG ▸ mv) fun h => disjoint_left.1 hce h mw
    · exact absurd (hG.symm ▸ mw) nv
    · refine inc v hv v' hv' ?_
      obtain ⟨h0, h1⟩ := hcol v hv p.1
      obtain ⟨k0, k1⟩ := hcol v' hv' q.1
      have hmm := hτi (hMr v hv p.1.le p.2.le ⟨h0, h1⟩) (hMr v' hv' q.1.le q.2.le ⟨k0, k1⟩)
        (ev.symm.trans (hG.trans ew))
      ext k
      fin_cases k
      · exact hα₀m.injOn (abs_le.1 h0) (abs_le.1 k0)
          (by simpa [M] using congrArg (fun w : Space => w 0) hmm)
      · exact hα₁m.injOn (abs_le.1 h1) (abs_le.1 k1)
          (by simpa [M] using congrArg (fun w : Space => w 1) hmm)
      · simpa [M] using congrArg (fun w : Space => w 2) hmm
    · exact absurd (hG.symm ▸ mw) nv'
    · exact absurd (hG.symm ▸ mw) fun h => disjoint_left.1 hce h mv
    · exact absurd (hG ▸ mv) nw'
    · refine inc v hv v' hv' ?_
      obtain ⟨h0, h1⟩ := hcol v hv (by linarith)
      obtain ⟨k0, k1⟩ := hcol v' hv' (by linarith)
      have hqq := hei (hQV v hv p) (hQV v' hv' q) (ev.symm.trans (hG.trans ew))
      have e2 : P v 2 = P v' 2 := by
        simpa [Q] using congrArg (fun w : Space => w 2) hqq
      ext k
      fin_cases k
      · exact (hΨ₀m (P v 2)).injOn (abs_le.1 h0) (abs_le.1 k0)
          (by simpa [Q, e2] using congrArg (fun w : Space => w 0) hqq)
      · exact (hΨ₁m (P v 2)).injOn (abs_le.1 h1) (abs_le.1 k1)
          (by simpa [Q, e2] using congrArg (fun w : Space => w 1) hqq)
      · exact e2
  · intro v hv hz hside
    have hfix : P v = v := (hP v (hVP v hv).1 (hVP v hv).2).1 <| by
      rcases hside with h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨hz, le_antisymm (hVP v hv).1 (h ▸ le_max_left _ _)⟩
      · exact Or.inr ⟨hz, le_antisymm (hVP v hv).1 (h ▸ le_max_right _ _)⟩
    simp [G, hfix, hz]
  · intro v hv
    have hvV := interior_subset (hKi hv)
    obtain ⟨-, -, e'⟩ := hhigh v hvV (hKs v hv).1 (hKs v hv).2
    have hp : 1 ≤ P v 2 := by
      have := congrArg (fun w : Space => w 2) e'
      simp at this
      linarith [(hKs v hv).2]
    simp [G, Q, not_le.2 (by linarith : (0 : ℝ) < P v 2), not_lt.2 hp, e']
  · intro v hv hne
    rcases le_or_gt (P v 2) 0 with h | h
    · refine Or.inl (Or.inl ⟨P v, ?_, (if_pos h).symm⟩)
      obtain ⟨-, -, -, -, h4, -, h6, -⟩ := hP v (hVP v hv).1 (hVP v hv).2
      have hz : v 2 ≤ 0 := h4.trans h
      have hlt : max |v 0| |v 1| < 1 := max_lt
        (lt_of_le_of_ne (hV.bounds v hv).1 fun e' => hne ⟨hz, Or.inr (Or.inl e')⟩)
        (lt_of_le_of_ne (hV.bounds v hv).2.1 fun e' => hne ⟨hz, Or.inr (Or.inr e')⟩)
      refine ⟨(h6 hlt).1, (h6 hlt).2, lt_of_lt_of_le (lt_of_le_of_ne (hVP v hv).2 ?_) h4, h⟩
      exact fun e' => hne ⟨hz, Or.inl e'.symm⟩
    rcases le_or_gt 1 (P v 2) with h' | h'
    · exact Or.inr ⟨Q (P v), hQV v hv h', by simp [G, not_le.2 h, not_lt.2 h']⟩
    · have hm := hMr v hv h.le h'.le (hcol v hv h)
      refine Or.inl (Or.inr ⟨M (P v), ⟨hm.1, hm.2.1, ?_⟩, by simp [G, not_le.2 h, h']⟩)
      simpa [M] using And.intro h h'

end FiniteTypeFoundations

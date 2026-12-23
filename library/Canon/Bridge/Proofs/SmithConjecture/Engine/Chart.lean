/-
Crossings of arcs seen from a common side of their triangle.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Crossing
import Canon.Bridge.Proofs.SmithConjecture.Engine.LeastPlaced

/-!
# Crossings of arcs

Any two arcs in a triangle start on a common side, and seen from there they cross exactly when
the order of the far ends differs from that of the starting points. If one of two arcs moves away
from the other at linear speed then every crossing saves a linear amount of length.

## Main results

* `SmithConjecture.Engine.exists_isCrossing`, `SmithConjecture.Engine.not_isCrossing`: when two
  arcs cross.
* `SmithConjecture.Engine.eventually_saving_bound`: what crossings with a moving arc save.
-/

open Finset Filter Topology

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V]

/-- The data of an arc seen from its starting side. -/
structure IsArc (lo hi r : V) (f : Finset V) (a a' : ℝ) : Prop where
  subset : f ⊆ {lo, hi, r}
  card_eq : f.card = 2
  ne : f ≠ {lo, hi}
  pos : 0 < a
  lt_one : a < 1
  pos' : 0 < a'
  lt_one' : a' < 1

variable {lo hi r : V} {f g : Finset V} {a a' b b' : ℝ} {q : V → ℝ}

/-- The far end of an arc is a side point. -/
theorem IsArc.isSidePoint (h : IsArc lo hi r f a a') (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) :
    IsSidePoint (abscissa hi r (location f a')) (location f a' r) :=
  isSidePoint_location h₁.ne h₂ h₃ h.subset h.card_eq h.ne h.pos' h.lt_one'

/-- A place on the base in the plane. -/
theorem base_coords (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) (t : ℝ) :
    abscissa hi r (location {lo, hi} t) = t ∧ location {lo, hi} t r = 0 ∧
      location {lo, hi} t lo + location {lo, hi} t hi + location {lo, hi} t r = 1 := by
  have hr : location {lo, hi} t r = 0 := location_of_notMem _ (by simp [h₂, h₃])
  rw [abscissa, hr, location_upper h₁, location_lower h₁]
  exact ⟨by ring, rfl, by ring⟩

/-- A crossing seen from the common side: its level solves the equations of both lines. -/
theorem IsCrossing.exists_level (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi)
    (hA : IsArc lo hi r f a a') (hB : IsArc lo hi r g b b')
    (h : IsCrossing {lo, hi, r} (location {lo, hi} a) (location f a') (location {lo, hi} b)
      (location g b') q) :
    q lo + q hi + q r = 1 ∧ 0 < q r ∧ q r < location f a' r ∧ q r < location g b' r ∧
      abscissa hi r q = a + slope a (abscissa hi r (location f a')) (location f a' r) * q r ∧
      abscissa hi r q = b + slope b (abscissa hi r (location g b')) (location g b' r) * q r := by
  have hs := hA.isSidePoint h₁ h₂ h₃
  have hs' := hB.isSidePoint h₁ h₂ h₃
  obtain ⟨⟨c, hc₀, hc₁, ec⟩, d, hd₀, hd₁, ed⟩ := h
  obtain ⟨ua, ra, sa⟩ := base_coords h₁ h₂ h₃ a
  obtain ⟨ub, rb, -⟩ := base_coords h₁ h₂ h₃ b
  have sf := location_sum h₁.ne h₂ h₃ hA.subset hA.card_eq a'
  have key : ∀ (t c : ℝ) (Z : V → ℝ), abscissa hi r (location {lo, hi} t) = t →
      location {lo, hi} t r = 0 → Z r ≠ 0 →
      (∀ v ∈ ({lo, hi, r} : Finset V), q v = (1 - c) * location {lo, hi} t v + c * Z v) →
        q r = c * Z r ∧ abscissa hi r q = t + slope t (abscissa hi r Z) (Z r) * q r := by
    intro t c Z ut rt hZ e
    have er : q r = c * Z r := by rw [e r (by simp), rt]; ring
    have el : slope t (abscissa hi r Z) (Z r) * q r = c * (abscissa hi r Z - t) := by
      rw [er, slope, div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, div_self hZ, mul_one, mul_comm]
    refine ⟨er, ?_⟩
    rw [el, abscissa, e r (by simp), e hi (by simp), abscissa]
    rw [abscissa] at ut
    linear_combination (1 - c) * ut
  obtain ⟨e₁, f₁⟩ := key a c _ ua ra hs.pos.ne' ec
  obtain ⟨e₂, f₂⟩ := key b d _ ub rb hs'.pos.ne' ed
  refine ⟨?_, by nlinarith [hs.pos], by nlinarith [hs.pos], by nlinarith [hs'.pos], f₁, f₂⟩
  rw [ec lo (by simp), ec hi (by simp), ec r (by simp)]
  linear_combination (1 - c) * sa + c * sf

/-- **When arcs cross**: the order of the far ends differs from that of the starting points. -/
theorem exists_isCrossing (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) (hA : IsArc lo hi r f a a')
    (hB : IsArc lo hi r g b b') (hab : a < b)
    (hh : farHeight hi r (location g b') < farHeight hi r (location f a')) :
    ∃ q, IsCrossing {lo, hi, r} (location {lo, hi} a) (location f a') (location {lo, hi} b)
      (location g b') q := by
  have hs := hA.isSidePoint h₁ h₂ h₃
  have hs' := hB.isSidePoint h₁ h₂ h₃
  obtain ⟨Y, hY₀, hYy, hYy', hmeet⟩ := exists_meet hA.pos hB.lt_one hab hs hs' hh
  set c := Y / location f a' r
  set d := Y / location g b' r
  refine ⟨fun v => (1 - c) * location {lo, hi} a v + c * location f a' v,
    ⟨c, div_pos hY₀ hs.pos, (div_lt_one hs.pos).2 hYy, fun v _ => rfl⟩,
    d, div_pos hY₀ hs'.pos, (div_lt_one hs'.pos).2 hYy', ?_⟩
  obtain ⟨ua, ra, sa⟩ := base_coords h₁ h₂ h₃ a
  obtain ⟨ub, rb, sb⟩ := base_coords h₁ h₂ h₃ b
  have sf := location_sum h₁.ne h₂ h₃ hA.subset hA.card_eq a'
  have sg := location_sum h₁.ne h₂ h₃ hB.subset hB.card_eq b'
  have ec : c * location f a' r = Y := div_mul_cancel₀ _ hs.pos.ne'
  have ed : d * location g b' r = Y := div_mul_cancel₀ _ hs'.pos.ne'
  have lc : ∀ {t u y : ℝ}, slope t u y * Y = Y / y * (u - t) := fun {t u y} => by
    rw [slope]
    ring
  rw [lc, lc] at hmeet
  have er : (1 - c) * location {lo, hi} a r + c * location f a' r =
      (1 - d) * location {lo, hi} b r + d * location g b' r := by
    rw [ra, rb]
    linarith
  have eh : (1 - c) * location {lo, hi} a hi + c * location f a' hi =
      (1 - d) * location {lo, hi} b hi + d * location g b' hi := by
    unfold abscissa at hmeet ua ub
    linear_combination (1 - c) * ua - (1 - d) * ub + hmeet - er / 2
  have el : (1 - c) * location {lo, hi} a lo + c * location f a' lo =
      (1 - d) * location {lo, hi} b lo + d * location g b' lo := by
    linear_combination (1 - c) * sa + c * sf - (1 - d) * sb - d * sg - eh - er
  simp [er, eh, el]

/-- Arcs whose far ends keep the order of their starting points do not cross. -/
theorem not_isCrossing (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) (hA : IsArc lo hi r f a a')
    (hB : IsArc lo hi r g b b') (hab : a < b)
    (hh : farHeight hi r (location f a') ≤ farHeight hi r (location g b')) :
    ¬ IsCrossing {lo, hi, r} (location {lo, hi} a) (location f a') (location {lo, hi} b)
      (location g b') q := fun h => by
  obtain ⟨-, hY₀, hYy, hYy', e₁, e₂⟩ := h.exists_level h₁ h₂ h₃ hA hB
  exact (line_lt_line hA.pos hB.lt_one hab (hA.isSidePoint h₁ h₂ h₃) (hB.isSidePoint h₁ h₂ h₃) hh
    hY₀.le hYy hYy').ne (e₁.symm.trans e₂)

/-- The four corners of a crossing cost at least a share of the shortest piece. -/
theorem le_saving (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) (hA : IsArc lo hi r f a a')
    (hB : IsArc lo hi r g b b')
    (h : IsCrossing {lo, hi, r} (location {lo, hi} a) (location f a') (location {lo, hi} b)
      (location g b') q) {m : ℝ} (m₀ : m ≤ q r) (m₁ : m ≤ location f a' r - q r)
    (m₂ : m ≤ location g b' r - q r) :
    m / 2 * (1 - |cosineBetween (slope a (abscissa hi r (location f a')) (location f a' r))
        (slope b (abscissa hi r (location g b')) (location g b' r))|) / 2 ≤
      saving {lo, hi, r} (location {lo, hi} a) (location f a') (location {lo, hi} b)
        (location g b') q := by
  obtain ⟨sq, hY₀, hYy, hYy', e₁, e₂⟩ := h.exists_level h₁ h₂ h₃ hA hB
  have hs := hA.isSidePoint h₁ h₂ h₃
  have hs' := hB.isSidePoint h₁ h₂ h₃
  obtain ⟨ua, ra, sa⟩ := base_coords h₁ h₂ h₃ a
  obtain ⟨ub, rb, sb⟩ := base_coords h₁ h₂ h₃ b
  have sf := location_sum h₁.ne h₂ h₃ hA.subset hA.card_eq a'
  have sg := location_sum h₁.ne h₂ h₃ hB.subset hB.card_eq b'
  set σ := slope a (abscissa hi r (location f a')) (location f a' r)
  set σ' := slope b (abscissa hi r (location g b')) (location g b' r)
  set κ := |cosineBetween σ σ'|
  have plane : ∀ {X Z : V → ℝ}, X lo + X hi + X r = 1 → Z lo + Z hi + Z r = 1 →
      chordLength {lo, hi, r} X Z =
        planeDist (abscissa hi r X, X r) (abscissa hi r Z, Z r) := fun hX hZ =>
    chordLength_eq_plane h₁.ne h₂.symm h₃.symm hX hZ
  have corner : ∀ Y₁ Y₂ (X Z : V → ℝ), X lo + X hi + X r = 1 → Z lo + Z hi + Z r = 1 →
      X r = Y₁ → Z r = Y₂ → abscissa hi r X = a + σ * Y₁ → abscissa hi r Z = b + σ' * Y₂ →
      m ≤ |Y₁ - q r| → m ≤ |Y₂ - q r| →
        m / 2 * (1 - κ) / 2 ≤ cornerCost {lo, hi, r} X q Z := by
    intro Y₁ Y₂ X Z hX hZ rX rZ uX uZ l₁ l₂
    rw [cornerCost, plane hX sq, plane sq hZ, plane hX hZ, rX, rZ, uX, uZ]
    refine le_trans ?_ ((le_corner_saving (Y₁ := Y₁) (Y₂ := Y₂) (e₁.symm.trans e₂)).trans_eq
      (by rw [← e₁]))
    have half : ∀ x : ℝ, (1 : ℝ) / 2 ≤ √(x ^ 2 + 3 / 4) := fun x => by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hm : m / 2 ≤ min (|Y₁ - q r| * √(σ ^ 2 + 3 / 4)) (|Y₂ - q r| * √(σ' ^ 2 + 3 / 4)) := by
      refine le_min ?_ ?_
      · nlinarith [mul_le_mul_of_nonneg_left (half σ) (abs_nonneg (Y₁ - q r))]
      · nlinarith [mul_le_mul_of_nonneg_left (half σ') (abs_nonneg (Y₂ - q r))]
    have hκ : 0 ≤ 1 - κ := by
      rcases eq_or_ne σ σ' with e | e
      · have : cosineBetween σ σ' = 1 := by
          rw [cosineBetween, e, Real.mul_self_sqrt (by positivity), ← pow_two]
          exact div_self (show (0 : ℝ) < σ' ^ 2 + 3 / 4 by positivity).ne'
        simp [κ, this]
      · exact sub_nonneg.2 (abs_cosineBetween_lt_one e).le
    gcongr
  have l₀ : ∀ {y : ℝ}, m ≤ y - q r → m ≤ |y - q r| := fun {_} h => h.trans (le_abs_self _)
  have l₀' : m ≤ |(0 : ℝ) - q r| := by rwa [zero_sub, abs_neg, abs_of_pos hY₀]
  have fa : abscissa hi r (location f a') = a + σ * location f a' r := (line_at_end hs).symm
  have gb : abscissa hi r (location g b') = b + σ' * location g b' r := (line_at_end hs').symm
  simp only [saving, le_min_iff]
  exact ⟨⟨corner _ _ _ _ sa sb ra rb (by rw [ua]; ring) (by rw [ub]; ring) l₀' l₀',
      corner _ _ _ _ sa sg ra rfl (by rw [ua]; ring) gb l₀' (l₀ m₂)⟩,
    corner _ _ _ _ sf sb rfl rb fa (by rw [ub]; ring) (l₀ m₁) l₀',
    corner _ _ _ _ sf sg rfl rfl fa gb (l₀ m₁) (l₀ m₂)⟩

/-- Two arcs that move alike do not cross. -/
theorem not_isCrossing_of_parallel {F e : Finset V} (hF : F.card = 3) (he : e ⊆ F)
    (he2 : e.card = 2) (hf : f ⊆ F) (hf2 : f.card = 2) (hne : f ≠ e) (ha : 0 < a) (hb : b < 1)
    (ha' : 0 < a') (ha'' : a' < 1) (hb' : 0 < b') (hb'' : b' < 1) (hab : a < b)
    (hasc : Ascends F e f → a' < b') (hdesc : ¬ Ascends F e f → b' < a') :
    ¬ IsCrossing F (location e a) (location f a') (location e b) (location f b') q := by
  obtain ⟨lo, hi, r, h₁, h₂, h₃, rfl, rfl⟩ := exists_edge_triangle hF he he2
  refine not_isCrossing h₁ h₂ h₃ ⟨hf, hf2, hne, ha, hab.trans hb, ha', ha''⟩
    ⟨hf, hf2, hne, ha.trans hab, hb, hb', hb''⟩ hab ?_
  by_cases h : Ascends {lo, hi, r} {lo, hi} f
  · exact ((farHeight_lt_farHeight h₁ h₂ h₃ hf hf2 hne ha' (hasc h) hb'').1 h).le
  · exact ((farHeight_lt_farHeight h₁ h₂ h₃ hf hf2 hne hb' (hdesc h) ha'').2 h).le

variable {T T' : ℝ → ℝ}

/-- Crossings with a moving arc that starts at the same side save a linear amount. -/
theorem eventually_saving_bound_base {F e : Finset V} (hF : F.card = 3) (he : e ⊆ F)
    (he2 : e.card = 2) (hf : f ⊆ F) (hf2 : f.card = 2) (hfe : f ≠ e) (hg : g ⊆ F)
    (hg2 : g.card = 2) (hge : g ≠ e) (ha : a ∈ Set.Ioo 0 1) (ha' : a' ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (hb' : b' ∈ Set.Ioo 0 1) (hT : Tendsto T (𝓝[>] 0) (𝓝 b))
    (hT' : Tendsto T' (𝓝[>] 0) (𝓝 b')) (hfar : ¬ (f = g ∧ a' = b'))
    (hshift : a = b → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T η - a|) :
    ∃ c > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q,
      IsCrossing F (location e a) (location f a') (location e (T η)) (location g (T' η)) q →
        c * η ≤ saving F (location e a) (location f a') (location e (T η)) (location g (T' η)) q := by
  obtain ⟨lo, hi, r, h₁, h₂, h₃, rfl, rfl⟩ := exists_edge_triangle hF he he2
  have hA : IsArc lo hi r f a a' := ⟨hf, hf2, hfe, ha.1, ha.2, ha'.1, ha'.2⟩
  have hB : IsArc lo hi r g b b' := ⟨hg, hg2, hge, hb.1, hb.2, hb'.1, hb'.2⟩
  have hBη : ∀ᶠ η in 𝓝[>] (0 : ℝ), IsArc lo hi r g (T η) (T' η) := by
    filter_upwards [hT.eventually_const_lt hb.1, hT.eventually_lt_const hb.2,
      hT'.eventually_const_lt hb'.1, hT'.eventually_lt_const hb'.2] with η p p' s s'
      using ⟨hg, hg2, hge, p, p', s, s'⟩
  have hlim : ∀ v, Tendsto (fun η => location g (T' η) v) (𝓝[>] 0) (𝓝 (location g b' v)) :=
    fun v => ((continuous_location g v).tendsto _).comp hT'
  have hU : Tendsto (fun η => abscissa hi r (location g (T' η))) (𝓝[>] 0)
      (𝓝 (abscissa hi r (location g b'))) := (hlim hi).add ((hlim r).div_const 2)
  obtain ⟨c, hc, hev⟩ := eventually_meet_bound ha.1 ha.2 hb.1 hb.2 (hA.isSidePoint h₁ h₂ h₃)
    (hB.isSidePoint h₁ h₂ h₃) hT hU (hlim r) (fun h => hfar (eq_of_farHeight_eq h₁ h₂ h₃ hf hf2
      hfe hg hg2 hge ha'.1 ha'.2 hb'.1 hb'.2 (by rw [farHeight, farHeight, h.1, h.2]))) hshift
  refine ⟨c * c / 4, by positivity, ?_⟩
  filter_upwards [hev, hBη, self_mem_nhdsWithin] with η hη hAB (hη0 : 0 < η) q hq
  obtain ⟨-, hY₀, hYy, hYy', e₁, e₂⟩ := hq.exists_level h₁ h₂ h₃ hA hAB
  obtain ⟨l₀, l₁, l₂, hκ⟩ := hη (q r) hY₀ hYy hYy' (e₁.symm.trans e₂)
  refine le_trans ?_ (le_saving h₁ h₂ h₃ hA hAB hq l₀ l₁ l₂)
  calc c * c / 4 * η = c * η / 2 * c / 2 := by ring
    _ ≤ _ := by gcongr; linarith

/-- Whether two ends are at one place of one edge. -/
def SamePlace (e : Finset V) (a : ℝ) (f : Finset V) (b : ℝ) : Prop := e = f ∧ a = b

/-- **Crossings with a moving arc** save a linear amount, unless the two arcs are the same at
time zero. -/
theorem eventually_saving_bound {F e e' g g' : Finset V} {a a' b b' : ℝ} {T T' : ℝ → ℝ}
    (hF : F.card = 3) (he : e ⊆ F ∧ e.card = 2 ∧ a ∈ Set.Ioo 0 1)
    (he' : e' ⊆ F ∧ e'.card = 2 ∧ a' ∈ Set.Ioo 0 1) (hne : e' ≠ e)
    (hg : g ⊆ F ∧ g.card = 2 ∧ b ∈ Set.Ioo 0 1) (hg' : g' ⊆ F ∧ g'.card = 2 ∧ b' ∈ Set.Ioo 0 1)
    (hne' : g' ≠ g) (hT : Tendsto T (𝓝[>] 0) (𝓝 b)) (hT' : Tendsto T' (𝓝[>] 0) (𝓝 b'))
    (hdiff : ¬ (SamePlace e a g b ∧ SamePlace e' a' g' b') ∧
      ¬ (SamePlace e a g' b' ∧ SamePlace e' a' g b))
    (s₁ : SamePlace e a g b → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T η - a|)
    (s₂ : SamePlace e' a' g' b' → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T' η - a'|)
    (s₃ : SamePlace e a g' b' → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T' η - a|)
    (s₄ : SamePlace e' a' g b → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T η - a'|) :
    ∃ c > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q,
      IsCrossing F (location e a) (location e' a') (location g (T η)) (location g' (T' η)) q →
        c * η ≤ saving F (location e a) (location e' a') (location g (T η)) (location g' (T' η)) q := by
  -- it suffices to treat arcs with a common first side and different far ends at time zero
  have base : ∀ {e e' g g' : Finset V} {a a' b b' : ℝ} {T T' : ℝ → ℝ},
      e ⊆ F ∧ e.card = 2 ∧ a ∈ Set.Ioo 0 1 → e' ⊆ F ∧ e'.card = 2 ∧ a' ∈ Set.Ioo 0 1 → e' ≠ e →
      b ∈ Set.Ioo 0 1 → g' ⊆ F ∧ g'.card = 2 ∧ b' ∈ Set.Ioo 0 1 → g' ≠ g →
      Tendsto T (𝓝[>] 0) (𝓝 b) → Tendsto T' (𝓝[>] 0) (𝓝 b') → e = g →
      ¬ SamePlace e' a' g' b' → (SamePlace e a g b → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T η - a|) →
      ∃ c > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q,
        IsCrossing F (location e a) (location e' a') (location g (T η)) (location g' (T' η)) q →
          c * η ≤ saving F (location e a) (location e' a') (location g (T η))
            (location g' (T' η)) q := by
    rintro e e' g g' a a' b b' T T' he he' hne hb hg' hne' hT hT' rfl hfar s
    exact eventually_saving_bound_base hF he.1 he.2.1 he'.1 he'.2.1 hne hg'.1 hg'.2.1 hne' he.2.2
      he'.2.2 hb hg'.2.2 hT hT' hfar fun h => s ⟨rfl, h⟩
  obtain ⟨d₁, d₂⟩ := hdiff
  have pick : ∀ {e e' g g' : Finset V} {a a' b b' : ℝ} {T T' : ℝ → ℝ},
      e ⊆ F ∧ e.card = 2 ∧ a ∈ Set.Ioo 0 1 → e' ⊆ F ∧ e'.card = 2 ∧ a' ∈ Set.Ioo 0 1 → e' ≠ e →
      g ⊆ F ∧ g.card = 2 ∧ b ∈ Set.Ioo 0 1 → g' ⊆ F ∧ g'.card = 2 ∧ b' ∈ Set.Ioo 0 1 → g' ≠ g →
      Tendsto T (𝓝[>] 0) (𝓝 b) → Tendsto T' (𝓝[>] 0) (𝓝 b') → e = g →
      ¬ (SamePlace e a g b ∧ SamePlace e' a' g' b') →
      (SamePlace e a g b → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T η - a|) →
      (SamePlace e' a' g' b' → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |T' η - a'|) →
      ∃ c > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q,
        IsCrossing F (location e a) (location e' a') (location g (T η)) (location g' (T' η)) q →
          c * η ≤ saving F (location e a) (location e' a') (location g (T η))
            (location g' (T' η)) q := by
    intro e e' g g' a a' b b' T T' he he' hne hg hg' hne' hT hT' heg hd s s'
    by_cases hfar : SamePlace e' a' g' b'
    · obtain ⟨c, hc, h⟩ := base he' he hne.symm hg'.2.2 hg hne'.symm hT' hT hfar.1
        (fun h => hd ⟨h, hfar⟩) s'
      refine ⟨c, hc, h.mono fun η hη q hq => (hη q hq.swap_fst.swap_snd).trans_eq ?_⟩
      rw [saving_swap_fst, saving_swap_snd]
    · exact base he he' hne hg.2.2 hg' hne' hT hT' heg hfar s
  obtain ⟨lo, hi, r, h₁, h₂, h₃, rfl, rfl⟩ := exists_edge_triangle hF he.1 he.2.1
  by_cases c₁ : ({lo, hi} : Finset V) = g
  · exact pick he he' hne hg hg' hne' hT hT' c₁ d₁ s₁ s₂
  by_cases c₂ : ({lo, hi} : Finset V) = g'
  · obtain ⟨c, hc, h⟩ := pick he he' hne hg' hg hne'.symm hT' hT c₂ d₂ s₃ s₄
    exact ⟨c, hc, h.mono fun η hη q hq => (hη q hq.swap_snd).trans_eq saving_swap_snd⟩
  have h := other_side h₁.ne h₂ h₃ he'.1 he'.2.1 hne
  have k := other_side h₁.ne h₂ h₃ hg.1 hg.2.1 (Ne.symm c₁)
  have k' := other_side h₁.ne h₂ h₃ hg'.1 hg'.2.1 (Ne.symm c₂)
  have : e' = g ∨ e' = g' := by
    rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> rcases k' with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne'
  rcases this with c₃ | c₃
  · obtain ⟨c, hc, h⟩ := pick he' he hne.symm hg hg' hne' hT hT' c₃
      (fun h => d₂ ⟨h.2, h.1⟩) s₄ s₃
    exact ⟨c, hc, h.mono fun η hη q hq => (hη q hq.swap_fst).trans_eq saving_swap_fst⟩
  · obtain ⟨c, hc, h⟩ := pick he' he hne.symm hg' hg hne'.symm hT' hT c₃
      (fun h => d₁ ⟨h.2, h.1⟩) s₂ s₁
    refine ⟨c, hc, h.mono fun η hη q hq => (hη q hq.swap_fst.swap_snd).trans_eq ?_⟩
    rw [saving_swap_fst, saving_swap_snd]

end SmithConjecture.Engine

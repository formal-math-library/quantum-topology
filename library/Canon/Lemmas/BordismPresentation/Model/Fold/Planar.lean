/-
The planar pieces of the zigzag of a fold.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# The planar pieces of a zigzag

Near an end of a surface, the composite of a zigzag is made of four squares, with coordinates
`(σ, τ)`: the height in the piece and the distance to the end.  They are carried onto four
regions of the square with coordinates `(s, t)` which stack up in `s` over every `t`: below the
graphs of `zigzagLow` and `1 / 4` the lower cylinder, between them the cofold, above them the fold
and above `3 / 4` the upper cylinder.  At `t = 1` the regions are the four quarters of the
segment, and each map is affine in `σ` there.

## Main definitions

* `zigzagLow`: the lower edge of the region of the fold.
* `zigzagFold`, `zigzagCofold`, `zigzagBottom`, `zigzagTop`: the maps of the four pieces.

## Main results

* `injOn_zigzagFold`, `zigzagFold_mem`, `exists_zigzagFold_eq`: the map of the fold is a bijection
  onto its region.
* `zigzag_cover`: the four regions cover the square.
* `zigzagFold_eq_bottom`, `zigzagCofold_eq_bottom`, `zigzagFold_eq_cofold`, `zigzagFold_eq_top`:
  two regions meet only along their common seam.
-/

open Set

noncomputable section

namespace BordismPresentation.Fold

/-- The unit square of the parameters `(σ, τ)`. -/
def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The lower edge of the region of the fold: `0` up to `t = 1 / 4`, then `t - 1 / 4` up to the
triple point at `t = 1 / 2`, then `t / 2`. -/
def zigzagLow (t : ℝ) : ℝ := max 0 (min (t - 1 / 4) (t / 2))

/-- The distance to the end of the point `(σ, 0)` of the fold. -/
def foldEdge (σ : ℝ) : ℝ := max 0 (max (σ - 1 / 2) (σ / 2 - 1 / 8))

/-- The relative height in its region of the point `(σ, 0)` of the fold. -/
def foldRise (σ : ℝ) : ℝ := max 0 (1 - 4 * σ)

/-- The distance to the end of the point `(σ, τ)` of the fold. -/
def foldTime (p : ℝ × ℝ) : ℝ := foldEdge p.1 + p.2 * (1 - foldEdge p.1)

/-- The relative height in its region of the point `(σ, τ)` of the fold. -/
def foldHeight (p : ℝ × ℝ) : ℝ := foldRise p.1 + p.2 * (1 - p.1 - foldRise p.1)

/-- The map of the fold, with values `(s, t)`: the quarters of the edge `τ = 0` run down the end,
along the bottom and up to the triple point, and the segments to `τ = 1` rule the region. -/
def zigzagFold (p : ℝ × ℝ) : ℝ × ℝ :=
  (zigzagLow (foldTime p) + foldHeight p * (3 / 4 - zigzagLow (foldTime p)), foldTime p)

/-- The map of the cofold, with values `(s, t)`: a triangle at the triple point. -/
def zigzagCofold (p : ℝ × ℝ) : ℝ × ℝ := (1 / 4 + (1 - p.1) * p.2 / 4, 1 / 2 + p.2 / 2)

/-- The map of the lower cylinder, with values `(s, t)`. -/
def zigzagBottom (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / 4, 1 / 4 + p.1 / 4 + p.2 * (3 / 4 - p.1 / 4))

/-- The map of the upper cylinder, with values `(s, t)`. -/
def zigzagTop (p : ℝ × ℝ) : ℝ × ℝ := ((3 + p.1) / 4, p.2)

/-- The fold map of the zig-zag is continuous. -/
@[fun_prop]
theorem continuous_zigzagFold : Continuous zigzagFold := by
  unfold zigzagFold foldHeight foldTime zigzagLow foldRise foldEdge
  fun_prop

/-- The cofold map of the zig-zag is continuous. -/
@[fun_prop]
theorem continuous_zigzagCofold : Continuous zigzagCofold := by
  unfold zigzagCofold
  fun_prop

/-- The map of the bottom slab of the zig-zag is continuous. -/
@[fun_prop]
theorem continuous_zigzagBottom : Continuous zigzagBottom := by
  unfold zigzagBottom
  fun_prop

/-- The map of the top slab of the zig-zag is continuous. -/
@[fun_prop]
theorem continuous_zigzagTop : Continuous zigzagTop := by
  unfold zigzagTop
  fun_prop

/-- The lower edge of the fold lies between `0` and `1 / 2`. -/
theorem zigzagLow_mem {t : ℝ} (ht : t ≤ 1) : zigzagLow t ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold zigzagLow
  refine ⟨le_max_left _ _, max_le (by norm_num) ((min_le_right _ _).trans (by linarith))⟩

/-- The edge of the fold lies at distance at most `1 / 2`. -/
theorem foldEdge_mem {σ : ℝ} (hσ : σ ≤ 1) : foldEdge σ ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold foldEdge
  exact ⟨le_max_left _ _, max_le (by norm_num) (max_le (by linarith) (by linarith))⟩

/-- The rise of the edge of the fold is at most `1 - σ`. -/
theorem foldRise_mem {σ : ℝ} (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) : foldRise σ ∈ Icc (0 : ℝ) (1 - σ) := by
  unfold foldRise
  exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩

/-- A point of the fold at distance at most that of the edge point of parameter `σ` has larger
parameter or lies on the edge. -/
theorem foldEdge_mono : Monotone foldEdge := fun x y h => by
  unfold foldEdge
  exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))

/-- The rise of the edge decreases. -/
theorem foldRise_anti : Antitone foldRise := fun x y h => by
  unfold foldRise
  exact max_le_max le_rfl (by linarith)

/-- The edge of the fold is an embedded path. -/
theorem foldEdge_rise_injective {x y : ℝ}
    (he : foldEdge x = foldEdge y) (hr : foldRise x = foldRise y) : x = y := by
  unfold foldEdge at he
  unfold foldRise at hr
  rcases le_total x (1 / 4) with hx' | hx' <;> rcases le_total y (1 / 4) with hy' | hy'
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at hr
    linarith
  all_goals grind

/-- The map of the fold is injective on the square. -/
theorem injOn_zigzagFold : InjOn zigzagFold unitSquare := by
  rintro ⟨σ, τ⟩ ⟨hσ, hτ⟩ ⟨σ', τ'⟩ ⟨hσ', hτ'⟩ h
  simp only [mem_Icc] at hσ hτ hσ' hτ'
  have ht : foldTime (σ, τ) = foldTime (σ', τ') := congrArg Prod.snd h
  have hh : foldHeight (σ, τ) = foldHeight (σ', τ') := by
    have h1 := congrArg Prod.fst h
    simp only [zigzagFold] at h1
    rw [← ht] at h1
    have hlt : zigzagLow (foldTime (σ, τ)) < 3 / 4 := by
      refine lt_of_le_of_lt (zigzagLow_mem ?_).2 (by norm_num)
      have := (foldEdge_mem hσ.2)
      unfold foldTime
      nlinarith [this.1, this.2]
    exact mul_right_cancel₀ (by linarith) (by linarith : foldHeight (σ, τ) *
      (3 / 4 - zigzagLow (foldTime (σ, τ))) = foldHeight (σ', τ') *
      (3 / 4 - zigzagLow (foldTime (σ, τ))))
  suffices key : ∀ x a y b : ℝ, 0 ≤ x → y ≤ 1 → 0 ≤ a → 0 ≤ b → b ≤ 1 → x ≤ y →
      foldTime (x, a) = foldTime (y, b) → foldHeight (x, a) = foldHeight (y, b) →
      x = y ∧ a = b by
    rcases le_total σ σ' with hle | hle
    · obtain ⟨h1, h2⟩ := key σ τ σ' τ' hσ.1 hσ'.2 hτ.1 hτ'.1 hτ'.2 hle ht hh
      exact Prod.ext h1 h2
    · obtain ⟨h1, h2⟩ := key σ' τ' σ τ hσ'.1 hσ.2 hτ'.1 hτ.1 hτ.2 hle ht.symm hh.symm
      exact Prod.ext h1.symm h2.symm
  intro x a y b hx hy ha hb hb1 hxy ht hh
  have e := foldEdge_mono hxy
  have r := foldRise_anti hxy
  have ex := foldEdge_mem (hxy.trans hy)
  have ey := foldEdge_mem hy
  have rx := foldRise_mem hx (hxy.trans hy)
  have ry := foldRise_mem (hx.trans hxy) hy
  simp only [foldTime, foldHeight] at ht hh
  have hba : b ≤ a := by nlinarith [ex.2, ey.2]
  have hxy' : x = y := by
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0
      have h1 : 0 ≤ a * (1 - x - foldRise x) := mul_nonneg ha (by linarith [rx.2])
      have h2 : foldRise x = foldRise y := by linarith
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · subst ha0
        exact foldEdge_rise_injective (by linarith) h2
      · have h3 : 1 - x - foldRise x = 0 := by nlinarith
        unfold foldRise at h3 h2
        grind
    · nlinarith [mul_le_mul_of_nonneg_right hba (sub_nonneg.2 rx.2)]
  subst hxy'
  refine ⟨rfl, ?_⟩
  nlinarith [ex.2]

/-- The map of the fold takes values in its region. -/
theorem zigzagFold_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (zigzagFold p).2 ∈ Icc (0 : ℝ) 1 ∧
      (zigzagFold p).1 ∈ Icc (zigzagLow (zigzagFold p).2) (3 / 4) := by
  obtain ⟨⟨hσ₀, hσ₁⟩, hτ₀, hτ₁⟩ := hp
  have e := foldEdge_mem hσ₁
  have r := foldRise_mem hσ₀ hσ₁
  have ht : foldTime p ∈ Icc (0 : ℝ) 1 := by
    unfold foldTime
    constructor <;> nlinarith [e.1, e.2]
  have hh : foldHeight p ∈ Icc (0 : ℝ) 1 := by
    unfold foldHeight
    constructor <;> nlinarith [r.1, r.2]
  have hl := zigzagLow_mem ht.2
  refine ⟨ht, ?_, ?_⟩ <;> simp only [zigzagFold] <;> nlinarith [hh.1, hh.2, hl.1, hl.2]

/-- The parameter of the last point of the edge of the fold at distance at most `t`. -/
def foldEdgeInv (t : ℝ) : ℝ := min 1 (min (2 * t + 1 / 4) (t + 1 / 2))

/-- Every point of the region of the fold is a value of its map. -/
theorem exists_zigzagFold_eq {s t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (zigzagLow t) (3 / 4)) : ∃ p ∈ unitSquare, zigzagFold p = (s, t) := by
  have hl := zigzagLow_mem ht.2
  have h34 : (0 : ℝ) < 3 / 4 - zigzagLow t := by linarith [hl.2]
  set lam := (s - zigzagLow t) / (3 / 4 - zigzagLow t) with hlam
  set u := foldEdgeInv t with hu
  have hu₀ : 0 ≤ u := by
    refine le_min zero_le_one (le_min ?_ ?_) <;> linarith [ht.1]
  have hu₁ : u ≤ 1 := min_le_left _ _
  have hle : ∀ σ ∈ Icc (0 : ℝ) u, foldEdge σ ≤ t := fun σ hσ => by
    have h1 : σ ≤ 2 * t + 1 / 4 := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : σ ≤ t + 1 / 2 := hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact max_le ht.1 (max_le (by linarith) (by linarith))
  let τ : ℝ → ℝ := fun σ => (t - foldEdge σ) / (1 - foldEdge σ)
  have hcont : ContinuousOn (fun σ => foldHeight (σ, τ σ)) (Icc 0 u) := by
    have hc : ContinuousOn τ (Icc 0 u) := by
      refine ContinuousOn.div ?_ ?_ fun σ hσ => ?_
      · unfold foldEdge; fun_prop
      · unfold foldEdge; fun_prop
      · linarith [(foldEdge_mem (hσ.2.trans hu₁)).2]
    unfold foldHeight foldRise
    fun_prop
  have h0 : foldHeight (0, τ 0) = 1 := by
    have : foldRise 0 = 1 := by norm_num [foldRise]
    simp [foldHeight, this]
  have hend : foldHeight (u, τ u) = 0 := by
    have hr : foldRise u = 0 := by
      refine max_eq_left ?_
      have : (1 : ℝ) / 4 ≤ u :=
        le_min (by norm_num) (le_min (by linarith [ht.1]) (by linarith [ht.1]))
      linarith
    rcases eq_or_lt_of_le hu₁ with h | h
    · rw [h] at hr ⊢
      simp [foldHeight, hr]
    · have : foldEdge u = t := by
        refine le_antisymm (hle u (right_mem_Icc.2 hu₀)) ?_
        rw [hu, foldEdgeInv] at h ⊢
        unfold foldEdge
        grind
      simp [foldHeight, hr, τ, this]
  have hlam01 : lam ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hs.1]) h34.le, (div_le_one h34).2 (by linarith [hs.2])⟩
  obtain ⟨σ, hσ, hval⟩ := intermediate_value_Icc' hu₀ hcont
    (show lam ∈ Icc (foldHeight (u, τ u)) (foldHeight (0, τ 0)) by rwa [hend, h0])
  have e := foldEdge_mem (hσ.2.trans hu₁)
  have h1e : (0 : ℝ) < 1 - foldEdge σ := by linarith [e.2]
  refine ⟨(σ, τ σ), ⟨⟨hσ.1, hσ.2.trans hu₁⟩, div_nonneg (by linarith [hle σ hσ]) h1e.le,
    (div_le_one h1e).2 (by linarith [ht.2])⟩, ?_⟩
  have htime : foldTime (σ, τ σ) = t := by
    simp only [foldTime, τ]
    field_simp
    ring
  simp only [zigzagFold, htime, Prod.mk.injEq, and_true]
  rw [show foldHeight (σ, τ σ) = lam from hval, hlam, div_mul_cancel₀ _ h34.ne']
  ring

/-- The time of a point of the fold is below `1` off the edge `τ = 1`. -/
theorem zigzagFold_snd_eq_one {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (zigzagFold p).2 = 1 ↔ p.2 = 1 := by
  have e := foldEdge_mem hp.1.2
  simp only [zigzagFold, foldTime]
  constructor
  · intro h
    nlinarith [e.2]
  · intro h
    rw [h]
    ring

/-- On the edge `τ = 1` the fold fills the third quarter, backwards. -/
theorem zigzagFold_top (σ : ℝ) : zigzagFold (σ, 1) = (3 / 4 - σ / 4, 1) := by
  have ht : foldTime (σ, 1) = 1 := by unfold foldTime; ring
  have hl : zigzagLow 1 = 1 / 2 := by norm_num [zigzagLow]
  simp only [zigzagFold, ht, hl, Prod.mk.injEq, and_true]
  unfold foldHeight
  ring

/-- The first quarter of the edge of the fold runs along the end. -/
theorem zigzagFold_end {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (1 / 4)) :
    zigzagFold (σ, 0) = (3 * (1 - 4 * σ) / 4, 0) := by
  have he : foldEdge σ = 0 := by
    unfold foldEdge
    grind
  have hr : foldRise σ = 1 - 4 * σ := by
    unfold foldRise
    grind
  have ht : foldTime (σ, 0) = 0 := by simp [foldTime, he]
  have hl : zigzagLow 0 = 0 := by norm_num [zigzagLow]
  simp only [zigzagFold, ht, hl, foldHeight, hr, Prod.mk.injEq, and_true]
  ring

/-- The middle half of the edge of the fold runs along the bottom. -/
theorem zigzagFold_source {σ : ℝ} (hσ : σ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    zigzagFold (σ, 0) = (0, σ / 2 - 1 / 8) := by
  obtain ⟨h₁, h₂⟩ := hσ
  have he : foldEdge σ = σ / 2 - 1 / 8 := by
    unfold foldEdge
    grind
  have hr : foldRise σ = 0 := by
    unfold foldRise
    grind
  have ht : foldTime (σ, 0) = σ / 2 - 1 / 8 := by simp [foldTime, he]
  have hl : zigzagLow (σ / 2 - 1 / 8) = 0 := by
    unfold zigzagLow
    grind
  simp only [zigzagFold, ht, hl, foldHeight, hr, Prod.mk.injEq, and_true]
  ring

/-- The last quarter of the edge of the fold is the seam with the lower cylinder. -/
theorem zigzagFold_seam {σ : ℝ} (hσ : σ ∈ Icc (3 / 4 : ℝ) 1) :
    zigzagFold (σ, 0) = zigzagBottom (4 * σ - 3, 0) := by
  obtain ⟨h₁, h₂⟩ := hσ
  have he : foldEdge σ = σ - 1 / 2 := by
    unfold foldEdge
    grind
  have hr : foldRise σ = 0 := by
    unfold foldRise
    grind
  have ht : foldTime (σ, 0) = σ - 1 / 2 := by simp [foldTime, he]
  have hl : zigzagLow (σ - 1 / 2) = σ - 3 / 4 := by
    unfold zigzagLow
    grind
  simp only [zigzagFold, zigzagBottom, ht, hl, foldHeight, hr, Prod.mk.injEq]
  constructor <;> ring

/-- The edge `σ = 1` of the fold is the edge `σ = 0` of the cofold. -/
theorem zigzagFold_right {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    zigzagFold (1, τ) = zigzagCofold (0, τ) := by
  obtain ⟨h₁, h₂⟩ := hτ
  have he : foldEdge 1 = 1 / 2 := by norm_num [foldEdge]
  have hr : foldRise 1 = 0 := by norm_num [foldRise]
  have ht : foldTime (1, τ) = 1 / 2 + τ / 2 := by simp [foldTime, he]; ring
  have hl : zigzagLow (1 / 2 + τ / 2) = 1 / 4 + τ / 4 := by
    unfold zigzagLow
    grind
  simp only [zigzagFold, zigzagCofold, ht, hl, foldHeight, hr, Prod.mk.injEq, and_true]
  ring

/-- The edge `σ = 0` of the fold is the bottom edge of the upper cylinder. -/
theorem zigzagFold_left (τ : ℝ) : zigzagFold (0, τ) = zigzagTop (0, τ) := by
  have he : foldEdge 0 = 0 := by norm_num [foldEdge]
  have hr : foldRise 0 = 1 := by norm_num [foldRise]
  have ht : foldTime (0, τ) = τ := by simp [foldTime, he]
  simp only [zigzagFold, zigzagTop, ht, foldHeight, hr, Prod.mk.injEq, and_true]
  ring

/-- The top edge of the lower cylinder is the edge `σ = 1` of the cofold. -/
theorem zigzagBottom_top (τ : ℝ) : zigzagBottom (1, τ) = zigzagCofold (1, τ) := by
  simp only [zigzagBottom, zigzagCofold, Prod.mk.injEq]
  constructor <;> ring

/-- The lower cylinder, the cofold and the upper cylinder keep inside the square. -/
theorem zigzag_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    zigzagBottom p ∈ unitSquare ∧ zigzagCofold p ∈ unitSquare ∧ zigzagTop p ∈ unitSquare := by
  obtain ⟨⟨hσ₀, hσ₁⟩, hτ₀, hτ₁⟩ := hp
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;>
    simp only [zigzagBottom, zigzagCofold, zigzagTop] <;> nlinarith

/-- The time of the lower cylinder, the cofold and the upper cylinder is `1` only for `τ = 1`. -/
theorem zigzag_snd_eq_one {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    ((zigzagBottom p).2 = 1 ↔ p.2 = 1) ∧ ((zigzagCofold p).2 = 1 ↔ p.2 = 1) ∧
      ((zigzagTop p).2 = 1 ↔ p.2 = 1) := by
  obtain ⟨⟨hσ₀, hσ₁⟩, hτ₀, hτ₁⟩ := hp
  simp only [zigzagBottom, zigzagCofold, zigzagTop, iff_self, and_true]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · nlinarith
  · rw [h]; ring
  · linarith
  · rw [h]; ring

/-- The map of the lower cylinder is injective on the square. -/
theorem injOn_zigzagBottom : InjOn zigzagBottom unitSquare := by
  rintro ⟨σ, τ⟩ hp ⟨σ', τ'⟩ - h
  simp only [zigzagBottom, Prod.mk.injEq] at h
  have hσ : σ = σ' := by linarith [h.1]
  subst hσ
  exact Prod.ext rfl (mul_right_cancel₀ (by linarith [hp.1.2] : (3 / 4 - σ / 4) ≠ 0)
    (by linarith [h.2]))

/-- The map of the upper cylinder is injective. -/
theorem injective_zigzagTop : Function.Injective zigzagTop := by
  rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ h
  simp only [zigzagTop, Prod.mk.injEq] at h
  exact Prod.ext (by linarith [h.1]) h.2

/-- The map of the cofold collapses exactly the edge `τ = 0`. -/
theorem zigzagCofold_eq_iff (p q : ℝ × ℝ) :
    zigzagCofold p = zigzagCofold q ↔ p = q ∨ p.2 = 0 ∧ q.2 = 0 := by
  constructor
  · intro h
    simp only [zigzagCofold, Prod.mk.injEq] at h
    have h2 : p.2 = q.2 := by linarith [h.2]
    rcases eq_or_ne p.2 0 with h0 | h0
    · exact .inr ⟨h0, h2 ▸ h0⟩
    · refine .inl (Prod.ext ?_ h2)
      rw [← h2] at h
      have := mul_right_cancel₀ h0 (by linarith [h.1] : (1 - p.1) * p.2 = (1 - q.1) * p.2)
      linarith
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · simp [zigzagCofold, h, h']

/-- The four regions cover the square. -/
theorem zigzag_cover {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ p ∈ unitSquare, zigzagBottom p = (s, t)) ∨ (∃ p ∈ unitSquare, zigzagCofold p = (s, t)) ∨
      (∃ p ∈ unitSquare, zigzagFold p = (s, t)) ∨ ∃ p ∈ unitSquare, zigzagTop p = (s, t) := by
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨ht₀, ht₁⟩ := ht
  rcases le_total (3 / 4) s with h | h
  · refine .inr (.inr (.inr ⟨(4 * s - 3, t), ⟨⟨by linarith, by linarith⟩, ht₀, ht₁⟩, ?_⟩))
    simp only [zigzagTop, Prod.mk.injEq, and_true]
    ring
  rcases le_or_gt (zigzagLow t) s with hl | hl
  · exact .inr (.inr (.inl (exists_zigzagFold_eq ⟨ht₀, ht₁⟩ ⟨hl, h⟩)))
  have h1 : s < t - 1 / 4 ∧ s < t / 2 := by
    unfold zigzagLow at hl
    grind
  rcases le_total s (1 / 4) with hq | hq
  · have hd : (0 : ℝ) < 3 / 4 - s := by linarith
    refine .inl ⟨(4 * s, (t - 1 / 4 - s) / (3 / 4 - s)), ⟨⟨by linarith, by linarith⟩,
      div_nonneg (by linarith [h1.1]) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
    simp only [zigzagBottom, Prod.mk.injEq]
    refine ⟨by ring, ?_⟩
    rw [show 3 / 4 - 4 * s / 4 = 3 / 4 - s by ring, div_mul_cancel₀ _ hd.ne']
    ring
  · have hd : (0 : ℝ) < 2 * t - 1 := by linarith [h1.2]
    refine .inr (.inl ⟨(1 - (4 * s - 1) / (2 * t - 1), 2 * t - 1), ⟨⟨?_, ?_⟩, hd.le,
      by linarith⟩, ?_⟩)
    · linarith [(div_le_one hd).2 (by linarith [h1.2] : 4 * s - 1 ≤ 2 * t - 1)]
    · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 4 * s - 1) hd.le]
    · simp only [zigzagCofold, sub_sub_cancel, div_mul_cancel₀ _ hd.ne', Prod.mk.injEq]
      constructor <;> ring

/-- The fold meets the lower cylinder only along the seam over the last quarter of its edge. -/
theorem zigzagFold_eq_bottom {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (h : zigzagFold p = zigzagBottom q) :
    p.2 = 0 ∧ q.2 = 0 ∧ 3 / 4 ≤ p.1 ∧ q.1 = 4 * p.1 - 3 := by
  obtain ⟨σ, τ⟩ := p
  obtain ⟨v, b⟩ := q
  obtain ⟨⟨hv₀, hv₁⟩, hb₀, hb₁⟩ := hq
  obtain ⟨⟨hσ₀, hσ₁⟩, hτ₀, hτ₁⟩ := hp
  have hm := zigzagFold_mem (show (σ, τ) ∈ unitSquare from ⟨⟨hσ₀, hσ₁⟩, hτ₀, hτ₁⟩)
  rw [h] at hm
  simp only [zigzagBottom] at hm hv₀ hv₁ hb₀ hb₁ hσ₀ hσ₁ hτ₀ hτ₁
  set t := 1 / 4 + v / 4 + b * (3 / 4 - v / 4) with htdef
  have hb : 0 ≤ b * (3 / 4 - v / 4) := mul_nonneg hb₀ (by linarith)
  have hl : zigzagLow t ≤ v / 4 := hm.2.1
  have htle : t ≤ 1 / 4 + v / 4 := by
    unfold zigzagLow at hl
    grind
  have hb0 : b = 0 := by nlinarith
  subst hb0
  have hzero : τ = 0 ∧ 3 / 4 ≤ σ ∧ v = 4 * σ - 3 := by
    have key : zigzagBottom (v, 0) = zigzagFold ((v + 3) / 4, 0) := by
      rw [zigzagFold_seam ⟨by linarith, by linarith⟩]
      ring_nf
    have := injOn_zigzagFold (x₁ := (σ, τ)) (x₂ := ((v + 3) / 4, 0))
      ⟨⟨hσ₀, hσ₁⟩, hτ₀, hτ₁⟩ ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩ (h.trans key)
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2, by linarith [this.1], by linarith [this.1]⟩
  exact ⟨hzero.1, rfl, hzero.2⟩

/-- The fold meets the cofold only along its edge `σ = 1`. -/
theorem zigzagFold_eq_cofold {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (h : zigzagFold p = zigzagCofold q) : p.1 = 1 ∧ p.2 = q.2 ∧ (q.1 = 0 ∨ q.2 = 0) := by
  obtain ⟨σ, τ⟩ := p
  obtain ⟨c, b⟩ := q
  obtain ⟨⟨hc₀, hc₁⟩, hb₀, hb₁⟩ := hq
  simp only at hc₀ hc₁ hb₀ hb₁
  have hm := (zigzagFold_mem hp).2.1
  rw [h] at hm
  simp only [zigzagCofold] at hm
  have hl : 1 / 4 + b / 4 ≤ zigzagLow (1 / 2 + b / 2) := by
    unfold zigzagLow
    grind
  have hcb : c * b = 0 := by nlinarith [mul_nonneg hc₀ hb₀]
  have key : zigzagCofold (c, b) = zigzagFold (1, b) := by
    rw [zigzagFold_right ⟨hb₀, hb₁⟩, zigzagCofold_eq_iff]
    rcases mul_eq_zero.1 hcb with h0 | h0
    · exact .inl (by rw [h0])
    · exact .inr ⟨h0, h0⟩
  have := injOn_zigzagFold hp (x₂ := (1, b)) ⟨⟨zero_le_one, le_rfl⟩, hb₀, hb₁⟩ (h.trans key)
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, this.2, mul_eq_zero.1 hcb⟩

/-- The fold meets the upper cylinder only along its edge `σ = 0`. -/
theorem zigzagFold_eq_top {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (h : zigzagFold p = zigzagTop q) : p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2 := by
  obtain ⟨v, b⟩ := q
  obtain ⟨⟨hv₀, hv₁⟩, hb⟩ := hq
  have hm := (zigzagFold_mem hp).2.2
  rw [h] at hm
  simp only [zigzagTop] at hm hv₀
  have hv : v = 0 := by linarith
  subst hv
  have := injOn_zigzagFold hp (x₂ := (0, b)) ⟨⟨le_rfl, zero_le_one⟩, hb⟩
    (h.trans (zigzagFold_left b).symm)
  rw [this]
  exact ⟨rfl, rfl, rfl⟩

/-- The cofold meets the lower cylinder only along the top edge of the latter. -/
theorem zigzagCofold_eq_bottom {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (h : zigzagCofold p = zigzagBottom q) : q.1 = 1 ∧ p.2 = q.2 ∧ (p.1 = 1 ∨ p.2 = 0) := by
  obtain ⟨c, b⟩ := p
  obtain ⟨v, d⟩ := q
  obtain ⟨⟨hc₀, hc₁⟩, hb₀, hb₁⟩ := hp
  simp only [zigzagCofold, zigzagBottom, Prod.mk.injEq] at h
  simp only at hc₀ hc₁ hb₀ hb₁
  have hv₁ : v ≤ 1 := hq.1.2
  have hz : (1 - c) * b = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hc₁) hb₀]
  have hv : v = 1 := by linarith [h.1]
  subst hv
  refine ⟨rfl, ?_, ?_⟩
  · nlinarith [h.2]
  · rcases mul_eq_zero.1 hz with h0 | h0
    · exact .inl (by simp only; linarith)
    · exact .inr h0

/-- The upper cylinder meets neither the cofold nor the lower cylinder. -/
theorem zigzagTop_ne {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    zigzagTop p ≠ zigzagCofold q ∧ zigzagTop p ≠ zigzagBottom q := by
  obtain ⟨⟨hp₀, -⟩, -⟩ := hp
  obtain ⟨⟨hq₀, hq₁⟩, hb₀, hb₁⟩ := hq
  constructor <;> intro h <;>
    simp only [zigzagTop, zigzagCofold, zigzagBottom, Prod.mk.injEq] at h <;>
    nlinarith [h.1, mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hq₀) hb₀]

end BordismPresentation.Fold

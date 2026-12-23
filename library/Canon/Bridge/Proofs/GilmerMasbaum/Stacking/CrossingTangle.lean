/-
The two smoothings of a crossing of a slanted strand with an upright one as planar tangles.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWindow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CapLift

/-!
# The smoothings of a crossing as planar tangles

A path across a strip crosses one upright line once and is straight near the crossing.  Beside
further upright lines, the smoothing that follows the levels realises the identity and the one
that turns back the cap-cup of the two neighbouring strands.

## Main definitions

* `Canon.BHMVPlanar.IsSlant`: such a path;
* `Canon.BHMVPlanar.passSet`, `Canon.BHMVPlanar.turnSet`: the two smoothings in the plane.

## Main results

* `Canon.BHMVPlanar.IsSlant.isPlanarTangle_pass`, `Canon.BHMVPlanar.IsSlant.isPlanarTangle_turn`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.BHMVPlanar

open Skein (IsPlanarTangle graphPiece mem_graphPiece smoothingWidth)

/-- A path over the levels `[b₂, b]` from `l` to `r` through `x₀` at the level `y₀`, straight of
slope `κ` near that level. -/
structure IsSlant (P : ℝ → ℝ) (l x₀ r y₀ κ δ b₂ b : ℝ) : Prop where
  continuous : Continuous P
  slope_pos : 0 < κ
  pos : 0 < δ
  low : b₂ < y₀ - δ
  high : y₀ + δ < b
  apply_low : P b₂ = l
  apply_high : P b = r
  linear : ∀ y, |y - y₀| ≤ δ → P y = x₀ + κ * (y - y₀)
  lt : ∀ y < y₀, P y < x₀
  gt : ∀ y, y₀ < y → x₀ < P y
  mem : ∀ y, P y ∈ Icc l r

/-- The points of the two strands away from their crossing. -/
def outsideStrands (P : ℝ → ℝ) (x₀ y₀ δ b₂ b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc b₂ b ∧ δ ≤ |p.2 - y₀| ∧ (p.1 = P p.2 ∨ p.1 = x₀)}

/-- The smoothing that follows the levels. -/
def passSet (P : ℝ → ℝ) (x₀ y₀ κ δ b₂ b : ℝ) : Set (ℝ × ℝ) :=
  outsideStrands P x₀ y₀ δ b₂ b ∪ {p | |(p.2 - y₀) / δ| < 1 ∧
    (p.1 = passArc x₀ y₀ κ δ 1 p.2 ∨ p.1 = passArc x₀ y₀ κ δ (-1) p.2)}

/-- The smoothing that turns back. -/
def turnSet (P : ℝ → ℝ) (x₀ y₀ κ δ b₂ b : ℝ) : Set (ℝ × ℝ) :=
  outsideStrands P x₀ y₀ δ b₂ b ∪
    (turnArc x₀ y₀ κ δ 1 '' Ioo (-1) 1 ∪ turnArc x₀ y₀ κ δ (-1) '' Ioo (-1) 1)

/-- The upright lines other than two neighbouring ones. -/
def otherLegs {N : ℕ} (z : Fin N → ℝ) (k k' : Fin N) (b₂ b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc b₂ b ∧ ∃ i, i ≠ k ∧ i ≠ k' ∧ p.1 = z i}

lemma abs_arcShift_le {w σ : ℝ} (hw : |w| ≤ 1) (hσ : σ = 1 ∨ σ = -1) :
    |(w + σ * smoothingWidth w) / 2| ≤ 1 := by
  have h₁ : smoothingWidth w ≤ 1 := by
    rcases hw.lt_or_eq with h | h
    · exact (smoothingWidth_lt_one h).le
    · rw [Skein.smoothingWidth_of_half_le_abs (by rw [h]; norm_num), h]
  have h₀ := Skein.smoothingWidth_pos w
  obtain ⟨a, c⟩ := abs_le.1 hw
  rw [abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> linarith

lemma smoothingWidth_eq_one {t : ℝ} (h : t = 1 ∨ t = -1) : smoothingWidth t = 1 := by
  rcases h with rfl | rfl <;>
    rw [Skein.smoothingWidth_of_half_le_abs (by norm_num)] <;> norm_num

namespace IsSlant

variable {P : ℝ → ℝ} {l x₀ r y₀ κ δ b₂ b : ℝ} (hP : IsSlant P l x₀ r y₀ κ δ b₂ b)
include hP

lemma eq_crossing (σ : ℝ) {y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : |y - y₀| = δ) :
    passArc x₀ y₀ κ δ σ y = if σ = 1 then max (P y) x₀ else min (P y) x₀ := by
  have hl := hP.linear y hy.le
  have hκδ := mul_pos hP.slope_pos hP.pos
  rcases (abs_eq hP.pos.le).1 hy with h | h
  · rw [passArc, h, div_self hP.pos.ne', smoothingWidth_eq_one (.inl rfl)]
    rcases hσ with rfl | rfl
    · rw [if_pos rfl, hl, h, max_eq_left (by linarith)]; ring
    · rw [if_neg (by norm_num), hl, h, min_eq_right (by linarith)]; ring
  · rw [passArc, h, neg_div, div_self hP.pos.ne', smoothingWidth_eq_one (.inr rfl)]
    rcases hσ with rfl | rfl
    · rw [if_pos rfl, hl, h, max_eq_right (by linarith)]; ring
    · rw [if_neg (by norm_num), hl, h, min_eq_left (by linarith)]; ring

omit hP in
/-- The two strands of the smoothing along the levels, as functions of the level. -/
def passPath (_hP : IsSlant P l x₀ r y₀ κ δ b₂ b) (σ y : ℝ) : ℝ :=
  if |y - y₀| ≤ δ then passArc x₀ y₀ κ δ σ y else if σ = 1 then max (P y) x₀ else min (P y) x₀

lemma continuous_passPath {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Continuous (hP.passPath σ) := by
  refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ fun y hy => hP.eq_crossing σ hσ hy
  · refine Continuous.continuousOn ?_
    unfold passArc
    have := Skein.contDiff_smoothingWidth.continuous
    fun_prop
  · refine Continuous.continuousOn ?_
    split_ifs
    exacts [hP.continuous.max continuous_const, hP.continuous.min continuous_const]

lemma l_lt : l < x₀ := hP.apply_low ▸ hP.lt b₂ (by linarith [hP.low, hP.pos])

lemma lt_r : x₀ < r := hP.apply_high ▸ hP.gt b (by linarith [hP.high, hP.pos])

lemma arc_mem {w σ : ℝ} (hw : |w| ≤ 1) (hσ : σ = 1 ∨ σ = -1) :
    x₀ + κ * δ * ((w + σ * smoothingWidth w) / 2) ∈ Icc l r := by
  have h := abs_le.1 (abs_arcShift_le hw hσ)
  have hκδ := mul_pos hP.slope_pos hP.pos
  have h₁ := (hP.mem (y₀ - δ)).1
  rw [hP.linear _ (by simp [abs_of_pos hP.pos])] at h₁
  have h₂ := (hP.mem (y₀ + δ)).2
  rw [hP.linear _ (by simp [abs_of_pos hP.pos])] at h₂
  constructor <;> nlinarith

lemma passPath_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : ℝ) : hP.passPath σ y ∈ Icc l r := by
  rw [passPath]
  split_ifs with h h'
  · exact hP.arc_mem (by rw [abs_div, abs_of_pos hP.pos, div_le_one hP.pos]; exact h) hσ
  · exact ⟨(hP.mem y).1.trans (le_max_left _ _), max_le (hP.mem y).2 hP.lt_r.le⟩
  · exact ⟨le_min (hP.mem y).1 hP.l_lt.le, (min_le_left _ _).trans (hP.mem y).2⟩

lemma passPath_lt (y : ℝ) : hP.passPath (-1) y < hP.passPath 1 y := by
  rw [passPath, passPath, if_neg (show ¬(-1 : ℝ) = 1 by norm_num), if_pos (rfl : (1 : ℝ) = 1)]
  split_ifs with h
  · have := mul_pos (mul_pos hP.slope_pos hP.pos)
      (Skein.smoothingWidth_pos ((y - y₀) / δ))
    simp only [passArc]
    nlinarith
  · refine min_lt_max.2 ?_
    rcases lt_trichotomy y y₀ with e | e | e
    · exact (hP.lt y e).ne
    · exact absurd (by simp [e, hP.pos.le]) h
    · exact (hP.gt y e).ne'

lemma mem_passSet_iff {p : ℝ × ℝ} : p ∈ passSet P x₀ y₀ κ δ b₂ b ↔
    p.2 ∈ Icc b₂ b ∧ (p.1 = hP.passPath 1 p.2 ∨ p.1 = hP.passPath (-1) p.2) := by
  have hlow := hP.low
  have hhigh := hP.high
  have hpair : ∀ a c : ℝ, (p.1 = max a c ∨ p.1 = min a c) ↔ (p.1 = a ∨ p.1 = c) := fun a c => by
    rcases le_total a c with h | h <;> simp [h, or_comm]
  simp only [passSet, outsideStrands, passPath, mem_union, mem_ofPred_eq, if_true,
    show (-1 : ℝ) ≠ 1 by norm_num, if_false, abs_div, abs_of_pos hP.pos, div_lt_one hP.pos]
  by_cases h : |p.2 - y₀| ≤ δ
  · simp only [if_pos h]
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    have hI : p.2 ∈ Icc b₂ b := ⟨by linarith, by linarith⟩
    constructor
    · rintro (⟨-, hd, he⟩ | ⟨-, he⟩)
      · have hd := le_antisymm h hd
        rw [hP.eq_crossing 1 (.inl rfl) hd, hP.eq_crossing (-1) (.inr rfl) hd, if_pos rfl,
          if_neg (by norm_num)]
        exact ⟨hI, (hpair _ _).2 he⟩
      · exact ⟨hI, he⟩
    · rintro ⟨-, he⟩
      rcases h.lt_or_eq with hd | hd
      · exact .inr ⟨hd, he⟩
      · rw [hP.eq_crossing 1 (.inl rfl) hd, hP.eq_crossing (-1) (.inr rfl) hd, if_pos rfl,
          if_neg (by norm_num)] at he
        exact .inl ⟨hI, hd.ge, (hpair _ _).1 he⟩
  · simp only [if_neg h]
    rw [not_le] at h
    exact ⟨fun h' => h'.elim (fun h' => ⟨h'.1, (hpair _ _).2 h'.2.2⟩)
      fun h' => absurd h'.1 h.not_gt, fun h' => .inl ⟨h'.1, h.le, (hpair _ _).1 h'.2⟩⟩

section Lines

variable {N : ℕ} {z z' : Fin N → ℝ} {k k' : Fin N} (hk : (k' : ℕ) = k + 1) (hz : StrictMono z)
  (hz' : StrictMono z') (h₁ : z k = x₀) (h₂ : z k' = r) (h₁' : z' k = l) (h₂' : z' k' = x₀)
  (hrest : ∀ i, i ≠ k → i ≠ k' → z' i = z i)
include hk hz hz' h₁ h₂ h₁' h₂' hrest

omit hP h₁ h₂' in
lemma other_outside {i : Fin N} (hi : i ≠ k) (hi' : i ≠ k') : z i < l ∨ r < z i := by
  have : (i : ℕ) < k ∨ (k' : ℕ) < i := by
    have := Fin.val_ne_of_ne hi
    have := Fin.val_ne_of_ne hi'
    omega
  rcases this with h | h
  · exact .inl (hrest i hi hi' ▸ h₁' ▸ hz' h)
  · exact .inr (h₂ ▸ hz h)

/-- The smoothing along the levels realises the identity. -/
theorem isPlanarTangle_pass :
    IsPlanarTangle z' z b₂ b (passSet P x₀ y₀ κ δ b₂ b ∪ otherLegs z k k' b₂ b)
      (PlanarMatching.id N) 0 := by
  have hkk : k' ≠ k := fun h => by rw [h] at hk; omega
  have hb : b₂ < b := by linarith [hP.low, hP.high, hP.pos]
  let f : Fin N → ℝ → ℝ := fun i =>
    if i = k then hP.passPath (-1) else if i = k' then hP.passPath 1 else fun _ => z i
  have hends : (fun i => f i b₂) = z' ∧ (fun i => f i b) = z := by
    have hlow := hP.low
    have hhigh := hP.high
    have hd := hP.pos
    have e₁ : ¬|b₂ - y₀| ≤ δ := fun h => by linarith [(abs_le.1 h).1]
    have e₂ : ¬|b - y₀| ≤ δ := fun h => by linarith [(abs_le.1 h).2]
    constructor <;> funext i <;> simp only [f] <;> split_ifs with h h'
    · subst h
      rw [passPath, if_neg e₁, if_neg (by norm_num), hP.apply_low, min_eq_left hP.l_lt.le, h₁']
    · subst h'
      rw [passPath, if_neg e₁, if_pos rfl, hP.apply_low, max_eq_right hP.l_lt.le, h₂']
    · exact (hrest i h h').symm
    · subst h
      rw [passPath, if_neg e₂, if_neg (by norm_num), hP.apply_high, min_eq_right hP.lt_r.le, h₁]
    · subst h'
      rw [passPath, if_neg e₂, if_pos rfl, hP.apply_high, max_eq_left hP.lt_r.le, h₂]
    · rfl
  have hinj : ∀ y ∈ Icc b₂ b, Injective fun i => f i y := by
    intro y _
    have hlt := hP.passPath_lt y
    have hm₁ := hP.passPath_mem (.inl rfl) y
    have hm₂ := hP.passPath_mem (.inr rfl) y
    have hfk : f k y = hP.passPath (-1) y := by simp [f]
    have hfk' : f k' y = hP.passPath 1 y := by simp [f, hkk]
    have hout : ∀ i, i ≠ k → i ≠ k' → f i y = z i ∧ (z i < l ∨ r < z i) := fun i hi hi' =>
      ⟨by simp [f, hi, hi'], other_outside hk hz hz' h₂ h₁' hrest hi hi'⟩
    have hsep : ∀ i j, f i y = f j y → i = k ∨ i = k' → j = k ∨ j = k' := by
      intro i j e hi
      by_contra hj
      rw [not_or] at hj
      obtain ⟨e', hz''⟩ := hout j hj.1 hj.2
      rw [e'] at e
      rcases hi with rfl | rfl <;> rcases hz'' with h | h <;>
        linarith [hm₁.1, hm₁.2, hm₂.1, hm₂.2]
    intro i j e
    replace e : f i y = f j y := e
    by_cases hi : i = k ∨ i = k'
    · rcases hi with rfl | rfl <;> rcases hsep _ _ e (by tauto) with rfl | rfl <;>
        first
          | rfl
          | (rw [hfk, hfk'] at e; exact absurd e (by first | exact hlt.ne | exact hlt.ne'))
    · by_cases hj : j = k ∨ j = k'
      · exact absurd (hsep _ _ e.symm hj) hi
      · rw [not_or] at hi hj
        rw [(hout i hi.1 hi.2).1, (hout j hj.1 hj.2).1] at e
        exact hz.injective e
  have key := Skein.isPlanarTangle_graphs hb (f := f) (fun i => by
    simp only [f]
    split_ifs
    exacts [(hP.continuous_passPath (.inr rfl)).continuousOn,
      (hP.continuous_passPath (.inl rfl)).continuousOn, continuousOn_const]) hinj
  rw [hends.1, hends.2] at key
  convert key using 1
  ext p
  simp only [mem_union, mem_iUnion, mem_graphPiece, hP.mem_passSet_iff, otherLegs, mem_ofPred_eq]
  constructor
  · rintro (⟨hI, h | h⟩ | ⟨hI, i, hi, hi', h⟩)
    · exact ⟨k', hI, by simp [f, hkk, h]⟩
    · exact ⟨k, hI, by simp [f, h]⟩
    · exact ⟨i, hI, by simp [f, hi, hi', h]⟩
  · rintro ⟨i, hI, h⟩
    simp only [f] at h
    split_ifs at h with a₁ a₂
    exacts [.inl ⟨hI, .inr h⟩, .inl ⟨hI, .inl h⟩, .inr ⟨hI, i, a₁, a₂, h⟩]

end Lines

/-- The lower arc of the turning smoothing with its strands. -/
private def lowerTurn (_hP : IsSlant P l x₀ r y₀ κ δ b₂ b) : Set (ℝ × ℝ) :=
  graphPiece P b₂ (y₀ - δ) ∪ turnArc x₀ y₀ κ δ (-1) '' Icc (-1) 1 ∪
    graphPiece (fun _ => x₀) b₂ (y₀ - δ)

/-- The upper arc of the turning smoothing with its strands. -/
private def upperTurn (_hP : IsSlant P l x₀ r y₀ κ δ b₂ b) : Set (ℝ × ℝ) :=
  graphPiece P (y₀ + δ) b ∪ turnArc x₀ y₀ κ δ 1 '' Icc (-1) 1 ∪
    graphPiece (fun _ => x₀) (y₀ + δ) b

lemma turnArc_ends :
    turnArc x₀ y₀ κ δ (-1) (-1) = (P (y₀ - δ), y₀ - δ) ∧
      turnArc x₀ y₀ κ δ (-1) 1 = (x₀, y₀ - δ) ∧
      turnArc x₀ y₀ κ δ 1 (-1) = (x₀, y₀ + δ) ∧
      turnArc x₀ y₀ κ δ 1 1 = (P (y₀ + δ), y₀ + δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [turnArc, smoothingWidth_eq_one (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1),
      smoothingWidth_eq_one (.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1),
      hP.linear (y₀ - δ) (by simp [abs_of_pos hP.pos]),
      hP.linear (y₀ + δ) (by simp [abs_of_pos hP.pos]), Prod.mk.injEq] <;>
    constructor <;> ring

lemma turnSet_eq : turnSet P x₀ y₀ κ δ b₂ b = hP.lowerTurn ∪ hP.upperTurn := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hP.turnArc_ends
  have hlow := hP.low
  have hhigh := hP.high
  have hd := hP.pos
  ext p
  simp only [turnSet, outsideStrands, lowerTurn, upperTurn, mem_union, mem_ofPred_eq,
    mem_graphPiece]
  constructor
  · rintro (⟨hI, hy, h⟩ | h | h)
    · rcases le_abs.1 hy with hy | hy
      · have hI' : p.2 ∈ Icc (y₀ + δ) b := ⟨by linarith, hI.2⟩
        rcases h with h | h
        exacts [.inr (.inl (.inl ⟨hI', h⟩)), .inr (.inr ⟨hI', h⟩)]
      · have hI' : p.2 ∈ Icc b₂ (y₀ - δ) := ⟨hI.1, by linarith⟩
        rcases h with h | h
        exacts [.inl (.inl (.inl ⟨hI', h⟩)), .inl (.inr ⟨hI', h⟩)]
    · exact .inr (.inl (.inr (image_mono Ioo_subset_Icc_self h)))
    · exact .inl (.inl (.inr (image_mono Ioo_subset_Icc_self h)))
  · have hI₁ : y₀ - δ ∈ Icc b₂ b := ⟨by linarith, by linarith⟩
    have hI₂ : y₀ + δ ∈ Icc b₂ b := ⟨by linarith, by linarith⟩
    rintro (((⟨hI, h⟩ | ⟨t, ht, rfl⟩) | ⟨hI, h⟩) | ((⟨hI, h⟩ | ⟨t, ht, rfl⟩) | ⟨hI, h⟩))
    · exact .inl ⟨⟨hI.1, by linarith [hI.2]⟩, le_abs.2 (.inr (by linarith [hI.2])), .inl h⟩
    · rcases ht.1.eq_or_lt with rfl | h₀
      · rw [e₁]
        exact .inl ⟨hI₁, by simp [abs_of_pos hd], .inl rfl⟩
      rcases ht.2.eq_or_lt with rfl | h₁
      · rw [e₂]
        exact .inl ⟨hI₁, by simp [abs_of_pos hd], .inr rfl⟩
      exact .inr (.inr ⟨t, ⟨h₀, h₁⟩, rfl⟩)
    · exact .inl ⟨⟨hI.1, by linarith [hI.2]⟩, le_abs.2 (.inr (by linarith [hI.2])), .inr h⟩
    · exact .inl ⟨⟨by linarith [hI.1], hI.2⟩, le_abs.2 (.inl (by linarith [hI.1])), .inl h⟩
    · rcases ht.1.eq_or_lt with rfl | h₀
      · rw [e₃]
        exact .inl ⟨hI₂, by simp [abs_of_pos hd], .inr rfl⟩
      rcases ht.2.eq_or_lt with rfl | h₁
      · rw [e₄]
        exact .inl ⟨hI₂, by simp [abs_of_pos hd], .inl rfl⟩
      exact .inr (.inl ⟨t, ⟨h₀, h₁⟩, rfl⟩)
    · exact .inl ⟨⟨by linarith [hI.1], hI.2⟩, le_abs.2 (.inl (by linarith [hI.1])), .inr h⟩

lemma turn_bounds {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (turnArc x₀ y₀ κ δ 1 t).1 ∈ Icc x₀ r ∧ (turnArc x₀ y₀ κ δ (-1) t).1 ∈ Icc l x₀ ∧
      0 < smoothingWidth t ∧ smoothingWidth t ≤ 1 := by
  have ht' : |t| ≤ 1 := abs_le.2 ht
  have hκδ := mul_pos hP.slope_pos hP.pos
  have hw := Skein.abs_le_smoothingWidth t
  obtain ⟨a, c⟩ := abs_le.1 hw
  have h₁ : smoothingWidth t ≤ 1 := by
    rcases ht'.lt_or_eq with h | h
    · exact (smoothingWidth_lt_one h).le
    · rw [Skein.smoothingWidth_of_half_le_abs (by rw [h]; norm_num), h]
  refine ⟨⟨?_, (hP.arc_mem ht' (.inl rfl)).2⟩, ⟨(hP.arc_mem ht' (.inr rfl)).1, ?_⟩,
    Skein.smoothingWidth_pos t, h₁⟩ <;> simp only [turnArc]
  · nlinarith
  · nlinarith

section Turn

variable {N : ℕ} {z z' : Fin N → ℝ} {k k' : Fin N} (hk : (k' : ℕ) = k + 1) (hz : StrictMono z)
  (hz' : StrictMono z') (h₁ : z k = x₀) (h₂ : z k' = r) (h₁' : z' k = l) (h₂' : z' k' = x₀)
  (hrest : ∀ i, i ≠ k → i ≠ k' → z' i = z i)
include hk hz hz' h₁ h₂ h₁' h₂' hrest

/-- The smoothing that turns back realises the cap-cup. -/
theorem isPlanarTangle_turn :
    IsPlanarTangle z' z b₂ b (turnSet P x₀ y₀ κ δ b₂ b ∪ otherLegs z k k' b₂ b)
      (PlanarMatching.capCup (n := N) ⟨k, by omega⟩) 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  set i : Fin (M + 1) := ⟨k, by omega⟩
  have ek : k = i.castSucc := Fin.ext (by simp [i])
  have ek' : k' = i.succ := Fin.ext (by simp [i, hk])
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hP.turnArc_ends
  have hlow := hP.low
  have hhigh := hP.high
  have hd := hP.pos
  have hl := hP.l_lt
  have hr := hP.lt_r
  have hc : Continuous smoothingWidth := Skein.contDiff_smoothingWidth.continuous
  have harc : ∀ σ : ℝ, Continuous (turnArc x₀ y₀ κ δ σ) := fun σ => by unfold turnArc; fun_prop
  have hconst : ∀ {a c : ℝ}, a ≤ c → IsConnected (graphPiece (fun _ => x₀) a c) := fun h =>
    Skein.isConnected_graphPiece h continuousOn_const
  have hcont : ∀ {s : Set ℝ}, ContinuousOn P s := hP.continuous.continuousOn
  -- the upper half
  have hU : IsPlanarTangle (z ∘ PlanarMatching.skipEquiv i ∘ Sum.inr) z y₀ b
      (legSegments (z ∘ PlanarMatching.skipEquiv i ∘ Sum.inr) y₀ b ∪ hP.upperTurn)
      (PlanarMatching.cupAt i) 0 := by
    refine isPlanarTangle_cupBand hz i (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ((Skein.isCompact_graphPiece hcont).union (isCompact_Icc.image (harc 1))).union
        (Skein.isCompact_graphPiece continuousOn_const)
    · refine ((Skein.isConnected_graphPiece (a := y₀ + δ) (b := b) (by linarith) hcont).union
          ?_ ((isConnected_Icc (by norm_num)).image _ (harc 1).continuousOn)).union
        ?_ (hconst (by linarith))
      · exact ⟨(P (y₀ + δ), y₀ + δ), mem_graphPiece.2 ⟨⟨le_rfl, by linarith⟩, rfl⟩, 1,
          ⟨by norm_num, le_rfl⟩, e₄⟩
      · exact ⟨(x₀, y₀ + δ), .inr ⟨-1, ⟨le_rfl, by norm_num⟩, e₃⟩,
          mem_graphPiece.2 ⟨⟨le_rfl, by linarith⟩, rfl⟩⟩
    · rw [← ek, ← ek', h₁, h₂]
      rintro p ((hp | ⟨t, ht, rfl⟩) | hp)
      · obtain ⟨hI, h⟩ := mem_graphPiece.1 hp
        have := hP.gt p.2 (by linarith [hI.1])
        exact ⟨h ▸ ⟨this.le, (hP.mem _).2⟩, by linarith [hI.1], hI.2⟩
      · obtain ⟨b₁, -, w₀, w₁⟩ := hP.turn_bounds ht
        refine ⟨b₁, ?_, ?_⟩ <;> simp only [turnArc] <;> nlinarith
      · obtain ⟨hI, h⟩ := mem_graphPiece.1 hp
        exact ⟨(show p.1 ∈ Icc x₀ r by rw [h]; exact ⟨le_rfl, hr.le⟩), by linarith [hI.1], hI.2⟩
    · rw [← ek, h₁]
      exact .inr (mem_graphPiece.2 ⟨⟨by linarith, le_rfl⟩, rfl⟩)
    · rw [← ek', h₂]
      exact .inl (.inl (mem_graphPiece.2 ⟨⟨by linarith, le_rfl⟩, hP.apply_high.symm⟩))
    · rw [← ek, ← ek', h₁, h₂]
      rintro p ((hp | ⟨t, ht, rfl⟩) | hp) he
      · exact .inr (by rw [(mem_graphPiece.1 hp).2, he, hP.apply_high])
      · obtain ⟨-, -, w₀, w₁⟩ := hP.turn_bounds ht
        simp only [turnArc] at he
        nlinarith
      · exact .inl (mem_graphPiece.1 hp).2
  -- the lower half, mirrored
  set m : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, b₂ + y₀ - p.2) with hm
  have hmm : ∀ p, m (m p) = p := fun p => Prod.ext rfl (by simp [m])
  have hmc : Continuous m := by fun_prop
  have hD : IsPlanarTangle (z' ∘ PlanarMatching.skipEquiv i ∘ Sum.inr) z' b₂ y₀
      (legSegments (z' ∘ PlanarMatching.skipEquiv i ∘ Sum.inr) b₂ y₀ ∪ m '' hP.lowerTurn)
      (PlanarMatching.cupAt i) 0 := by
    refine isPlanarTangle_cupBand hz' i (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    · exact (((Skein.isCompact_graphPiece hcont).union (isCompact_Icc.image (harc (-1)))).union
        (Skein.isCompact_graphPiece continuousOn_const)).image hmc
    · refine (IsConnected.union ?_
        ((Skein.isConnected_graphPiece (a := b₂) (b := y₀ - δ) (by linarith) hcont).union
          ?_ ((isConnected_Icc (by norm_num)).image _ (harc (-1)).continuousOn))
        (hconst (by linarith))).image m hmc.continuousOn
      · exact ⟨(x₀, y₀ - δ), .inr ⟨1, ⟨by norm_num, le_rfl⟩, e₂⟩,
          mem_graphPiece.2 ⟨⟨by linarith, le_rfl⟩, rfl⟩⟩
      · exact ⟨(P (y₀ - δ), y₀ - δ), mem_graphPiece.2 ⟨⟨by linarith, le_rfl⟩, rfl⟩, -1,
          ⟨le_rfl, by norm_num⟩, e₁⟩
    · rw [← ek, ← ek', h₁', h₂']
      rintro _ ⟨p, (hp | ⟨t, ht, rfl⟩) | hp, rfl⟩
      · obtain ⟨hI, h⟩ := mem_graphPiece.1 hp
        have := hP.lt p.2 (by linarith [hI.2])
        exact ⟨(show p.1 ∈ Icc l x₀ from h ▸ ⟨(hP.mem _).1, this.le⟩),
          by simp [m]; linarith [hI.2], by simp [m]; linarith [hI.1]⟩
      · obtain ⟨-, b₁, w₀, w₁⟩ := hP.turn_bounds ht
        refine ⟨b₁, ?_, ?_⟩ <;> simp only [m, turnArc] <;> nlinarith
      · obtain ⟨hI, h⟩ := mem_graphPiece.1 hp
        exact ⟨(show p.1 ∈ Icc l x₀ by rw [h]; exact ⟨hl.le, le_rfl⟩),
          by simp [m]; linarith [hI.2], by simp [m]; linarith [hI.1]⟩
    · rw [← ek, h₁']
      exact ⟨(l, b₂), .inl (.inl (mem_graphPiece.2 ⟨⟨le_rfl, by linarith⟩, hP.apply_low.symm⟩)),
        by simp [m]⟩
    · rw [← ek', h₂']
      exact ⟨(x₀, b₂), .inr (mem_graphPiece.2 ⟨⟨le_rfl, by linarith⟩, rfl⟩), by simp [m]⟩
    · rw [← ek, ← ek', h₁', h₂']
      rintro _ ⟨p, hp, rfl⟩ he
      have he' : p.2 = b₂ := by simp [m] at he; linarith
      rcases hp with (hp | ⟨t, ht, rfl⟩) | hp
      · exact .inl (show p.1 = l by rw [(mem_graphPiece.1 hp).2, he', hP.apply_low])
      · obtain ⟨-, -, w₀, w₁⟩ := hP.turn_bounds ht
        simp only [turnArc] at he'
        nlinarith
      · exact .inr (show p.1 = x₀ from (mem_graphPiece.1 hp).2)
  have hskip : z' ∘ PlanarMatching.skipEquiv i ∘ Sum.inr =
      z ∘ PlanarMatching.skipEquiv i ∘ Sum.inr := funext fun j => by
    refine hrest _ (fun h => ?_) fun h => ?_ <;>
    · have := congrArg Fin.val h
      simp only [comp_apply, PlanarMatching.skipEquiv_inr] at this
      split_ifs at this <;> simp only [i] at * <;> omega
  rw [hskip] at hD
  have hlegs : ∀ j, m '' legSegments j b₂ y₀ = legSegments (k := M) j b₂ y₀ := fun j => by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hj⟩, rfl⟩
      exact ⟨⟨by simp [m]; linarith [hq.2], by simp [m]; linarith [hq.1]⟩, hj⟩
    · rintro ⟨hq, hj⟩
      exact ⟨m p, ⟨⟨by simp [m]; linarith [hq.2], by simp [m]; linarith [hq.1]⟩, hj⟩, hmm p⟩
  have hD' := hD.flip
  rw [PlanarMatching.cupAt, PlanarMatching.reflect_reflect] at hD'
  have key := hD'.stack (by linarith) (by linarith)
    (hz.injective.comp ((PlanarMatching.skipEquiv i).injective.comp Sum.inr_injective)) hU
  rw [(PlanarMatching.capAt_comp_cupAt i).1, (PlanarMatching.capAt_comp_cupAt i).2] at key
  have hset : turnSet P x₀ y₀ κ δ b₂ b ∪ otherLegs z k k' b₂ b =
      (fun p : ℝ × ℝ => (p.1, b₂ + y₀ - p.2)) ''
          (legSegments (z ∘ PlanarMatching.skipEquiv i ∘ Sum.inr) b₂ y₀ ∪ m '' hP.lowerTurn) ∪
        (legSegments (z ∘ PlanarMatching.skipEquiv i ∘ Sum.inr) y₀ b ∪ hP.upperTurn) := by
    show _ = m '' _ ∪ _
    rw [image_union, hlegs, image_image]
    simp only [hmm, image_id']
    rw [hP.turnSet_eq, union_union_union_comm, union_comm (legSegments _ b₂ y₀ ∪ _)]
    congr 1
    ext p
    simp only [otherLegs, legSegments, mem_union, mem_ofPred_eq, comp_apply]
    constructor
    · rintro ⟨hI, j, hj, hj', h⟩
      obtain ⟨u | u, hu⟩ := (PlanarMatching.skipEquiv i).surjective j
      · exfalso
        have h' := congrArg Fin.val hu
        simp only [PlanarMatching.skipEquiv_inl] at h'
        have := Fin.val_ne_of_ne hj
        have := Fin.val_ne_of_ne hj'
        fin_cases u <;> simp [i] at h' <;> omega
      subst hu
      rcases le_total p.2 y₀ with h' | h'
      exacts [.inl ⟨⟨hI.1, h'⟩, u, h⟩, .inr ⟨⟨h', hI.2⟩, u, h⟩]
    · have hne : ∀ u, PlanarMatching.skipEquiv i (.inr u) ≠ k ∧
          PlanarMatching.skipEquiv i (.inr u) ≠ k' := fun u => by
        refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        · have := congrArg Fin.val h
          simp only [PlanarMatching.skipEquiv_inr] at this
          split_ifs at this <;> simp only [i] at * <;> omega
      rintro (⟨hI, u, h⟩ | ⟨hI, u, h⟩)
      · exact ⟨⟨hI.1, by linarith [hI.2]⟩, _, (hne u).1, (hne u).2, h⟩
      · exact ⟨⟨by linarith [hI.1], hI.2⟩, _, (hne u).1, (hne u).2, h⟩
  rw [hset]
  exact key

end Turn

end IsSlant

end Canon.BHMVPlanar

end

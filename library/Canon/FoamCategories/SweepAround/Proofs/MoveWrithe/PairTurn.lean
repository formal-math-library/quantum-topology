/-
The signed count of the crossings of two lifted paths from the turns of their difference.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.PoleLift
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Turn

/-!
# The linking turn of a space vector over a box

For a family of space vectors without zeros over a box with a pole lift, the linking turn adds the
turn of the point of the plane and twice that of the first entry of the lift, taken negatively.
For the difference of two paths it is `2πi` for each crossing times its sign, whichever path is
over, and homotopies that keep the points of the plane off zero on the sides do not change it.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.linkTurn`: the linking turn.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.linkTurn_eq_of_homotopy`: invariance.
* `FloerLinks.OnePigment.MoveWrithe.linkTurn_crossing`: one crossing.
-/

noncomputable section

open Set Complex ComplexConjugate
open scoped Real

namespace FloerLinks.OnePigment.MoveWrithe

/-- Continuous space vectors without zeros with continuous pole lifts. -/
structure IsLiftOn {X : Type*} [TopologicalSpace X] (H : X → ℝ × ℂ) (V : X → ℂ × ℂ)
    (s : Set X) : Prop where
  continuousOn : ContinuousOn H s
  ne_zero : ∀ x ∈ s, H x ≠ 0
  continuousOn_lift : ContinuousOn V s
  lift : ∀ x ∈ s, IsPoleLift (H x) (V x)

/-- The linking turn round a box. -/
def linkTurn (H : ℝ × ℝ → ℝ × ℂ) (V : ℝ × ℝ → ℂ × ℂ) (a b c d : ℝ) : ℂ :=
  -boxTurn (fun p => (H p).2) a b c d - 2 * boxTurn (fun p => (V p).1) a b c d

variable {H : ℝ × ℝ → ℝ × ℂ} {V : ℝ × ℝ → ℂ × ℂ} {a b c d : ℝ}

theorem IsLiftOn.mono {X : Type*} [TopologicalSpace X] {H : X → ℝ × ℂ} {V : X → ℂ × ℂ}
    {s t : Set X} (h : IsLiftOn H V s) (hts : t ⊆ s) : IsLiftOn H V t :=
  ⟨h.continuousOn.mono hts, fun x hx => h.ne_zero x (hts hx), h.continuousOn_lift.mono hts,
    fun x hx => h.lift x (hts hx)⟩

theorem IsLiftOn.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {H : X → ℝ × ℂ}
    {V : X → ℂ × ℂ} {s : Set X} (h : IsLiftOn H V s) {f : Y → X} {t : Set Y}
    (hf : ContinuousOn f t) (hm : MapsTo f t s) :
    IsLiftOn (fun y => H (f y)) (fun y => V (f y)) t :=
  ⟨h.continuousOn.comp hf hm, fun _ hy => h.ne_zero _ (hm hy),
    h.continuousOn_lift.comp hf hm, fun _ hy => h.lift _ (hm hy)⟩

/-- Where the points of the plane are not zero, neither they nor the first entries vanish. -/
theorem IsLiftOn.isUnitOn {X : Type*} [TopologicalSpace X] {H : X → ℝ × ℂ} {V : X → ℂ × ℂ}
    {s : Set X} (h : IsLiftOn H V s) (h0 : ∀ x ∈ s, (H x).2 ≠ 0) :
    IsUnitOn (fun x => (H x).2) s ∧ IsUnitOn (fun x => (V x).1) s :=
  ⟨⟨continuous_snd.comp_continuousOn h.continuousOn, h0⟩,
    ⟨continuous_fst.comp_continuousOn h.continuousOn_lift, fun x hx e =>
      h0 x hx (((h.lift x hx).fst_eq_zero_iff (h.ne_zero x hx)).1 e).1⟩⟩

/-- Without zeros of the point of the plane the linking turn is zero. -/
theorem linkTurn_eq_zero (hab : a ≤ b) (hcd : c ≤ d) (h : IsLiftOn H V (Icc a b ×ˢ Icc c d))
    (h0 : ∀ p ∈ Icc a b ×ˢ Icc c d, (H p).2 ≠ 0) : linkTurn H V a b c d = 0 := by
  obtain ⟨h₁, h₂⟩ := h.isUnitOn h0
  rw [linkTurn, boxTurn_eq_zero hab hcd h₁, boxTurn_eq_zero hab hcd h₂]
  ring

/-- Two boxes side by side. -/
theorem linkTurn_split_fst {e : ℝ} (hae : a ≤ e) (heb : e ≤ b)
    (h : IsLiftOn H V (boxSides a b c d)) (h0 : ∀ p ∈ boxSides a b c d, (H p).2 ≠ 0) :
    linkTurn H V a e c d + linkTurn H V e b c d = linkTurn H V a b c d := by
  obtain ⟨h₁, h₂⟩ := h.isUnitOn h0
  simp only [linkTurn]
  linear_combination -(boxTurn_split_fst hae heb h₁) - 2 * boxTurn_split_fst hae heb h₂

/-- Two boxes one above the other. -/
theorem linkTurn_split_snd {e : ℝ} (hce : c ≤ e) (hed : e ≤ d)
    (h : IsLiftOn H V (boxSides a b c d)) (h0 : ∀ p ∈ boxSides a b c d, (H p).2 ≠ 0) :
    linkTurn H V a b c e + linkTurn H V a b e d = linkTurn H V a b c d := by
  obtain ⟨h₁, h₂⟩ := h.isUnitOn h0
  simp only [linkTurn]
  linear_combination -(boxTurn_split_snd hce hed h₁) - 2 * boxTurn_split_snd hce hed h₂

/-- The linking turn does not see changes of the parameters that keep the sides. -/
theorem linkTurn_comp {φ ψ : ℝ → ℝ} {a' b' c' d' : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hab' : a' ≤ b') (hcd' : c' ≤ d') (h : IsLiftOn H V (boxSides a' b' c' d'))
    (h0 : ∀ p ∈ boxSides a' b' c' d', (H p).2 ≠ 0)
    (hφ : ContinuousOn φ (Icc a b)) (hφm : MapsTo φ (Icc a b) (Icc a' b')) (ha : φ a = a')
    (hb : φ b = b') (hψ : ContinuousOn ψ (Icc c d)) (hψm : MapsTo ψ (Icc c d) (Icc c' d'))
    (hc : ψ c = c') (hd : ψ d = d') :
    linkTurn (fun p => H (φ p.1, ψ p.2)) (fun p => V (φ p.1, ψ p.2)) a b c d =
      linkTurn H V a' b' c' d' := by
  obtain ⟨h₁, h₂⟩ := h.isUnitOn h0
  simp only [linkTurn]
  rw [boxTurn_comp (f := fun p => (H p).2) hab hcd hab' hcd' h₁ hφ hφm ha hb hψ hψm hc hd,
    boxTurn_comp (f := fun p => (V p).1) hab hcd hab' hcd' h₂ hφ hφm ha hb hψ hψm hc hd]

/-- **The linking turn is kept by homotopies.** -/
theorem linkTurn_eq_of_homotopy {H : ℝ × ℝ × ℝ → ℝ × ℂ} {V : ℝ × ℝ × ℝ → ℂ × ℂ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hab : a ≤ b) (hcd : c ≤ d)
    (h : IsLiftOn H V (Icc t₀ t₁ ×ˢ boxSides a b c d))
    (h0 : ∀ p ∈ Icc t₀ t₁ ×ˢ boxSides a b c d, (H p).2 ≠ 0) :
    linkTurn (fun p => H (t₀, p)) (fun p => V (t₀, p)) a b c d =
      linkTurn (fun p => H (t₁, p)) (fun p => V (t₁, p)) a b c d := by
  obtain ⟨h₁, h₂⟩ := h.isUnitOn h0
  simp only [linkTurn]
  rw [boxTurn_eq_of_homotopy (F := fun p => (H p).2) ht hab hcd h₁,
    boxTurn_eq_of_homotopy (F := fun p => (V p).1) ht hab hcd h₂]

/-- One turn round a transversal zero, in either direction. -/
theorem boxTurn_of_ne {v w : ℂ} (hvw : (conj v * w).im ≠ 0) {σ τ : ℝ → ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hσ : ContinuousOn σ (Icc a b)) (hτ : ContinuousOn τ (Icc c d))
    (hσa : σ a < 0) (hσb : 0 < σ b) (hτc : τ c < 0) (hτd : 0 < τ d)
    (h0 : ∀ p ∈ boxSides a b c d, σ p.1 • v + τ p.2 • w ≠ 0) :
    boxTurn (fun p => σ p.1 • v + τ p.2 • w) a b c d =
      if 0 < (conj v * w).im then 2 * π * I else -(2 * π * I) := by
  split_ifs with h
  · exact boxTurn_of_pos h hab hcd hσ hτ hσa hσb hτc hτd
  have hneg : 0 < (conj (conj v) * conj w).im := by
    rw [← map_mul, conj_im]
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hvw)
  have e := boxTurn_of_pos hneg hab hcd hσ hτ hσa hσb hτc hτd
  have hu : IsUnitOn (fun p => σ p.1 • v + τ p.2 • w) (boxSides a b c d) :=
    ⟨ContinuousOn.mono (((hσ.comp continuousOn_fst fun p hp => hp.1).smul continuousOn_const).add
      ((hτ.comp continuousOn_snd fun p hp => hp.2).smul continuousOn_const))
      (boxSides_subset hab hcd), h0⟩
  have e' := boxTurn_conj hab hcd hu
  have hfun : (fun p : ℝ × ℝ => conj (σ p.1 • v + τ p.2 • w)) =
      fun p => σ p.1 • conj v + τ p.2 • conj w := funext fun p => by
    simp [real_smul]
  rw [hfun, e] at e'
  have := congrArg conj e'
  rw [conj_conj] at this
  rw [← this]
  simp [conj_ofReal, conj_ofNat]

/-- **One crossing.**  The two paths run straight along `v` and `w` through their crossing; it
counts its sign, whichever of them is over. -/
theorem linkTurn_crossing (hab : a ≤ b) (hcd : c ≤ d) (h : IsLiftOn H V (Icc a b ×ˢ Icc c d))
    {v w : ℂ} (hvw : (conj v * w).im ≠ 0) {σ τ : ℝ → ℝ}
    (hσ : ContinuousOn σ (Icc a b)) (hτ : ContinuousOn τ (Icc c d))
    (hσa : σ a < 0) (hσb : 0 < σ b) (hτc : τ c < 0) (hτd : 0 < τ d)
    (hH : ∀ p ∈ Icc a b ×ˢ Icc c d, (H p).2 = σ p.1 • v - τ p.2 • w)
    (h0 : ∀ p ∈ boxSides a b c d, (H p).2 ≠ 0) :
    ((∀ p ∈ Icc a b ×ˢ Icc c d, (H p).2 = 0 → 0 < (H p).1) →
      linkTurn H V a b c d = if 0 < (conj v * w).im then 2 * π * I else -(2 * π * I)) ∧
    ((∀ p ∈ Icc a b ×ˢ Icc c d, (H p).2 = 0 → (H p).1 < 0) →
      linkTurn H V a b c d = if 0 < (conj v * w).im then -(2 * π * I) else 2 * π * I) := by
  have hbox := boxSides_subset hab hcd
  obtain ⟨hw, -⟩ := (h.mono hbox).isUnitOn h0
  have hw' : ∀ p ∈ boxSides a b c d, (H p).2 = σ p.1 • v + τ p.2 • -w := fun p hp => by
    rw [hH p (hbox hp)]; module
  have hneg : (conj v * -w).im ≠ 0 := by rw [mul_neg, neg_im]; exact neg_ne_zero.2 hvw
  have h0' : ∀ p ∈ boxSides a b c d, σ p.1 • v + τ p.2 • -w ≠ 0 := fun p hp =>
    hw' p hp ▸ h0 p hp
  have hT : boxTurn (fun p => (H p).2) a b c d =
      if 0 < (conj v * w).im then -(2 * π * I) else 2 * π * I := by
    rw [← boxTurn_congr hab hcd hw fun p hp => (hw' p hp).symm,
      boxTurn_of_ne hneg hab hcd hσ hτ hσa hσb hτc hτd h0']
    have e : (conj v * -w).im = -(conj v * w).im := by rw [mul_neg, neg_im]
    rw [e]
    rcases lt_or_gt_of_ne hvw with hlt | hgt
    · rw [if_pos (neg_pos.2 hlt), if_neg hlt.not_gt]
    · rw [if_neg (by linarith), if_pos hgt]
  constructor
  · intro hpos
    have hu : IsUnitOn (fun p => (V p).1) (Icc a b ×ˢ Icc c d) :=
      ⟨continuous_fst.comp_continuousOn h.continuousOn_lift, fun p hp e => by
        obtain ⟨e₂, e₁⟩ := ((h.lift p hp).fst_eq_zero_iff (h.ne_zero p hp)).1 e
        linarith [hpos p hp e₂]⟩
    rw [linkTurn, hT, boxTurn_eq_zero hab hcd hu]
    split_ifs <;> ring
  · intro hneg'
    have hnot : ∀ p ∈ Icc a b ×ˢ Icc c d, ¬ ((H p).2 = 0 ∧ 0 ≤ (H p).1) := fun p hp e =>
      (hneg' p hp e.1).not_ge e.2
    set g : ℝ × ℝ → ℂ := fun p => (V p).2 / ((spaceNorm (H p) - (H p).1 : ℝ) : ℂ)
    have hg : IsUnitOn g (Icc a b ×ˢ Icc c d) :=
      ⟨(continuous_snd.comp_continuousOn h.continuousOn_lift).div
        (continuous_ofReal.comp_continuousOn ((continuous_spaceNorm.comp_continuousOn
          h.continuousOn).sub (continuous_fst.comp_continuousOn h.continuousOn)))
        fun p hp => by exact_mod_cast ((h.lift p hp).fst_eq (hnot p hp)).1,
      fun p hp => div_ne_zero ((h.lift p hp).fst_eq (hnot p hp)).2.1
        (by exact_mod_cast ((h.lift p hp).fst_eq (hnot p hp)).1)⟩
    have hc : IsUnitOn (fun p => conj (H p).2) (boxSides a b c d) :=
      ⟨continuous_conj.comp_continuousOn hw.1, fun p hp => by simpa using h0 p hp⟩
    have hprod : IsUnitOn (fun p => conj (H p).2 * g p) (boxSides a b c d) :=
      ⟨hc.1.mul (hg.mono hbox).1, fun p hp => mul_ne_zero (hc.2 p hp) ((hg.mono hbox).2 p hp)⟩
    rw [linkTurn, boxTurn_congr hab hcd hprod fun p hp => ((h.lift p (hbox hp)).fst_eq
        (hnot p (hbox hp))).2.2,
      boxTurn_mul hab hcd hc (hg.mono hbox), boxTurn_eq_zero hab hcd hg,
      boxTurn_conj hab hcd hw, hT]
    split_ifs <;> simp [conj_ofReal, conj_ofNat] <;> ring

end FloerLinks.OnePigment.MoveWrithe

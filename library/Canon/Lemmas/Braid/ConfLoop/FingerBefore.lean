import Canon.Lemmas.Braid.ConfLoop.Finger

/-!
# The finger of a stabilisation, when the tether stays off the ray of `Y`

Let `Braid.FingerSlices` hold: the strand `k` before the stabilisation is the strand `X` up to
the angle `θA` and the strand `Y` from the angle `θB` on, and `X` is tied to `k` (from `θA` to
`θB`) and to a base curve (from `θB` to `θC`) by tethers that meet no other strand.  This file
treats the case in which, seen from the point `(0, q)` of the axis, the tether does not pass in
front of or behind `Y` shortly before `θB` (only its far end may lie on the ray through `Y`), and
`Y` is outside the triangle spanned by the axis point and the tether shortly after `θB`.

The main result, `Braid.FingerSlices.lStabEquiv_of_before`, says that the labelled braids of
the two systems of strands then differ by one stabilisation, for labels of the strands that
agree on `X` and `Y`.  The proof reshapes both systems near `θB` and applies the visibility form
of a stabilisation (`Braid.Holonomy.lStabEquiv_of_visible`) on a window that ends at `θB`:

* `Braid.beforeEnd` is the curve at the far end of the tethers: the strand `k` up to `θB`, then
  the base curve up to `θC`, then the strand `X`.  `Braid.beforeX` pushes `X` along the tethers
  towards it, by the fraction `Braid.beforeFrac`, which is `0` up to `θB - η`, is a constant
  `τ` close to `1` on a window before `θB`, and is `1` from `θB + η` on.  `Braid.beforeK` is the
  pushed strand up to the beginning of the window and the strand `Y` from its middle on.
* `Braid.FingerSlices.exists_frac`: for `τ` close enough to `1` the pushed point at the angle
  `θB` spans with `Y` and the axis point a triangle free of other strands;
  `Braid.FingerSlices.exists_window`: this stays true for the angles close to `θB`.
* `Braid.FingerSlices.exists_slotConj_beforeX` and `Braid.FingerSlices.exists_slotConj_beforeK`:
  the reshaping changes the holonomies by slot conjugations (`Braid.SlotConj`).
* `Braid.FingerSlices.lStabEquiv_beforeX_beforeK`: the labelled braids of the reshaped systems
  are related by a labelled stabilisation.
-/

open Set

namespace Braid

/-! ### The curve at the far end of the tethers -/

/-- The curve that follows `fk` up to `θB`, then `fb` up to `θC`, then `fX`: the three pieces
are glued by clamping the angle. -/
noncomputable def beforeEnd (fk fb fX : ℝ → ℝ) (θB θC θ : ℝ) : ℝ :=
  fk (min θ θB) + (fb (max θB (min θ θC)) - fb θB) + (fX (max θ θC) - fX θC)

/-- Up to `θB` the glued curve is its first piece. -/
theorem beforeEnd_of_le {fk fb fX : ℝ → ℝ} {θB θC θ : ℝ} (hBC : θB ≤ θC) (hθ : θ ≤ θB) :
    beforeEnd fk fb fX θB θC θ = fk θ := by
  unfold beforeEnd
  rw [min_eq_left hθ, min_eq_left (hθ.trans hBC), max_eq_left hθ, max_eq_right (hθ.trans hBC)]
  ring

/-- Between `θB` and `θC` the glued curve is its second piece. -/
theorem beforeEnd_of_mem {fk fb fX : ℝ → ℝ} {θB θC θ : ℝ} (hkb : fk θB = fb θB)
    (hθ : θ ∈ Icc θB θC) : beforeEnd fk fb fX θB θC θ = fb θ := by
  unfold beforeEnd
  rw [min_eq_right hθ.1, min_eq_left hθ.2, max_eq_right hθ.1, max_eq_right hθ.2, hkb]
  ring

/-- From `θC` on the glued curve is its third piece. -/
theorem beforeEnd_of_ge {fk fb fX : ℝ → ℝ} {θB θC θ : ℝ} (hBC : θB ≤ θC)
    (hkb : fk θB = fb θB) (hbX : fb θC = fX θC) (hθ : θC ≤ θ) :
    beforeEnd fk fb fX θB θC θ = fX θ := by
  unfold beforeEnd
  rw [min_eq_right (hBC.trans hθ), min_eq_right hθ, max_eq_right hBC, max_eq_left hθ, hkb, hbX]
  ring

/-- The glued curve is continuous. -/
theorem continuous_beforeEnd {fk fb fX : ℝ → ℝ} {θB θC : ℝ} (hk : Continuous fk)
    (hb : ContinuousOn fb (Icc θB θC)) (hX : Continuous fX) (hBC : θB ≤ θC) :
    Continuous (beforeEnd fk fb fX θB θC) := by
  unfold beforeEnd
  have h1 : Continuous fun θ : ℝ => max θB (min θ θC) :=
    continuous_const.max (continuous_id.min continuous_const)
  have h2 : Continuous fun θ => fb (max θB (min θ θC)) :=
    hb.comp_continuous h1 fun θ => ⟨le_max_left _ _, max_le hBC (min_le_right _ _)⟩
  exact ((hk.comp (continuous_id.min continuous_const)).add (h2.sub continuous_const)).add
    ((hX.comp (continuous_id.max continuous_const)).sub continuous_const)

/-! ### The fraction of the push -/

/-- The fraction by which the strand `X` is pushed along its tether: it vanishes up to
`θB - η`, is `τ` from `θB - 2η/3` to `θB`, and is `1` from `θB + η` on. -/
noncomputable def beforeFrac (θB η τ θ : ℝ) : ℝ :=
  τ * ramp (θB - η) (θB - 2 * η / 3) θ + (1 - τ) * ramp θB (θB + η) θ

/-- The fraction of the push is continuous. -/
theorem continuous_beforeFrac (θB η τ : ℝ) : Continuous (beforeFrac θB η τ) :=
  (continuous_const.mul (continuous_ramp _ _)).add (continuous_const.mul (continuous_ramp _ _))

/-- The fraction of the push is not negative. -/
theorem beforeFrac_nonneg {θB η τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (θ : ℝ) :
    0 ≤ beforeFrac θB η τ θ :=
  add_nonneg (mul_nonneg hτ0 (ramp_nonneg _ _ _))
    (mul_nonneg (sub_nonneg.2 hτ1) (ramp_nonneg _ _ _))

/-- The fraction of the push is at most `1`. -/
theorem beforeFrac_le_one {θB η τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (θ : ℝ) :
    beforeFrac θB η τ θ ≤ 1 := by
  unfold beforeFrac
  nlinarith [mul_nonneg hτ0 (sub_nonneg.2 (ramp_le_one (θB - η) (θB - 2 * η / 3) θ)),
    mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 (ramp_le_one θB (θB + η) θ))]

/-- The fraction of the push vanishes up to `θB - η`. -/
theorem beforeFrac_of_le {θB η τ θ : ℝ} (hη : 0 < η) (hθ : θ ≤ θB - η) :
    beforeFrac θB η τ θ = 0 := by
  unfold beforeFrac
  rw [ramp_of_le (by linarith) hθ, ramp_of_le (by linarith) (by linarith)]
  ring

/-- Up to `θB` the fraction of the push is at most `τ`. -/
theorem beforeFrac_le {θB η τ θ : ℝ} (hη : 0 < η) (hτ0 : 0 ≤ τ) (hθ : θ ≤ θB) :
    beforeFrac θB η τ θ ≤ τ := by
  unfold beforeFrac
  rw [ramp_of_le (by linarith) hθ]
  nlinarith [mul_nonneg hτ0 (sub_nonneg.2 (ramp_le_one (θB - η) (θB - 2 * η / 3) θ))]

/-- From `θB - 2η/3` to `θB` the fraction of the push is `τ`. -/
theorem beforeFrac_of_mem {θB η τ θ : ℝ} (hη : 0 < η) (h₁ : θB - 2 * η / 3 ≤ θ)
    (h₂ : θ ≤ θB) : beforeFrac θB η τ θ = τ := by
  unfold beforeFrac
  rw [ramp_of_ge (by linarith) h₁, ramp_of_le (by linarith) h₂]
  ring

/-- From `θB` on the fraction of the push is at least `τ`. -/
theorem le_beforeFrac {θB η τ θ : ℝ} (hη : 0 < η) (hτ1 : τ ≤ 1) (hθ : θB ≤ θ) :
    τ ≤ beforeFrac θB η τ θ := by
  unfold beforeFrac
  rw [ramp_of_ge (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (ramp_nonneg θB (θB + η) θ)]

/-- From `θB + η` on the fraction of the push is `1`. -/
theorem beforeFrac_of_ge {θB η τ θ : ℝ} (hη : 0 < η) (hθ : θB + η ≤ θ) :
    beforeFrac θB η τ θ = 1 := by
  unfold beforeFrac
  rw [ramp_of_ge (by linarith) (by linarith), ramp_of_ge (by linarith) hθ]
  ring

/-! ### The pushed strand and the merged strand -/

/-- A coordinate of the strand `X` pushed along its tether, towards the strand `k` before `θB`
and towards the base curve after `θB`. -/
noncomputable def beforeX (fX fk fb : ℝ → ℝ) (θB θC η τ θ : ℝ) : ℝ :=
  (1 - beforeFrac θB η τ θ) * fX θ + beforeFrac θB η τ θ * beforeEnd fk fb fX θB θC θ

/-- A coordinate of the merged strand: the pushed strand `X` up to `θB - 2η/3`, the strand `Y`
from `θB - η/3` on, and the straight path from the one to the other in between. -/
noncomputable def beforeK (fX fk fb fY : ℝ → ℝ) (θB θC η τ θ : ℝ) : ℝ :=
  (1 - ramp (θB - 2 * η / 3) (θB - η / 3) θ) * beforeX fX fk fb θB θC η τ θ +
    ramp (θB - 2 * η / 3) (θB - η / 3) θ * fY θ

/-- The pushed strand is continuous. -/
theorem continuous_beforeX {fX fk fb : ℝ → ℝ} {θB θC : ℝ} (hX : Continuous fX)
    (hk : Continuous fk) (hb : ContinuousOn fb (Icc θB θC)) (hBC : θB ≤ θC) (η τ : ℝ) :
    Continuous (beforeX fX fk fb θB θC η τ) :=
  ((continuous_const.sub (continuous_beforeFrac _ _ _)).mul hX).add
    ((continuous_beforeFrac _ _ _).mul (continuous_beforeEnd hk hb hX hBC))

/-- The merged strand is continuous. -/
theorem continuous_beforeK {fX fk fb fY : ℝ → ℝ} {θB θC : ℝ} (hX : Continuous fX)
    (hk : Continuous fk) (hb : ContinuousOn fb (Icc θB θC)) (hY : Continuous fY)
    (hBC : θB ≤ θC) (η τ : ℝ) : Continuous (beforeK fX fk fb fY θB θC η τ) :=
  ((continuous_const.sub (continuous_ramp _ _)).mul (continuous_beforeX hX hk hb hBC η τ)).add
    ((continuous_ramp _ _).mul hY)

/-- Up to `θB` the pushed strand is on the tether towards the strand `k`. -/
theorem beforeX_of_le {fX fk fb : ℝ → ℝ} {θB θC θ : ℝ} (hBC : θB ≤ θC) (hθ : θ ≤ θB)
    (η τ : ℝ) : beforeX fX fk fb θB θC η τ θ =
      (1 - beforeFrac θB η τ θ) * fX θ + beforeFrac θB η τ θ * fk θ := by
  rw [beforeX, beforeEnd_of_le hBC hθ]

/-- Between `θB` and `θC` the pushed strand is on the tether towards the base curve. -/
theorem beforeX_of_mem {fX fk fb : ℝ → ℝ} {θB θC θ : ℝ} (hkb : fk θB = fb θB)
    (hθ : θ ∈ Icc θB θC) (η τ : ℝ) : beforeX fX fk fb θB θC η τ θ =
      (1 - beforeFrac θB η τ θ) * fX θ + beforeFrac θB η τ θ * fb θ := by
  rw [beforeX, beforeEnd_of_mem hkb hθ]

/-- From `θC` on the pushed strand is the strand `X`. -/
theorem beforeX_of_ge {fX fk fb : ℝ → ℝ} {θB θC θ : ℝ} (hBC : θB ≤ θC)
    (hkb : fk θB = fb θB) (hbX : fb θC = fX θC) (hθ : θC ≤ θ) (η τ : ℝ) :
    beforeX fX fk fb θB θC η τ θ = fX θ := by
  rw [beforeX, beforeEnd_of_ge hBC hkb hbX hθ]
  ring

namespace FingerSlices

variable {m : ℕ} {r z : Fin (m + 2) → ℝ → ℝ} {r' z' : Fin (m + 1) → ℝ → ℝ}
  {e : Fin (m + 1) → Fin (m + 2)} {k : Fin (m + 1)} {X Y : Fin (m + 2)} {q θA θB θC : ℝ}
  {ρ ζ : ℝ → ℝ}

/-- At the angle `θB` the strand `k` is on the base curve. -/
theorem strand_eq_base (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) :
    r' k θB = ρ θB ∧ z' k θB = ζ θB := by
  have h1 := h.after_B θB ⟨le_rfl, (h.lt_BC.trans h.lt_C).le⟩
  exact ⟨h1.1.trans h.base_B.1.symm, h1.2.trans h.base_B.2.symm⟩

/-- **A fraction for the push.** There is a fraction `τ < 1` such that at the angle `θB` the
triangle spanned by the axis point, the strand `Y` and the point at the fraction `τ` of the
tether from `X` to `Y` contains no strand other than `X` and `Y`. -/
theorem exists_frac (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ)
    {g : BraidGroup (m + 2)} (hg : Holonomy r z 0 (2 * Real.pi) g) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < 1 ∧ ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
      a₁ + a₂ + a₃ = 1 →
      ¬(r b θB = a₁ * ((1 - τ) * r X θB + τ * r Y θB) + a₂ * r Y θB + a₃ * 0 ∧
        z b θB = a₁ * ((1 - τ) * z X θB + τ * z Y θB) + a₂ * z Y θB + a₃ * q) := by
  have hθB : θB ∈ Icc 0 (2 * Real.pi) :=
    ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩
  have key : ∀ b : Fin (m + 2), ∃ δ : ℝ, 0 < δ ∧ (b ≠ X → b ≠ Y → ∀ τ ∈ Icc (0 : ℝ) 1,
      |τ - 1| < δ → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      ¬(r b θB = a₁ * ((1 - τ) * r X θB + τ * r Y θB) + a₂ * r Y θB + a₃ * 0 ∧
        z b θB = a₁ * ((1 - τ) * z X θB + τ * z Y θB) + a₂ * z Y θB + a₃ * q)) := by
    intro b
    by_cases hb : b ≠ X ∧ b ≠ Y
    · obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_notMem_triangle (α := 0) (β := 1) (θ₀ := 1)
        (r₁ := fun τ => (1 - τ) * r X θB + τ * r Y θB)
        (z₁ := fun τ => (1 - τ) * z X θB + τ * z Y θB) (r₂ := fun _ => r Y θB)
        (z₂ := fun _ => z Y θB) (r₃ := fun _ => 0) (z₃ := fun _ => q) (ρ := fun _ => r b θB)
        (ζ := fun _ => z b θB) (by fun_prop) (by fun_prop) continuousOn_const continuousOn_const
        continuousOn_const continuousOn_const continuousOn_const continuousOn_const
        (fun a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum hcon => by
          obtain ⟨h1, h2⟩ := hcon
          have h1' : r b θB = (a₁ + a₂) * r Y θB := by
            rw [h1]
            ring
          have h2' : z b θB - q = (a₁ + a₂) * (z Y θB - q) := by
            rw [h2]
            have : a₃ = 1 - (a₁ + a₂) := by linarith
            rw [this]
            ring
          rcases (add_nonneg ha₁ ha₂).eq_or_lt with h0 | h0
          · rw [← h0, zero_mul] at h1'
            exact (h.radius_pos b θB hθB).ne' h1'
          · rcases (show a₁ + a₂ ≤ 1 by linarith).eq_or_lt with h3 | h3
            · rw [h3, one_mul] at h1' h2'
              rcases hg.ne_or_ne hθB hb.2 with h4 | h4
              · exact h4 h1'
              · exact h4 (by linarith)
            · exact h.visible_Y θB ⟨hθB.1, le_rfl⟩ b hb.2 _ h0 h3 h1' h2')
      exact ⟨δ, hδ, fun _ _ τ hτ hd => hδ' τ hτ hd⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose δ hδ hδ' using key
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_le_of_finite δ hδ
  refine ⟨1 - min δ₀ 1 / 2, ?_, ?_, fun b hbX hbY => ?_⟩
  · have := min_le_right δ₀ 1
    linarith
  · have : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
    linarith
  · have h1 : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
    have h2 := min_le_right δ₀ 1
    have h3 := min_le_left δ₀ 1
    refine hδ' b hbX hbY _ ⟨by linarith, by linarith⟩ ?_
    rw [abs_lt]
    constructor <;> linarith [hδ₀le b]

/-- **A window for the push.** For a fraction `τ` as in `Braid.FingerSlices.exists_frac` there
is a width `η`, as small as we please, such that over the angles from `θB - η` to `θB` the
strand `k` is off the axis and no strand other than `X` and `Y` lies in the triangle spanned
by the axis point, the point at the fraction `τ` of the tether and `Y`, nor in the triangle
spanned by the strand `k`, that point and `Y`, and such that over the angles from `θB` to
`θB + η` no strand other than `X` and `Y` lies in the triangle spanned by the axis point, the
point at the fraction `τ` of the tether and the base curve. -/
theorem exists_window (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {τ δ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hδ : 0 < δ)
    (hτ : ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      ¬(r b θB = a₁ * ((1 - τ) * r X θB + τ * r Y θB) + a₂ * r Y θB + a₃ * 0 ∧
        z b θB = a₁ * ((1 - τ) * z X θB + τ * z Y θB) + a₂ * z Y θB + a₃ * q)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ θA < θB - η ∧ θB + η < θC ∧
      (∀ θ ∈ Icc (θB - η) θB, 0 < r' k θ) ∧
      (∀ θ ∈ Icc (θB - η) θB, ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        a₁ + a₂ + a₃ = 1 →
        ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * r' k θ) + a₂ * r Y θ + a₃ * 0 ∧
          z b θ = a₁ * ((1 - τ) * z X θ + τ * z' k θ) + a₂ * z Y θ + a₃ * q)) ∧
      (∀ θ ∈ Icc (θB - η) θB, ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        a₁ + a₂ + a₃ = 1 →
        ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * r' k θ) + a₂ * r Y θ + a₃ * r' k θ ∧
          z b θ = a₁ * ((1 - τ) * z X θ + τ * z' k θ) + a₂ * z Y θ + a₃ * z' k θ)) ∧
      ∀ θ ∈ Icc θB (θB + η), ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        a₁ + a₂ + a₃ = 1 →
        ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * ρ θ) + a₂ * ρ θ + a₃ * 0 ∧
          z b θ = a₁ * ((1 - τ) * z X θ + τ * ζ θ) + a₂ * ζ θ + a₃ * q) := by
  have hθB : θB ∈ Icc 0 (2 * Real.pi) :=
    ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩
  obtain ⟨hkY, hkY'⟩ := h.after_B θB ⟨le_rfl, hθB.2⟩
  obtain ⟨hkb, hkb'⟩ := h.strand_eq_base
  have hcr : ∀ a, ContinuousOn (r a) (Icc θA θB) := fun a =>
    (h.continuous_radius a).continuousOn
  have hcz : ∀ a, ContinuousOn (z a) (Icc θA θB) := fun a =>
    (h.continuous_height a).continuousOn
  have hcr' : ∀ a, ContinuousOn (r a) (Icc θB θC) := fun a =>
    (h.continuous_radius a).continuousOn
  have hcz' : ∀ a, ContinuousOn (z a) (Icc θB θC) := fun a =>
    (h.continuous_height a).continuousOn
  have hck : ContinuousOn (r' k) (Icc θA θB) := (h.continuous_radius' k).continuousOn
  have hck' : ContinuousOn (z' k) (Icc θA θB) := (h.continuous_height' k).continuousOn
  -- the strand `k` is off the axis near `θB`
  obtain ⟨δ₄, hδ₄, hpos⟩ : ∃ δ₄ : ℝ, 0 < δ₄ ∧ ∀ θ, |θ - θB| < δ₄ → 0 < r' k θ := by
    have h0 : 0 < r' k θB := by
      rw [hkY]
      exact h.radius_pos Y θB hθB
    obtain ⟨δ₄, hδ₄, h1⟩ := Metric.continuous_iff.1 (h.continuous_radius' k) θB (r' k θB) h0
    refine ⟨δ₄, hδ₄, fun θ hθ => ?_⟩
    have h2 := h1 θ (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at h2
    linarith [h2.1]
  -- the three triangles, for every strand
  have key : ∀ b : Fin (m + 2), ∃ δ' : ℝ, 0 < δ' ∧ (b ≠ X → b ≠ Y →
      (∀ θ ∈ Icc θA θB, |θ - θB| < δ' → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        a₁ + a₂ + a₃ = 1 →
        ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * r' k θ) + a₂ * r Y θ + a₃ * 0 ∧
          z b θ = a₁ * ((1 - τ) * z X θ + τ * z' k θ) + a₂ * z Y θ + a₃ * q)) ∧
      (∀ θ ∈ Icc θA θB, |θ - θB| < δ' → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        a₁ + a₂ + a₃ = 1 →
        ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * r' k θ) + a₂ * r Y θ + a₃ * r' k θ ∧
          z b θ = a₁ * ((1 - τ) * z X θ + τ * z' k θ) + a₂ * z Y θ + a₃ * z' k θ)) ∧
      ∀ θ ∈ Icc θB θC, |θ - θB| < δ' → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ →
        a₁ + a₂ + a₃ = 1 →
        ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * ρ θ) + a₂ * ρ θ + a₃ * 0 ∧
          z b θ = a₁ * ((1 - τ) * z X θ + τ * ζ θ) + a₂ * ζ θ + a₃ * q)) := by
    intro b
    by_cases hb : b ≠ X ∧ b ≠ Y
    · obtain ⟨δ₁, hδ₁, h1⟩ := exists_pos_forall_notMem_triangle (α := θA) (β := θB) (θ₀ := θB)
        (r₁ := fun θ => (1 - τ) * r X θ + τ * r' k θ)
        (z₁ := fun θ => (1 - τ) * z X θ + τ * z' k θ) (r₂ := r Y) (z₂ := z Y)
        (r₃ := fun _ => 0) (z₃ := fun _ => q) (ρ := r b) (ζ := z b)
        ((continuousOn_const.mul (hcr X)).add (continuousOn_const.mul hck))
        ((continuousOn_const.mul (hcz X)).add (continuousOn_const.mul hck')) (hcr Y) (hcz Y)
        continuousOn_const continuousOn_const (hcr b) (hcz b)
        (fun a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum hcon => by
          rw [hkY, hkY'] at hcon
          exact hτ b hb.1 hb.2 a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum hcon)
      obtain ⟨δ₂, hδ₂, h2⟩ := exists_pos_forall_notMem_triangle (α := θA) (β := θB) (θ₀ := θB)
        (r₁ := fun θ => (1 - τ) * r X θ + τ * r' k θ)
        (z₁ := fun θ => (1 - τ) * z X θ + τ * z' k θ) (r₂ := r Y) (z₂ := z Y)
        (r₃ := r' k) (z₃ := z' k) (ρ := r b) (ζ := z b)
        ((continuousOn_const.mul (hcr X)).add (continuousOn_const.mul hck))
        ((continuousOn_const.mul (hcz X)).add (continuousOn_const.mul hck')) (hcr Y) (hcz Y)
        hck hck' (hcr b) (hcz b)
        (fun a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum hcon => by
          obtain ⟨h3, h4⟩ := hcon
          have h5 : 0 ≤ a₁ * (1 - τ) := mul_nonneg ha₁ (by linarith)
          have h6 : a₁ * (1 - τ) ≤ 1 := by nlinarith
          have h7 := h.tether_AB θB ⟨h.lt_AB.le, le_rfl⟩ b hb.1 (1 - a₁ * (1 - τ))
            (by linarith) (by linarith)
            (by
              rw [h3, hkY]
              have : a₃ = 1 - a₁ - a₂ := by linarith
              rw [this]
              ring)
            (by
              rw [h4, hkY']
              have : a₃ = 1 - a₁ - a₂ := by linarith
              rw [this]
              ring)
          exact hb.2 h7.1)
      obtain ⟨δ₃, hδ₃, h3⟩ := exists_pos_forall_notMem_triangle (α := θB) (β := θC) (θ₀ := θB)
        (r₁ := fun θ => (1 - τ) * r X θ + τ * ρ θ)
        (z₁ := fun θ => (1 - τ) * z X θ + τ * ζ θ) (r₂ := ρ) (z₂ := ζ)
        (r₃ := fun _ => 0) (z₃ := fun _ => q) (ρ := r b) (ζ := z b)
        ((continuousOn_const.mul (hcr' X)).add
          (continuousOn_const.mul h.continuousOn_base_radius))
        ((continuousOn_const.mul (hcz' X)).add
          (continuousOn_const.mul h.continuousOn_base_height)) h.continuousOn_base_radius
        h.continuousOn_base_height continuousOn_const continuousOn_const (hcr' b) (hcz' b)
        (fun a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum hcon => by
          rw [h.base_B.1, h.base_B.2] at hcon
          exact hτ b hb.1 hb.2 a₁ a₂ a₃ ha₁ ha₂ ha₃ hsum hcon)
      refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun _ _ => ⟨?_, ?_, ?_⟩⟩
      · exact fun θ hθ hd => h1 θ hθ (hd.trans_le (min_le_left _ _))
      · exact fun θ hθ hd =>
          h2 θ hθ (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      · exact fun θ hθ hd =>
          h3 θ hθ (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose δ' hδ' hkey using key
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_le_of_finite δ' hδ'
  have hAB := h.lt_AB
  have hBC := h.lt_BC
  set η : ℝ := min (min δ δ₀) (min δ₄ (min (θB - θA) (θC - θB))) / 2 with hη
  have hm : 0 < min (min δ δ₀) (min δ₄ (min (θB - θA) (θC - θB))) :=
    lt_min (lt_min hδ hδ₀) (lt_min hδ₄ (lt_min (by linarith) (by linarith)))
  have e1 : min (min δ δ₀) (min δ₄ (min (θB - θA) (θC - θB))) ≤ δ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have e2 : min (min δ δ₀) (min δ₄ (min (θB - θA) (θC - θB))) ≤ δ₀ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have e3 : min (min δ δ₀) (min δ₄ (min (θB - θA) (θC - θB))) ≤ δ₄ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have e4 : min (min δ δ₀) (min δ₄ (min (θB - θA) (θC - θB))) ≤ θB - θA :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : min (min δ δ₀) (min δ₄ (min (θB - θA) (θC - θB))) ≤ θC - θB :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη0 : 0 < η := by positivity
  have hclose : ∀ θ, θB - η ≤ θ → θ ≤ θB + η → ∀ b, |θ - θB| < δ' b := fun θ h1 h2 b => by
    rw [abs_lt]
    constructor <;> linarith [hδ₀le b]
  refine ⟨η, hη0, by linarith, by linarith, by linarith, fun θ hθ => ?_,
    fun θ hθ b hbX hbY => ?_, fun θ hθ b hbX hbY => ?_, fun θ hθ b hbX hbY => ?_⟩
  · refine hpos θ ?_
    rw [abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  · exact (hkey b hbX hbY).1 θ ⟨by linarith [hθ.1], hθ.2⟩
      (hclose θ hθ.1 (by linarith [hθ.2]) b)
  · exact (hkey b hbX hbY).2.1 θ ⟨by linarith [hθ.1], hθ.2⟩
      (hclose θ hθ.1 (by linarith [hθ.2]) b)
  · exact (hkey b hbX hbY).2.2 θ ⟨hθ.1, by linarith [hθ.2]⟩
      (hclose θ (by linarith [hθ.1]) hθ.2 b)

/-- **Pushing the strand `X` along its tether** changes the holonomy of the loop after the
stabilisation by a slot conjugation: a conjugation by a braid whose permutation matches the
slots of the points of the two loops at the angle `0`. -/
theorem exists_slotConj_beforeX (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {τ η : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hη : 0 < η) (hηA : θA < θB - η)
    {g : BraidGroup (m + 2)} (hg : Holonomy r z 0 (2 * Real.pi) g) :
    ∃ g₁, Holonomy (Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ))
      (Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ)) 0 (2 * Real.pi) g₁ ∧
      SlotConj r z (Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ))
        (Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ)) g g₁ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hXY : X ≠ Y := fun hc => h.map_ne k (h.map_eq.trans hc)
  have hBC := h.lt_BC.le
  have hθB : θB ∈ Icc 0 (2 * Real.pi) :=
    ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩
  obtain ⟨hkY, hkY'⟩ := h.after_B θB ⟨le_rfl, hθB.2⟩
  obtain ⟨hkb, hkb'⟩ := h.strand_eq_base
  -- at `θB` the strand `Y` is at the far end of the tether and nowhere else on it
  have hYB : ∀ c : ℝ, c < 1 → ¬(r Y θB = (1 - c) * r X θB + c * r Y θB ∧
      z Y θB = (1 - c) * z X θB + c * z Y θB) := by
    rintro c hc ⟨h1, h2⟩
    have h3 : (1 - c) * (r Y θB - r X θB) = 0 := by linarith
    have h4 : (1 - c) * (z Y θB - z X θB) = 0 := by linarith
    have hc' : (1 - c) ≠ 0 := by linarith
    rcases hg.ne_or_ne hθB hXY with h5 | h5
    · exact h5 (by linarith [(mul_eq_zero.1 h3).resolve_left hc'])
    · exact h5 (by linarith [(mul_eq_zero.1 h4).resolve_left hc'])
  refine Holonomy.exists_slotConj_of_move (X := X)
    (fun a => (h.continuous_radius a).continuousOn)
    (fun a => (h.continuous_height a).continuousOn) (fun a => ?_) (fun a => ?_) h.loop
    (fun a ha θ _ => ?_) ?_ ?_ (fun θ hθ b hb u hu hcon => ?_) hg
  · by_cases ha : a = X
    · rw [ha, Function.update_self]
      exact (continuous_beforeX (h.continuous_radius X) (h.continuous_radius' k)
        h.continuousOn_base_radius hBC η τ).continuousOn
    · rw [Function.update_of_ne ha]
      exact (h.continuous_radius a).continuousOn
  · by_cases ha : a = X
    · rw [ha, Function.update_self]
      exact (continuous_beforeX (h.continuous_height X) (h.continuous_height' k)
        h.continuousOn_base_height hBC η τ).continuousOn
    · rw [Function.update_of_ne ha]
      exact (h.continuous_height a).continuousOn
  · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    exact ⟨rfl, rfl⟩
  · have h0 : (0 : ℝ) ≤ θB - η := by linarith [h.pos_A]
    rw [Function.update_self, Function.update_self, beforeX_of_le hBC hθB.1,
      beforeX_of_le hBC hθB.1, beforeFrac_of_le hη h0]
    constructor <;> ring
  · rw [Function.update_self, Function.update_self,
      beforeX_of_ge hBC hkb h.base_C.1 h.lt_C.le, beforeX_of_ge hBC hkb' h.base_C.2 h.lt_C.le]
    exact ⟨rfl, rfl⟩
  · rw [Function.update_self, Function.update_self] at hcon
    have hc0 := beforeFrac_nonneg (θB := θB) (η := η) hτ0 hτ1.le θ
    have hc1 := beforeFrac_le_one (θB := θB) (η := η) hτ0 hτ1.le θ
    have huc0 : 0 ≤ u * beforeFrac θB η τ θ := mul_nonneg hu.1 hc0
    have huc1 : u * beforeFrac θB η τ θ ≤ 1 := by nlinarith [hu.1, hu.2]
    rcases le_total θ θB with hθB' | hθB'
    · rw [beforeX_of_le hBC hθB', beforeX_of_le hBC hθB'] at hcon
      by_cases hθa : θ ≤ θB - η
      · rw [beforeFrac_of_le hη hθa] at hcon
        rcases hg.ne_or_ne hθ hb with h1 | h1
        · exact h1 (by linarith [hcon.1])
        · exact h1 (by linarith [hcon.2])
      · obtain ⟨rfl, rfl⟩ := h.tether_AB θ ⟨by linarith, hθB'⟩ b hb
          (u * beforeFrac θB η τ θ) huc0 huc1 (by linarith [hcon.1]) (by linarith [hcon.2])
        have hlt : u * beforeFrac θ η τ θ < 1 := by
          have := beforeFrac_le (θB := θ) (θ := θ) hη hτ0 le_rfl
          nlinarith [hu.1, hu.2]
        refine hYB _ hlt ⟨?_, ?_⟩
        · have h1 := hcon.1
          rw [hkY] at h1
          linear_combination h1
        · have h2 := hcon.2
          rw [hkY'] at h2
          linear_combination h2
    · rcases le_total θ θC with hθC | hθC
      · rw [beforeX_of_mem hkb ⟨hθB', hθC⟩, beforeX_of_mem hkb' ⟨hθB', hθC⟩] at hcon
        obtain ⟨rfl, rfl⟩ := h.tether_BC θ ⟨hθB', hθC⟩ b hb
          (u * beforeFrac θB η τ θ) huc0 huc1 (by linarith [hcon.1]) (by linarith [hcon.2])
        have hlt : u * beforeFrac θ η τ θ < 1 := by
          have := beforeFrac_le (θB := θ) (θ := θ) hη hτ0 le_rfl
          nlinarith [hu.1, hu.2]
        refine hYB _ hlt ⟨?_, ?_⟩
        · have h1 := hcon.1
          rw [h.base_B.1] at h1
          linear_combination h1
        · have h2 := hcon.2
          rw [h.base_B.2] at h2
          linear_combination h2
      · rw [beforeX_of_ge hBC hkb h.base_C.1 hθC, beforeX_of_ge hBC hkb' h.base_C.2 hθC] at hcon
        rcases hg.ne_or_ne hθ hb with h1 | h1
        · exact h1 (by linarith [hcon.1])
        · exact h1 (by linarith [hcon.2])

/-- **Moving the strand `k` to the merged strand** changes the holonomy of the loop before the
stabilisation by a slot conjugation. -/
theorem exists_slotConj_beforeK (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {τ η : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hη : 0 < η) (hηA : θA < θB - η)
    (hT : ∀ θ ∈ Icc (θB - η) θB, ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ →
      0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * r' k θ) + a₂ * r Y θ + a₃ * r' k θ ∧
        z b θ = a₁ * ((1 - τ) * z X θ + τ * z' k θ) + a₂ * z Y θ + a₃ * z' k θ))
    {g' : BraidGroup (m + 1)} (hg' : Holonomy r' z' 0 (2 * Real.pi) g') :
    ∃ g₁, Holonomy (Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ))
      (Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ)) 0 (2 * Real.pi) g₁ ∧
      SlotConj r' z' (Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ))
        (Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ)) g' g₁ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hBC := h.lt_BC.le
  have hθB : θB ∈ Icc 0 (2 * Real.pi) :=
    ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩
  have ht₁ : θB - 2 * η / 3 < θB - η / 3 := by linarith
  have h0t₁ : (0 : ℝ) ≤ θB - 2 * η / 3 := by linarith [h.pos_A]
  refine Holonomy.exists_slotConj_of_move (X := k)
    (fun a => (h.continuous_radius' a).continuousOn)
    (fun a => (h.continuous_height' a).continuousOn) (fun a => ?_) (fun a => ?_) h.loop'
    (fun a ha θ _ => ?_) ?_ ?_ (fun θ hθ j hj u hu hcon => ?_) hg'
  · by_cases ha : a = k
    · rw [ha, Function.update_self]
      exact (continuous_beforeK (h.continuous_radius X) (h.continuous_radius' k)
        h.continuousOn_base_radius (h.continuous_radius Y) hBC η τ).continuousOn
    · rw [Function.update_of_ne ha]
      exact (h.continuous_radius' a).continuousOn
  · by_cases ha : a = k
    · rw [ha, Function.update_self]
      exact (continuous_beforeK (h.continuous_height X) (h.continuous_height' k)
        h.continuousOn_base_height (h.continuous_height Y) hBC η τ).continuousOn
    · rw [Function.update_of_ne ha]
      exact (h.continuous_height' a).continuousOn
  · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    exact ⟨rfl, rfl⟩
  · have h0 : (0 : ℝ) ≤ θB - η := by linarith [h.pos_A]
    obtain ⟨h1, h2⟩ := h.before_A 0 ⟨le_rfl, h.pos_A.le⟩
    rw [Function.update_self, Function.update_self, beforeK, beforeK, ramp_of_le ht₁.le h0t₁,
      beforeX_of_le hBC hθB.1, beforeX_of_le hBC hθB.1, beforeFrac_of_le hη h0, h1, h2]
    constructor <;> ring
  · obtain ⟨h1, h2⟩ := h.after_B _ ⟨hθB.2, le_rfl⟩
    have h3 : θB - η / 3 ≤ 2 * Real.pi := by linarith [hθB.2]
    rw [Function.update_self, Function.update_self, beforeK, beforeK, ramp_of_ge ht₁ h3, h1, h2]
    constructor <;> ring
  · rw [Function.update_self, Function.update_self] at hcon
    have hejX : e j ≠ X := fun hc => hj (h.injective (hc.trans h.map_eq.symm))
    obtain ⟨ho1, ho2⟩ := h.other j hj θ hθ
    rcases le_total θ (θB - 2 * η / 3) with hθ₁ | hθ₁
    · have hθB' : θ ≤ θB := by linarith
      rw [beforeK, beforeK, ramp_of_le ht₁.le hθ₁, beforeX_of_le hBC hθB',
        beforeX_of_le hBC hθB'] at hcon
      rcases le_total θ θA with hθA | hθA
      · obtain ⟨h1, h2⟩ := h.before_A θ ⟨hθ.1, hθA⟩
        rw [beforeFrac_of_le hη (by linarith), ← h1, ← h2] at hcon
        rcases hg'.ne_or_ne hθ hj with h3 | h3
        · exact h3 (by linarith [hcon.1])
        · exact h3 (by linarith [hcon.2])
      · have hc0 := beforeFrac_nonneg (θB := θB) (η := η) hτ0 hτ1.le θ
        have hc1 := beforeFrac_le_one (θB := θB) (η := η) hτ0 hτ1.le θ
        have h3 := h.tether_AB θ ⟨hθA, hθB'⟩ (e j) hejX (1 - u * (1 - beforeFrac θB η τ θ))
          (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
          (by rw [← ho1]; linarith [hcon.1]) (by rw [← ho2]; linarith [hcon.2])
        exact h.map_ne j h3.1
    · rcases le_total θ θB with hθB' | hθB'
      · have hw0 := ramp_nonneg (θB - 2 * η / 3) (θB - η / 3) θ
        have hw1 := ramp_le_one (θB - 2 * η / 3) (θB - η / 3) θ
        rw [beforeK, beforeK, beforeX_of_le hBC hθB', beforeX_of_le hBC hθB',
          beforeFrac_of_mem hη hθ₁ hθB'] at hcon
        refine hT θ ⟨by linarith, hθB'⟩ (e j) hejX (h.map_ne j)
          (u * (1 - ramp (θB - 2 * η / 3) (θB - η / 3) θ))
          (u * ramp (θB - 2 * η / 3) (θB - η / 3) θ) (1 - u)
          (mul_nonneg hu.1 (by linarith)) (mul_nonneg hu.1 hw0) (by linarith [hu.2])
          (by ring) ⟨?_, ?_⟩
        · rw [← ho1]
          linarith [hcon.1]
        · rw [← ho2]
          linarith [hcon.2]
      · obtain ⟨h1, h2⟩ := h.after_B θ ⟨hθB', hθ.2⟩
        rw [beforeK, beforeK, ramp_of_ge ht₁ (by linarith), ← h1, ← h2] at hcon
        rcases hg'.ne_or_ne hθ hj with h3 | h3
        · exact h3 (by linarith [hcon.1])
        · exact h3 (by linarith [hcon.2])

/-- Up to the angle `θB - 2η/3` the pushed strand `X` does not lie strictly between the axis
point and the strand `Y`. -/
theorem visible_Y_beforeX (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {τ η δ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hη : 0 < η) (hηδ : η ≤ δ) (hηA : θA < θB - η)
    (hray : ∀ θ, θB - δ ≤ θ → θA ≤ θ → θ ≤ θB → ∀ c, 0 ≤ c → c < 1 → ∀ s, 0 < s →
      r Y θ = s * ((1 - c) * r X θ + c * r' k θ) →
      z Y θ - q = s * ((1 - c) * z X θ + c * z' k θ - q) → False)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (θB - 2 * η / 3)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ¬(beforeX (r X) (r' k) ρ θB θC η τ θ = s * r Y θ ∧
      beforeX (z X) (z' k) ζ θB θC η τ θ - q = s * (z Y θ - q)) := by
  rintro ⟨h1, h2⟩
  have hXY : X ≠ Y := fun hc => h.map_ne k (h.map_eq.trans hc)
  have hθB : θ ≤ θB := by linarith [hθ.2]
  rw [beforeX_of_le h.lt_BC.le hθB] at h1 h2
  by_cases hθa : θ ≤ θB - η
  · rw [beforeFrac_of_le hη hθa] at h1 h2
    exact h.visible_Y θ ⟨hθ.1, hθB⟩ X hXY s hs0 hs1 (by linarith) (by linarith)
  · have hc0 := beforeFrac_nonneg (θB := θB) (η := η) hτ0 hτ1.le θ
    have hc1 : beforeFrac θB η τ θ < 1 := (beforeFrac_le hη hτ0 hθB).trans_lt hτ1
    refine hray θ (by linarith) (by linarith) hθB _ hc0 hc1 (1 / s) (by positivity) ?_ ?_
    · rw [h1]
      field_simp
    · have h3 : (1 - beforeFrac θB η τ θ) * z X θ + beforeFrac θB η τ θ * z' k θ - q =
          s * (z Y θ - q) := h2
      rw [h3]
      field_simp

/-- From the angle `θB - η/3` on no strand lies strictly between the axis point and the pushed
strand `X`. -/
theorem visible_beforeX (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {τ η δ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hη : 0 < η) (hηδ : η ≤ δ) (hηA : θA < θB - η)
    (hηC : θB + η < θC)
    (hT₂ : ∀ θ ∈ Icc (θB - η) θB, ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ →
      0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * r' k θ) + a₂ * r Y θ + a₃ * 0 ∧
        z b θ = a₁ * ((1 - τ) * z X θ + τ * z' k θ) + a₂ * z Y θ + a₃ * q))
    (hT₁ : ∀ θ ∈ Icc θB (θB + η), ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ →
      0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * ρ θ) + a₂ * ρ θ + a₃ * 0 ∧
        z b θ = a₁ * ((1 - τ) * z X θ + τ * ζ θ) + a₂ * ζ θ + a₃ * q))
    (hray : ∀ θ, θB - δ ≤ θ → θA ≤ θ → θ ≤ θB → ∀ c, 0 ≤ c → c < 1 → ∀ s, 0 < s →
      r Y θ = s * ((1 - c) * r X θ + c * r' k θ) →
      z Y θ - q = s * ((1 - c) * z X θ + c * z' k θ - q) → False)
    (hout : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC → ∀ u v, 0 ≤ u → 0 ≤ v → u + v ≤ 1 →
      r Y θ = u * r X θ + v * ρ θ → z Y θ - q = u * (z X θ - q) + v * (ζ θ - q) → False)
    {θ : ℝ} (hθ : θ ∈ Icc (θB - η / 3) (2 * Real.pi)) {x : Fin (m + 2)} (hx : x ≠ X) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ¬(r x θ = s * beforeX (r X) (r' k) ρ θB θC η τ θ ∧
      z x θ - q = s * (beforeX (z X) (z' k) ζ θB θC η τ θ - q)) := by
  rintro ⟨h1, h2⟩
  have hBC := h.lt_BC.le
  obtain ⟨hkb, hkb'⟩ := h.strand_eq_base
  rcases le_or_gt θ θB with hθB | hθB
  · -- the pushed strand is at the fraction `τ` of the tether towards `k`
    rw [beforeX_of_le hBC hθB, beforeFrac_of_mem hη (by linarith [hθ.1]) hθB] at h1 h2
    by_cases hxY : x = Y
    · rw [hxY] at h1 h2
      exact hray θ (by linarith [hθ.1]) (by linarith [hθ.1]) hθB τ hτ0 hτ1 s hs0 h1 h2
    · exact hT₂ θ ⟨by linarith [hθ.1], hθB⟩ x hx hxY s 0 (1 - s) hs0.le le_rfl (by linarith)
        (by ring) ⟨by linarith, by linarith⟩
  · rcases le_total θ (θB + η) with hθη | hθη
    · -- the pushed strand is on the tether towards the base curve
      have hθC : θ ≤ θC := by linarith
      have hc0 := le_beforeFrac (θB := θB) (η := η) (τ := τ) hη hτ1.le hθB.le
      have hc1 := beforeFrac_le_one (θB := θB) (η := η) hτ0 hτ1.le θ
      rw [beforeX_of_mem hkb ⟨hθB.le, hθC⟩] at h1
      rw [beforeX_of_mem hkb' ⟨hθB.le, hθC⟩] at h2
      by_cases hxY : x = Y
      · rw [hxY] at h1 h2
        refine hout θ hθB (by linarith) hθC (s * (1 - beforeFrac θB η τ θ))
          (s * beforeFrac θB η τ θ) (mul_nonneg hs0.le (by linarith))
          (mul_nonneg hs0.le (by linarith)) (by nlinarith) (by linarith) (by linarith)
      · have hτ' : 0 < 1 - τ := by linarith
        have hl : (1 - beforeFrac θB η τ θ) / (1 - τ) * (1 - τ) = 1 - beforeFrac θB η τ θ :=
          div_mul_cancel₀ _ hτ'.ne'
        have hl0 : 0 ≤ (1 - beforeFrac θB η τ θ) / (1 - τ) := div_nonneg (by linarith) hτ'.le
        have hl1 : (1 - beforeFrac θB η τ θ) / (1 - τ) ≤ 1 := by
          rw [div_le_one hτ']
          linarith
        refine hT₁ θ ⟨hθB.le, hθη⟩ x hx hxY (s * ((1 - beforeFrac θB η τ θ) / (1 - τ)))
          (s * (1 - (1 - beforeFrac θB η τ θ) / (1 - τ))) (1 - s) (mul_nonneg hs0.le hl0)
          (mul_nonneg hs0.le (by linarith)) (by linarith) (by ring) ⟨?_, ?_⟩
        · rw [h1]
          linear_combination (s * (ρ θ - r X θ)) * hl
        · have h3 : z x θ = q + s * ((1 - beforeFrac θB η τ θ) * z X θ +
              beforeFrac θB η τ θ * ζ θ - q) := by linarith
          rw [h3]
          linear_combination (s * (ζ θ - z X θ)) * hl
    · rcases le_total θ θC with hθC | hθC
      · -- the pushed strand is on the base curve
        rw [beforeX_of_mem hkb ⟨hθB.le, hθC⟩, beforeFrac_of_ge hη hθη] at h1
        rw [beforeX_of_mem hkb' ⟨hθB.le, hθC⟩, beforeFrac_of_ge hη hθη] at h2
        exact h.visible_base θ ⟨hθB.le, hθC⟩ x s hs0 hs1 (by linarith) (by linarith)
      · -- the pushed strand is the strand `X`
        rw [beforeX_of_ge hBC hkb h.base_C.1 hθC] at h1
        rw [beforeX_of_ge hBC hkb' h.base_C.2 hθC] at h2
        exact h.visible_X θ ⟨hθC, hθ.2⟩ x hx s hs0 hs1 h1 h2

/-- After the push, the two loops are in the position of the visibility form of a
stabilisation, over the window from `θB - 2η/3` to `θB - η/3`: if the points of the loop after
the stabilisation carry labels, with the same label on `X` and `Y`, the labelled braids of the
two reshaped loops differ by one stabilisation, the loop before the stabilisation being
labelled through `e`. -/
theorem lStabEquiv_beforeX_beforeK (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ)
    {τ η δ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hη : 0 < η) (hηδ : η ≤ δ) (hηA : θA < θB - η)
    (hηC : θB + η < θC) (hpos : ∀ θ ∈ Icc (θB - η) θB, 0 < r' k θ)
    (hT₂ : ∀ θ ∈ Icc (θB - η) θB, ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ →
      0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * r' k θ) + a₂ * r Y θ + a₃ * 0 ∧
        z b θ = a₁ * ((1 - τ) * z X θ + τ * z' k θ) + a₂ * z Y θ + a₃ * q))
    (hT₁ : ∀ θ ∈ Icc θB (θB + η), ∀ b, b ≠ X → b ≠ Y → ∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ →
      0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      ¬(r b θ = a₁ * ((1 - τ) * r X θ + τ * ρ θ) + a₂ * ρ θ + a₃ * 0 ∧
        z b θ = a₁ * ((1 - τ) * z X θ + τ * ζ θ) + a₂ * ζ θ + a₃ * q))
    (hray : ∀ θ, θB - δ ≤ θ → θA ≤ θ → θ ≤ θB → ∀ c, 0 ≤ c → c < 1 → ∀ s, 0 < s →
      r Y θ = s * ((1 - c) * r X θ + c * r' k θ) →
      z Y θ - q = s * ((1 - c) * z X θ + c * z' k θ - q) → False)
    (hout : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC → ∀ u v, 0 ≤ u → 0 ≤ v → u + v ≤ 1 →
      r Y θ = u * r X θ + v * ρ θ → z Y θ - q = u * (z X θ - q) + v * (ζ θ - q) → False)
    {g₁ : BraidGroup (m + 2)} {g₁' : BraidGroup (m + 1)}
    (hg₁ : Holonomy (Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ))
      (Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ)) 0 (2 * Real.pi) g₁)
    (hg₁' : Holonomy (Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ))
      (Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ)) 0 (2 * Real.pi) g₁')
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L X = L Y) :
    LStabEquiv
      (lbraid (Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ))
        (Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ)) 0 g₁ L)
      (lbraid (Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ))
        (Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ)) 0 g₁' (L ∘ e)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hXY : X ≠ Y := fun hc => h.map_ne k (h.map_eq.trans hc)
  have hBC := h.lt_BC.le
  have hθB : θB ∈ Icc 0 (2 * Real.pi) :=
    ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩
  obtain ⟨hkb, hkb'⟩ := h.strand_eq_base
  have ht₁ : θB - 2 * η / 3 < θB - η / 3 := by linarith
  have h0a : (0 : ℝ) ≤ θB - η := by linarith [h.pos_A]
  have hA := h.pos_A
  -- the values of the two new loops
  have hXr : ∀ θ, Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ) X θ =
      beforeX (r X) (r' k) ρ θB θC η τ θ := fun θ => by rw [Function.update_self]
  have hXz : ∀ θ, Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ) X θ =
      beforeX (z X) (z' k) ζ θB θC η τ θ := fun θ => by rw [Function.update_self]
  have hor : ∀ a, a ≠ X → ∀ θ,
      Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ) a θ = r a θ := fun a ha θ => by
    rw [Function.update_of_ne ha]
  have hoz : ∀ a, a ≠ X → ∀ θ,
      Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ) a θ = z a θ := fun a ha θ => by
    rw [Function.update_of_ne ha]
  have hKr : ∀ θ, Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ) k θ =
      beforeK (r X) (r' k) ρ (r Y) θB θC η τ θ := fun θ => by rw [Function.update_self]
  have hKz : ∀ θ, Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ) k θ =
      beforeK (z X) (z' k) ζ (z Y) θB θC η τ θ := fun θ => by rw [Function.update_self]
  have hor' : ∀ j, j ≠ k → ∀ θ,
      Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ) j θ = r' j θ :=
    fun j hj θ => by rw [Function.update_of_ne hj]
  have hoz' : ∀ j, j ≠ k → ∀ θ,
      Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ) j θ = z' j θ :=
    fun j hj θ => by rw [Function.update_of_ne hj]
  -- the ends of the new strands
  have hX0 : beforeX (r X) (r' k) ρ θB θC η τ 0 = r X 0 ∧
      beforeX (z X) (z' k) ζ θB θC η τ 0 = z X 0 := by
    rw [beforeX_of_le hBC hθB.1, beforeX_of_le hBC hθB.1, beforeFrac_of_le hη h0a]
    constructor <;> ring
  have hX1 : beforeX (r X) (r' k) ρ θB θC η τ (2 * Real.pi) = r X (2 * Real.pi) ∧
      beforeX (z X) (z' k) ζ θB θC η τ (2 * Real.pi) = z X (2 * Real.pi) :=
    ⟨beforeX_of_ge hBC hkb h.base_C.1 h.lt_C.le _ _,
      beforeX_of_ge hBC hkb' h.base_C.2 h.lt_C.le _ _⟩
  have hK0 : beforeK (r X) (r' k) ρ (r Y) θB θC η τ 0 = r' k 0 ∧
      beforeK (z X) (z' k) ζ (z Y) θB θC η τ 0 = z' k 0 := by
    obtain ⟨h1, h2⟩ := h.before_A 0 ⟨le_rfl, h.pos_A.le⟩
    rw [beforeK, beforeK, ramp_of_le ht₁.le (by linarith), hX0.1, hX0.2, h1, h2]
    constructor <;> ring
  have hK1 : beforeK (r X) (r' k) ρ (r Y) θB θC η τ (2 * Real.pi) = r' k (2 * Real.pi) ∧
      beforeK (z X) (z' k) ζ (z Y) θB θC η τ (2 * Real.pi) = z' k (2 * Real.pi) := by
    obtain ⟨h1, h2⟩ := h.after_B _ ⟨hθB.2, le_rfl⟩
    rw [beforeK, beforeK, ramp_of_ge ht₁ (by linarith [hθB.2]), h1, h2]
    constructor <;> ring
  -- on the window the pushed strand is at the fraction `τ` of the tether
  have hwin : ∀ θ, θB - 2 * η / 3 ≤ θ → θ ≤ θB →
      beforeX (r X) (r' k) ρ θB θC η τ θ = (1 - τ) * r X θ + τ * r' k θ ∧
      beforeX (z X) (z' k) ζ θB θC η τ θ = (1 - τ) * z X θ + τ * z' k θ := fun θ h1 h2 => by
    rw [beforeX_of_le hBC h2, beforeX_of_le hBC h2, beforeFrac_of_mem hη h1 h2]
    exact ⟨rfl, rfl⟩
  have hwinpos : ∀ θ ∈ Icc 0 (2 * Real.pi), θB - 2 * η / 3 ≤ θ → θ ≤ θB →
      0 < (1 - τ) * r X θ + τ * r' k θ := fun θ hθ h1 h2 =>
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) (h.radius_pos X θ hθ))
      (mul_nonneg hτ0 (hpos θ ⟨by linarith, h2⟩).le)
  refine (Holonomy.lStabEquiv_of_visible (A := X) (B := Y) (k₀ := k) (e := e) (q := q)
    (t₁ := θB - 2 * η / 3) (t₂ := θB - η / 3) (fun a => ?_) (fun a => ?_) (fun j => ?_)
    (fun j => ?_) (fun a θ hθ => ?_) (fun a => ?_) (fun j => ?_) ?_ hXY (by linarith) ht₁
    (by linarith [hθB.2]) (fun θ hθ x hx s hs hcon => ?_) (fun θ hθ x hx s hs hcon => ?_)
    (fun θ hθ heq => ?_) h.injective h.map_ne h.map_eq (fun j hj θ hθ => ?_) (fun θ hθ => ?_)
    (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ x hxX hxY a b c ha hb hc habc hcon => ?_)
    hg₁ hg₁' L hL).1
  · by_cases ha : a = X
    · rw [ha, Function.update_self]
      exact (continuous_beforeX (h.continuous_radius X) (h.continuous_radius' k)
        h.continuousOn_base_radius hBC η τ).continuousOn
    · rw [Function.update_of_ne ha]
      exact (h.continuous_radius a).continuousOn
  · by_cases ha : a = X
    · rw [ha, Function.update_self]
      exact (continuous_beforeX (h.continuous_height X) (h.continuous_height' k)
        h.continuousOn_base_height hBC η τ).continuousOn
    · rw [Function.update_of_ne ha]
      exact (h.continuous_height a).continuousOn
  · by_cases hj : j = k
    · rw [hj, Function.update_self]
      exact (continuous_beforeK (h.continuous_radius X) (h.continuous_radius' k)
        h.continuousOn_base_radius (h.continuous_radius Y) hBC η τ).continuousOn
    · rw [Function.update_of_ne hj]
      exact (h.continuous_radius' j).continuousOn
  · by_cases hj : j = k
    · rw [hj, Function.update_self]
      exact (continuous_beforeK (h.continuous_height X) (h.continuous_height' k)
        h.continuousOn_base_height (h.continuous_height Y) hBC η τ).continuousOn
    · rw [Function.update_of_ne hj]
      exact (h.continuous_height' j).continuousOn
  · -- the radii of the new loop are positive
    by_cases ha : a = X
    · rw [ha, hXr]
      have hc0 := beforeFrac_nonneg (θB := θB) (η := η) hτ0 hτ1.le θ
      have hc1 := beforeFrac_le_one (θB := θB) (η := η) hτ0 hτ1.le θ
      have hX := h.radius_pos X θ hθ
      have hconv : ∀ y : ℝ, 0 < y →
          0 < (1 - beforeFrac θB η τ θ) * r X θ + beforeFrac θB η τ θ * y := fun y hy => by
        rcases hc0.eq_or_lt with h0 | h0
        · rw [← h0]
          linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hX.le) (mul_pos h0 hy)
      rcases le_total θ θB with hθB' | hθB'
      · rw [beforeX_of_le hBC hθB']
        by_cases hθa : θ ≤ θB - η
        · rw [beforeFrac_of_le hη hθa]
          linarith
        · exact hconv _ (hpos θ ⟨by linarith, hθB'⟩)
      · rcases le_total θ θC with hθC | hθC
        · rw [beforeX_of_mem hkb ⟨hθB', hθC⟩]
          exact hconv _ (h.base_pos θ ⟨hθB', hθC⟩)
        · rw [beforeX_of_ge hBC hkb h.base_C.1 hθC]
          exact hX
    · rw [hor a ha]
      exact h.radius_pos a θ hθ
  · -- the new loop closes up
    obtain ⟨b, hb1, hb2⟩ := h.loop a
    refine ⟨b, ?_, ?_⟩
    · have e1 : Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ) a (2 * Real.pi) =
          r a (2 * Real.pi) := by
        by_cases ha : a = X
        · rw [ha, hXr, hX1.1]
        · rw [hor a ha]
      have e2 : Function.update r X (beforeX (r X) (r' k) ρ θB θC η τ) b 0 = r b 0 := by
        by_cases hb : b = X
        · rw [hb, hXr, hX0.1]
        · rw [hor b hb]
      rw [e1, e2, hb1]
    · have e1 : Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ) a (2 * Real.pi) =
          z a (2 * Real.pi) := by
        by_cases ha : a = X
        · rw [ha, hXz, hX1.2]
        · rw [hoz a ha]
      have e2 : Function.update z X (beforeX (z X) (z' k) ζ θB θC η τ) b 0 = z b 0 := by
        by_cases hb : b = X
        · rw [hb, hXz, hX0.2]
        · rw [hoz b hb]
      rw [e1, e2, hb2]
  · obtain ⟨i, hi1, hi2⟩ := h.loop' j
    refine ⟨i, ?_, ?_⟩
    · have e1 : Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ) j
          (2 * Real.pi) = r' j (2 * Real.pi) := by
        by_cases hj : j = k
        · rw [hj, hKr, hK1.1]
        · rw [hor' j hj]
      have e2 : Function.update r' k (beforeK (r X) (r' k) ρ (r Y) θB θC η τ) i 0 =
          r' i 0 := by
        by_cases hi : i = k
        · rw [hi, hKr, hK0.1]
        · rw [hor' i hi]
      rw [e1, e2, hi1]
    · have e1 : Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ) j
          (2 * Real.pi) = z' j (2 * Real.pi) := by
        by_cases hj : j = k
        · rw [hj, hKz, hK1.2]
        · rw [hoz' j hj]
      have e2 : Function.update z' k (beforeK (z X) (z' k) ζ (z Y) θB θC η τ) i 0 =
          z' i 0 := by
        by_cases hi : i = k
        · rw [hi, hKz, hK0.2]
        · rw [hoz' i hi]
      rw [e1, e2, hi2]
  · rw [hXr, hXz, hor Y hXY.symm, hoz Y hXY.symm, hX1.1, hX1.2]
    exact h.loop_finger
  · -- up to the window nothing hides `Y`
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2, hθB.2]⟩
    rcases hs.2.eq_or_lt with hs1 | hs1
    · rw [hs1, one_mul, one_mul] at hcon
      rcases hg₁.ne_or_ne hθ' hx with h1 | h1
      · exact h1 hcon.1
      · exact h1 (by linarith [hcon.2])
    · rw [hor Y hXY.symm, hoz Y hXY.symm] at hcon
      by_cases hxX : x = X
      · rw [hxX, hXr, hXz] at hcon
        exact h.visible_Y_beforeX hτ0 hτ1 hη hηδ hηA hray hθ hs.1 hs1 hcon
      · rw [hor x hxX, hoz x hxX] at hcon
        exact h.visible_Y θ ⟨hθ.1, by linarith [hθ.2]⟩ x hx s hs.1 hs1 hcon.1 hcon.2
  · -- from the window on nothing hides the pushed `X`
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
    rcases hs.2.eq_or_lt with hs1 | hs1
    · rw [hs1, one_mul, one_mul] at hcon
      rcases hg₁.ne_or_ne hθ' hx with h1 | h1
      · exact h1 hcon.1
      · exact h1 (by linarith [hcon.2])
    · rw [hXr, hXz, hor x hx, hoz x hx] at hcon
      exact h.visible_beforeX hτ0 hτ1 hη hηδ hηA hηC hT₂ hT₁ hray hout hθ hx hs.1 hs1 hcon
  · -- on the window the pushed `X` and `Y` are not on one ray from the axis point
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2, hθB.2]⟩
    have hθB' : θ ≤ θB := by linarith [hθ.2]
    obtain ⟨e1, e2⟩ := hwin θ hθ.1 hθB'
    have hp := hwinpos θ hθ' hθ.1 hθB'
    rw [hXr, hXz, hor Y hXY.symm, hoz Y hXY.symm, e1, e2] at heq
    refine hray θ (by linarith [hθ.1]) (by linarith [hθ.1]) hθB' τ hτ0 hτ1
      (r Y θ / ((1 - τ) * r X θ + τ * r' k θ)) (div_pos (h.radius_pos Y θ hθ') hp) ?_ ?_
    · rw [div_mul_cancel₀ _ hp.ne']
    · rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
      linarith
  · -- the other strands
    have hejX : e j ≠ X := fun hc => hj (h.injective (hc.trans h.map_eq.symm))
    rw [hor' j hj, hoz' j hj, hor _ hejX, hoz _ hejX]
    exact h.other j hj θ hθ
  · rw [hKr, hKz, hXr, hXz, beforeK, beforeK, ramp_of_le ht₁.le hθ.2]
    constructor <;> ring
  · rw [hKr, hKz, hor Y hXY.symm, hoz Y hXY.symm, beforeK, beforeK, ramp_of_ge ht₁ hθ.1]
    constructor <;> ring
  · refine ⟨1 - ramp (θB - 2 * η / 3) (θB - η / 3) θ, ramp (θB - 2 * η / 3) (θB - η / 3) θ, 0,
      by linarith [ramp_le_one (θB - 2 * η / 3) (θB - η / 3) θ], ramp_nonneg _ _ _, le_rfl,
      by ring, ?_, ?_⟩
    · rw [hKr, hXr, hor Y hXY.symm, beforeK]
    · rw [hKz, hXz, hoz Y hXY.symm, beforeK]
      ring
  · -- the triangle of the window contains no other strand
    have hθB' : θ ≤ θB := by linarith [hθ.2]
    obtain ⟨e1, e2⟩ := hwin θ hθ.1 hθB'
    rw [hXr, hXz, hor Y hXY.symm, hoz Y hXY.symm, hor x hxX, hoz x hxX, e1, e2] at hcon
    exact hT₂ θ ⟨by linarith [hθ.1], hθB'⟩ x hxX hxY a b c ha hb hc habc
      ⟨by linarith [hcon.1], hcon.2⟩

/-- **The stabilisation seen in a window before the junction, with labels.** Suppose that, for
the angles shortly before `θB`, no point of the tether except its far end lies on the ray from
the axis point through the strand `Y`, and that, for the angles shortly after `θB`, the strand
`Y` is outside the triangle spanned by the axis point, the strand `X` and the base curve. If the
points of the loop after the stabilisation carry labels, with the same label on `X` and `Y`,
then the labelled braids of the loops after and before the stabilisation are labelled Markov
equivalent, the loop before the stabilisation being labelled through `e`. -/
theorem lStabEquiv_of_before (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {δ : ℝ}
    (hδ : 0 < δ)
    (hray : ∀ θ, θB - δ ≤ θ → θA ≤ θ → θ ≤ θB → ∀ c, 0 ≤ c → c < 1 → ∀ s, 0 < s →
      r Y θ = s * ((1 - c) * r X θ + c * r' k θ) →
      z Y θ - q = s * ((1 - c) * z X θ + c * z' k θ - q) → False)
    (hout : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC → ∀ u v, 0 ≤ u → 0 ≤ v → u + v ≤ 1 →
      r Y θ = u * r X θ + v * ρ θ → z Y θ - q = u * (z X θ - q) + v * (ζ θ - q) → False)
    {g : BraidGroup (m + 2)} {g' : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hg' : Holonomy r' z' 0 (2 * Real.pi) g')
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L X = L Y) :
    LStabEquiv (lbraid r z 0 g L) (lbraid r' z' 0 g' (L ∘ e)) := by
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := h.exists_frac hg
  obtain ⟨η, hη, hηδ, hηA, hηC, hpos, hT₂, hT₃, hT₁⟩ := h.exists_window hτ0 hτ1 hδ hτ
  obtain ⟨g₁, hg₁, hc₁⟩ := h.exists_slotConj_beforeX hτ0 hτ1 hη hηA hg
  obtain ⟨g₁', hg₁', hc₁'⟩ := h.exists_slotConj_beforeK hτ0 hτ1 hη hηA hT₃ hg'
  have hM := h.lStabEquiv_beforeX_beforeK hτ0 hτ1 hη hηδ hηA hηC hpos hT₂ hT₁ hray hout hg₁
    hg₁' L hL
  exact ((hc₁.lConjEquiv L).trans_lStabEquiv hM).trans_lConjEquiv (hc₁'.symm.lConjEquiv (L ∘ e))

end FingerSlices

end Braid

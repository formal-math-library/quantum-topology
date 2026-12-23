/-
The bent rounded closure and its levels where it is sheared.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Bend
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Raw
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedGraphs

/-!
# Bent closures

Bent, a rounded closure is sheared below the band and high above it: the place along the axis is
that along the braid, scaled, times one plus the height.  So its levels move as its velocity says,
and turn simply at the upper corners only.

## Main definitions

* `FloerLinks.Sweep.IsBentClosure`: the bent closure.
* `FloerLinks.Sweep.shearedLevel`: the levels where it is sheared.

## Main results

* `FloerLinks.Sweep.IsBentClosure.apply_low`, `FloerLinks.Sweep.IsBentClosure.apply_high`,
  `FloerLinks.Sweep.IsBentClosure.apply_side`: its points.
* `FloerLinks.Sweep.IsRoundedClosure.deriv_level_cases`: the sign of the speed of a level.
* `FloerLinks.Sweep.IsTopTurn.existsUnique_turn`: the levels turn once at a corner.
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot Set
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n r : ℕ} (w : List (Fin (r - 1) × Bool))

/-- The middle of the outermost gap across the braid. -/
def gapMiddle (r : ℕ) : ℝ := 2 * r - 1 / 2

/-- The bend of the drawn closure of the word. -/
def closureBend (s δ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  bend w.length (halfLength w) (gapMiddle r) s δ

/-- The height of a point before bending. -/
def bentHeight (K : Link (𝓡 3) Space n) (s : ℝ) (j : Fin n) (θ : ℝ) : ℝ :=
  s * (K j θ 0 - gapMiddle r)

/-- `M` is the rounded closure `K` bent, with heights scaled, for small parameters. -/
structure IsBentClosure (K M : Link (𝓡 3) Space n) (s δ : ℝ) : Prop where
  /-- The squeeze is positive. -/
  scale_pos : 0 < s
  /-- It is strong. -/
  scale_small : 64 * r * halfLength w * s < 1
  /-- The band is positive. -/
  band_pos : 0 < δ
  /-- It is thin. -/
  band_small : 16 * δ ≤ s
  /-- The bend is injective. -/
  bend_injective : Function.Injective (closureBend w s δ)
  /-- The points. -/
  value : ∀ j θ, M j θ =
    !₂[(closureBend w s δ (planeProj (K j θ))).1, (closureBend w s δ (planeProj (K j θ))).2,
      s * K j θ 2]

/-- The level for the slope `κ` where the bend shears and shifts the height by `C`. -/
def shearedLevel (K : Link (𝓡 3) Space n) (s C κ : ℝ) (j : Fin n) (θ : ℝ) : ℝ :=
  alongBraid w K j θ / halfLength w * (1 + (bentHeight (r := r) K s j θ + C)) -
    κ * (bentHeight (r := r) K s j θ + C)

variable {w} {K M : Link (𝓡 3) Space n} {s δ C κ : ℝ} {j : Fin n} {θ : ℝ}
  {p₀ : Fin r} {c₀ : Fin n} {turnOf : Bool → Fin r → Fin n × ℝ × ℝ} {T : Fin 6 → ℝ}

theorem IsRoundedClosure.one_le_r (_h : IsRoundedClosure w K p₀ c₀ turnOf T) : (1 : ℝ) ≤ r := by
  have := p₀.isLt
  exact_mod_cast (by omega : 1 ≤ r)

theorem IsRoundedClosure.le_halfLength (_h : IsRoundedClosure w K p₀ c₀ turnOf T) :
    (r : ℝ) ≤ halfLength w := by
  rw [halfLength]
  linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]

theorem IsRoundedClosure.halfLength_pos (h : IsRoundedClosure w K p₀ c₀ turnOf T) :
    0 < halfLength w := lt_of_lt_of_le zero_lt_one (h.one_le_r.trans h.le_halfLength)

namespace IsBentClosure

variable (hb : IsBentClosure w K M s δ) (h : IsRoundedClosure w K p₀ c₀ turnOf T)
include hb h

theorem scale_le : 64 * r * (r : ℝ) * s < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.le_halfLength (by positivity)) hb.scale_pos.le) hb.scale_small

theorem scale_lt_one : s < 1 / 64 := by
  have h₁ := h.one_le_r
  nlinarith [hb.scale_le h, hb.scale_pos, mul_le_mul h₁ h₁ zero_le_one (by linarith)]

/-- The heights before bending are small. -/
theorem height_mem (j : Fin n) (θ : ℝ) :
    -(2 * r * s) ≤ bentHeight (r := r) K s j θ ∧ bentHeight (r := r) K s j θ ≤ s / 2 := by
  obtain ⟨h₀, h₁⟩ := h.across_mem j θ
  rw [bentHeight, gapMiddle]
  constructor <;> nlinarith [hb.scale_pos]

theorem neg_quarter_le : -(1 / 4) ≤ bentHeight (r := r) K s j θ := by
  have h₁ := h.one_le_r
  nlinarith [(hb.height_mem h j θ).1, hb.scale_le h, hb.scale_pos,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hb.scale_pos.le)]

/-- The low part is sheared. -/
theorem apply_low (hx : K j θ 0 ≤ 2 * r - 5 / 8) :
    M j θ 0 = alongBraid w K j θ / halfLength w * (1 + bentHeight (r := r) K s j θ) ∧
      M j θ 1 = bentHeight (r := r) K s j θ ∧ M j θ 2 = s * K j θ 2 := by
  have hA := h.halfLength_pos
  have hin : |1 / (2 * halfLength w) * (-(planeProj (K j θ)).2 - w.length)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * halfLength w))]
    refine (mul_le_mul_of_nonneg_left (h.along_le j θ) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hneg : s * ((planeProj (K j θ)).1 - gapMiddle r) ≤ -(2 * δ) := by
    show s * (K j θ 0 - gapMiddle r) ≤ _
    rw [gapMiddle]
    have h₁ : s * (K j θ 0 - (2 * r - 1 / 2)) ≤ s * (-(1 / 8)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.scale_pos.le
    linarith [hb.band_small, hb.band_pos]
  have hδ : δ ≤ 1 / 8 := by linarith [hb.band_small, hb.scale_lt_one h]
  have e := bend_low (ℓ := (w.length : ℝ)) (A := halfLength w) (b := gapMiddle r)
    (p := planeProj (K j θ)) hb.scale_pos hb.band_pos hδ (hb.neg_quarter_le h (j := j) (θ := θ))
      hneg hin
  rw [hb.value, closureBend, e]
  refine ⟨?_, rfl, rfl⟩
  show 2 * (1 / (2 * halfLength w) * alongBraid w K j θ) * _ = _
  simp only [bentHeight, planeProj]
  ring

/-- The high part is sheared, higher. -/
theorem apply_high (hx : 2 * r - 1 / 4 ≤ K j θ 0) :
    M j θ 0 = alongBraid w K j θ / halfLength w *
        (1 + (bentHeight (r := r) K s j θ + (4 - s / 2))) ∧
      M j θ 1 = bentHeight (r := r) K s j θ + (4 - s / 2) ∧ M j θ 2 = s * K j θ 2 := by
  have hA := h.halfLength_pos
  have hhigh : s / 4 ≤ s * ((planeProj (K j θ)).1 - gapMiddle r) := by
    show s / 4 ≤ s * (K j θ 0 - gapMiddle r)
    rw [gapMiddle]
    nlinarith [hb.scale_pos]
  have e := bend_high (ℓ := (w.length : ℝ)) (A := halfLength w) (b := gapMiddle r) (δ := δ)
    hb.scale_pos (by linarith [hb.scale_lt_one h]) hhigh
  rw [hb.value, closureBend, e]
  refine ⟨?_, rfl, rfl⟩
  show 2 * (1 / (2 * halfLength w) * alongBraid w K j θ) * _ = _
  simp only [bentHeight, planeProj]
  ring

/-- The sides follow the profile. -/
theorem apply_side {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (ha : alongBraid w K j θ = τ * halfLength w) :
    M j θ 0 = τ * (1 + riseMap s (bentHeight (r := r) K s j θ)) ∧
      M j θ 1 = pressProfile δ (riseMap s (bentHeight (r := r) K s j θ)) ∧
      M j θ 2 = s * K j θ 2 := by
  have hlow : -(1 / 4) ≤ riseMap s (s * ((planeProj (K j θ)).1 - gapMiddle r)) := by
    show -(1 / 4) ≤ riseMap s (bentHeight (r := r) K s j θ)
    have h₁ := hb.neg_quarter_le h (j := j) (θ := θ)
    rcases le_total (bentHeight (r := r) K s j θ) (s / 8) with h₂ | h₂
    · rwa [riseMap_of_le hb.scale_pos h₂]
    · refine le_trans ?_
        ((strictMono_riseMap hb.scale_pos (by linarith [hb.scale_lt_one h])).monotone h₂)
      rw [riseMap_of_le hb.scale_pos le_rfl]
      linarith [hb.scale_pos]
  have e := bend_side (δ := δ) (b := gapMiddle r) h.halfLength_pos.ne' hτ
    (p := planeProj (K j θ)) (ℓ := (w.length : ℝ)) ha hlow
  rw [hb.value, closureBend, e]
  exact ⟨rfl, rfl, rfl⟩

end IsBentClosure

/-- The coordinates of a component are smooth. -/
theorem contDiff_coord (K : Link (𝓡 3) Space n) (j : Fin n) (k : Fin 3) :
    ContDiff ℝ ∞ fun t => K j t k :=
  contDiff_euclidean.1 (K.contDiff j) k

/-- The place along the braid is smooth. -/
theorem contDiff_alongBraid (K : Link (𝓡 3) Space n) (j : Fin n) :
    ContDiff ℝ ∞ (alongBraid w K j) :=
  (contDiff_coord K j 1).neg.sub contDiff_const

/-- The speed of a level. -/
theorem deriv_shearedLevel (θ : ℝ) :
    deriv (shearedLevel w K s C κ j) θ =
      deriv (alongBraid w K j) θ / halfLength w * (1 + (bentHeight (r := r) K s j θ + C)) +
        (alongBraid w K j θ / halfLength w - κ) * (s * deriv (fun t => K j t 0) θ) := by
  have hu := ((contDiff_alongBraid (w := w) K j).differentiable (by simp) θ).hasDerivAt
  have hx := ((contDiff_coord K j 0).differentiable (by simp) θ).hasDerivAt
  have hY : HasDerivAt (fun t => bentHeight (r := r) K s j t + C)
      (s * deriv (fun t => K j t 0) θ) θ := ((hx.sub_const _).const_mul s).add_const C
  have h : HasDerivAt (shearedLevel w K s C κ j) _ θ :=
    ((hu.div_const (halfLength w)).mul (hY.const_add 1)).sub (hY.const_mul κ)
  rw [h.deriv]
  ring

/-- The change of the speed of a level. -/
theorem deriv_deriv_shearedLevel (θ : ℝ) :
    deriv (deriv (shearedLevel w K s C κ j)) θ =
      deriv (deriv (alongBraid w K j)) θ / halfLength w *
          (1 + (bentHeight (r := r) K s j θ + C)) +
        2 * (deriv (alongBraid w K j) θ / halfLength w * (s * deriv (fun t => K j t 0) θ)) +
        (alongBraid w K j θ / halfLength w - κ) *
          (s * deriv (deriv fun t => K j t 0) θ) := by
  have hu := ((contDiff_alongBraid (w := w) K j).differentiable (by simp) θ).hasDerivAt
  have hx := ((contDiff_coord K j 0).differentiable (by simp) θ).hasDerivAt
  have hu' := (((contDiff_infty_iff_deriv.1 (contDiff_alongBraid (w := w) K j)).2).differentiable
    (by simp) θ).hasDerivAt
  have hx' := (((contDiff_infty_iff_deriv.1 (contDiff_coord K j 0)).2).differentiable
    (by simp) θ).hasDerivAt
  have hY : HasDerivAt (fun t => bentHeight (r := r) K s j t + C)
      (s * deriv (fun t => K j t 0) θ) θ := ((hx.sub_const _).const_mul s).add_const C
  rw [show deriv (shearedLevel w K s C κ j) = _ from funext deriv_shearedLevel]
  have h : HasDerivAt (fun t => deriv (alongBraid w K j) t / halfLength w *
      (1 + (bentHeight (r := r) K s j t + C)) +
      (alongBraid w K j t / halfLength w - κ) * (s * deriv (fun t => K j t 0) t)) _ θ :=
    ((hu'.div_const (halfLength w)).mul (hY.const_add 1)).add
      (((hu.div_const (halfLength w)).sub_const κ).mul (hx'.const_mul s))
  rw [h.deriv]
  ring

/-- **The sign of the speed of a level** outside the turns. -/
theorem IsRoundedClosure.deriv_level_cases (h : IsRoundedClosure w K p₀ c₀ turnOf T)
    (hs : 0 < s) (hsA : 4 * halfLength w * s < 1) (hκ : 2 * halfLength w * |κ| < 1)
    (hY : -(1 / 4) ≤ bentHeight (r := r) K s j θ + C) :
    0 < deriv (shearedLevel w K s C κ j) θ ∨
      (r : ℝ) ≤ K j θ 0 ∧ deriv (shearedLevel w K s C κ j) θ < 0 ∨
      ∃ right p, (turnOf right p).1 = j ∧ ∃ z : ℤ,
        θ + z * (2 * Real.pi) ∈ Icc (turnOf right p).2.1 (turnOf right p).2.2 := by
  have hA := h.halfLength_pos
  set A := halfLength w
  rw [deriv_shearedLevel]
  set du := deriv (alongBraid w K j) θ
  set dx := deriv (fun t => K j t 0) θ
  set u := alongBraid w K j θ
  set Y := bentHeight (r := r) K s j θ + C
  have hκA : |κ| < 1 / (2 * A) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hκ₁ := (abs_lt.1 hκA).1
  have hκ₂ := (abs_lt.1 hκA).2
  rcases h.runs j θ with ⟨hdu, hdx⟩ | ⟨hu, hdu, hdx, hne⟩ | ⟨hu, hdu, hdx, hne⟩ |
    ⟨hx, hdu, hdx⟩ | hturn
  · left
    have hu : |u / A| ≤ 1 := by
      rw [abs_div, abs_of_pos hA]
      exact (div_le_one hA).2 (h.along_le j θ)
    have h₁ : |(u / A - κ) * (s * dx)| ≤ 2 * s * du := by
      rw [abs_mul, abs_mul, abs_of_pos hs]
      have h₂ : |u / A - κ| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        have h₃ : 1 / (2 * A) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [h.one_le_r.trans h.le_halfLength]
        linarith
      calc |u / A - κ| * (s * |dx|) ≤ 2 * (s * du) :=
            mul_le_mul h₂ (mul_le_mul_of_nonneg_left hdx hs.le) (by positivity) (by norm_num)
        _ = 2 * s * du := by ring
    have h₂ : 2 * s * du < du / A * (3 / 4) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hA]
      nlinarith
    have h₃ : du / A * (3 / 4) ≤ du / A * (1 + Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [(abs_le.1 h₁).1]
  · left
    have hc : 0 < u / A - κ := by
      have : 1 / (2 * A) ≤ u / A := by
        rw [div_le_div_iff₀ (by positivity) hA]; nlinarith
      linarith
    have h1 : 0 ≤ du / A * (1 + Y) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (u / A - κ) * (s * dx) := mul_nonneg hc.le (mul_nonneg hs.le hdx)
    rcases hne with hne | hne
    · have : 0 < du / A * (1 + Y) :=
        mul_pos (div_pos (lt_of_le_of_ne hdu (Ne.symm hne)) hA) (by linarith)
      linarith
    · have : 0 < (u / A - κ) * (s * dx) :=
        mul_pos hc (mul_pos hs (lt_of_le_of_ne hdx (Ne.symm hne)))
      linarith
  · left
    have hc : u / A - κ < 0 := by
      have : u / A ≤ -(1 / (2 * A)) := by
        rw [div_le_iff₀ hA]
        field_simp
        linarith
      linarith
    have h1 : 0 ≤ du / A * (1 + Y) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (u / A - κ) * (s * dx) :=
      mul_nonneg_of_nonpos_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hs.le hdx)
    rcases hne with hne | hne
    · have : 0 < du / A * (1 + Y) :=
        mul_pos (div_pos (lt_of_le_of_ne hdu (Ne.symm hne)) hA) (by linarith)
      linarith
    · have : 0 < (u / A - κ) * (s * dx) :=
        mul_pos_of_neg_of_neg hc (mul_neg_of_pos_of_neg hs (lt_of_le_of_ne hdx hne))
      linarith
  · refine .inr (.inl ⟨hx, ?_⟩)
    rw [show dx = 0 from hdx, mul_zero, mul_zero, add_zero]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hdu hA) (by linarith)
  · exact .inr (.inr hturn)

/-- **A level turns simply, and once, at a corner.** -/
theorem IsTopTurn.existsUnique_turn (h : IsRoundedClosure w K p₀ c₀ turnOf T) {right : Bool}
    {p : Fin r} {a b : ℝ} (ht : IsTopTurn w K right p j a b)
    (hs : 0 < s) (hκ : 2 * halfLength w * |κ| < 1)
    (hY : ∀ θ ∈ Icc a b, -(1 / 4) ≤ bentHeight (r := r) K s j θ + C) :
    ∃ θ₀ ∈ Ioo a b, deriv (shearedLevel w K s C κ j) θ₀ = 0 ∧
      deriv (deriv (shearedLevel w K s C κ j)) θ₀ ≠ 0 ∧
      deriv (fun t => K j t 0) θ₀ ≠ 0 ∧
      ∀ θ ∈ Icc a b, deriv (shearedLevel w K s C κ j) θ = 0 → θ = θ₀ := by
  have hA := h.halfLength_pos
  set τ := sideSign right with hτdef
  have hτ : τ * τ = 1 := by cases right <;> simp [hτdef, sideSign]
  set g : ℝ → ℝ := fun θ => τ * deriv (shearedLevel w K s C κ j) θ with hg
  have hp : (3 / 4 : ℝ) ≤ halfLength w - (p : ℕ) - 1 / 4 := by
    have : (p : ℕ) + 1 ≤ r := p.isLt
    have : ((p : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast this
    rw [halfLength]
    linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
  have hc : ∀ θ ∈ Icc a b, 0 < τ * (alongBraid w K j θ / halfLength w - κ) := fun θ hθ => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (ht.near_along θ hθ)
    have h3 : 3 / 4 ≤ τ * alongBraid w K j θ := by
      cases right <;> simp [hτdef, sideSign] at h₁ h₂ ⊢ <;> linarith
    have h4 : τ * κ ≤ |κ| := by
      cases right <;> simp [hτdef, sideSign] <;>
        linarith [le_abs_self κ, neg_le_abs κ]
    rw [mul_sub, ← mul_div_assoc, sub_pos, lt_div_iff₀ hA]
    nlinarith [mul_le_mul_of_nonneg_right h4 hA.le]
  have hd : ∀ θ ∈ Icc a b, τ * deriv (deriv (shearedLevel w K s C κ j)) θ ≤ 0 ∧
      (g θ = 0 → τ * deriv (deriv (shearedLevel w K s C κ j)) θ < 0 ∧
        deriv (fun t => K j t 0) θ ≠ 0) := fun θ hθ => by
    have hu'' := ht.bend_along θ hθ
    have hx'' := ht.bend_across θ hθ
    have hu' := ht.backwards θ hθ
    have hx' := ht.vertical θ hθ
    have hY' := hY θ hθ
    rw [deriv_deriv_shearedLevel]
    set A := halfLength w
    set du := deriv (alongBraid w K j) θ
    set dx := deriv (fun t => K j t 0) θ
    set d2u := deriv (deriv (alongBraid w K j)) θ
    set d2x := deriv (deriv fun t => K j t 0) θ
    set q := alongBraid w K j θ / A - κ
    set Y := bentHeight (r := r) K s j θ + C
    have hq : 0 < τ * q := hc θ hθ
    have e₁ : τ * d2u / A * (1 + Y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hu'' hA.le) (by linarith)
    have e₂ : du / A * (s * (τ * dx)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hu' hA.le)
        (mul_nonneg hs.le hx')
    have e₃ : τ * q * (s * d2x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq.le (mul_nonpos_of_nonneg_of_nonpos hs.le hx'')
    have e₀ : τ * (d2u / A * (1 + Y) + 2 * (du / A * (s * dx)) + q * (s * d2x)) =
        τ * d2u / A * (1 + Y) + 2 * (du / A * (s * (τ * dx))) + τ * q * (s * d2x) := by ring
    refine ⟨by linarith, fun h0 => ?_⟩
    have hne := ht.moves θ hθ
    simp only [hg, deriv_shearedLevel] at h0
    have e4 : du / A * (1 + Y) + q * (s * dx) = 0 :=
      (mul_eq_zero.1 h0).resolve_left fun h1 => by rw [h1] at hτ; simp at hτ
    have hdx : dx ≠ 0 := fun h1 => by
      rw [h1, mul_zero, mul_zero, add_zero, mul_eq_zero, div_eq_zero_iff] at e4
      rcases e4 with (h2 | h2) | h2
      · exact hne.elim (· h2) (· h1)
      · linarith
      · linarith
    have hdu : du ≠ 0 := fun h1 => by
      rw [h1, zero_div, zero_mul, zero_add, mul_eq_zero, mul_eq_zero] at e4
      rcases e4 with h2 | h2 | h2
      · rw [h2, mul_zero] at hq; exact lt_irrefl _ hq
      · linarith
      · exact hdx h2
    have e₅ : du / A * (s * (τ * dx)) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (lt_of_le_of_ne hu' hdu) hA)
        (mul_pos hs (lt_of_le_of_ne hx' (Ne.symm (mul_ne_zero
          (fun h1 => by rw [h1] at hτ; simp at hτ) hdx))))
    exact ⟨by linarith, hdx⟩
  have hsm : ContDiff ℝ ∞ (shearedLevel w K s C κ j) := by
    have hY : ContDiff ℝ ∞ fun t => bentHeight (r := r) K s j t + C :=
      (contDiff_const.mul ((contDiff_coord K j 0).sub contDiff_const)).add contDiff_const
    exact (((contDiff_alongBraid (w := w) K j).div_const _).mul (contDiff_const.add hY)).sub
      (contDiff_const.mul hY)
  have hgd : ∀ θ, HasDerivAt g (τ * deriv (deriv (shearedLevel w K s C κ j)) θ) θ := fun θ =>
    (((contDiff_infty_iff_deriv.1 hsm).2.differentiable (by simp) θ).hasDerivAt).const_mul τ
  have hanti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun θ _ => (hgd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hgd θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hgd θ).deriv]
    exact (hd θ (Ioo_subset_Icc_self hθ)).1
  have hga : 0 < g a ∧ g b < 0 := by
    have ha := left_mem_Icc.2 ht.lt.le
    have hb := right_mem_Icc.2 ht.lt.le
    have hends := ht.ends
    simp only [hg, deriv_shearedLevel]
    cases right
    · simp only [Bool.false_eq_true, if_false] at hends
      have hτ' : τ = -1 := by simp [hτdef, sideSign]
      have h1 := lt_of_le_of_ne (ht.backwards a ha) ((ht.moves a ha).resolve_right (· hends.1))
      have h2 := ht.vertical b hb
      have h3 := (ht.moves b hb).resolve_left (· hends.2)
      have hc' := hc b hb
      rw [← hτdef, hτ'] at h2
      rw [hτ'] at hc' ⊢
      rw [hends.1, hends.2]
      constructor
      · have : deriv (alongBraid w K j) a / halfLength w *
            (1 + (bentHeight (r := r) K s j a + C)) < 0 :=
          mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h1 hA) (by linarith [hY a ha])
        linarith
      · have : 0 < (alongBraid w K j b / halfLength w - κ) * (s * deriv (fun t => K j t 0) b) :=
          mul_pos_of_neg_of_neg (by linarith)
            (mul_neg_of_pos_of_neg hs (lt_of_le_of_ne (by linarith) h3))
        simp only [zero_div, zero_mul, zero_add]
        linarith
    · simp only [if_true] at hends
      have hτ' : τ = 1 := by simp [hτdef, sideSign]
      have h1 := lt_of_le_of_ne (ht.backwards b hb) ((ht.moves b hb).resolve_right (· hends.2))
      have h2 := ht.vertical a ha
      have h3 := (ht.moves a ha).resolve_left (· hends.1)
      have hc' := hc a ha
      rw [← hτdef, hτ'] at h2
      rw [hτ'] at hc' ⊢
      rw [hends.1, hends.2]
      constructor
      · have : 0 < (alongBraid w K j a / halfLength w - κ) * (s * deriv (fun t => K j t 0) a) :=
          mul_pos (by linarith) (mul_pos hs (lt_of_le_of_ne (by linarith) (Ne.symm h3)))
        simp only [zero_div, zero_mul, zero_add]
        linarith
      · have : deriv (alongBraid w K j) b / halfLength w *
            (1 + (bentHeight (r := r) K s j b + C)) < 0 :=
          mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h1 hA) (by linarith [hY b hb])
        simp only [mul_zero, add_zero]
        linarith
  obtain ⟨θ₀, hθ₀, h0⟩ := intermediate_value_Icc' ht.lt.le
    (fun θ _ => (hgd θ).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Icc (g b) (g a) from ⟨hga.2.le, hga.1.le⟩)
  have hne : θ₀ ≠ a ∧ θ₀ ≠ b :=
    ⟨fun e => hga.1.ne' (e ▸ h0), fun e => hga.2.ne (e ▸ h0)⟩
  have hτ0 : τ ≠ 0 := fun h1 => by rw [h1] at hτ; simp at hτ
  obtain ⟨hneg, hdx⟩ := (hd θ₀ hθ₀).2 h0
  refine ⟨θ₀, ⟨lt_of_le_of_ne hθ₀.1 (Ne.symm hne.1), lt_of_le_of_ne hθ₀.2 hne.2⟩,
    (mul_eq_zero.1 h0).resolve_left hτ0,
      fun h1 => by rw [h1, mul_zero] at hneg; exact lt_irrefl _ hneg,
    hdx, fun θ hθ h1 => ?_⟩
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → g x = 0 → g y = 0 → False := by
    intro x hx y hy hxy gx gy
    have hev : g =ᶠ[nhdsWithin x (Ioi x)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hxy] with z hz
      have hz' : z ∈ Icc a b := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
      exact le_antisymm (gx ▸ hanti hx hz' hz.1.le) (gy ▸ hanti hz' hy hz.2.le)
    have h2 : HasDerivWithinAt g 0 (Ioi x) x :=
      (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr_of_eventuallyEq hev gx
    have h3 := (uniqueDiffWithinAt_Ioi x).eq_deriv _ h2 (hgd x).hasDerivWithinAt
    linarith [((hd x hx).2 gx).1]
  have gθ : g θ = 0 := by simp [hg, h1]
  rcases lt_trichotomy θ θ₀ with h2 | h2 | h2
  · exact (key θ hθ θ₀ hθ₀ h2 gθ h0).elim
  · exact h2
  · exact (key θ₀ hθ₀ θ hθ h2 h0 gθ).elim

end FloerLinks.Sweep

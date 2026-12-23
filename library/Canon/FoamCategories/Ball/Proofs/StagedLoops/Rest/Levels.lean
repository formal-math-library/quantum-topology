/-
The levels of the bent closure off its arc.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Bent
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Swept

/-!
# Levels of a bent closure

For a small slope the levels of a bent rounded closure rise along the two sides off the arc, turn
once and simply at each upper corner, and rise at the double points.  As the squeeze is strong,
they keep near the places along the braid, so equal levels of such points mean one point of the
plane.

## Main results

* `FloerLinks.Sweep.IsBentClosure.isDouble_iff`: the bend keeps the double points.
* `FloerLinks.Sweep.IsBentClosure.exists_steep`: **small slopes give good levels.**
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n r : ℕ} {w : List (Fin (r - 1) × Bool)} {K M : Link (𝓡 3) Space n} {s δ κ : ℝ}
  {p₀ : Fin r} {c₀ : Fin n} {turnOf : Bool → Fin r → Fin n × ℝ × ℝ} {T : Fin 6 → ℝ}

/-- The velocity of a periodic function is periodic. -/
private theorem periodic_deriv {f : ℝ → ℝ} {q : ℝ} (hf : Function.Periodic f q) :
    Function.Periodic (deriv f) q := fun x => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g x) (funext hf)

/-- The sheared level is periodic. -/
private theorem periodic_shearedLevel (j : Fin n) :
    Function.Periodic (shearedLevel w K s 0 κ j) (2 * Real.pi) := fun θ => by
  simp only [shearedLevel, alongBraid, bentHeight, K.periodic j θ]

/-- Natural numbers nearer than one are equal. -/
private theorem eq_of_abs_sub_lt {p q : ℕ} (h : |(p : ℝ) - q| < 1) : p = q := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have h₁' : q < p + 1 := by exact_mod_cast (show (q : ℝ) < p + 1 by linarith)
  have h₂' : p < q + 1 := by exact_mod_cast (show (p : ℝ) < q + 1 by linarith)
  omega

namespace IsRoundedClosure

variable (h : IsRoundedClosure w K p₀ c₀ turnOf T)
include h

/-- A double point lies low. -/
theorem low_of_isDouble {j : Fin n} {θ : ℝ} (hd : IsDouble K (K j θ)) :
    K j θ 0 + 1 < r ∧ K j θ 0 < 2 * r - 5 / 8 := by
  obtain ⟨c, -, hx⟩ := h.double j θ hd
  have hc : ((w.get c).1.1 : ℝ) + 2 ≤ r := by
    have := (w.get c).1.2
    exact_mod_cast (show (w.get c).1.1 + 2 ≤ r by omega)
  have := h.one_le_r
  constructor <;> linarith

/-- A point off the arc is low, or on a side below the middle of the gap. -/
theorem low_or_side {a b : ℝ} (ha : a ∈ Ioo (T 0) (T 1)) (ha' : K c₀ a 0 = gapMiddle r)
    (hb₁ : b ∈ Ioo (T 4) (T 5)) (hb' : K c₀ b 0 = gapMiddle r) {j : Fin n} {θ : ℝ}
    (hoff : OffArc c₀ a b j θ) :
    K j θ 0 < 2 * r - 5 / 8 ∨ j = c₀ ∧ ∃ (τ : ℝ) (z : ℤ), (τ = 1 ∨ τ = -1) ∧
      (∀ᶠ t in 𝓝 (θ + z * (2 * Real.pi)), alongBraid w K c₀ t = τ * halfLength w) ∧
      K c₀ (θ + z * (2 * Real.pi)) 0 ≤ gapMiddle r ∧
      0 < τ * deriv (fun t => K c₀ t 0) (θ + z * (2 * Real.pi)) := by
  refine or_iff_not_imp_left.2 fun hlow => ?_
  have hr := h.one_le_r
  obtain ⟨z, hj, hz⟩ : ∃ z : ℤ, j = c₀ ∧ θ + z * (2 * Real.pi) ∈ Icc (T 0) (T 5) := by
    by_contra hne
    have := h.low j θ fun z => or_iff_not_imp_left.2 fun hj hz => hne ⟨z, not_not.1 hj, hz⟩
    exact hlow (by linarith)
  subst hj
  refine ⟨rfl, ?_⟩
  have hθ : θ ∈ Icc b (a + 2 * Real.pi) := hoff.resolve_left fun e => e rfl
  obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆⟩ := h.ordered
  have hpi := Real.pi_pos
  have hx : K j (θ + z * (2 * Real.pi)) 0 = K j θ 0 := by rw [(K.periodic j).int_mul z θ]
  have hz01 : (z : ℝ) < 1 ∧ (-2 : ℝ) < z := by
    obtain ⟨hθ₁, hθ₂⟩ := hθ
    constructor <;> by_contra hc <;> push Not at hc
    · nlinarith [hz.2, hb₁.1, ha.1]
    · nlinarith [hz.1, ha.2, hb₁.2]
  have hz0 : z = 0 ∨ z = -1 := by
    obtain ⟨h₁, h₂⟩ := hz01
    have h₁' : z < 1 := by exact_mod_cast h₁
    have h₂' : -2 < z := by exact_mod_cast h₂
    omega
  rcases hz0 with rfl | rfl
  · refine ⟨-1, 0, .inr rfl, ?_⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hz hx ⊢
    have hne : θ ≠ T 5 := fun e => hlow (by
      rw [e]; linarith [h.left_ends.2])
    have hmem : θ ∈ Ioo (T 4) (T 5) :=
      ⟨hb₁.1.trans_le hθ.1, lt_of_le_of_ne hz.2 hne⟩
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t ht
      rw [(h.left_side t (Ioo_subset_Icc_self ht)).1, neg_one_mul]
    · rw [← hb']
      exact (strictAntiOn_of_deriv_neg (convex_Icc (T 4) (T 5))
        (contDiff_coord K j 0).continuous.continuousOn fun t ht =>
          (h.left_side t (interior_subset ht)).2).antitoneOn (Ioo_subset_Icc_self hb₁)
        (Ioo_subset_Icc_self hmem) hθ.1
    · linarith [(h.left_side θ (Ioo_subset_Icc_self hmem)).2]
  · refine ⟨1, -1, .inl rfl, ?_⟩
    set x := θ + ((-1 : ℤ) : ℝ) * (2 * Real.pi) with hxdef
    have hxa : x ≤ a := by
      rw [hxdef]; push_cast; linarith [hθ.2]
    have hne : x ≠ T 0 := fun e => hlow (by
      rw [← hx, e]; linarith [h.right_ends.1])
    have hmem : x ∈ Ioo (T 0) (T 1) := ⟨lt_of_le_of_ne hz.1 (Ne.symm hne), hxa.trans_lt ha.2⟩
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t ht
      rw [(h.right_side t (Ioo_subset_Icc_self ht)).1, one_mul]
    · rw [← ha']
      exact (strictMonoOn_of_deriv_pos (convex_Icc (T 0) (T 1))
        (contDiff_coord K j 0).continuous.continuousOn fun t ht =>
          (h.right_side t (interior_subset ht)).2).monotoneOn (Ioo_subset_Icc_self hmem)
        (Ioo_subset_Icc_self ha) hxa
    · linarith [(h.right_side x (Ioo_subset_Icc_self hmem)).2]

end IsRoundedClosure

namespace IsBentClosure

variable (hb : IsBentClosure w K M s δ)
include hb

/-- The bend carries the shadow. -/
theorem planeProj_eq (j : Fin n) (θ : ℝ) :
    planeProj (M j θ) = closureBend w s δ (planeProj (K j θ)) := by
  rw [hb.value]
  rfl

/-- **The bend keeps the double points.** -/
theorem isDouble_iff (j : Fin n) (θ : ℝ) : IsDouble M (M j θ) ↔ IsDouble K (K j θ) := by
  have he : ∀ k η, M k η = M j θ ↔ K k η = K j θ := fun k η => by
    refine ⟨fun e => ?_, fun e => by rw [hb.value, hb.value, e]⟩
    have h₂ := congrArg (fun q : Space => q 2) e
    have h₀ := congrArg planeProj e
    rw [hb.planeProj_eq, hb.planeProj_eq, hb.bend_injective.eq_iff] at h₀
    simp only [hb.value] at h₂
    obtain ⟨h₁, h₃⟩ := Prod.ext_iff.1 h₀
    have h₄ : K k η 2 = K j θ 2 := mul_left_cancel₀ hb.scale_pos.ne' (by simpa using h₂)
    ext m
    fin_cases m
    exacts [h₁, h₃, h₄]
  constructor
  · rintro ⟨-, y, hy, hne, e⟩
    obtain ⟨k, η, rfl⟩ := mem_iUnion.1 hy
    rw [hb.planeProj_eq, hb.planeProj_eq, hb.bend_injective.eq_iff] at e
    exact ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, _, mem_iUnion.2 ⟨k, η, rfl⟩, fun e' => hne ((he k η).2 e'), e⟩
  · rintro ⟨-, y, hy, hne, e⟩
    obtain ⟨k, η, rfl⟩ := mem_iUnion.1 hy
    exact ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, _, mem_iUnion.2 ⟨k, η, rfl⟩, fun e' => hne ((he k η).1 e'),
      by rw [hb.planeProj_eq, hb.planeProj_eq, e]⟩

variable (h : IsRoundedClosure w K p₀ c₀ turnOf T)
include h

/-- The squeeze is strong against the length. -/
theorem four_halfLength_mul_lt : 4 * halfLength w * s < 1 := by
  have := h.one_le_r
  nlinarith [hb.scale_small, mul_pos h.halfLength_pos hb.scale_pos]

/-- Low, the level is the sheared level. -/
theorem level_eventuallyEq {c σ : ℝ} {j : Fin n} {θ : ℝ} (hlow : K j θ 0 < 2 * r - 5 / 8) :
    level M c σ j =ᶠ[𝓝 θ] shearedLevel w K s 0 (σ * c) j := by
  filter_upwards [(contDiff_coord K j 0).continuous.continuousAt.eventually_lt_const hlow]
    with t ht
  obtain ⟨h₀, h₁, -⟩ := hb.apply_low h (j := j) (θ := t) ht.le
  rw [level, shearedLevel, h₀, h₁, add_zero]

variable (hκ : 2 * halfLength w * |κ| < 1)
include hκ

/-- A critical point of the sheared level lies once on an upper corner. -/
theorem exists_turn {j : Fin n} {θ : ℝ} (h0 : deriv (shearedLevel w K s 0 κ j) θ = 0) :
    ∃ right p x, (turnOf right p).1 = j ∧ K j θ = K j x ∧
      x ∈ Icc (turnOf right p).2.1 (turnOf right p).2.2 ∧
      deriv (shearedLevel w K s 0 κ j) x = 0 := by
  rcases h.deriv_level_cases (C := 0) (j := j) (θ := θ) hb.scale_pos (hb.four_halfLength_mul_lt h)
    hκ (by linarith [hb.neg_quarter_le h (j := j) (θ := θ)]) with hp | ⟨-, hn⟩ | ht
  · linarith
  · linarith
  · obtain ⟨right, p, rfl, z, hz⟩ := ht
    exact ⟨right, p, _, rfl, ((K.periodic _).int_mul z θ).symm, hz,
      ((periodic_deriv (periodic_shearedLevel _)).int_mul z θ).trans h0⟩

/-- The sheared level turns simply. -/
theorem deriv_deriv_ne_zero {j : Fin n} {θ : ℝ} (h0 : deriv (shearedLevel w K s 0 κ j) θ = 0) :
    deriv (deriv (shearedLevel w K s 0 κ j)) θ ≠ 0 := by
  rcases h.deriv_level_cases (C := 0) (j := j) (θ := θ) hb.scale_pos (hb.four_halfLength_mul_lt h)
    hκ (by linarith [hb.neg_quarter_le h (j := j) (θ := θ)]) with hp | ⟨-, hn⟩ | ht
  · linarith
  · linarith
  obtain ⟨right, p, rfl, z, hz⟩ := ht
  obtain ⟨x₀, -, -, hne, -, huniq⟩ := (h.turn right p).existsUnique_turn (C := 0) h hb.scale_pos
    hκ fun x _ => by linarith [hb.neg_quarter_le h (j := (turnOf right p).1) (θ := x)]
  have hx := huniq _ hz (((periodic_deriv (periodic_shearedLevel _)).int_mul z θ).trans h0)
  rw [← (periodic_deriv (periodic_deriv (periodic_shearedLevel _))).int_mul z θ, hx]
  exact hne

/-- The sheared level rises at the double points. -/
theorem deriv_pos_of_isDouble {j : Fin n} {θ : ℝ} (hd : IsDouble K (K j θ)) :
    0 < deriv (shearedLevel w K s 0 κ j) θ := by
  have hlt := (h.low_of_isDouble hd).1
  rcases h.deriv_level_cases (C := 0) (j := j) (θ := θ) hb.scale_pos (hb.four_halfLength_mul_lt h)
    hκ (by linarith [hb.neg_quarter_le h (j := j) (θ := θ)]) with hp | ⟨hr, -⟩ | ht
  · exact hp
  · linarith
  obtain ⟨right, p, rfl, z, hz⟩ := ht
  have hnear := (abs_le.1 ((h.turn right p).near_across _ hz)).1
  rw [(K.periodic _).int_mul z θ] at hnear
  have : ((p : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast (show (p : ℕ) + 1 ≤ r from p.2)
  linarith

/-- The sheared level keeps near the place along the braid. -/
theorem near_shearedLevel (j : Fin n) (θ : ℝ) :
    |halfLength w * shearedLevel w K s 0 κ j θ - alongBraid w K j θ| < 1 / 4 := by
  have hA := h.halfLength_pos
  have hy : |bentHeight (r := r) K s j θ| ≤ 2 * r * s := by
    obtain ⟨h₁, h₂⟩ := hb.height_mem h j θ
    have := h.one_le_r
    exact abs_le.2 ⟨h₁, by nlinarith [hb.scale_pos]⟩
  have hu : |alongBraid w K j θ / halfLength w| ≤ 1 := by
    rw [abs_div, abs_of_pos hA]
    exact (div_le_one hA).2 (h.along_le j θ)
  have hκ1 : |κ| ≤ 1 := by nlinarith [h.one_le_r.trans h.le_halfLength, abs_nonneg κ]
  rw [show halfLength w * shearedLevel w K s 0 κ j θ - alongBraid w K j θ = halfLength w *
      ((alongBraid w K j θ / halfLength w - κ) * bentHeight (r := r) K s j θ) by
    rw [shearedLevel]; field_simp; ring, abs_mul, abs_of_pos hA, abs_mul]
  calc halfLength w * (|alongBraid w K j θ / halfLength w - κ| * |bentHeight (r := r) K s j θ|)
      ≤ halfLength w * (2 * (2 * r * s)) := by
        gcongr
        exact (abs_sub _ _).trans (by linarith)
    _ < 1 / 4 := by nlinarith [hb.scale_small]

/-- A special point is that of a turn, or lies at a crossing. -/
theorem exists_place {j : Fin n} {θ : ℝ}
    (hsp : deriv (shearedLevel w K s 0 κ j) θ = 0 ∨ IsDouble K (K j θ)) :
    (∃ right p x, (turnOf right p).1 = j ∧ K j θ = K j x ∧
      x ∈ Icc (turnOf right p).2.1 (turnOf right p).2.2 ∧
      deriv (shearedLevel w K s 0 κ j) x = 0 ∧
      |alongBraid w K j θ - sideSign right * (halfLength w - (p : ℕ))| ≤ 1 / 4) ∨
    ∃ c : Fin w.length, alongBraid w K j θ = 2 * ((c : ℕ) : ℝ) + 1 / 2 - w.length ∧
      K j θ 0 = ((w.get c).1.1 : ℝ) + 1 / 2 := by
  rcases hsp with h0 | hd
  · obtain ⟨right, p, x, rfl, ex, hx, hx0⟩ := hb.exists_turn h hκ h0
    refine .inl ⟨right, p, x, rfl, ex, hx, hx0, ?_⟩
    rw [show alongBraid w K (turnOf right p).1 θ = alongBraid w K (turnOf right p).1 x by
      simp only [alongBraid, ex]]
    exact (h.turn right p).near_along x hx
  · obtain ⟨c, hy, hx⟩ := h.double j θ hd
    exact .inr ⟨c, by rw [alongBraid, hy]; ring, hx⟩

/-- Equal levels of special points mean one point of the plane. -/
theorem planeProj_eq_of_level_eq {j k : Fin n} {θ η : ℝ}
    (hj : deriv (shearedLevel w K s 0 κ j) θ = 0 ∨ IsDouble K (K j θ))
    (hk : deriv (shearedLevel w K s 0 κ k) η = 0 ∨ IsDouble K (K k η))
    (heq : shearedLevel w K s 0 κ j θ = shearedLevel w K s 0 κ k η) :
    planeProj (K j θ) = planeProj (K k η) := by
  have hn := abs_lt.1 (hb.near_shearedLevel h hκ j θ)
  have hn' := abs_lt.1 (hb.near_shearedLevel h hκ k η)
  rw [heq] at hn
  have hp : ∀ p : Fin r, (w.length : ℝ) + 1 ≤ halfLength w - (p : ℕ) := fun p => by
    have : ((p : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast (show (p : ℕ) + 1 ≤ r from p.2)
    rw [halfLength]
    linarith
  have hcross : ∀ c : Fin w.length, ((c : ℕ) : ℝ) + 1 ≤ w.length ∧ (0 : ℝ) ≤ (c : ℕ) := fun c =>
    ⟨by exact_mod_cast (show (c : ℕ) + 1 ≤ w.length from c.2), Nat.cast_nonneg _⟩
  have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  rcases hb.exists_place h hκ hj with ⟨right, p, x, rfl, ex, hx, h0, hp₁⟩ | ⟨c, hy, hx⟩ <;>
    rcases hb.exists_place h hκ hk with
      ⟨right', p', x', rfl, ex', hx', h0', hp₂⟩ | ⟨c', hy', hx'⟩
  · obtain ⟨ha₁, ha₂⟩ := abs_le.1 hp₁
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hp₂
    have := hp p
    have := hp p'
    obtain rfl : right = right' := by
      cases right <;> cases right' <;> first
        | rfl
        | (simp only [sideSign, if_true, Bool.false_eq_true, if_false] at ha₁ ha₂ hb₁ hb₂
           linarith [hn.1, hn.2, hn'.1, hn'.2])
    obtain rfl : p = p' := Fin.ext <| eq_of_abs_sub_lt <| by
      rw [abs_lt]
      cases right <;>
        simp only [sideSign, if_true, Bool.false_eq_true, if_false] at ha₁ ha₂ hb₁ hb₂ <;>
        constructor <;> linarith [hn.1, hn.2, hn'.1, hn'.2]
    obtain ⟨x₀, -, -, -, -, huniq⟩ := (h.turn right p).existsUnique_turn (C := 0) h hb.scale_pos
      hκ fun x _ => by linarith [hb.neg_quarter_le h (j := (turnOf right p).1) (θ := x)]
    rw [ex, ex', huniq x hx h0, huniq x' hx' h0']
  · obtain ⟨ha₁, ha₂⟩ := abs_le.1 hp₁
    have := hp p
    have := hcross c'
    exfalso
    cases right <;> simp only [sideSign, if_true, Bool.false_eq_true, if_false] at ha₁ ha₂ <;>
      linarith [hn.1, hn.2, hn'.1, hn'.2]
  · obtain ⟨hb₁, hb₂⟩ := abs_le.1 hp₂
    have := hp p'
    have := hcross c
    exfalso
    cases right' <;> simp only [sideSign, if_true, Bool.false_eq_true, if_false] at hb₁ hb₂ <;>
      linarith [hn.1, hn.2, hn'.1, hn'.2]
  · obtain rfl : c = c' := Fin.ext <| eq_of_abs_sub_lt <| abs_lt.2
      ⟨by linarith [hn.1, hn.2, hn'.1, hn'.2], by linarith [hn.1, hn.2, hn'.1, hn'.2]⟩
    simp only [alongBraid] at hy hy'
    exact Prod.ext (hx.trans hx'.symm) (show K j θ 1 = K k η 1 by linarith)

omit hκ in
/-- On a side below the middle of the gap a level rises for small slopes. -/
theorem deriv_level_side {c σ τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {x : ℝ}
    (hal : ∀ᶠ t in 𝓝 x, alongBraid w K c₀ t = τ * halfLength w)
    (hle : K c₀ x 0 ≤ gapMiddle r) (hdir : 0 < τ * deriv (fun t => K c₀ t 0) x)
    (hsmall : ∀ v ∈ Icc (-(1 / 4) : ℝ) 0, |σ * c * deriv (pressProfile δ) v| < 1) :
    0 < deriv (level M c σ c₀) x := by
  set y := fun t => bentHeight (r := r) K s c₀ t with hy
  have hy0 : y x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.scale_pos.le (by linarith)
  have hd : HasDerivAt y (s * deriv (fun t => K c₀ t 0) x) x :=
    ((((contDiff_coord K c₀ 0).differentiable (by simp)) x).hasDerivAt.sub_const _).const_mul s
  have heq : level M c σ c₀ =ᶠ[𝓝 x] fun t => τ * (1 + y t) - σ * c * pressProfile δ (y t) := by
    have hev : ∀ᶠ t in 𝓝 x, y t < s / 8 :=
      hd.continuousAt.eventually_lt_const (by linarith [hb.scale_pos])
    filter_upwards [hal, hev] with t ht hyt
    obtain ⟨h₀, h₁, -⟩ := hb.apply_side h hτ ht
    rw [level, h₀, h₁, riseMap_of_le hb.scale_pos hyt.le]
  have hp : HasDerivAt (fun t => pressProfile δ (y t))
      (deriv (pressProfile δ) (y x) * (s * deriv (fun t => K c₀ t 0) x)) x :=
    (((contDiff_pressProfile (δ := δ)).differentiable (by simp)) (y x)).hasDerivAt.comp x hd
  rw [heq.deriv_eq, (((hd.const_add 1).const_mul τ).fun_sub (hp.const_mul (σ * c))).deriv]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 (hsmall (y x) ⟨hb.neg_quarter_le h, hy0⟩)
  have hτ' : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hpos : 0 < 1 - τ * (σ * c * deriv (pressProfile δ) (y x)) := by
    rcases hτ with rfl | rfl <;> linarith
  refine lt_of_lt_of_eq (mul_pos (mul_pos hb.scale_pos hdir) hpos) ?_
  linear_combination
    (-(σ * c * deriv (pressProfile δ) (y x) * s * deriv (fun t => K c₀ t 0) x)) * hτ'

omit hκ in
/-- **Small slopes give good levels.** -/
theorem exists_steep {a b : ℝ} (ha : a ∈ Ioo (T 0) (T 1)) (ha' : K c₀ a 0 = gapMiddle r)
    (hb₁ : b ∈ Ioo (T 4) (T 5)) (hb' : K c₀ b 0 = gapMiddle r) :
    ∃ c₁ > 0, ∀ c, 0 < c → c ≤ c₁ →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j θ, OffArc c₀ a b j θ →
        deriv (level M c σ j) θ = 0 → deriv (deriv (level M c σ j)) θ ≠ 0) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j θ, OffArc c₀ a b j θ → IsDouble M (M j θ) →
        0 < deriv (level M c σ j) θ) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j θ k η, OffArc c₀ a b j θ → OffArc c₀ a b k η →
        (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
        (deriv (level M c σ k) η = 0 ∨ IsDouble M (M k η)) →
        level M c σ j θ = level M c σ k η → planeProj (M j θ) = planeProj (M k η) := by
  obtain ⟨S, hS⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc (a := (-(1 / 4) : ℝ)) (b := 0))
    (contDiff_infty_iff_deriv.1 (contDiff_pressProfile (δ := δ))).2.continuous.continuousOn
  have hA := h.halfLength_pos
  refine ⟨min (1 / (4 * halfLength w)) (1 / (|S| + 1)), by positivity, fun c hc hc₁ => ?_⟩
  have hκ' : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → 2 * halfLength w * |σ * c| < 1 := fun {σ} hσ => by
    have h₁ := hc₁.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hc] <;> nlinarith
  have hsmall : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 →
      ∀ v ∈ Icc (-(1 / 4) : ℝ) 0, |σ * c * deriv (pressProfile δ) v| < 1 := fun {σ} hσ v hv => by
    have h₁ := hc₁.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    have h₂ : |deriv (pressProfile δ) v| ≤ |S| :=
      (Real.norm_eq_abs _ ▸ hS v hv).trans (le_abs_self _)
    rw [abs_mul, show |σ * c| = c by rcases hσ with rfl | rfl <;> simp [abs_of_pos hc]]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hc.le]
  -- off the arc a special point is low
  have hlow : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ j θ, OffArc c₀ a b j θ →
      deriv (level M c σ j) θ = 0 → K j θ 0 < 2 * r - 5 / 8 := fun {σ} hσ j θ hoff h0 => by
    rcases h.low_or_side ha ha' hb₁ hb' hoff with hl | ⟨rfl, τ, z, hτ, hal, hle, hdir⟩
    · exact hl
    · have hper : Function.Periodic (level M c σ j) (2 * Real.pi) := fun t => by
        simp only [level, M.periodic j t]
      have := hb.deriv_level_side h hτ hal hle hdir (hsmall hσ) (c := c) (σ := σ)
      rw [(periodic_deriv hper).int_mul z θ, h0] at this
      exact absurd this (lt_irrefl 0)
  refine ⟨fun σ hσ j θ hoff h0 => ?_, fun σ hσ j θ _ hd => ?_, fun σ hσ j θ k η hj hk sj sk e => ?_⟩
  · have he := hb.level_eventuallyEq h (c := c) (σ := σ) (hlow hσ j θ hoff h0)
    rw [he.deriv_eq] at h0
    rw [he.deriv.deriv_eq]
    exact hb.deriv_deriv_ne_zero h (hκ' hσ) h0
  · have hd' := (hb.isDouble_iff j θ).1 hd
    rw [(hb.level_eventuallyEq h (c := c) (σ := σ) (h.low_of_isDouble hd').2).deriv_eq]
    exact hb.deriv_pos_of_isDouble h (hκ' hσ) hd'
  · have hspec : ∀ l t, OffArc c₀ a b l t →
        (deriv (level M c σ l) t = 0 ∨ IsDouble M (M l t)) →
        level M c σ l t = shearedLevel w K s 0 (σ * c) l t ∧
        (deriv (shearedLevel w K s 0 (σ * c) l) t = 0 ∨ IsDouble K (K l t)) := fun l t ho hsp => by
      have hl : K l t 0 < 2 * r - 5 / 8 := hsp.elim (hlow hσ l t ho)
        fun hd => (h.low_of_isDouble ((hb.isDouble_iff l t).1 hd)).2
      have he := hb.level_eventuallyEq h (c := c) (σ := σ) hl
      exact ⟨he.eq_of_nhds, hsp.imp (fun h0 => he.deriv_eq.symm.trans h0) (hb.isDouble_iff l t).1⟩
    obtain ⟨ej, pj⟩ := hspec j θ hj sj
    obtain ⟨ek, pk⟩ := hspec k η hk sk
    rw [hb.planeProj_eq, hb.planeProj_eq,
      hb.planeProj_eq_of_level_eq h (hκ' hσ) pj pk (by rw [← ej, ← ek, e])]

end IsBentClosure

end FloerLinks.Sweep

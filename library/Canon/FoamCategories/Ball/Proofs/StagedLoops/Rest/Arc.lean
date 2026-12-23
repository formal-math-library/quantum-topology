/-
The turned arc of a bent rounded closure.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Bent
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedGraphsRotated

/-!
# The turned arc of a bent closure

From the middle of the gap on the right side, over the outermost return, to the middle of the gap
on the left side the bent closure is a turned arc: it lies in the half plane, outside the ball,
and turns one way about the origin.  The rest is in the ball.  Over the unit interval the arc is
at the height `4`, and it turns exactly twice along the axis, at the two upper corners.

## Main results

* `FloerLinks.Sweep.IsBentClosure.exists_turnedArc`: the arc, its radius and its two turns.
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot Set Filter Topology
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n r : ℕ} {w : List (Fin (r - 1) × Bool)} {K M : Link (𝓡 3) Space n} {s δ : ℝ}
  {p₀ : Fin r} {c₀ : Fin n} {turnOf : Bool → Fin r → Fin n × ℝ × ℝ} {T : Fin 6 → ℝ} {a b : ℝ}

/-- The place along the axis and the height. -/
private theorem hasDerivAt_axis (M : Link (𝓡 3) Space n) (j : Fin n) (k : Fin 3) (θ : ℝ) :
    HasDerivAt (fun t => M j t k) (deriv (fun t => M j t k) θ) θ :=
  ((contDiff_coord M j k).differentiable (by simp) θ).hasDerivAt

namespace IsBentClosure

variable (hb : IsBentClosure w K M s δ) (h : IsRoundedClosure w K p₀ c₀ turnOf T)
include hb h

omit hb in
/-- Between the corners of the outermost return the closure is high. -/
private theorem high_of_mem {θ : ℝ} (hθ : θ ∈ Icc (T 1) (T 4)) :
    2 * (r : ℝ) - 1 / 4 < K c₀ θ 0 := by
  have hz : ((p₀ : ℕ) : ℝ) = 0 := by simp [h.slot_zero]
  rcases le_total θ (T 2) with h₁ | h₁
  · have ht := h.turn true p₀
    rw [h.turn_right] at ht
    have := (abs_le.1 (ht.near_across θ ⟨hθ.1, h₁⟩)).1
    rw [hz] at this
    linarith
  rcases le_total θ (T 3) with h₂ | h₂
  · rw [(h.top θ ⟨h₁, h₂⟩).1]
    linarith
  · have ht := h.turn false p₀
    rw [h.turn_left] at ht
    have := (abs_le.1 (ht.near_across θ ⟨h₂, hθ.2⟩)).1
    rw [hz] at this
    linarith

/-- High up the bent closure is the sheared level and the shifted height. -/
private theorem eventually_high {θ : ℝ} (hθ : 2 * (r : ℝ) - 1 / 4 < K c₀ θ 0) :
    (fun t => M c₀ t 0) =ᶠ[𝓝 θ] shearedLevel w K s (4 - s / 2) 0 c₀ ∧
      (fun t => M c₀ t 1) =ᶠ[𝓝 θ] fun t => bentHeight (r := r) K s c₀ t + (4 - s / 2) := by
  have he : ∀ᶠ t in 𝓝 θ, 2 * (r : ℝ) - 1 / 4 < K c₀ t 0 :=
    (contDiff_coord K c₀ 0).continuous.continuousAt.eventually_const_lt hθ
  refine ⟨he.mono fun t ht => ?_, he.mono fun t ht => ?_⟩
  · show M c₀ t 0 = _
    rw [(hb.apply_high h (j := c₀) ht.le).1, shearedLevel]
    ring
  · exact (hb.apply_high h (j := c₀) ht.le).2.1

omit hb in
/-- The height before bending rises on the right side and falls on the left. -/
private theorem strictMono_sides (hs : 0 < s) :
    StrictMonoOn (fun t => bentHeight (r := r) K s c₀ t) (Icc (T 0) (T 1)) ∧
      StrictAntiOn (fun t => bentHeight (r := r) K s c₀ t) (Icc (T 4) (T 5)) := by
  have hd : ∀ t, HasDerivAt (fun t => bentHeight (r := r) K s c₀ t)
      (s * deriv (fun t => K c₀ t 0) t) t := fun t =>
    ((hasDerivAt_axis K c₀ 0 t).sub_const _).const_mul s
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_⟩ <;>
    rw [(hd t).deriv]
  · exact mul_pos hs (h.right_side t (interior_subset ht)).2
  · exact mul_neg_of_pos_of_neg hs (h.left_side t (interior_subset ht)).2

omit h in
/-- On the axis and the bands nothing is risen. -/
private theorem riseMap_zero : riseMap s 0 = 0 :=
  riseMap_of_le hb.scale_pos (by linarith [hb.scale_pos])

/-- The velocity on a side. -/
private theorem deriv_side {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {θ : ℝ}
    (ha : ∀ᶠ t in 𝓝 θ, alongBraid w K c₀ t = τ * halfLength w) :
    deriv (fun t => M c₀ t 0) θ =
        τ * (deriv (riseMap s) (bentHeight (r := r) K s c₀ θ) *
          (s * deriv (fun t => K c₀ t 0) θ)) ∧
      deriv (fun t => M c₀ t 1) θ =
        deriv (pressProfile δ) (riseMap s (bentHeight (r := r) K s c₀ θ)) *
          (deriv (riseMap s) (bentHeight (r := r) K s c₀ θ) *
            (s * deriv (fun t => K c₀ t 0) θ)) := by
  have hV : HasDerivAt (fun t => riseMap s (bentHeight (r := r) K s c₀ t))
      (deriv (riseMap s) (bentHeight (r := r) K s c₀ θ) *
        (s * deriv (fun t => K c₀ t 0) θ)) θ :=
    ((contDiff_riseMap.differentiable (by simp) _).hasDerivAt).comp θ
      (((hasDerivAt_axis K c₀ 0 θ).sub_const _).const_mul s)
  exact ⟨(((hV.const_add 1).const_mul τ).congr_of_eventuallyEq
      (ha.mono fun t ht => (hb.apply_side h hτ ht).1)).deriv,
    (((contDiff_pressProfile.differentiable (by simp) _).hasDerivAt.comp θ hV).congr_of_eventuallyEq
      (ha.mono fun t ht => (hb.apply_side h hτ ht).2.1)).deriv⟩

variable (ha : a ∈ Ioo (T 0) (T 1)) (ha' : K c₀ a 0 = gapMiddle r)
  (hb₁ : b ∈ Ioo (T 4) (T 5)) (hb' : K c₀ b 0 = gapMiddle r)
include ha ha' hb₁ hb'

/-- **Points of the arc**: above the axis, outside the ball, turning one way, and moving along
the axis except at the corners. -/
private theorem arc_point {θ : ℝ} (hθ : θ ∈ Ioo a b) :
    0 < M c₀ θ 1 ∧ M c₀ θ 1 ≤ 4 ∧
      deriv (fun t => M c₀ t 0) θ * M c₀ θ 1 - M c₀ θ 0 * deriv (fun t => M c₀ t 1) θ < 0 ∧
      (1 < |M c₀ θ 0| ∨ 1 < M c₀ θ 1) ∧ (|M c₀ θ 0| ≤ 1 → M c₀ θ 1 = 4) ∧
      (deriv (fun t => M c₀ t 0) θ = 0 → θ ∈ Icc (T 1) (T 2) ∨ θ ∈ Icc (T 3) (T 4)) := by
  have hs := hb.scale_pos
  have hs' := hb.scale_lt_one h
  have hA := h.halfLength_pos
  have hδ : δ ≤ 1 / 4 := by linarith [hb.band_small]
  obtain ⟨hmono, hanti⟩ := strictMono_sides h hs
  have hz : bentHeight (r := r) K s c₀ a = 0 ∧ bentHeight (r := r) K s c₀ b = 0 := by
    simp [bentHeight, ha', hb']
  obtain ⟨h01, h12, h23, h34, h45, -⟩ := h.ordered
  have hside : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ t,
      (∀ᶠ u in 𝓝 t, alongBraid w K c₀ u = τ * halfLength w) →
      0 < bentHeight (r := r) K s c₀ t → 0 < τ * deriv (fun u => K c₀ u 0) t →
      0 < M c₀ t 1 ∧ M c₀ t 1 ≤ 4 ∧
      deriv (fun u => M c₀ u 0) t * M c₀ t 1 - M c₀ t 0 * deriv (fun u => M c₀ u 1) t < 0 ∧
      1 < |M c₀ t 0| ∧ deriv (fun u => M c₀ u 0) t ≠ 0 := by
    intro τ hτ t hev hpos hd
    obtain ⟨e₀, e₁, -⟩ := hb.apply_side h hτ hev.self_of_nhds
    obtain ⟨d₀, d₁⟩ := hb.deriv_side h hτ hev
    set V := riseMap s (bentHeight (r := r) K s c₀ t) with hV
    have hV0 : 0 < V := by
      rw [hV, ← hb.riseMap_zero]
      exact strictMono_riseMap hs (by linarith) hpos
    have hV4 : V ≤ 4 := by
      refine ((strictMono_riseMap hs (by linarith)).monotone (hb.height_mem h c₀ t).2).trans ?_
      rw [riseMap_of_ge hs (by linarith)]
      linarith
    obtain ⟨hP0, hP1⟩ := pressProfile_of_pos (δ := δ) hV0
    have hrad := pressProfile_radial hb.band_pos hδ hV0
    have hr' := deriv_riseMap_pos hs (by linarith) (bentHeight (r := r) K s c₀ t)
    have hq : 0 < deriv (riseMap s) (bentHeight (r := r) K s c₀ t) *
        (s * (τ * deriv (fun u => K c₀ u 0) t)) := mul_pos hr' (mul_pos hs hd)
    rw [d₀, d₁, e₀, e₁]
    refine ⟨hP0, hP1.trans hV4, ?_, ?_, ?_⟩
    · have := mul_pos hq hrad
      linarith
    · rcases hτ with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
        linarith
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
        linarith
    · intro e
      have : τ * (deriv (riseMap s) (bentHeight (r := r) K s c₀ t) *
          (s * deriv (fun u => K c₀ u 0) t)) = deriv (riseMap s) (bentHeight (r := r) K s c₀ t) *
          (s * (τ * deriv (fun u => K c₀ u 0) t)) := by ring
      linarith
  rcases lt_or_ge θ (T 1) with h₁ | h₁
  · have hev : ∀ᶠ u in 𝓝 θ, alongBraid w K c₀ u = 1 * halfLength w := by
      filter_upwards [Ioo_mem_nhds (lt_trans ha.1 hθ.1) h₁] with u hu
      rw [one_mul]
      exact (h.right_side u (Ioo_subset_Icc_self hu)).1
    have hpos : 0 < bentHeight (r := r) K s c₀ θ := hz.1 ▸
      hmono ⟨ha.1.le, ha.2.le⟩ ⟨(lt_trans ha.1 hθ.1).le, h₁.le⟩ hθ.1
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := hside 1 (Or.inl rfl) θ hev hpos (by
      rw [one_mul]; exact (h.right_side θ ⟨(lt_trans ha.1 hθ.1).le, h₁.le⟩).2)
    exact ⟨g₁, g₂, g₃, Or.inl g₄, fun e => absurd e g₄.not_ge, fun e => absurd e g₅⟩
  rcases lt_or_ge (T 4) θ with h₄ | h₄
  · have hev : ∀ᶠ u in 𝓝 θ, alongBraid w K c₀ u = -1 * halfLength w := by
      filter_upwards [Ioo_mem_nhds h₄ (lt_trans hθ.2 hb₁.2)] with u hu
      rw [neg_one_mul]
      exact (h.left_side u (Ioo_subset_Icc_self hu)).1
    have hpos : 0 < bentHeight (r := r) K s c₀ θ := hz.2 ▸
      hanti ⟨h₄.le, (lt_trans hθ.2 hb₁.2).le⟩ ⟨hb₁.1.le, hb₁.2.le⟩ hθ.2
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := hside (-1) (Or.inr rfl) θ hev hpos (by
      linarith [(h.left_side θ ⟨h₄.le, (lt_trans hθ.2 hb₁.2).le⟩).2])
    exact ⟨g₁, g₂, g₃, Or.inl g₄, fun e => absurd e g₄.not_ge, fun e => absurd e g₅⟩
  have hhigh := high_of_mem h ⟨h₁, h₄⟩
  obtain ⟨f₀, f₁⟩ := hb.eventually_high h hhigh
  have hY : HasDerivAt (fun t => bentHeight (r := r) K s c₀ t + (4 - s / 2))
      (s * deriv (fun t => K c₀ t 0) θ) θ :=
    (((hasDerivAt_axis K c₀ 0 θ).sub_const _).const_mul s).add_const _
  rw [f₀.deriv_eq, f₀.eq_of_nhds, f₁.deriv_eq, f₁.eq_of_nhds, hY.deriv, deriv_shearedLevel,
    shearedLevel, sub_zero, zero_mul, sub_zero]
  obtain ⟨hY₀, hY₁⟩ := hb.height_mem h c₀ θ
  have hY₂ : 0 < bentHeight (r := r) K s c₀ θ := by
    rw [bentHeight, gapMiddle]
    exact mul_pos hs (by linarith)
  set Y := bentHeight (r := r) K s c₀ θ + (4 - s / 2) with hYdef
  have hY3 : 7 / 2 < Y := by linarith
  set du := deriv (alongBraid w K c₀) θ
  set dx := deriv (fun t => K c₀ t 0) θ
  set u := alongBraid w K c₀ θ
  have key : du ≤ 0 → 0 ≤ u * dx → (du ≠ 0 ∨ u * dx ≠ 0) →
      (du / halfLength w * (1 + Y) + u / halfLength w * (s * dx)) * Y -
        u / halfLength w * (1 + Y) * (s * dx) < 0 := fun hdu hud hne => by
    have e : (du / halfLength w * (1 + Y) + u / halfLength w * (s * dx)) * Y -
        u / halfLength w * (1 + Y) * (s * dx) =
        (du * ((1 + Y) * Y) - s * (u * dx)) / halfLength w := by ring
    rw [e, div_neg_iff]
    refine Or.inr ⟨?_, hA⟩
    rcases hne with hne | hne
    · nlinarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne hdu hne)
        (show 0 < (1 + Y) * Y by positivity), mul_nonneg hs.le hud]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hdu
        (show 0 ≤ (1 + Y) * Y by positivity), mul_pos hs (lt_of_le_of_ne hud (Ne.symm hne))]
  have hfar : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → |u - τ * halfLength w| ≤ 1 / 4 →
      1 < |u / halfLength w * (1 + Y)| ∧ 0 < τ * u := fun τ hτ hu => by
    have h1 : 1 ≤ halfLength w := h.one_le_r.trans h.le_halfLength
    obtain ⟨u₁, u₂⟩ := abs_le.1 hu
    have h2 : 3 / 4 * halfLength w ≤ τ * u := by rcases hτ with rfl | rfl <;> linarith
    refine ⟨?_, by linarith⟩
    rw [abs_mul, abs_div, abs_of_pos hA, abs_of_pos (by linarith : 0 < 1 + Y)]
    have h3 : 3 / 4 ≤ |u| / halfLength w := by
      rw [le_div_iff₀ hA]
      rcases hτ with rfl | rfl <;> linarith [le_abs_self u, neg_le_abs u]
    nlinarith
  have hz₀ : ((p₀ : ℕ) : ℝ) = 0 := by simp [h.slot_zero]
  refine ⟨by linarith, by linarith, ?_⟩
  rcases lt_or_ge θ (T 2) with h₂ | h₂
  · have ht := h.turn true p₀
    rw [h.turn_right] at ht
    have hm : θ ∈ Icc (T 1) (T 2) := ⟨h₁, h₂.le⟩
    have hn := ht.near_along θ hm
    have hv := ht.vertical θ hm
    simp only [sideSign, if_true, one_mul, hz₀, sub_zero] at hn hv
    obtain ⟨g₁, g₂⟩ := hfar 1 (Or.inl rfl) (by rwa [one_mul])
    rw [one_mul] at g₂
    refine ⟨key (ht.backwards θ hm) (mul_nonneg g₂.le hv) ?_, Or.inr (by linarith),
      fun e => absurd e g₁.not_ge, fun _ => Or.inl hm⟩
    exact (ht.moves θ hm).imp_right fun e => mul_ne_zero g₂.ne' e
  rcases lt_or_ge (T 3) θ with h₃ | h₃
  · have ht := h.turn false p₀
    rw [h.turn_left] at ht
    have hm : θ ∈ Icc (T 3) (T 4) := ⟨h₃.le, h₄⟩
    have hn := ht.near_along θ hm
    have hv := ht.vertical θ hm
    simp only [sideSign, Bool.false_eq_true, if_false, hz₀, sub_zero] at hn hv
    obtain ⟨g₁, g₂⟩ := hfar (-1) (Or.inr rfl) (by simpa using hn)
    have g₂' : u < 0 := by linarith
    refine ⟨key (ht.backwards θ hm) (mul_nonneg_of_nonpos_of_nonpos g₂'.le (by linarith)) ?_,
      Or.inr (by linarith), fun e => absurd e g₁.not_ge, fun _ => Or.inr hm⟩
    exact (ht.moves θ hm).imp_right fun e => mul_ne_zero g₂'.ne e
  obtain ⟨hx, hdu⟩ := h.top θ ⟨h₂, h₃⟩
  have hY4 : Y = 4 := by
    rw [hYdef, bentHeight, gapMiddle, hx]
    ring
  rcases eq_or_lt_of_le h₂ with e₂ | e₂
  · have ht := h.turn true p₀
    rw [h.turn_right] at ht
    have hm : θ ∈ Icc (T 1) (T 2) := ⟨h₁, e₂.ge⟩
    have hv := ht.vertical θ hm
    have hn := ht.near_along θ hm
    simp only [sideSign, if_true, one_mul, hz₀, sub_zero] at hn hv
    obtain ⟨-, g₂⟩ := hfar 1 (Or.inl rfl) (by rwa [one_mul])
    rw [one_mul] at g₂
    exact ⟨key hdu.le (mul_nonneg g₂.le hv) (Or.inl hdu.ne), Or.inr (by linarith), fun _ => hY4,
      fun _ => Or.inl hm⟩
  rcases eq_or_lt_of_le h₃ with e₃ | e₃
  · have ht := h.turn false p₀
    rw [h.turn_left] at ht
    have hm : θ ∈ Icc (T 3) (T 4) := ⟨e₃.ge, h₄⟩
    have hv := ht.vertical θ hm
    have hn := ht.near_along θ hm
    simp only [sideSign, Bool.false_eq_true, if_false, hz₀, sub_zero] at hn hv
    obtain ⟨-, g₂⟩ := hfar (-1) (Or.inr rfl) (by simpa using hn)
    exact ⟨key hdu.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      (Or.inl hdu.ne), Or.inr (by linarith), fun _ => hY4, fun _ => Or.inr hm⟩
  have hdx : dx = 0 := by
    have he : (fun t => K c₀ t 0) =ᶠ[𝓝 θ] fun _ => 2 * (r : ℝ) := by
      filter_upwards [Ioo_mem_nhds e₂ e₃] with t ht
      exact (h.top t (Ioo_subset_Icc_self ht)).1
    simp only [dx, he.deriv_eq, deriv_const]
  refine ⟨key hdu.le (by rw [hdx, mul_zero]) (Or.inl hdu.ne), Or.inr (by linarith), fun _ => hY4,
    fun e => absurd e (ne_of_lt ?_)⟩
  rw [hdx, mul_zero, mul_zero, add_zero]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hdu hA) (by linarith)

/-- **Points off the arc** are in the ball. -/
private theorem off_point {j : Fin n} {θ : ℝ} (hoff : OffArc c₀ a b j θ) :
    M j θ 0 ^ 2 + M j θ 1 ^ 2 + M j θ 2 ^ 2 ≤ 1 := by
  have hs := hb.scale_pos
  obtain ⟨hmono, hanti⟩ := strictMono_sides h hs
  obtain ⟨h01, h12, h23, h34, h45, h50⟩ := h.ordered
  have hside : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ t ∈ Icc (T 0) (T 5),
      alongBraid w K c₀ t = τ * halfLength w → bentHeight (r := r) K s c₀ t ≤ 0 →
      M c₀ t 0 ^ 2 + M c₀ t 1 ^ 2 + M c₀ t 2 ^ 2 ≤ 1 := fun τ hτ t ht hu hneg => by
    obtain ⟨e₀, e₁, e₂⟩ := hb.apply_side h hτ hu
    rw [e₀, e₁, e₂, h.flat t ht, riseMap_of_le hs (by linarith)]
    obtain ⟨p₁, p₂⟩ := pressProfile_of_nonpos (δ := δ) hneg
    have h₁ := hb.neg_quarter_le h (j := c₀) (θ := t)
    have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have h₂ : pressProfile δ (bentHeight (r := r) K s c₀ t) ^ 2 ≤
        bentHeight (r := r) K s c₀ t ^ 2 := by nlinarith
    rw [mul_pow, hτ2, mul_zero]
    nlinarith
  have hz : bentHeight (r := r) K s c₀ a = 0 ∧ bentHeight (r := r) K s c₀ b = 0 := by
    simp [bentHeight, ha', hb']
  have hlow : (∀ z : ℤ, j ≠ c₀ ∨ θ + z * (2 * Real.pi) ∉ Icc (T 0) (T 5)) →
      M j θ 0 ^ 2 + M j θ 1 ^ 2 + M j θ 2 ^ 2 ≤ 1 := fun hl => by
    have hx := h.low j θ hl
    obtain ⟨e₀, e₁, e₂⟩ := hb.apply_low h (j := j) (θ := θ) (by linarith)
    rw [e₀, e₁, e₂]
    set Y := bentHeight (r := r) K s j θ with hY
    have h₁ : -(1 / 4) ≤ Y := hb.neg_quarter_le h
    have h₂ : Y ≤ -(3 / 8 * s) := by
      rw [hY, bentHeight, gapMiddle]
      nlinarith [mul_le_mul_of_nonneg_left hx hs.le]
    have h₃ : (alongBraid w K j θ / halfLength w) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos h.halfLength_pos]
      exact (div_le_one h.halfLength_pos).2 (h.along_le j θ)
    have h₄ : (K j θ 2) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (h.height_le j θ)
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (1 + Y)),
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg s), hb.scale_lt_one h]
  rcases hoff with hj | ⟨hb2, ha2⟩
  · exact hlow fun _ => Or.inl hj
  rcases eq_or_ne j c₀ with rfl | hj
  swap
  · exact hlow fun _ => Or.inl hj
  rcases le_or_gt θ (T 5) with h5 | h5
  · have h4 : θ ∈ Icc (T 4) (T 5) := ⟨hb₁.1.le.trans hb2, h5⟩
    refine hside (-1) (Or.inr rfl) θ ⟨(by linarith [h4.1]), h5⟩ ?_ ?_
    · rw [neg_one_mul]
      exact (h.left_side θ h4).1
    · exact hz.2 ▸ hanti.antitoneOn ⟨hb₁.1.le, hb₁.2.le⟩ h4 hb2
  rcases le_or_gt (T 0 + 2 * Real.pi) θ with h0 | h0
  · have h1 : θ - 2 * Real.pi ∈ Icc (T 0) (T 1) := ⟨by linarith, by linarith [ha.2]⟩
    have hper : M j θ = M j (θ - 2 * Real.pi) := ((M.periodic j).sub_eq θ).symm
    rw [hper]
    refine hside 1 (Or.inl rfl) _ ⟨h1.1, by linarith [h1.2]⟩ ?_ ?_
    · rw [one_mul]
      exact (h.right_side _ h1).1
    · exact hz.1 ▸ hmono.monotoneOn h1 ⟨ha.1.le, ha.2.le⟩ (by linarith)
  refine hlow fun z => Or.inr fun hz' => ?_
  rcases le_or_gt 0 z with hz0 | hz0
  · have : (0 : ℝ) ≤ z * (2 * Real.pi) :=
      mul_nonneg (by exact_mod_cast hz0) (by linarith [Real.pi_pos])
    linarith [hz'.2]
  · have : (z : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : z ≤ -1)) (by linarith [Real.pi_pos])
    linarith [hz'.1]

/-- The ends of the arc are on the axis, flat to the outside. -/
private theorem arc_ends :
    M c₀ a 0 = 1 ∧ M c₀ b 0 = -1 ∧ (∀ᶠ t in 𝓝 a, t ≤ a → M c₀ t 1 = 0) ∧
      ∀ᶠ t in 𝓝 b, b ≤ t → M c₀ t 1 = 0 := by
  have hs := hb.scale_pos
  have hδ : δ ≤ 1 / 2 := by linarith [hb.band_small, hb.scale_lt_one h]
  obtain ⟨hmono, hanti⟩ := strictMono_sides h hs
  have hz : bentHeight (r := r) K s c₀ a = 0 ∧ bentHeight (r := r) K s c₀ b = 0 := by
    simp [bentHeight, ha', hb']
  have hc : ∀ t, ContinuousAt (fun u => bentHeight (r := r) K s c₀ u) t := fun t =>
    (((contDiff_coord K c₀ 0).continuous.sub continuous_const).const_mul s).continuousAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hb.apply_side h (Or.inl rfl)
      (by rw [one_mul]; exact (h.right_side a (Ioo_subset_Icc_self ha)).1)).1,
        hz.1, hb.riseMap_zero]
    norm_num
  · rw [(hb.apply_side h (Or.inr rfl)
      (by rw [neg_one_mul]; exact (h.left_side b (Ioo_subset_Icc_self hb₁)).1)).1, hz.2,
      hb.riseMap_zero]
    norm_num
  · filter_upwards [Ioo_mem_nhds ha.1 ha.2, (hc a).eventually_const_lt
      (show -δ < bentHeight (r := r) K s c₀ a by rw [hz.1]; linarith [hb.band_pos])]
        with t ht hn hle
    have h0 : bentHeight (r := r) K s c₀ t ≤ 0 :=
      hz.1 ▸ hmono.monotoneOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ha) hle
    rw [(hb.apply_side h (Or.inl rfl)
      (by rw [one_mul]; exact (h.right_side t (Ioo_subset_Icc_self ht)).1)).2.1,
      riseMap_of_le hs (by linarith), pressProfile_of_flat hb.band_pos hδ hn.le h0]
  · filter_upwards [Ioo_mem_nhds hb₁.1 hb₁.2, (hc b).eventually_const_lt
      (show -δ < bentHeight (r := r) K s c₀ b by rw [hz.2]; linarith [hb.band_pos])]
        with t ht hn hle
    have h0 : bentHeight (r := r) K s c₀ t ≤ 0 :=
      hz.2 ▸ hanti.antitoneOn (Ioo_subset_Icc_self hb₁) (Ioo_subset_Icc_self ht) hle
    rw [(hb.apply_side h (Or.inr rfl)
      (by rw [neg_one_mul]; exact (h.left_side t (Ioo_subset_Icc_self ht)).1)).2.1,
      riseMap_of_le hs (by linarith), pressProfile_of_flat hb.band_pos hδ hn.le h0]

/-- The arc has a radius. -/
private theorem exists_radius :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Function.Periodic ρ (2 * Real.pi) ∧
      (∀ θ ∈ Icc a b, ρ θ = M c₀ θ 1) ∧ (∀ θ ∈ Icc b (a + 2 * Real.pi), ρ θ = 0) ∧
      ∀ θ, ρ θ ≤ 4 := by
  obtain ⟨h01, h12, h23, h34, h45, h50⟩ := h.ordered
  obtain ⟨-, -, hfa, hfb⟩ := hb.arc_ends h ha ha' hb₁ hb'
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hab : a < b := by linarith [ha.2, hb₁.1]
  have hbp : b < a + 2 * Real.pi := by linarith [hb₁.2, ha.1]
  have hza : M c₀ a 1 = 0 := hfa.self_of_nhds le_rfl
  have hzb : M c₀ b 1 = 0 := hfb.self_of_nhds le_rfl
  set ρ : ℝ → ℝ := fun θ => if toIcoMod hp a θ ≤ b then M c₀ (toIcoMod hp a θ) 1 else 0 with hρ
  have hper : Function.Periodic ρ (2 * Real.pi) := fun θ => by
    simp only [hρ, toIcoMod_add_right]
  have hid : ∀ θ ∈ Ico a (a + 2 * Real.pi), toIcoMod hp a θ = θ := fun θ hθ =>
    (toIcoMod_eq_self hp).2 hθ
  have harc : ∀ θ ∈ Icc a b, ρ θ = M c₀ θ 1 := fun θ hθ => by
    simp only [hρ, hid θ ⟨hθ.1, hθ.2.trans_lt hbp⟩, hθ.2, if_true]
  have hrest : ∀ θ ∈ Icc b (a + 2 * Real.pi), ρ θ = 0 := fun θ hθ => by
    rcases hθ.2.lt_or_eq with h1 | h1
    · rcases hθ.1.lt_or_eq with h2 | h2
      · simp only [hρ, hid θ ⟨by linarith, h1⟩, not_le.2 h2, if_false]
      · rw [← h2, harc b (right_mem_Icc.2 hab.le), hzb]
    · rw [h1, hper a, harc a (left_mem_Icc.2 hab.le), hza]
  refine ⟨ρ, contDiff_iff_contDiffAt.2 fun θ => ?_, hper, harc, hrest, fun θ => ?_⟩
  · have hloc : ∀ u ∈ Ico a (a + 2 * Real.pi), ContDiffAt ℝ ∞ ρ u := fun u hu => by
      have hsm : ContDiffAt ℝ ∞ (fun t => M c₀ t 1) u := (contDiff_coord M c₀ 1).contDiffAt
      rcases lt_trichotomy u b with hub | hub | hub
      · refine hsm.congr_of_eventuallyEq ?_
        rcases hu.1.lt_or_eq with hau | hau
        · filter_upwards [Ioo_mem_nhds hau hub] with t ht
          exact harc t (Ioo_subset_Icc_self ht)
        · subst hau
          filter_upwards [hfa, Ioo_mem_nhds (by linarith : b - 2 * Real.pi < a) hub] with t ht hm
          rcases le_or_gt a t with hat | hat
          · exact harc t ⟨hat, hm.2.le⟩
          · rw [← hper t, hrest _ ⟨by linarith [hm.1], by linarith⟩, ht hat.le]
      · subst hub
        refine hsm.congr_of_eventuallyEq ?_
        filter_upwards [hfb, Ioo_mem_nhds hab hbp] with t ht hm
        rcases le_or_gt t u with htb | htb
        · exact harc t ⟨hm.1.le, htb⟩
        · rw [hrest t ⟨htb.le, hm.2.le⟩, ht htb.le]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hub hu.2] with t ht
        exact hrest t ⟨ht.1.le, ht.2.le⟩
    have hsh : ρ = fun t => ρ (t - toIcoDiv hp a θ • (2 * Real.pi)) :=
      funext fun t => (hper.sub_zsmul_eq _).symm
    rw [hsh]
    have := hloc _ (toIcoMod_mem_Ico hp a θ)
    exact ContDiffAt.comp θ (g := ρ) (f := fun t => t - toIcoDiv hp a θ • (2 * Real.pi))
      this (contDiffAt_id.sub contDiffAt_const)
  · simp only [hρ]
    split_ifs with hle
    · rcases (toIcoMod_mem_Ico hp a θ).1.lt_or_eq with h1 | h1
      · rcases hle.lt_or_eq with h2 | h2
        · exact (hb.arc_point h ha ha' hb₁ hb' ⟨h1, h2⟩).2.1
        · rw [h2, hzb]; norm_num
      · rw [← h1, hza]; norm_num
    · norm_num

/-- **The turned arc**, its radius and its two turns. -/
theorem exists_turnedArc :
    ∃ (L : Link (𝓡 3) Space n) (ρ : ℝ → ℝ) (θ₁ θ₂ : ℝ),
      IsTurnedArc L c₀ a b ∧ IsArcRadius L c₀ a b ρ ∧ (∀ j θ, M j θ = cycleMap (L j θ)) ∧
      M c₀ a 0 = 1 ∧ M c₀ b 0 = -1 ∧
      (∀ θ ∈ Ioo a b, |M c₀ θ 0| ≤ 1 → ρ θ = 4) ∧ (∀ θ, ρ θ ≤ 4) ∧
      (a < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < b) ∧ (2 < M c₀ θ₁ 0 ∧ M c₀ θ₂ 0 < -2) ∧
      (∀ θ ∈ Icc a b, deriv (fun u => M c₀ u 0) θ = 0 → θ = θ₁ ∨ θ = θ₂) ∧
      ∀ θ, θ = θ₁ ∨ θ = θ₂ → deriv (fun u => M c₀ u 0) θ = 0 ∧
        deriv (deriv fun u => M c₀ u 0) θ ≠ 0 ∧ deriv ρ θ ≠ 0 := by
  have hs := hb.scale_pos
  obtain ⟨h01, h12, h23, h34, h45, h50⟩ := h.ordered
  have hab : a < b := by linarith [ha.2, hb₁.1]
  have hbp : b < a + 2 * Real.pi := by linarith [hb₁.2, ha.1]
  obtain ⟨hMa, hMb, hfa, hfb⟩ := hb.arc_ends h ha ha' hb₁ hb'
  have hza : M c₀ a 1 = 0 := hfa.self_of_nhds le_rfl
  have hzb : M c₀ b 1 = 0 := hfb.self_of_nhds le_rfl
  obtain ⟨ρ, hρs, hρp, hρarc, hρoff, hρle⟩ := hb.exists_radius h ha ha' hb₁ hb'
  set back : Space →L[ℝ] Space := cycleMap.comp cycleMap with hback
  have hbk : ∀ p, cycleMap (back p) = p := fun p => by
    simp only [hback, ContinuousLinearMap.comp_apply, cycleMap_apply]
    ext k; fin_cases k <;> simp
  have hcd : ∀ j, ContDiff ℝ ∞ fun t => back (M j t) := fun j =>
    back.contDiff.comp (M.contDiff j)
  let L : Link (𝓡 3) Space n := Knot.Link.ofContDiff (fun j t => back (M j t)) hcd
    (fun j t => by simp [M.periodic j t])
    (fun j t h0 => M.deriv_ne_zero j t (by
      have hd := (back.hasFDerivAt).comp_hasDerivAt t
        (((M.contDiff j).differentiable (by simp)) t).hasDerivAt
      rw [← hbk (deriv (M j) t), ← hd.deriv, show back ∘ M j = fun u => back (M j u) from rfl, h0,
        map_zero]))
    (fun i j u v e => M.injective (by rw [← hbk (M i u), ← hbk (M j v), e]))
  have hL : ∀ j t, L j t = back (M j t) := fun j t => rfl
  have hcoord : ∀ j t, L j t 0 = M j t 1 ∧ L j t 1 = M j t 2 ∧ L j t 2 = M j t 0 := fun j t => by
    simp [hL, hback, cycleMap_apply]
  have hnorm : ∀ j t, ‖L j t‖ ^ 2 = M j t 0 ^ 2 + M j t 1 ^ 2 + M j t 2 ^ 2 := fun j t => by
    obtain ⟨c0, c1, c2⟩ := hcoord j t
    rw [norm_sq_eq_sum_three, c0, c1, c2]
    ring
  -- the slope of the arc
  set q : ℝ → ℝ := fun t => M c₀ t 0 / M c₀ t 1 with hq
  have hqa : StrictAntiOn q (Ioo a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo a b) (fun t ht => ?_) fun t ht => ?_
    · exact ((contDiff_coord M c₀ 0).continuous.continuousAt.div
        (contDiff_coord M c₀ 1).continuous.continuousAt
        (hb.arc_point h ha ha' hb₁ hb' ht).1.ne').continuousWithinAt
    · rw [interior_Ioo] at ht
      obtain ⟨hy, -, hneg, -⟩ := hb.arc_point h ha ha' hb₁ hb' ht
      rw [show deriv q t = _ from
        ((hasDerivAt_axis M c₀ 0 t).div (hasDerivAt_axis M c₀ 1 t) hy.ne').deriv]
      exact div_neg_of_neg_of_pos hneg (by positivity)
  have houtn : ∀ t ∈ Ioo a b, 1 < ‖L c₀ t‖ := fun t ht => by
    rw [← one_lt_sq_iff₀ (norm_nonneg _), hnorm]
    rcases (hb.arc_point h ha ha' hb₁ hb' ht).2.2.2.1 with h1 | h1
    · nlinarith [sq_abs (M c₀ t 0), sq_nonneg (M c₀ t 1), sq_nonneg (M c₀ t 2)]
    · nlinarith [sq_nonneg (M c₀ t 0), sq_nonneg (M c₀ t 2)]
  have hne : ∀ t ∈ Icc a b, L c₀ t ≠ 0 := fun t ht e => by
    rcases ht.1.lt_or_eq with h1 | h1
    · rcases ht.2.lt_or_eq with h2 | h2
      · have := houtn t ⟨h1, h2⟩
        rw [e, norm_zero] at this
        linarith
      · have := (hcoord c₀ t).2.2
        rw [e, h2, hMb] at this
        simp at this
    · have := (hcoord c₀ t).2.2
      rw [e, ← h1, hMa] at this
      simp at this
  have hinj : InjOn (fun t => ‖L c₀ t‖⁻¹ • L c₀ t) (Icc a b) := fun u hu v hv e => by
    set nu := ‖L c₀ u‖⁻¹
    set nv := ‖L c₀ v‖⁻¹
    have hnu : 0 < nu := inv_pos.2 (norm_pos_iff.2 (hne u hu))
    have hnv : 0 < nv := inv_pos.2 (norm_pos_iff.2 (hne v hv))
    have e0 : nu * M c₀ u 1 = nv * M c₀ v 1 := by
      simpa [(hcoord c₀ u).1, (hcoord c₀ v).1] using congrArg (fun p : Space => p 0) e
    have e2 : nu * M c₀ u 0 = nv * M c₀ v 0 := by
      simpa [(hcoord c₀ u).2.2, (hcoord c₀ v).2.2] using congrArg (fun p : Space => p 2) e
    have hpos : ∀ t ∈ Icc a b, 0 ≤ M c₀ t 1 ∧ (M c₀ t 1 = 0 → t = a ∨ t = b) := fun t ht => by
      rcases ht.1.lt_or_eq with h1 | h1
      · rcases ht.2.lt_or_eq with h2 | h2
        · have := (hb.arc_point h ha ha' hb₁ hb' ⟨h1, h2⟩).1
          exact ⟨this.le, fun e => absurd e this.ne'⟩
        · rw [h2]; exact ⟨hzb.ge, fun _ => Or.inr rfl⟩
      · rw [← h1]; exact ⟨hza.ge, fun _ => Or.inl rfl⟩
    by_cases h0 : M c₀ u 1 = 0
    · have h0' : M c₀ v 1 = 0 := by
        rw [h0, mul_zero] at e0
        exact (mul_eq_zero.1 e0.symm).resolve_left hnv.ne'
      rcases (hpos u hu).2 h0 with rfl | rfl <;> rcases (hpos v hv).2 h0' with rfl | rfl
      · rfl
      · rw [hMa, hMb] at e2; linarith
      · rw [hMa, hMb] at e2; linarith
      · rfl
    · have hu1 : 0 < M c₀ u 1 := lt_of_le_of_ne (hpos u hu).1 (Ne.symm h0)
      have hv1 : 0 < M c₀ v 1 :=
        pos_of_mul_pos_right (e0 ▸ mul_pos hnu hu1) hnv.le
      have hint : ∀ t ∈ Icc a b, 0 < M c₀ t 1 → t ∈ Ioo a b := fun t ht h1 =>
        ⟨lt_of_le_of_ne ht.1 fun e => by rw [← e, hza] at h1; exact lt_irrefl _ h1,
          lt_of_le_of_ne ht.2 fun e => by rw [e, hzb] at h1; exact lt_irrefl _ h1⟩
      refine hqa.injOn (hint u hu hu1) (hint v hv hv1) ?_
      show M c₀ u 0 / M c₀ u 1 = M c₀ v 0 / M c₀ v 1
      rw [← mul_div_mul_left (M c₀ u 0) (M c₀ u 1) hnu.ne', e0, e2,
        mul_div_mul_left _ _ hnv.ne']
  have harc : IsTurnedArc L c₀ a b :=
    { lt := hab
      lt_period := hbp
      outside := houtn
      inside := fun j t ht => by
        rw [← sq_le_one_iff₀ (norm_nonneg _), hnorm]
        exact hb.off_point h ha ha' hb₁ hb' ht
      plane := fun t ht => by
        rw [(hcoord c₀ t).2.1, hb.value, h.flat t ⟨by linarith [ha.1, ht.1],
          by linarith [hb₁.2, ht.2]⟩]
        simp
      side := fun t ht => by
        rw [(hcoord c₀ t).1]
        exact (hb.arc_point h ha ha' hb₁ hb' ht).1
      axis_start := by rw [(hcoord c₀ a).1, hza]
      axis_finish := by rw [(hcoord c₀ b).1, hzb]
      injOn := hinj }
  have hrad : IsArcRadius L c₀ a b ρ :=
    ⟨hρs, hρp, fun t ht => (hρarc t ht).trans (hcoord c₀ t).1.symm, hρoff⟩
  -- the two turns
  have hturn : ∀ (right : Bool) (lo hi : ℝ), turnOf right p₀ = (c₀, lo, hi) →
      T 1 ≤ lo → hi ≤ T 4 →
      ∃ t ∈ Ioo lo hi, deriv (fun u => M c₀ u 0) t = 0 ∧
        deriv (deriv fun u => M c₀ u 0) t ≠ 0 ∧ deriv ρ t ≠ 0 ∧
        (2 < sideSign right * M c₀ t 0) ∧
        ∀ u ∈ Icc lo hi, deriv (fun v => M c₀ v 0) u = 0 → u = t := by
    intro right lo hi he hlo hhi
    have ht := h.turn right p₀
    rw [he] at ht
    have hY : ∀ t ∈ Icc lo hi, 7 / 2 < bentHeight (r := r) K s c₀ t + (4 - s / 2) := fun t ht => by
      have := high_of_mem h (θ := t) ⟨hlo.trans ht.1, ht.2.trans hhi⟩
      have h2 : 0 ≤ bentHeight (r := r) K s c₀ t := by
        rw [bentHeight, gapMiddle]
        exact mul_nonneg hs.le (by linarith)
      linarith [hb.scale_lt_one h]
    obtain ⟨t, htm, t₁, t₂, t₃, tu⟩ := ht.existsUnique_turn h hs (κ := 0) (C := 4 - s / 2)
      (by simp) fun u hu => by linarith [hY u hu]
    have hd : ∀ u ∈ Icc lo hi, deriv (fun v => M c₀ v 0) u =
        deriv (shearedLevel w K s (4 - s / 2) 0 c₀) u := fun u hu =>
      (hb.eventually_high h (high_of_mem h ⟨hlo.trans hu.1, hu.2.trans hhi⟩)).1.deriv_eq
    have htm' := Ioo_subset_Icc_self htm
    obtain ⟨f₀, f₁⟩ := hb.eventually_high h
      (high_of_mem h ⟨hlo.trans htm'.1, htm'.2.trans hhi⟩)
    refine ⟨t, htm, (hd t htm').trans t₁, ?_, ?_, ?_,
      fun u hu hu0 => tu u hu ((hd u hu).symm.trans hu0)⟩
    · rw [f₀.deriv.deriv_eq]
      exact t₂
    · have hin : t ∈ Ioo a b := ⟨by linarith [ha.2, htm.1], by linarith [hb₁.1, htm.2]⟩
      have he : ρ =ᶠ[𝓝 t] fun v => bentHeight (r := r) K s c₀ v + (4 - s / 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hin, f₁] with v hv hv'
        rw [hρarc v (Ioo_subset_Icc_self hv), hv']
      have hB : HasDerivAt (fun v => bentHeight (r := r) K s c₀ v + (4 - s / 2))
          (s * deriv (fun v => K c₀ v 0) t) t :=
        (((hasDerivAt_axis K c₀ 0 t).sub_const _).const_mul s).add_const _
      rw [he.deriv_eq, hB.deriv]
      exact mul_ne_zero hs.ne' t₃
    · rw [f₀.eq_of_nhds, shearedLevel, zero_mul, sub_zero]
      have hn := ht.near_along t htm'
      rw [h.slot_zero, Nat.cast_zero, sub_zero] at hn
      have h1 : 1 ≤ halfLength w := h.one_le_r.trans h.le_halfLength
      have h3 : 3 / 4 ≤ sideSign right * (alongBraid w K c₀ t / halfLength w) := by
        rw [← mul_div_assoc, le_div_iff₀ h.halfLength_pos]
        cases right <;> simp [sideSign] at hn ⊢ <;> linarith [(abs_le.1 hn).1, (abs_le.1 hn).2]
      nlinarith [hY t htm']
  obtain ⟨θ₁, m₁, z₁, w₁, r₁, f₁, u₁⟩ := hturn true (T 1) (T 2) h.turn_right le_rfl (by linarith)
  obtain ⟨θ₂, m₂, z₂, w₂, r₂, f₂, u₂⟩ := hturn false (T 3) (T 4) h.turn_left (by linarith) le_rfl
  simp only [sideSign, if_true, one_mul, Bool.false_eq_true, if_false] at f₁ f₂
  refine ⟨L, ρ, θ₁, θ₂, harc, hrad, fun j t => by rw [hL, hbk], hMa, hMb,
    fun t ht h1 => (hρarc t (Ioo_subset_Icc_self ht)).trans
      ((hb.arc_point h ha ha' hb₁ hb' ht).2.2.2.2.1 h1), hρle,
    ⟨by linarith [ha.2, m₁.1], by linarith [m₁.2, m₂.1], by linarith [hb₁.1, m₂.2]⟩,
    ⟨f₁, by linarith⟩, fun t ht h0 => ?_, fun t ht => by
      rcases ht with rfl | rfl
      exacts [⟨z₁, w₁, r₁⟩, ⟨z₂, w₂, r₂⟩]⟩
  rcases ht.1.lt_or_eq with h1 | h1
  · rcases ht.2.lt_or_eq with h2 | h2
    · rcases (hb.arc_point h ha ha' hb₁ hb' ⟨h1, h2⟩).2.2.2.2.2 h0 with hm | hm
      exacts [Or.inl (u₁ t hm h0), Or.inr (u₂ t hm h0)]
    · have hev : ∀ᶠ u in 𝓝 b, alongBraid w K c₀ u = -1 * halfLength w := by
        filter_upwards [Ioo_mem_nhds hb₁.1 hb₁.2] with u hu
        rw [neg_one_mul]
        exact (h.left_side u (Ioo_subset_Icc_self hu)).1
      rw [h2, (hb.deriv_side h (Or.inr rfl) hev).1] at h0
      exact absurd h0 (mul_ne_zero (by norm_num) (mul_ne_zero
        (deriv_riseMap_pos hs (by linarith [hb.scale_lt_one h]) _).ne'
        (mul_ne_zero hs.ne' (h.left_side b (Ioo_subset_Icc_self hb₁)).2.ne)))
  · have hev : ∀ᶠ u in 𝓝 a, alongBraid w K c₀ u = 1 * halfLength w := by
      filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
      rw [one_mul]
      exact (h.right_side u (Ioo_subset_Icc_self hu)).1
    rw [← h1, (hb.deriv_side h (Or.inl rfl) hev).1] at h0
    exact absurd h0 (mul_ne_zero one_ne_zero (mul_ne_zero
      (deriv_riseMap_pos hs (by linarith [hb.scale_lt_one h]) _).ne'
      (mul_ne_zero hs.ne' (h.right_side a (Ioo_subset_Icc_self ha)).2.ne')))

end IsBentClosure

end FloerLinks.Sweep

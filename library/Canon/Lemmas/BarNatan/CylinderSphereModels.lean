/-
Model spheres and a torus in the solid cylinder.
-/
import Canon.Lemmas.BarNatan.CylinderSphere
import Canon.Lemmas.BarNatan.LevelSurface
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# Model spheres and a torus in the solid cylinder

## Main results

* `BarNatan.SphereModels.nonempty_homeomorph_surface`: a surface of revolution whose profile
  rises to a positive value and falls back, with one zero on each side, is a sphere.
* `BarNatan.SphereModels.exists_homeomorph_sphere`,
  `BarNatan.SphereModels.exists_homeomorph_cap_cup`,
  `BarNatan.SphereModels.exists_homeomorph_roundSphere`: the round spheres and the cap on top of
  the cup are spheres.
* `BarNatan.SphereModels.isCobordism_torus`,
  `BarNatan.SphereModels.isEmpty_homeomorph_torus_sphere`: a torus of revolution is a cobordism
  that is no sphere.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace BarNatan

namespace SphereModels

open CylinderCobordism EmbeddedCob3 LevelSurface CylinderModels

/-- A surface of revolution with a continuous profile is compact. -/
theorem isCompact_surface {ρ : ℝ → ℝ} (hρ : Continuous ρ) : IsCompact (surface ρ) :=
  ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).inter_right
    (isClosed_eq ((continuous_norm.comp continuous_fst).pow 2) (hρ.comp continuous_snd))

/-- A surface of revolution whose profile is negative at both ends, positive at `c`, monotone
below `c` and antitone above, with at most one zero on each side, is a sphere. -/
theorem nonempty_homeomorph_surface {ρ : ℝ → ℝ} (hρ : Continuous ρ) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hpos : 0 < ρ c) (hle : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ≤ 1)
    (h0 : ρ 0 < 0) (h1 : ρ 1 < 0) (hmono : MonotoneOn ρ (Icc 0 c))
    (hanti : AntitoneOn ρ (Icc c 1))
    (hzero : ∀ s t, s < t → ρ s = 0 → ρ t = 0 → s < c ∧ c < t) :
    Nonempty (surface ρ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hmem : ∀ (u : ℂ × ℝ) (r : ℝ), 0 ≤ r → (((0 : ℂ), c) + r • u ∈ surface ρ ↔
      (0 ≤ c + r * u.2 ∧ c + r * u.2 ≤ 1) ∧ r ^ 2 * ‖u.1‖ ^ 2 = ρ (c + r * u.2)) := by
    intro u r hr
    have e : ((0 : ℂ), c) + r • u = (r • u.1, c + r * u.2) := by ext <;> simp
    rw [e, mem_surface, norm_smul, Real.norm_of_nonneg hr, mul_pow]
    refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
    have h2 := hle _ h.1
    have h3 : 0 ≤ r * ‖u.1‖ := by positivity
    nlinarith [h.2]
  refine EmbeddedCob3.nonempty_homeomorph_sphere_of_rays (isCompact_surface hρ)
    (c := (0, c)) ?_ ?_ ?_
  · rw [mem_surface]
    rintro ⟨-, h⟩
    rw [norm_zero] at h
    linarith
  · rintro ⟨a, b⟩ hu
    let h : ℝ → ℝ := fun r => ρ (c + r * b) - r ^ 2 * ‖a‖ ^ 2
    have hh : Continuous h := by fun_prop
    have main : ∀ R : ℝ, 0 < R → h R < 0 →
        (∀ r ∈ Ioo 0 R, 0 ≤ c + r * b ∧ c + r * b ≤ 1) →
        ∃ r : ℝ, 0 < r ∧ ((0 : ℂ), c) + r • (a, b) ∈ surface ρ := by
      intro R hR hneg hrange
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hR.le hh.continuousOn
        (show (0 : ℝ) ∈ Ioo (h R) (h 0) from ⟨hneg, by simpa [h] using hpos⟩)
      refine ⟨r, hr.1, (hmem _ r hr.1.le).2 ⟨hrange r hr, ?_⟩⟩
      simp only [h] at hr0
      linarith
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · refine main (-c / b) (div_pos_of_neg_of_neg (by linarith [hc.1]) hb) ?_ fun r hr => ?_
      · have e : c + -c / b * b = 0 := by rw [div_mul_cancel₀ _ hb.ne, add_neg_cancel]
        have : 0 ≤ (-c / b) ^ 2 * ‖a‖ ^ 2 := by positivity
        simp only [h, e]
        linarith
      · have h2 : -c < r * b := (lt_div_iff_of_neg hb).1 hr.2
        have h3 : r * b < 0 := mul_neg_of_pos_of_neg hr.1 hb
        exact ⟨by linarith, by linarith [hc.2]⟩
    · have ha : 0 < ‖a‖ := norm_pos_iff.2 fun ha => hu (by rw [ha]; rfl)
      refine main (2 / ‖a‖) (by positivity) ?_ fun r _ => by simpa using ⟨hc.1.le, hc.2.le⟩
      have e : (2 / ‖a‖) ^ 2 * ‖a‖ ^ 2 = 4 := by field_simp; norm_num
      simp only [h, mul_zero, add_zero, e]
      linarith [hle c ⟨hc.1.le, hc.2.le⟩]
    · refine main ((1 - c) / b) (div_pos (by linarith [hc.2]) hb) ?_ fun r hr => ?_
      · have e : c + (1 - c) / b * b = 1 := by rw [div_mul_cancel₀ _ hb.ne', add_sub_cancel]
        have : 0 ≤ ((1 - c) / b) ^ 2 * ‖a‖ ^ 2 := by positivity
        simp only [h, e]
        linarith
      · have h2 : r * b < 1 - c := (lt_div_iff₀ hb).1 hr.2
        have h3 : 0 < r * b := mul_pos hr.1 hb
        exact ⟨by linarith [hc.1], by linarith⟩
  · rintro ⟨a, b⟩ r r' hu hr hlt hm hm'
    obtain ⟨hI, e⟩ := (hmem _ r hr.le).1 hm
    obtain ⟨hI', e'⟩ := (hmem _ r' (hr.trans hlt).le).1 hm'
    have hle' : ρ (c + r' * b) ≤ ρ (c + r * b) := by
      rcases le_total 0 b with hb | hb
      · exact hanti ⟨le_add_of_nonneg_right (mul_nonneg hr.le hb), hI.2⟩
          ⟨le_add_of_nonneg_right (mul_nonneg (hr.trans hlt).le hb), hI'.2⟩
          (by nlinarith)
      · exact hmono ⟨hI'.1, add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
            (hr.trans hlt).le hb)⟩
          ⟨hI.1, add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le hb)⟩ (by nlinarith)
    have ha2 : ‖a‖ ^ 2 = 0 := by
      have h3 : (r' ^ 2 - r ^ 2) * ‖a‖ ^ 2 ≤ 0 := by simp only at e e'; linarith
      have h4 : 0 < r' ^ 2 - r ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖a‖]
    simp only [ha2, mul_zero] at e e'
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · have := (hzero _ _ (show c + r' * b < c + r * b by nlinarith) e'.symm e.symm).2
      linarith [mul_neg_of_pos_of_neg hr hb]
    · exact hu (Prod.ext (norm_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 ha2)) rfl)
    · have := (hzero _ _ (show c + r * b < c + r' * b by nlinarith) e.symm e'.symm).1
      linarith [mul_pos hr hb]

/-- The round sphere of radius `1 / 4` about `(0, 1 / 2)` lies in the open cylinder
and is a sphere. -/
theorem exists_homeomorph_sphere :
    surface sphereProfile ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      Nonempty (surface sphereProfile ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_surface (c := 1 / 2) contDiff_sphereProfile.continuous
    (by norm_num) (by norm_num [sphereProfile])
    (fun t _ => by rw [sphereProfile]; nlinarith [sq_nonneg (t - 1 / 2)])
    (by norm_num [sphereProfile]) (by norm_num [sphereProfile])
    (fun s hs t ht hst => by
      obtain ⟨-, ht'⟩ := ht
      simp only [sphereProfile]
      nlinarith)
    (fun s hs t ht hst => by
      obtain ⟨hs', -⟩ := hs
      simp only [sphereProfile]
      nlinarith)
    (fun s t hst hs ht => by
      simp only [sphereProfile] at hs ht
      have : (s - t) * (s + t - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by linarith)
      constructor <;> linarith)
  exact ⟨subset_interior_of_homeomorph_sphere isCobordism_sphere.2.2.2.2.1 (fun _ h => h.1)
    subset_rfl e, ⟨e⟩⟩

/-- The profile of the cap on top of the cup: going up, the cup opens from a point at the level
`1 / 4` and the cap closes to a point at the level `3 / 4`, so that this is the profile of a
sphere. -/
noncomputable def capCupProfile (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then cupProfile (2 * t) else capProfile (2 * t - 1)

/-- The profile of the cap decreases. -/
theorem antitone_capProfile : Antitone capProfile := fun s t h => by
  rcases le_total t (1 / 4) with ht | ht
  · rw [capProfile_of_le ht, capProfile_of_le (h.trans ht)]
  rcases le_total s (1 / 4) with hs | hs
  · rw [capProfile_of_le hs]
    exact capProfile_le t
  · have h1 : Reparam.step (1 / 4) (3 / 8) s * (s - 1 / 4) ≤
        Reparam.step (1 / 4) (3 / 8) t * (t - 1 / 4) :=
      mul_le_mul (Reparam.monotone_step (by norm_num) h) (by linarith) (by linarith)
        (Reparam.step_nonneg _ _ _)
    simp only [capProfile]
    linarith

/-- The profile of the cap vanishes only at `1 / 2`. -/
theorem eq_half_of_capProfile_eq_zero {t : ℝ} (h : capProfile t = 0) : t = 1 / 2 := by
  rcases lt_or_ge t (1 / 2) with h' | h'
  · exact absurd h (capProfile_pos h').ne'
  · rw [capProfile_of_ge (by linarith)] at h
    linarith

/-- The cap on top of the cup is the surface of revolution with the joined profile. -/
theorem stack_cap_cup :
    stack (surface capProfile) (surface cupProfile) = surface capCupProfile := by
  ext ⟨z, t⟩
  rw [EmbeddedCob3.mem_stack, mem_surface, mem_surface, mem_surface, capCupProfile]
  have hj : capProfile (2 * (1 / 2) - 1) = cupProfile (2 * (1 / 2)) := by
    rw [cupProfile]; norm_num
  split_ifs with ht
  · constructor
    · rintro (⟨⟨hz, h0, h1⟩, h⟩ | ⟨⟨hz, h0, h1⟩, h⟩)
      · exact ⟨⟨hz, by linarith, by linarith⟩, h⟩
      · have : t = 1 / 2 := by linarith
        subst this
        exact ⟨⟨hz, by linarith, by linarith⟩, h.trans hj⟩
    · rintro ⟨⟨hz, h0, h1⟩, h⟩
      exact Or.inl ⟨⟨hz, by linarith, by linarith⟩, h⟩
  · rw [not_le] at ht
    constructor
    · rintro (⟨⟨hz, h0, h1⟩, h⟩ | ⟨⟨hz, h0, h1⟩, h⟩)
      · linarith
      · exact ⟨⟨hz, by linarith, by linarith⟩, h⟩
    · rintro ⟨⟨hz, h0, h1⟩, h⟩
      exact Or.inr ⟨⟨hz, by linarith, by linarith⟩, h⟩

/-- The cap on top of the cup lies in the open cylinder and is a sphere. -/
theorem exists_homeomorph_cap_cup :
    stack (surface capProfile) (surface cupProfile) ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      Nonempty (stack (surface capProfile) (surface cupProfile) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hN : IsNeatSurface (surface capCupProfile) := stack_cap_cup ▸
    (isCobordism_stack LevelSurface.isCobordism_cap exists_collar_cap LevelSurface.isCobordism_cup
      exists_collar_cup).2.2.2.2.1
  have hcont : Continuous capCupProfile :=
    Continuous.if_le (contDiff_cupProfile.continuous.comp (by fun_prop))
      (contDiff_capProfile.continuous.comp (by fun_prop)) continuous_id continuous_const
      fun x hx => by
        subst hx
        show cupProfile (2 * (1 / 2)) = capProfile (2 * (1 / 2) - 1)
        rw [cupProfile]; norm_num
  have hup : ∀ t, 1 / 2 ≤ t → capCupProfile t = capProfile (2 * t - 1) := fun t ht => by
    rw [capCupProfile]
    split_ifs with h
    · obtain rfl : t = 1 / 2 := le_antisymm h ht
      rw [cupProfile]; norm_num
    · rfl
  have hdown : ∀ t, t ≤ 1 / 2 → capCupProfile t = cupProfile (2 * t) := fun t ht => if_pos ht
  obtain ⟨e⟩ := nonempty_homeomorph_surface (c := 1 / 2) hcont (by norm_num)
    (by rw [hup _ le_rfl]; exact capProfile_pos (by norm_num))
    (fun t _ => by
      rcases le_total t (1 / 2) with h | h
      · rw [hdown t h]; exact (capProfile_le _).trans (by norm_num)
      · rw [hup t h]; exact (capProfile_le _).trans (by norm_num))
    (by rw [hdown 0 (by norm_num), cupProfile, capProfile_of_ge (by norm_num)]; norm_num)
    (by rw [hup 1 (by norm_num), capProfile_of_ge (by norm_num)]; norm_num)
    (fun s hs t ht hst => by
      rw [hdown s hs.2, hdown t ht.2]
      exact antitone_capProfile (by linarith))
    (fun s hs t ht hst => by
      rw [hup s hs.1, hup t ht.1]
      exact antitone_capProfile (by linarith))
    (fun s t hst hs ht => by
      have key : ∀ x, capCupProfile x = 0 → x = 1 / 4 ∨ x = 3 / 4 := fun x hx => by
        rcases le_total x (1 / 2) with h | h
        · rw [hdown x h] at hx
          have := eq_half_of_capProfile_eq_zero hx
          exact Or.inl (by linarith)
        · rw [hup x h] at hx
          have := eq_half_of_capProfile_eq_zero hx
          exact Or.inr (by linarith)
      rcases key s hs with rfl | rfl <;> rcases key t ht with rfl | rfl <;>
        constructor <;> linarith)
  rw [stack_cap_cup]
  exact ⟨subset_interior_of_homeomorph_sphere hN (fun _ h => h.1) subset_rfl e, ⟨e⟩⟩

/-- The round sphere of radius `1 / 4` about `(i / 2, 1 / 2)` lies in the open cylinder
and is a sphere. -/
theorem exists_homeomorph_roundSphere :
    {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} ⊆
        ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      Nonempty ({q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set K := {q : ℂ × ℝ | ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16} with hK
  have hsub : K ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun q hq => by
    have hq' : ‖q.1 - Complex.I / 2‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16 := hq
    have h1 : ‖q.1 - Complex.I / 2‖ ≤ 1 / 4 := by
      nlinarith [sq_nonneg (q.2 - 1 / 2), norm_nonneg (q.1 - Complex.I / 2)]
    have h2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
    have h3 := norm_add_le (q.1 - Complex.I / 2) (Complex.I / 2)
    rw [sub_add_cancel] at h3
    have h4 := sq_nonneg ‖q.1 - Complex.I / 2‖
    exact ⟨mem_ball_zero_iff.2 (by linarith), by nlinarith, by nlinarith⟩
  have hcomp : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const)
      fun q hq => ⟨ball_subset_closedBall (hsub hq).1, Ioo_subset_Icc_self (hsub hq).2⟩
  obtain ⟨e⟩ := EmbeddedCob3.nonempty_homeomorph_sphere_of_rays hcomp
    (c := (Complex.I / 2, 1 / 2)) (by simp [hK])
    (fun u hu => by
      have hpos : 0 < ‖u.1‖ ^ 2 + u.2 ^ 2 := by
        by_contra h
        have h1 := sq_nonneg ‖u.1‖
        have h2 := sq_nonneg u.2
        exact hu (Prod.ext (norm_eq_zero.1 (by nlinarith [norm_nonneg u.1]))
          (show u.2 = 0 by nlinarith))
      refine ⟨1 / (4 * √(‖u.1‖ ^ 2 + u.2 ^ 2)), by positivity, ?_⟩
      show ‖_ - Complex.I / 2‖ ^ 2 + (_ - 1 / 2) ^ 2 = (1 / 16 : ℝ)
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_sub_cancel_left,
        norm_smul, smul_eq_mul]
      rw [Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt hpos.le]
      field_simp
      ring)
    (fun u r r' hu hr hlt h h' => by
      have e1 : ‖_ - Complex.I / 2‖ ^ 2 + (_ - 1 / 2) ^ 2 = (1 / 16 : ℝ) := h
      have e2 : ‖_ - Complex.I / 2‖ ^ 2 + (_ - 1 / 2) ^ 2 = (1 / 16 : ℝ) := h'
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_sub_cancel_left,
        norm_smul, smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs] at e1 e2
      have h4 : 0 < r' ^ 2 - r ^ 2 := by nlinarith
      have h5 : (r' ^ 2 - r ^ 2) * (‖u.1‖ ^ 2 + u.2 ^ 2) = 0 := by linarith
      have h6 := (mul_eq_zero.1 h5).resolve_left h4.ne'
      have h7 := sq_nonneg ‖u.1‖
      have h8 := sq_nonneg u.2
      exact hu (Prod.ext (norm_eq_zero.1 (by nlinarith [norm_nonneg u.1]))
        (show u.2 = 0 by nlinarith)))
  exact ⟨hsub, ⟨e⟩⟩

/-! ### A torus -/

/-- The torus of revolution made by the circle of radius `1 / 4` about the points at distance
`1 / 2` from the axis on the level `1 / 2`. -/
def torus : Set (ℂ × ℝ) :=
  {q | (‖q.1‖ - 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}

/-- The torus stays in the open cylinder, off the axis. -/
theorem bounds_of_mem_torus {q : ℂ × ℝ} (h : q ∈ torus) :
    1 / 4 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 3 / 4 ∧ 1 / 4 ≤ q.2 ∧ q.2 ≤ 3 / 4 := by
  have h' : (‖q.1‖ - 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16 := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (‖q.1‖ - 1 / 2), sq_nonneg (q.2 - 1 / 2)]

/-- The torus lies in the open cylinder. -/
theorem torus_subset : torus ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun q hq => by
  obtain ⟨-, h1, h2, h3⟩ := bounds_of_mem_torus hq
  exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith, by linarith⟩

/-- The torus is compact. -/
theorem isCompact_torus : IsCompact torus :=
  ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const)
    fun _ hq => ⟨ball_subset_closedBall (torus_subset hq).1,
      Ioo_subset_Icc_self (torus_subset hq).2⟩

/-- The torus does not come near the two discs. -/
theorem isVertical_torus : IsVertical torus := by
  refine ⟨1 / 4, by norm_num, fun z t => ⟨fun _ ht => ?_, fun ht _ => ?_⟩⟩ <;>
    constructor <;> intro h <;> have := bounds_of_mem_torus h <;> norm_num at this <;> linarith

/-- The torus is a cobordism from the empty smoothing to itself. -/
theorem isCobordism_torus : IsCobordism ∅ ∅ ∅ torus := by
  have hsm : IsSmoothing ∅ (∅ : Set ℂ) :=
    ⟨finite_empty, isCompact_empty, empty_subset _, fun p hp => absurd hp (notMem_empty p),
      empty_inter _⟩
  refine ⟨hsm, hsm, isCompact_torus,
    fun q hq => ⟨ball_subset_closedBall (torus_subset hq).1,
      Ioo_subset_Icc_self (torus_subset hq).2⟩, fun p hp => ?_, fun z => ?_, fun z => ?_,
    fun z t hz => ?_⟩
  · obtain ⟨g, hg, hgq, hne⟩ : ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
        (∀ q : ℂ × ℝ, ‖q.1‖ < 1 → (g q = 0 ↔ q ∈ torus)) ∧ fderiv ℝ g p ≠ 0 := by
      refine ⟨fun q => (‖q.1‖ ^ 2 + (q.2 - 1 / 2) ^ 2 + 3 / 16) ^ 2 - ‖q.1‖ ^ 2, ?_,
        fun q _ => ?_, fun h => ?_⟩
      · exact (((((contDiff_norm_sq ℝ).comp contDiff_fst)).add
          ((contDiff_snd.sub contDiff_const).pow 2)).add contDiff_const).pow 2 |>.sub
            ((contDiff_norm_sq ℝ).comp contDiff_fst)
      · have hn := norm_nonneg q.1
        have e : (‖q.1‖ ^ 2 + (q.2 - 1 / 2) ^ 2 + 3 / 16) ^ 2 - ‖q.1‖ ^ 2 =
            ((‖q.1‖ - 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 - 1 / 16) *
              ((‖q.1‖ + 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 - 1 / 16) := by ring
        have hpos : 0 < (‖q.1‖ + 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 - 1 / 16 := by
          nlinarith [sq_nonneg (q.2 - 1 / 2)]
        simp only [e, mul_eq_zero, hpos.ne', or_false, sub_eq_zero]
        rfl
      · obtain ⟨hn1, hn2, ht1, ht2⟩ := bounds_of_mem_torus hp
        have hp' : (‖p.1‖ - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16 := hp
        have es : ‖p.1‖ ^ 2 + (p.2 - 1 / 2) ^ 2 + 3 / 16 = ‖p.1‖ := by linarith [hp', sq ‖p.1‖]
        have hG : DifferentiableAt ℝ
            (fun q : ℂ × ℝ => (‖q.1‖ ^ 2 + (q.2 - 1 / 2) ^ 2 + 3 / 16) ^ 2 - ‖q.1‖ ^ 2) p :=
          ((((differentiableAt_fst.norm_sq ℝ).add
            ((differentiableAt_snd.sub_const _).pow 2)).add_const _).pow 2).sub
              (differentiableAt_fst.norm_sq ℝ)
        have key : ∀ (w : ℂ × ℝ) (φ : ℝ → ℝ) (d : ℝ), (∀ x : ℝ,
            φ x = (‖(p + x • w).1‖ ^ 2 + ((p + x • w).2 - 1 / 2) ^ 2 + 3 / 16) ^ 2 -
              ‖(p + x • w).1‖ ^ 2) → HasDerivAt φ d 0 → d = 0 := fun w φ d hφ hd => by
          have h1 := hG.hasFDerivAt
          rw [h] at h1
          have h2 : HasDerivAt (fun x : ℝ => p + x • w) w 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
          have h3 := h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
          exact hd.unique ((h3.congr_deriv rfl).congr_of_eventuallyEq (Eventually.of_forall hφ))
        have hv : p.2 - 1 / 2 = 0 := by
          have h3 := key (0, 1) (fun x => (‖p.1‖ ^ 2 + (p.2 + x - 1 / 2) ^ 2 + 3 / 16) ^ 2 -
            ‖p.1‖ ^ 2) (2 * ‖p.1‖ * (2 * (p.2 - 1 / 2))) (fun x => by simp) (by
              refine ((((((hasDerivAt_id (0 : ℝ)).const_add p.2).sub_const (1 / 2)).pow 2
                ).const_add (‖p.1‖ ^ 2)).add_const (3 / 16)).pow 2 |>.sub_const (‖p.1‖ ^ 2)
                  |>.congr_deriv ?_
              simp only [id, Pi.pow_apply, add_zero, mul_one, Nat.cast_ofNat, pow_one,
                Nat.add_one_sub_one, es])
          rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
        have h3 := key (p.1, 0) (fun x : ℝ =>
          (((1 + x) * ‖p.1‖) ^ 2 + (p.2 - 1 / 2) ^ 2 + 3 / 16) ^ 2 - ((1 + x) * ‖p.1‖) ^ 2)
          (2 * ‖p.1‖ * (2 * ‖p.1‖ * ‖p.1‖) - 2 * ‖p.1‖ * ‖p.1‖) (fun x => by
            rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
              show p.1 + x • p.1 = (1 + x) • p.1 by rw [add_smul, one_smul], norm_smul, mul_pow,
              mul_pow, Real.norm_eq_abs, sq_abs]) (by
            have hs := (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖p.1‖).pow 2
            refine (((hs.add_const ((p.2 - 1 / 2) ^ 2)).add_const (3 / 16)).pow 2).sub hs
              |>.congr_deriv ?_
            simp only [id, Pi.pow_apply, add_zero, one_mul, Nat.cast_ofNat, pow_one,
              Nat.add_one_sub_one, es])
        rw [hv] at hp'
        have h4 : ‖p.1‖ = 1 / 4 ∨ ‖p.1‖ = 3 / 4 := by
          have : (‖p.1‖ - 1 / 4) * (‖p.1‖ - 3 / 4) = 0 := by linarith
          rcases mul_eq_zero.1 this with h5 | h5 <;> [left; right] <;> linarith
        rcases h4 with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3
    refine ⟨(ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {q | fderiv ℝ g q ≠ 0}, g,
      (isOpen_ball.prod isOpen_Ioo).inter
        (isOpen_ne_fun (hg.continuous_fderiv (by simp)) continuous_const),
      ⟨torus_subset hp, hne⟩, hg, fun q hq => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hq.2
      exact ⟨v, ⟨fun h => absurd h (mem_ball_zero_iff.1 hq.1.1).ne,
        fun h => absurd h (by rintro (h | h) <;> linarith [hq.1.2.1, hq.1.2.2])⟩, hv⟩
    · ext q
      constructor
      · rintro ⟨hq, hqU⟩
        exact ⟨hqU, ⟨ball_subset_closedBall hqU.1.1, Ioo_subset_Icc_self hqU.1.2⟩,
          (hgq q (mem_ball_zero_iff.1 hqU.1.1)).2 hq⟩
      · rintro ⟨hqU, -, hq0⟩
        exact ⟨(hgq q (mem_ball_zero_iff.1 hqU.1.1)).1 hq0, hqU⟩
  · exact iff_of_false (fun h => by linarith [(bounds_of_mem_torus h).2.2.1]) (notMem_empty z)
  · exact iff_of_false (fun h => by linarith [(bounds_of_mem_torus h).2.2.2]) (notMem_empty z)
  · exact iff_of_false (fun h => by linarith [(bounds_of_mem_torus h).2.1, hz])
      (fun h => notMem_empty z h.1)

/-- The parametrisation of the torus by two circles. -/
noncomputable def torusMap (x : Circle × Circle) : ℂ × ℝ :=
  ((1 / 2 + (x.1 : ℂ).re / 4) • (x.2 : ℂ), 1 / 2 + (x.1 : ℂ).im / 4)

/-- The torus is the product of two circles. -/
theorem nonempty_homeomorph_torus : Nonempty (Circle × Circle ≃ₜ torus) := by
  have hpos : ∀ a : Circle, 0 < 1 / 2 + (a : ℂ).re / 4 := fun a => by
    have := Complex.abs_re_le_norm (a : ℂ)
    rw [Circle.norm_coe] at this
    linarith [abs_le.1 this]
  have hnorm : ∀ x, ‖(torusMap x).1‖ = 1 / 2 + (x.1 : ℂ).re / 4 := fun x => by
    simp only [torusMap]
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hpos x.1).le]
  have hsq : ∀ a : Circle, (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := fun a => by
    rw [re_mul_re_add_im_mul_im, Circle.norm_coe, one_pow]
  have hmem : ∀ x, torusMap x ∈ torus := fun x => by
    show (‖(torusMap x).1‖ - 1 / 2) ^ 2 + ((torusMap x).2 - 1 / 2) ^ 2 = 1 / 16
    rw [hnorm]
    simp only [torusMap]
    linarith [hsq x.1]
  let f : Circle × Circle → torus := fun x => ⟨torusMap x, hmem x⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (((continuous_const.add ((Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst)).div_const 4)).smul
        (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_const.add ((Complex.continuous_im.comp
        (continuous_subtype_val.comp continuous_fst)).div_const 4))) _
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : torusMap (a, b) = torusMap (a', b') := congrArg Subtype.val h
      have h1 : ‖(torusMap (a, b)).1‖ = ‖(torusMap (a', b')).1‖ := by rw [h']
      rw [hnorm, hnorm] at h1
      have h2 : 1 / 2 + (a : ℂ).im / 4 = 1 / 2 + (a' : ℂ).im / 4 := congrArg Prod.snd h'
      have ha : a = a' := Circle.ext (Complex.ext (by linarith) (by linarith))
      subst ha
      have h3 : (1 / 2 + (a : ℂ).re / 4) • (b : ℂ) = (1 / 2 + (a : ℂ).re / 4) • (b' : ℂ) :=
        congrArg Prod.fst h'
      exact Prod.ext rfl (Circle.ext (smul_right_injective ℂ (hpos a).ne' h3))
    · rintro ⟨⟨z, t⟩, hq⟩
      obtain ⟨hn, -⟩ := bounds_of_mem_torus hq
      have hn' : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hn
      have hq' : (‖z‖ - 1 / 2) ^ 2 + (t - 1 / 2) ^ 2 = 1 / 16 := hq
      have ha : ‖(⟨4 * (‖z‖ - 1 / 2), 4 * (t - 1 / 2)⟩ : ℂ)‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2) (by norm_num),
          ← re_mul_re_add_im_mul_im]
        simp only
        linarith
      have hb : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn'.ne']
      refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 ha⟩, ⟨_, mem_sphere_zero_iff_norm.2 hb⟩),
        Subtype.ext ?_⟩
      show ((1 / 2 + 4 * (‖z‖ - 1 / 2) / 4) • ‖z‖⁻¹ • z, 1 / 2 + 4 * (t - 1 / 2) / 4) = (z, t)
      rw [show 1 / 2 + 4 * (‖z‖ - 1 / 2) / 4 = ‖z‖ by ring, smul_inv_smul₀ hn'.ne']
      exact Prod.ext rfl (by ring)
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩

/-- The torus is connected. -/
theorem isPreconnected_torus : IsPreconnected torus := by
  obtain ⟨e⟩ := nonempty_homeomorph_torus
  have h := isPreconnected_range (e.continuous.subtype_val)
  rwa [show (range fun x => (e x : ℂ × ℝ)) = torus by
    rw [show (fun x => (e x : ℂ × ℝ)) = Subtype.val ∘ e from rfl, range_comp,
      e.surjective.range_eq, image_univ, Subtype.range_coe]] at h

/-- The torus is not homeomorphic to the two-sphere. -/
theorem isEmpty_homeomorph_torus_sphere :
    IsEmpty (torus ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e'⟩ := nonempty_homeomorph_torus
  exact ⟨fun e => (Circle.isEmpty_homeomorph_prod_sphere Circle).false (e'.trans e)⟩

end SphereModels

end BarNatan

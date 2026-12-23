/-
A strand of a braided link makes an excursion to a thin cylinder around the axis.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.Braid.ConfLoop

/-!
# Excursions of a strand towards the axis

A link that is braided about the vertical axis can be deformed, through braided links, so that a
stretch of a chosen component runs along a helix on a thin cylinder around the axis, inside of
which there is nothing else (`Braid.IsKinkWindow`).  This is where a turn around the axis can be
added to the component.

The link is swept by a loop of configurations of points of a half-plane.  The loop is first
reparametrised so that all strands rest during the first half of every turn.  While the others
rest, one strand travels along a straight segment to a point that rises (or descends) along the
line at distance `ρ₀` from the axis, follows that point for a while, and travels back.  The
points on the segments from the resting place of the strand to the points of a half-line form a
cone; the half-line is chosen beyond the shadows of the other strands, so that the cone contains
none of them, and shrinking the excursion towards the resting place is a homotopy of loops.

## Main results

* `Braid.IsConfLoop.exists_excursion`: the loop of configurations with the excursion.
* `Braid.IsBraided.exists_kinkWindow`: the braided link with a stretch along a helix.
-/

open scoped Manifold ContDiff

namespace Braid

namespace Excursion

/-- The time profile of an excursion during the first half of a turn: a smooth function with
values in `[0, 1]` that vanishes up to the angle `π / 5` and from the angle `4π / 5` on, and is
`1` exactly between the angles `2π / 5` and `3π / 5`. -/
noncomputable def profile (θ : ℝ) : ℝ :=
  step (Real.pi / 5) (2 * Real.pi / 5) θ * (1 - step (3 * Real.pi / 5) (4 * Real.pi / 5) θ)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  (contDiff_step _ _).mul (contDiff_const.sub (contDiff_step _ _))

/-- The profile is nonnegative. -/
theorem profile_nonneg (θ : ℝ) : 0 ≤ profile θ :=
  mul_nonneg (step_nonneg _ _ θ) (sub_nonneg.2 (step_le_one _ _ θ))

/-- The profile is at most `1`. -/
theorem profile_le_one (θ : ℝ) : profile θ ≤ 1 := by
  have h1 := step_nonneg (Real.pi / 5) (2 * Real.pi / 5) θ
  have h2 := step_le_one (Real.pi / 5) (2 * Real.pi / 5) θ
  have h3 := step_nonneg (3 * Real.pi / 5) (4 * Real.pi / 5) θ
  have h4 := step_le_one (3 * Real.pi / 5) (4 * Real.pi / 5) θ
  unfold profile
  nlinarith

/-- The profile vanishes up to the angle `π / 5`. -/
theorem profile_of_le {θ : ℝ} (h : θ ≤ Real.pi / 5) : profile θ = 0 := by
  unfold profile
  rw [step_of_le (by linarith [Real.pi_pos]) h, zero_mul]

/-- The profile vanishes from the angle `4π / 5` on. -/
theorem profile_of_ge {θ : ℝ} (h : 4 * Real.pi / 5 ≤ θ) : profile θ = 0 := by
  unfold profile
  rw [step_of_ge (by linarith [Real.pi_pos]) h, sub_self, mul_zero]

/-- The profile is `1` between the angles `2π / 5` and `3π / 5`. -/
theorem profile_of_mem {θ : ℝ} (h : θ ∈ Set.Icc (2 * Real.pi / 5) (3 * Real.pi / 5)) :
    profile θ = 1 := by
  unfold profile
  rw [step_of_ge (by linarith [Real.pi_pos]) h.1, step_of_le (by linarith [Real.pi_pos]) h.2]
  ring

/-- The profile is `1` only between the angles `2π / 5` and `3π / 5`. -/
theorem mem_of_profile_eq_one {θ : ℝ} (h : profile θ = 1) :
    θ ∈ Set.Icc (2 * Real.pi / 5) (3 * Real.pi / 5) := by
  unfold profile at h
  have hπ := Real.pi_pos
  have h1 := step_nonneg (Real.pi / 5) (2 * Real.pi / 5) θ
  have h2 := step_le_one (Real.pi / 5) (2 * Real.pi / 5) θ
  have h3 := step_nonneg (3 * Real.pi / 5) (4 * Real.pi / 5) θ
  have h4 := step_le_one (3 * Real.pi / 5) (4 * Real.pi / 5) θ
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have h5 := step_lt_one_of_lt (α := Real.pi / 5) (β := 2 * Real.pi / 5) (by linarith) hlt
    nlinarith [mul_nonneg h1 h3]
  · by_contra hlt
    rw [not_le] at hlt
    have h5 := step_pos_of_lt (α := 3 * Real.pi / 5) (β := 4 * Real.pi / 5) (by linarith) hlt
    have h6 : step (Real.pi / 5) (2 * Real.pi / 5) θ = 1 := by nlinarith [mul_nonneg h1 h3]
    rw [h6] at h
    linarith

/-- A reparametrisation of the angle that commutes with full turns and rests at the angle `0`
during the first half of the first turn. -/
theorem exists_idle_reparam :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi) ∧
      ∀ θ ∈ Set.Icc 0 Real.pi, Φ θ = 0 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  obtain ⟨Φ, hΦ, hΦs, hΦ0⟩ := exists_reparam_extension
    (φ := fun θ => 2 * Real.pi * step Real.pi (2 * Real.pi) θ)
    (contDiff_const.mul (contDiff_step _ _))
    (fun θ hθ => by
      show 2 * Real.pi * step Real.pi (2 * Real.pi) θ = 0
      rw [step_of_le (by linarith) (by linarith), mul_zero])
    (fun θ hθ => by
      show 2 * Real.pi * step Real.pi (2 * Real.pi) θ = 2 * Real.pi
      rw [step_of_ge (by linarith) hθ, mul_one])
  refine ⟨Φ, hΦ, hΦs, fun θ hθ => ?_⟩
  rw [hΦ0 θ ⟨hθ.1, by linarith [hθ.2]⟩]
  show 2 * Real.pi * step Real.pi (2 * Real.pi) θ = 0
  rw [step_of_le (by linarith) hθ.2, mul_zero]

/-- **A half-line beyond the shadows.** Given finitely many points `(ρ a, ζ a)` of the plane,
one of them `(ρ j, ζ j)` with `ρ₀ < ρ j`, and a direction `ε = ±1`, there is a height `zB` such
that no other point lies on a line through `(ρ j, ζ j)` and a point `(ρ₀, zB + ε y)`, `y ≥ 0`,
of the vertical line of abscissa `ρ₀`. -/
theorem exists_free_height {N : ℕ} (ρ ζ : Fin N → ℝ) (j : Fin N) {ρ₀ ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hρ₀ : ρ₀ < ρ j) (hinj : ∀ a, ρ a = ρ j → ζ a = ζ j → a = j) :
    ∃ zB : ℝ, ∀ a, a ≠ j → ∀ s y : ℝ, 0 ≤ y → ρ a = ρ j + s * (ρ₀ - ρ j) →
      ζ a ≠ ζ j + s * (zB + ε * y - ζ j) := by
  set H : Fin N → ℝ := fun a => ζ j + (ζ a - ζ j) * (ρ j - ρ₀) / (ρ j - ρ a) with hH
  set S : ℝ := ∑ a, |H a| with hS
  refine ⟨ε * (1 + S), fun a haj s y hy hr hz => ?_⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact haj (hinj a (by simpa using hr) (by simpa using hz))
  have hd : ρ j - ρ a = s * (ρ j - ρ₀) := by linarith
  have hd0 : ρ j - ρ₀ ≠ 0 := by linarith
  have hHa : H a = ε * (1 + S) + ε * y := by
    have h1 : ζ a - ζ j = s * (ε * (1 + S) + ε * y - ζ j) := by linarith
    show ζ j + (ζ a - ζ j) * (ρ j - ρ₀) / (ρ j - ρ a) = _
    rw [h1, hd]
    field_simp
    ring
  have hsum : |H a| ≤ S :=
    Finset.single_le_sum (fun b _ => abs_nonneg (H b)) (Finset.mem_univ a)
  rcases hε with rfl | rfl
  · have := le_abs_self (H a)
    linarith
  · have := neg_abs_le (H a)
    linarith

/-- A correction supported in the first turn, applied to the strand `j` and carried to all
turns by the monodromy. -/
noncomputable def bump {N : ℕ} (π : Equiv.Perm (Fin N)) (j : Fin N) (c : ℝ → ℝ) :
    Fin N → ℝ → ℝ :=
  monodromyExtend π fun a θ => (if a = j then 1 else 0) * c θ

/-- The correction is smooth if it vanishes before the angle `0` and after the angle `2π`. -/
theorem contDiff_bump {N : ℕ} (π : Equiv.Perm (Fin N)) (j : Fin N) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (h0 : ∀ θ ≤ 0, c θ = 0) (h1 : ∀ θ, 2 * Real.pi ≤ θ → c θ = 0)
    (a : Fin N) : ContDiff ℝ ∞ (bump π j c a) :=
  contDiff_monodromyExtend (fun _ => contDiff_const.mul hc) (fun _ => 0)
    (fun a θ hθ => by simp only [h0 θ hθ, mul_zero])
    (fun a θ hθ => by simp only [h1 θ hθ, mul_zero]) a

/-- After a full turn the correction of the strand `a` is that of the strand `π a`. -/
theorem bump_add_two_pi {N : ℕ} (π : Equiv.Perm (Fin N)) (j : Fin N) (c : ℝ → ℝ) (a : Fin N)
    (θ : ℝ) : bump π j c a (θ + 2 * Real.pi) = bump π j c (π a) θ :=
  monodromyExtend_add_two_pi π _ a θ

/-- During the first turn only the strand `j` is corrected. -/
theorem bump_of_mem_Ico {N : ℕ} (π : Equiv.Perm (Fin N)) (j : Fin N) (c : ℝ → ℝ) (a : Fin N)
    {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    bump π j c a θ = (if a = j then 1 else 0) * c θ :=
  monodromyExtend_of_mem_Ico π _ a hθ

end Excursion

/-- **An excursion of one strand.** A loop of configurations is homotopic to a loop in which,
during the first half of the first turn, the strand `j` goes to the line at a distance `ρ₀` from
the axis, runs along it at unit speed, upwards for `ε = 1` and downwards for `ε = -1`, between
the angles `2π / 5` and `3π / 5`, and goes back; in the first turn no strand is at a distance at
most `ρ₀` from the axis at any other time. -/
theorem IsConfLoop.exists_excursion {N : ℕ} {π : Equiv.Perm (Fin N)} {r z : Fin N → ℝ → ℝ}
    (hc : IsConfLoop π r z) (j : Fin N) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (r' z' : Fin N → ℝ → ℝ) (ρ₀ zB : ℝ), ConfHomotopic π r z r' z' ∧ 0 < ρ₀ ∧
      (∀ θ ∈ Set.Icc (2 * Real.pi / 5) (3 * Real.pi / 5), r' j θ = ρ₀ ∧ z' j θ = zB + ε * θ) ∧
      ∀ a, ∀ θ ∈ Set.Ico 0 (2 * Real.pi), r' a θ ≤ ρ₀ →
        a = j ∧ θ ∈ Set.Icc (2 * Real.pi / 5) (3 * Real.pi / 5) := by
  have hπ := Real.pi_pos
  obtain ⟨Φ, hΦ, hΦs, hΦ0⟩ := Excursion.exists_idle_reparam
  obtain ⟨δ, hδ, hδr⟩ := hc.exists_pos_le
  have hc₁ := hc.comp_reparam hΦ hΦs
  have hhom₁ := ConfHomotopic.comp_reparam hc hΦ hΦs
  have hρ₀lt : ∀ a θ, δ / 2 < r a θ := fun a θ => by
    have := hδr a θ
    linarith
  obtain ⟨zB, hfree⟩ := Excursion.exists_free_height (fun a => r a 0) (fun a => z a 0) j hε
    (hρ₀lt j 0) (fun a h1 h2 => hc.inj 0 a j h1 h2)
  -- the corrections of the radius and of the height of the strand `j`
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ → ℝ, ∀ θ, cr θ = Excursion.profile θ * (δ / 2 - r j 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cz, hcz⟩ : ∃ cz : ℝ → ℝ, ∀ θ, cz θ = Excursion.profile θ * (zB + ε * θ - z j 0) :=
    ⟨_, fun _ => rfl⟩
  have hcrs : ContDiff ℝ ∞ cr := by
    rw [show cr = fun θ => Excursion.profile θ * (δ / 2 - r j 0) from funext hcr]
    exact Excursion.contDiff_profile.mul contDiff_const
  have hczs : ContDiff ℝ ∞ cz := by
    rw [show cz = fun θ => Excursion.profile θ * (zB + ε * θ - z j 0) from funext hcz]
    exact Excursion.contDiff_profile.mul
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_const)
  have hcr0 : ∀ θ ≤ 0, cr θ = 0 := fun θ hθ => by
    rw [hcr, Excursion.profile_of_le (by linarith), zero_mul]
  have hcr1 : ∀ θ, 2 * Real.pi ≤ θ → cr θ = 0 := fun θ hθ => by
    rw [hcr, Excursion.profile_of_ge (by linarith), zero_mul]
  have hcz0 : ∀ θ ≤ 0, cz θ = 0 := fun θ hθ => by
    rw [hcz, Excursion.profile_of_le (by linarith), zero_mul]
  have hcz1 : ∀ θ, 2 * Real.pi ≤ θ → cz θ = 0 := fun θ hθ => by
    rw [hcz, Excursion.profile_of_ge (by linarith), zero_mul]
  have hCrs := Excursion.contDiff_bump π j hcrs hcr0 hcr1
  have hCzs := Excursion.contDiff_bump π j hczs hcz0 hcz1
  -- the segment from the resting loop to the loop with the excursion
  have hloop : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      IsConfLoop π (fun a θ => r a (Φ θ) + u * Excursion.bump π j cr a θ)
        (fun a θ => z a (Φ θ) + u * Excursion.bump π j cz a θ) := by
    intro u hu
    refine ⟨fun a => (hc₁.contDiff_r a).add (contDiff_const.mul (hCrs a)),
      fun a => (hc₁.contDiff_z a).add (contDiff_const.mul (hCzs a)), ?_, ?_, ?_, ?_⟩
    · intro a θ
      refine forall_of_forall_Ico_single (π := π)
        (P := fun a θ => 0 < r a (Φ θ) + u * Excursion.bump π j cr a θ) ?_ ?_ θ a
      · intro a θ
        simp only [Excursion.bump_add_two_pi, hΦs, hc.shift_r]
      · intro θ hθ a
        rw [Excursion.bump_of_mem_Ico π j cr a hθ]
        by_cases haj : a = j
        · rw [if_pos haj, one_mul, haj]
          rcases le_or_gt θ Real.pi with hle | hgt
          · rw [hΦ0 θ ⟨hθ.1, hle⟩, hcr]
            have h1 := Excursion.profile_nonneg θ
            have h2 := Excursion.profile_le_one θ
            have h3 := hρ₀lt j 0
            have h4 : 0 ≤ u * Excursion.profile θ := mul_nonneg hu.1 h1
            have h5 : u * Excursion.profile θ ≤ 1 := by nlinarith [hu.2]
            nlinarith
          · rw [hcr, Excursion.profile_of_ge (by linarith), zero_mul, mul_zero, add_zero]
            exact hc.pos _ _
        · rw [if_neg haj, zero_mul, mul_zero, add_zero]
          exact hc.pos _ _
    · intro θ a b hr hz
      by_contra hab
      refine forall_of_forall_Ico (π := π)
        (P := fun a b θ => r a (Φ θ) + u * Excursion.bump π j cr a θ =
            r b (Φ θ) + u * Excursion.bump π j cr b θ →
          z a (Φ θ) + u * Excursion.bump π j cz a θ =
            z b (Φ θ) + u * Excursion.bump π j cz b θ → False) ?_ ?_ θ a b hab hr hz
      · intro a b θ
        simp only [Excursion.bump_add_two_pi, hΦs, hc.shift_r, hc.shift_z]
      · intro θ hθ a b hab hr hz
        rw [Excursion.bump_of_mem_Ico π j cr a hθ, Excursion.bump_of_mem_Ico π j cr b hθ] at hr
        rw [Excursion.bump_of_mem_Ico π j cz a hθ, Excursion.bump_of_mem_Ico π j cz b hθ] at hz
        have key : ∀ b, b ≠ j → r j (Φ θ) + u * (1 * cr θ) = r b (Φ θ) + u * (0 * cr θ) →
            z j (Φ θ) + u * (1 * cz θ) = z b (Φ θ) + u * (0 * cz θ) → False := by
          intro b hb hr hz
          rcases le_or_gt θ Real.pi with hle | hgt
          · rw [hΦ0 θ ⟨hθ.1, hle⟩, hcr] at hr
            rw [hΦ0 θ ⟨hθ.1, hle⟩, hcz] at hz
            refine hfree b hb (u * Excursion.profile θ) θ hθ.1 ?_ ?_
            · show r b 0 = r j 0 + u * Excursion.profile θ * (δ / 2 - r j 0)
              linarith
            · show z b 0 = z j 0 + u * Excursion.profile θ * (zB + ε * θ - z j 0)
              linarith
          · have hp := Excursion.profile_of_ge (θ := θ) (by linarith)
            rw [hcr, hp] at hr
            rw [hcz, hp] at hz
            exact hb (hc.inj (Φ θ) j b (by linarith) (by linarith)).symm
        by_cases haj : a = j
        · have hbj : b ≠ j := fun h => hab (haj.trans h.symm)
          rw [haj, if_pos rfl, if_neg hbj] at hr hz
          exact key b hbj hr hz
        · by_cases hbj : b = j
          · rw [hbj, if_neg haj, if_pos rfl] at hr hz
            exact key a haj hr.symm hz.symm
          · rw [if_neg haj, if_neg hbj] at hr hz
            exact hab (hc.inj (Φ θ) a b (by linarith) (by linarith))
    · intro a θ
      simp only [Excursion.bump_add_two_pi, hΦs, hc.shift_r]
    · intro a θ
      simp only [Excursion.bump_add_two_pi, hΦs, hc.shift_z]
  refine ⟨fun a θ => r a (Φ θ) + Excursion.bump π j cr a θ,
    fun a θ => z a (Φ θ) + Excursion.bump π j cz a θ, δ / 2, zB, ?_, by positivity, ?_, ?_⟩
  · refine hhom₁.trans ⟨fun u a θ => r a (Φ θ) + u * Excursion.bump π j cr a θ,
      fun u a θ => z a (Φ θ) + u * Excursion.bump π j cz a θ, ?_, ?_, hloop, ?_, ?_, ?_, ?_⟩
    · intro a
      exact ((hc₁.contDiff_r a).comp contDiff_snd).add
        (contDiff_fst.mul ((hCrs a).comp contDiff_snd))
    · intro a
      exact ((hc₁.contDiff_z a).comp contDiff_snd).add
        (contDiff_fst.mul ((hCzs a).comp contDiff_snd))
    · funext a θ
      simp
    · funext a θ
      simp
    · funext a θ
      simp
    · funext a θ
      simp
  · intro θ hθ
    have hθ' : θ ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hθ'' : θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    simp only [Excursion.bump_of_mem_Ico π j _ j hθ', if_true, one_mul, hΦ0 θ hθ'', hcr, hcz,
      Excursion.profile_of_mem hθ]
    constructor <;> ring
  · intro a θ hθ hle
    beta_reduce at hle
    rw [Excursion.bump_of_mem_Ico π j cr a hθ] at hle
    by_cases haj : a = j
    · refine ⟨haj, ?_⟩
      rw [if_pos haj, one_mul, haj] at hle
      rcases le_or_gt θ Real.pi with hle' | hgt
      · rw [hΦ0 θ ⟨hθ.1, hle'⟩, hcr] at hle
        apply Excursion.mem_of_profile_eq_one
        have h1 := Excursion.profile_le_one θ
        have h2 := hρ₀lt j 0
        by_contra hne
        have hlt : Excursion.profile θ < 1 := lt_of_le_of_ne h1 hne
        nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h2)]
      · exfalso
        rw [hcr, Excursion.profile_of_ge (by linarith), zero_mul, add_zero] at hle
        linarith [hρ₀lt j (Φ θ)]
    · exfalso
      rw [if_neg haj, zero_mul, add_zero] at hle
      linarith [hρ₀lt a (Φ θ)]

/-- **A braided link can be given a stretch along a helix around the axis.** A link that is
braided about the vertical axis is isotopic, as a framed link with the vertical field, to a
braided link in which a stretch of the component `c` runs along a helix on a thin cylinder around
the axis, rising for `ε = 1` and descending for `ε = -1`, while the rest of the link stays
outside the solid cylinder. -/
theorem IsBraided.exists_kinkWindow {m : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided K) (c : Fin m) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (h' : IsBraided K') (d : ℕ) (ρ₀ ζ₀ κ t₀ t₁ : ℝ),
      (upright K h).IsotopicB (upright K' h') ∧ 0 < ε * κ ∧
        IsKinkWindow K' c d ρ₀ ζ₀ κ t₀ t₁ := by
  obtain ⟨N, π, r, z, f, K₁, h₁, hc, hf, hK₁, hiso⟩ := h.exists_confLoop
  obtain ⟨r', z', ρ₀, zB, hhom, hρ₀, harc, hfree⟩ := hc.exists_excursion (f c) hε
  have hc' := hhom.isConfLoop_right
  -- the link of the loop with the excursion
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      ∀ c t, K₂ c t = ClosedBraid.cyl (r' (f c) (Function.minimalPeriod π (f c) * t),
        z' (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t) :=
    ⟨ClosedBraid.strandLink π (fun k θ => (r' k θ, z' k θ)) f hf
      (fun k => (hc'.contDiff_r k).prodMk (hc'.contDiff_z k))
      (fun k θ => Prod.ext (hc'.shift_r k θ) (hc'.shift_z k θ))
      (fun θ k l hkl => hc'.inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
      (fun k θ => hc'.pos k θ), fun c t => rfl⟩
  have h₂ : IsBraided K₂ := ClosedBraid.isBraided_of_confLoop hc' f K₂ hK₂
  have hiso₂ : (upright K₁ h₁).IsotopicB (upright K₂ h₂) :=
    ClosedBraid.upright_isotopic_of_confHomotopic hhom f hf K₁ K₂ h₁ h₂ hK₁ hK₂
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Function.minimalPeriod π (f c) := ⟨_, rfl⟩
  have hdpos : 0 < d := hd ▸ ClosedBraid.minimalPeriod_pos π (f c)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hdpos
  have hπ := Real.pi_pos
  have hεsq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  refine ⟨K₂, h₂, d, ρ₀, zB, ε * d, 2 * Real.pi / 5 / d, 3 * Real.pi / 5 / d,
    hiso.trans hiso₂, ?_, hρ₀, hdpos, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, hεsq, one_mul]
    exact hdR
  · intro h0
    have h1 : ε * (ε * d) = 0 := by rw [h0, mul_zero]
    rw [← mul_assoc, hεsq, one_mul] at h1
    exact hdR.ne' h1
  · exact div_lt_div_of_pos_right (by linarith) hdR
  · have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    calc 3 * Real.pi / 5 / d ≤ 3 * Real.pi / 5 := div_le_self (by positivity) h1
      _ < 2 * Real.pi := by linarith
  · intro t ht
    have hθ : (d : ℝ) * t ∈ Set.Icc (2 * Real.pi / 5) (3 * Real.pi / 5) := by
      constructor
      · have := (div_le_iff₀ hdR).1 ht.1
        linarith
      · have := (le_div_iff₀ hdR).1 ht.2
        linarith
    obtain ⟨hr, hz⟩ := harc _ hθ
    rw [hK₂, ← hd, hr, hz, mul_assoc]
  · intro c' t' hle
    obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ, θ' = Function.minimalPeriod π (f c') * t' := ⟨_, rfl⟩
    rw [hK₂, ← hθ'] at hle
    simp only [ClosedBraid.cyl_apply_zero, ClosedBraid.cyl_apply_one] at hle
    have hrad : r' (f c') θ' ≤ ρ₀ := by
      have hpos := hc'.pos (f c') θ'
      have hsq : r' (f c') θ' ^ 2 ≤ ρ₀ ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ'
        nlinarith
      exact le_of_sq_le_sq hsq hρ₀.le
    obtain ⟨k, θ₀, hθ₀, hk⟩ := exists_int_mul_add_mem_Ico θ'
    rw [hk, hc'.shift_r_int] at hrad
    obtain ⟨hj, hmem⟩ := hfree _ θ₀ hθ₀ hrad
    have hcc : c' = c := ClosedBraid.eq_of_sameCycle_base hf ⟨k, hj⟩
    subst hcc
    refine ⟨rfl, ?_⟩
    obtain ⟨q, hq⟩ := ClosedBraid.minimalPeriod_dvd_of_zpow_apply π (f c') hj
    refine ⟨q, ?_⟩
    have hkq : (k : ℝ) = d * q := by
      rw [hq, hd]
      push_cast
      ring
    have ht' : t' - q * (2 * Real.pi) = θ₀ / d := by
      rw [eq_div_iff hdR.ne']
      rw [← hd] at hθ'
      rw [hθ', hkq] at hk
      linarith
    rw [ht']
    exact ⟨div_le_div_of_nonneg_right hmem.1 hdR.le, div_le_div_of_nonneg_right hmem.2 hdR.le⟩

end Braid

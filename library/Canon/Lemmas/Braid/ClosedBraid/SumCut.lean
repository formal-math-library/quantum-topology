/-
Loops of configurations in sum position at a round sphere.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Knot.SumPrinciple.AffineLocality
import Canon.Lemmas.Knot.SumPrinciple.CrossesAtSphere
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlongExists
import Canon.Lemmas.Knot.SumPrinciple.SmoothSphereSum
import Canon.Lemmas.Knot.SumPrinciple.RoundSphere

/-!
# Loops of configurations in sum position: the cut along the sphere

A loop of configurations of points of the half-plane closes up to a link that winds around the
vertical axis (`Braid.ClosedBraid.strandLink`).  The loop is *in sum position* at the sphere of
radius `ρ` about the origin (`Braid.IsSumLoop`) when, during a turn, exactly two of its strands
meet the sphere, once each and not tangentially.  A knot of such a loop crosses the sphere at two
parameters, and the sphere cuts it there into two arcs (`Knot.SplitsAlong`), so that the knot is a
connected sum of the types of the two arcs.

The type of an arc only depends on the strands that the knot follows along it.  Hence two loops
in sum position at the same sphere whose knots follow, along the first arc, strands at the same
points have the same first type (`Braid.IsSumLoop.exists_splitsAlong_of_rel`), even when the
knots have different numbers of turns.

## Main definitions

* `Braid.IsSumLoop π r z ρ θc a₁ a₂`: the loop `(r, z)` with monodromy `π` is in sum position at
  the sphere of radius `ρ`, with the crossing strands `a₁`, `a₂` and the crossing angle `θc`.

## Main statements

* `Braid.pow_apply_eq_of_rel`: two permutations that agree along an orbit.
* `Braid.IsSumLoop.sq_eq_iff`, `Braid.IsSumLoop.mem_sphere_iff`: the angles at which a strand,
  and the parameters at which a knot, of a loop in sum position is on the sphere.
* `Braid.IsSumLoop.exists_splitsAlong`: the sphere cuts the knot.
* `Braid.IsSumLoop.exists_splitsAlong_of_rel`: the first type only depends on the strands of the
  first arc.
* `Braid.IsSumLoop.splitsAlong_symm`: the knot that starts on the other arc is cut into the
  same two types, in the other order.
-/

open scoped Manifold ContDiff Topology

namespace Braid

open ClosedBraid Knot

variable {n : ℕ}

/-- Two powers of a permutation agree at a slot exactly when the exponents differ by a multiple
of the period of the slot. -/
private theorem zpow_apply_eq_zpow_apply_iff (π : Equiv.Perm (Fin n)) (a : Fin n) (m m' : ℤ) :
    (π ^ m) a = (π ^ m') a ↔ (Function.minimalPeriod π a : ℤ) ∣ m - m' := by
  constructor
  · intro h
    apply minimalPeriod_dvd_of_zpow_apply π a
    have h1 := congrArg (π ^ (-m')) h
    rwa [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, neg_add_cancel,
      zpow_zero, Equiv.Perm.one_apply, neg_add_eq_sub] at h1
  · rintro ⟨i, hi⟩
    have h1 : m = m' + (Function.minimalPeriod π a : ℤ) * i := by linarith
    have h2 : (π ^ ((Function.minimalPeriod π a : ℤ) * i)) a = a := by
      rw [zpow_mul, zpow_natCast]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod_apply π a) i
    rw [h1, zpow_add, Equiv.Perm.mul_apply, h2]

/-- **Two permutations that agree along an orbit.**  Let `E` relate slots of two permutations so
that related slots are the slot `a₁`, respectively `a₁'`, together, and related slots other than
`a₁` are sent to related slots.  If `a` and `a'` are related and `a` reaches `a₁` after `j₁`
steps, fewer than its period, then the orbits are related for `j₁` steps, and `a'` reaches `a₁'`
after `j₁` steps, fewer than its period. -/
theorem pow_apply_eq_of_rel {π : Equiv.Perm (Fin n)} {n' : ℕ} {π' : Equiv.Perm (Fin n')}
    {a a₁ : Fin n}
    {a' a₁' : Fin n'} {j₁ : ℕ} (hj₁ : (π ^ j₁) a = a₁) (hj₁N : j₁ < Function.minimalPeriod π a)
    {E : Fin n → Fin n' → Prop} (hE₀ : E a a')
    (hE : ∀ b b', E b b' → (b = a₁ ↔ b' = a₁') ∧ (b ≠ a₁ → E (π b) (π' b'))) :
    (∀ j ≤ j₁, E ((π ^ j) a) ((π' ^ j) a')) ∧ (π' ^ j₁) a' = a₁' ∧
      j₁ < Function.minimalPeriod π' a' := by
  -- the first orbit is not at `a₁` before the step `j₁`
  have hne : ∀ j < j₁, (π ^ j) a ≠ a₁ := fun j hj hja => by
    rw [← hj₁, ← zpow_natCast, ← zpow_natCast, zpow_apply_eq_zpow_apply_iff] at hja
    obtain ⟨i, hi⟩ := hja
    have h1 : (0 : ℤ) < (Function.minimalPeriod π a : ℤ) * -i := by
      have : (j : ℤ) < j₁ := by exact_mod_cast hj
      linarith
    have h2 : (1 : ℤ) ≤ -i := by
      by_contra hcon
      have h3 : -i ≤ 0 := by omega
      have h4 : (Function.minimalPeriod π a : ℤ) * -i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h3
      omega
    have h5 : (Function.minimalPeriod π a : ℤ) ≤ (Function.minimalPeriod π a : ℤ) * -i :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) h2
    have h6 : (j₁ : ℤ) < Function.minimalPeriod π a := by exact_mod_cast hj₁N
    have h7 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    linarith
  have hrel : ∀ j ≤ j₁, E ((π ^ j) a) ((π' ^ j) a') := by
    intro j
    induction j with
    | zero => exact fun _ => hE₀
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      exact (hE _ _ (ih (by omega))).2 (hne j (by omega))
  have hj₁' : (π' ^ j₁) a' = a₁' := ((hE _ _ (hrel j₁ le_rfl)).1).1 hj₁
  refine ⟨hrel, hj₁', ?_⟩
  by_contra hcon
  have hN'0 := minimalPeriod_pos π' a'
  have h1 : (π' ^ (j₁ - Function.minimalPeriod π' a')) a' = a₁' := by
    have h2 := pow_minimalPeriod_apply π' a'
    have h3 : j₁ = (j₁ - Function.minimalPeriod π' a') + Function.minimalPeriod π' a' := by omega
    rw [h3, pow_add, Equiv.Perm.mul_apply, h2] at hj₁'
    exact hj₁'
  exact hne (j₁ - Function.minimalPeriod π' a') (by omega)
    (((hE _ _ (hrel (j₁ - Function.minimalPeriod π' a') (by omega))).1).2 h1)

/-- The loop of configurations `(r, z)` with monodromy `π` is *in sum position* at the sphere of
radius `ρ` about the origin, with the crossing strands `a₁` and `a₂` and the crossing angle
`θc`: during the first turn the strands `a₁` and `a₂` are on the sphere exactly at the angle
`θc`, where their distance from the origin has a nonzero derivative, and no other strand meets
the sphere.  (A point at the radius `r` and the height `z` is at the distance `√(r² + z²)` from
the origin.) -/
structure IsSumLoop (π : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (ρ θc : ℝ)
    (a₁ a₂ : Fin n) : Prop where
  /-- The functions form a loop of configurations. -/
  loop : IsConfLoop π r z
  /-- The crossing angle lies inside the first turn. -/
  mem_Ioo : θc ∈ Set.Ioo 0 (2 * Real.pi)
  /-- The two crossing strands are distinct. -/
  ne : a₁ ≠ a₂
  /-- The other strands do not meet the sphere during the first turn. -/
  sq_ne : ∀ a, a ≠ a₁ → a ≠ a₂ → ∀ θ ∈ Set.Icc 0 (2 * Real.pi), r a θ ^ 2 + z a θ ^ 2 ≠ ρ ^ 2
  /-- During the first turn the first crossing strand is on the sphere at the angle `θc` only. -/
  sq_eq_iff_left : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), r a₁ θ ^ 2 + z a₁ θ ^ 2 = ρ ^ 2 ↔ θ = θc
  /-- During the first turn the second crossing strand is on the sphere at the angle `θc`
  only. -/
  sq_eq_iff_right : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), r a₂ θ ^ 2 + z a₂ θ ^ 2 = ρ ^ 2 ↔ θ = θc
  /-- The first crossing strand is not tangent to the sphere. -/
  deriv_left : deriv (fun θ => r a₁ θ ^ 2 + z a₁ θ ^ 2) θc ≠ 0
  /-- The second crossing strand is not tangent to the sphere. -/
  deriv_right : deriv (fun θ => r a₂ θ ^ 2 + z a₂ θ ^ 2) θc ≠ 0

namespace IsSumLoop

variable {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ρ θc : ℝ} {a₁ a₂ : Fin n}

/-- The two crossing strands of a loop in sum position may be exchanged. -/
theorem symm (h : IsSumLoop π r z ρ θc a₁ a₂) : IsSumLoop π r z ρ θc a₂ a₁ :=
  ⟨h.loop, h.mem_Ioo, h.ne.symm, fun a h2 h1 => h.sq_ne a h1 h2, h.sq_eq_iff_right,
    h.sq_eq_iff_left, h.deriv_right, h.deriv_left⟩

/-- **The angles at which a strand of a loop in sum position is on the sphere**: the crossing
angle of the turns in which the strand is one of the two crossing strands. -/
theorem sq_eq_iff (h : IsSumLoop π r z ρ θc a₁ a₂) (a : Fin n) (θ : ℝ) :
    r a θ ^ 2 + z a θ ^ 2 = ρ ^ 2 ↔
      ∃ m : ℤ, θ = θc + m * (2 * Real.pi) ∧ ((π ^ m) a = a₁ ∨ (π ^ m) a = a₂) := by
  constructor
  · intro hq
    obtain ⟨m, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
    rw [h.loop.shift_r_int, h.loop.shift_z_int] at hq
    have hθ₀' : θ₀ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ₀.1, hθ₀.2.le⟩
    by_cases h1 : (π ^ m) a = a₁
    · rw [h1, h.sq_eq_iff_left θ₀ hθ₀'] at hq
      exact ⟨m, by rw [hq], Or.inl h1⟩
    · by_cases h2 : (π ^ m) a = a₂
      · rw [h2, h.sq_eq_iff_right θ₀ hθ₀'] at hq
        exact ⟨m, by rw [hq], Or.inr h2⟩
      · exact absurd hq (h.sq_ne _ h1 h2 θ₀ hθ₀')
  · rintro ⟨m, rfl, h1 | h1⟩
    · rw [h.loop.shift_r_int, h.loop.shift_z_int, h1]
      exact (h.sq_eq_iff_left θc ⟨h.mem_Ioo.1.le, h.mem_Ioo.2.le⟩).2 rfl
    · rw [h.loop.shift_r_int, h.loop.shift_z_int, h1]
      exact (h.sq_eq_iff_right θc ⟨h.mem_Ioo.1.le, h.mem_Ioo.2.le⟩).2 rfl

/-- **The parameters at which the knot of a loop in sum position is on the sphere.**  The strand
that starts where the second crossing strand arrives, followed at `N` times the speed of the
parameter, `N` its period, is on the sphere exactly at the parameters `(θc - 2π) / N` and
`(θc + 2π j₁) / N` and their translates by multiples of `2π`, where `j₁` is a number of turns
after which this strand is the first crossing strand. -/
theorem sq_eq_iff_exists (h : IsSumLoop π r z ρ θc a₁ a₂) {j₁ : ℕ}
    (hj₁ : (π ^ j₁) (π a₂) = a₁) (t : ℝ) :
    r (π a₂) (Function.minimalPeriod π (π a₂) * t) ^ 2 +
        z (π a₂) (Function.minimalPeriod π (π a₂) * t) ^ 2 = ρ ^ 2 ↔
      ∃ i : ℤ, t = (θc - 2 * Real.pi) / Function.minimalPeriod π (π a₂) + i * (2 * Real.pi) ∨
        t = (θc + 2 * Real.pi * j₁) / Function.minimalPeriod π (π a₂) + i * (2 * Real.pi) := by
  have hN : (0 : ℝ) < Function.minimalPeriod π (π a₂) := by
    exact_mod_cast minimalPeriod_pos π (π a₂)
  have h1 : ∀ m : ℤ, (π ^ m) (π a₂) = a₁ ↔
      ∃ i : ℤ, m = j₁ + (Function.minimalPeriod π (π a₂) : ℤ) * i := fun m => by
    rw [← hj₁, ← zpow_natCast, zpow_apply_eq_zpow_apply_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by linarith⟩, fun ⟨i, hi⟩ => ⟨i, by linarith⟩⟩
  have h2 : ∀ m : ℤ, (π ^ m) (π a₂) = a₂ ↔
      ∃ i : ℤ, m = -1 + (Function.minimalPeriod π (π a₂) : ℤ) * i := fun m => by
    have h3 : (π ^ m) (π a₂) = a₂ ↔ (π ^ (m + 1)) (π a₂) = (π ^ (0 : ℤ)) (π a₂) := by
      rw [zpow_zero, Equiv.Perm.one_apply, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        π.injective.eq_iff]
    rw [h3, zpow_apply_eq_zpow_apply_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by linarith⟩, fun ⟨i, hi⟩ => ⟨i, by linarith⟩⟩
  rw [h.sq_eq_iff]
  constructor
  · rintro ⟨m, hm, hm' | hm'⟩
    · obtain ⟨i, rfl⟩ := (h1 m).1 hm'
      refine ⟨i, Or.inr ?_⟩
      push_cast at hm
      field_simp
      linarith
    · obtain ⟨i, rfl⟩ := (h2 m).1 hm'
      refine ⟨i, Or.inl ?_⟩
      push_cast at hm
      field_simp
      linarith
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨-1 + (Function.minimalPeriod π (π a₂) : ℤ) * i, ?_, Or.inr ((h2 _).2 ⟨i, rfl⟩)⟩
      push_cast
      field_simp
      ring
    · refine ⟨j₁ + (Function.minimalPeriod π (π a₂) : ℤ) * i, ?_, Or.inl ((h1 _).2 ⟨i, rfl⟩)⟩
      push_cast
      field_simp
      ring

end IsSumLoop

/-- The squared distance from the origin of the point at the radius `p.1` and the height
`p.2`. -/
private theorem norm_cyl_sq (p : ℝ × ℝ) (θ : ℝ) : ‖cyl p θ‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cyl_apply_zero, cyl_apply_one,
    cyl_apply_two]
  linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq θ

variable {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot that follows a strand of a loop of configurations is not tangent to a sphere about
the origin at a parameter at which the distance of the strand from the origin has a nonzero
derivative. -/
private theorem inner_deriv_ne_zero (hloop : IsConfLoop π r z) {a s : Fin n} {N : ℕ}
    (hK : ∀ t, K 0 t = cyl (r a (N * t), z a (N * t)) (N * t)) (hN : 0 < N) {t₀ θc : ℝ} {m : ℤ}
    (ht₀ : N * t₀ = θc + m * (2 * Real.pi)) (hs : (π ^ m) a = s)
    (hd : deriv (fun θ => r s θ ^ 2 + z s θ ^ 2) θc ≠ 0) :
    inner ℝ (deriv (K 0) t₀) (K 0 t₀ - 0) ≠ 0 := by
  have hKd : HasDerivAt (K 0) (deriv (K 0) t₀) t₀ :=
    ((K.contDiff 0).differentiable (by simp) t₀).hasDerivAt
  have h1 := hKd.norm_sq
  have hra : ∀ θ, r a θ = r s (θ - m * (2 * Real.pi)) := fun θ => by
    rw [← hs, ← hloop.shift_r_int, sub_add_cancel]
  have hza : ∀ θ, z a θ = z s (θ - m * (2 * Real.pi)) := fun θ => by
    rw [← hs, ← hloop.shift_z_int, sub_add_cancel]
  have hfun : (fun t => ‖K 0 t‖ ^ 2) = (fun θ => r s θ ^ 2 + z s θ ^ 2) ∘
      fun t : ℝ => N * t - m * (2 * Real.pi) := by
    funext t
    rw [hK, norm_cyl_sq, hra, hza]
    rfl
  have hq : ContDiff ℝ ∞ fun θ => r s θ ^ 2 + z s θ ^ 2 :=
    ((hloop.contDiff_r s).pow 2).add ((hloop.contDiff_z s).pow 2)
  have hg : HasDerivAt (fun t : ℝ => N * t - m * (2 * Real.pi)) N t₀ := by
    simpa using ((hasDerivAt_id t₀).const_mul (N : ℝ)).sub_const (m * (2 * Real.pi))
  have hθ : (N : ℝ) * t₀ - m * (2 * Real.pi) = θc := by linarith
  have h2 : HasDerivAt ((fun θ => r s θ ^ 2 + z s θ ^ 2) ∘
      fun t : ℝ => N * t - m * (2 * Real.pi)) (deriv (fun θ => r s θ ^ 2 + z s θ ^ 2) θc * N) t₀ :=
    HasDerivAt.comp t₀ (by rw [hθ]; exact (hq.differentiable (by simp) θc).hasDerivAt) hg
  rw [hfun] at h1
  have h3 := h1.unique h2
  rw [sub_zero, real_inner_comm]
  intro h0
  rw [h0, mul_zero] at h3
  exact mul_ne_zero hd (Nat.cast_ne_zero.2 hN.ne') h3.symm

namespace IsSumLoop

variable {ρ θc : ℝ} {a₁ a₂ : Fin n}

/-- The knot that follows the strand which starts where the second crossing strand arrives,
through its `N` turns, is on the sphere exactly at the parameters `(θc - 2π) / N` and
`(θc + 2π j₁) / N` and their translates by multiples of `2π`. -/
theorem mem_sphere_iff (h : IsSumLoop π r z ρ θc a₁ a₂) (hρ : 0 < ρ) {N : ℕ}
    (hN : Function.minimalPeriod π (π a₂) = N) {j₁ : ℕ} (hj₁ : (π ^ j₁) (π a₂) = a₁)
    (hK : ∀ t, K 0 t = cyl (r (π a₂) (N * t), z (π a₂) (N * t)) (N * t)) (t : ℝ) :
    K 0 t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ ↔
      ∃ i : ℤ, t = (θc - 2 * Real.pi) / N + i * (2 * Real.pi) ∨
        t = (θc + 2 * Real.pi * j₁) / N + i * (2 * Real.pi) := by
  subst hN
  rw [mem_sphere_zero_iff_norm, ← h.sq_eq_iff_exists hj₁, ← sq_eq_sq₀ (norm_nonneg _) hρ.le, hK,
    norm_cyl_sq]

/-- The first crossing strand is reached before the last turn: the last turn is that of the
second crossing strand. -/
theorem succ_lt_of_pow_apply_eq (h : IsSumLoop π r z ρ θc a₁ a₂) {N : ℕ}
    (hN : Function.minimalPeriod π (π a₂) = N) {j₁ : ℕ} (hj₁ : (π ^ j₁) (π a₂) = a₁)
    (hj₁N : j₁ < N) : j₁ + 1 < N := by
  rcases Nat.lt_or_ge (j₁ + 1) N with h1 | h1
  · exact h1
  · exfalso
    have h2 : j₁ + 1 = N := by omega
    have h3 := pow_minimalPeriod_apply π (π a₂)
    rw [hN, ← h2, pow_succ', Equiv.Perm.mul_apply, hj₁] at h3
    exact h.ne (π.injective h3)

/-- **The sphere cuts the knot of a loop in sum position.**  The knot that follows the strand
which starts where the second crossing strand arrives, through its `N` turns, is cut by the
sphere at the parameters `(θc - 2π) / N` and `(θc + 2π j₁) / N`, where `j₁ < N` is the number
of turns after which this strand is the first crossing strand. -/
theorem exists_splitsAlong (h : IsSumLoop π r z ρ θc a₁ a₂) (hρ : 0 < ρ) {N : ℕ}
    (hN : Function.minimalPeriod π (π a₂) = N) {j₁ : ℕ} (hj₁ : (π ^ j₁) (π a₂) = a₁)
    (hj₁N : j₁ < N)
    (hK : ∀ t, K 0 t = cyl (r (π a₂) (N * t), z (π a₂) (N * t)) (N * t)) :
    ∃ X Y : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      SplitsAlong (Metric.sphere 0 ρ) K ((θc - 2 * Real.pi) / N)
        ((θc + 2 * Real.pi * j₁) / N) X Y := by
  have hN0 : 0 < N := by rw [← hN]; exact minimalPeriod_pos π (π a₂)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hπ := Real.pi_pos
  have hj₁' : (j₁ : ℝ) + 2 ≤ N := by exact_mod_cast h.succ_lt_of_pow_apply_eq hN hj₁ hj₁N
  have hj₁0 : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
  have hmem := h.mem_sphere_iff hρ hN hj₁ hK
  refine exists_splitsAlong_of_crossesAt (isSmoothSphere_sphere 0 hρ) ?_ ?_
    (fun t ht => (hmem t).1 ht) ?_ ?_
  · rw [div_lt_div_iff_of_pos_right hNr]
    nlinarith
  · rw [div_add' _ _ _ hNr.ne', div_lt_div_iff_of_pos_right hNr]
    nlinarith
  · refine crossesAt_sphere hρ ((hmem _).2 ⟨0, Or.inl (by simp)⟩)
      (inner_deriv_ne_zero h.loop hK hN0 (m := -1) (s := a₂) ?_ ?_ h.deriv_right)
    · field_simp
      push_cast
      ring
    · simp
  · refine crossesAt_sphere hρ ((hmem _).2 ⟨0, Or.inr (by simp)⟩)
      (inner_deriv_ne_zero h.loop hK hN0 (m := j₁) (s := a₁) ?_ ?_ h.deriv_left)
    · field_simp
      push_cast
      ring
    · rw [zpow_natCast]
      exact hj₁

variable {n' : ℕ} {π' : Equiv.Perm (Fin n')} {r' z' : Fin n' → ℝ → ℝ} {a₁' a₂' : Fin n'}
  {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **Two loops in sum position whose first arcs agree turn by turn.**  Let the strands of two
loops in sum position at the same sphere be related by a relation `E` such that the strands on
which the two knots start are related, related strands are at the same points during the first
turn and are first crossing strands together, and related strands other than the first crossing
strands arrive at related strands; let also the second crossing strands agree from some angle
before the crossing on.  If the sphere cuts the first knot into the types `X` and `Y`, and the
second knot has at most as many turns, then the sphere cuts the second knot into the same first
type `X` and some second type. -/
theorem exists_splitsAlong_of_rel (h : IsSumLoop π r z ρ θc a₁ a₂)
    (h' : IsSumLoop π' r' z' ρ θc a₁' a₂') (hρ : 0 < ρ) {N N' : ℕ}
    (hN : Function.minimalPeriod π (π a₂) = N) (hN' : Function.minimalPeriod π' (π' a₂') = N')
    (hNN' : N' ≤ N) {j₁ : ℕ} (hj₁ : (π ^ j₁) (π a₂) = a₁) (hj₁N : j₁ < N)
    {E : Fin n → Fin n' → Prop} (hE₀ : E (π a₂) (π' a₂'))
    (hE : ∀ a a', E a a' → (a = a₁ ↔ a' = a₁') ∧ (a ≠ a₁ → E (π a) (π' a')))
    (hEeq : ∀ a a', E a a' → ∀ θ ∈ Set.Icc 0 (2 * Real.pi), r a θ = r' a' θ ∧ z a θ = z' a' θ)
    {θ₁ : ℝ} (hθ₁ : θ₁ < θc)
    (hlast : ∀ θ ∈ Set.Icc θ₁ (2 * Real.pi), r a₂ θ = r' a₂' θ ∧ z a₂ θ = z' a₂' θ)
    (hK : ∀ t, K 0 t = cyl (r (π a₂) (N * t), z (π a₂) (N * t)) (N * t))
    (hK' : ∀ t, K' 0 t = cyl (r' (π' a₂') (N' * t), z' (π' a₂') (N' * t)) (N' * t))
    {X Y : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hsplit : SplitsAlong (Metric.sphere 0 ρ) K ((θc - 2 * Real.pi) / N)
      ((θc + 2 * Real.pi * j₁) / N) X Y) :
    ∃ Y₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      SplitsAlong (Metric.sphere 0 ρ) K' ((θc - 2 * Real.pi) / N')
        ((θc + 2 * Real.pi * j₁) / N') X Y₂ := by
  obtain ⟨hrel, hj₁', hj₁N'⟩ := pow_apply_eq_of_rel hj₁ (hN ▸ hj₁N) hE₀ hE
  rw [hN'] at hj₁N'
  have hπ := Real.pi_pos
  have hN0 : 0 < N := by rw [← hN]; exact minimalPeriod_pos π (π a₂)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN'0 : 0 < N' := by rw [← hN']; exact minimalPeriod_pos π' (π' a₂')
  have hN'r : (0 : ℝ) < N' := by exact_mod_cast hN'0
  have hS := (isSmoothSphere_sphere (0 : EuclideanSpace ℝ (Fin 3)) hρ).hasFramedSumPrinciple
  -- the two starting strands agree from before the first crossing until after the second
  have hstrand : ∀ θ ∈ Set.Ioo (θ₁ - 2 * Real.pi) (2 * Real.pi * (j₁ + 1)),
      r (π a₂) θ = r' (π' a₂') θ ∧ z (π a₂) θ = z' (π' a₂') θ := by
    intro θ hθ
    rcases le_or_gt θ 0 with h0 | h0
    · have h1 := hlast (θ + 2 * Real.pi) ⟨by linarith [hθ.1], by linarith⟩
      rwa [h.loop.shift_r, h.loop.shift_z, h'.loop.shift_r, h'.loop.shift_z] at h1
    · obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
      have hk0 : 0 ≤ k := by
        by_contra hcon
        have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [hθ₀.2]
      have hkj : k ≤ j₁ := by
        by_contra hcon
        have h1 : (j₁ : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : (j₁ : ℤ) + 1 ≤ k)
        nlinarith [hθ₀.1, hθ.2]
      lift k to ℕ using hk0
      rw [Int.cast_natCast, shift_nat_mul h.loop.shift_r, shift_nat_mul h.loop.shift_z,
        shift_nat_mul h'.loop.shift_r, shift_nat_mul h'.loop.shift_z]
      exact hEeq _ _ (hrel k (by exact_mod_cast hkj)) θ₀ ⟨hθ₀.1, hθ₀.2.le⟩
  have hc : (1 : ℝ) ≤ N / N' := by
    rw [one_le_div hN'r]
    exact_mod_cast hNN'
  have hj' : (j₁ : ℝ) + 2 ≤ N' := by exact_mod_cast h'.succ_lt_of_pow_apply_eq hN' hj₁' hj₁N'
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (θc - θ₁) (2 * Real.pi - θc) / N := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (lt_min (by linarith) (by linarith [h.mem_Ioo.2])) hNr
  have hNε : (N : ℝ) * ε = min (θc - θ₁) (2 * Real.pi - θc) := by
    rw [hε]
    field_simp
  have hb : (θc - 2 * Real.pi) / N' + N / N' * ((θc + 2 * Real.pi * j₁) / N -
      (θc - 2 * Real.pi) / N) = (θc + 2 * Real.pi * j₁) / N' := by
    field_simp
    ring
  have hlen : (N : ℝ) / N' * ((θc + 2 * Real.pi * j₁) / N - (θc - 2 * Real.pi) / N) <
      2 * Real.pi := by
    have h1 : (N : ℝ) / N' * ((θc + 2 * Real.pi * j₁) / N - (θc - 2 * Real.pi) / N) =
        2 * Real.pi * (j₁ + 1) / N' := by
      field_simp
      ring
    rw [h1, div_lt_iff₀ hN'r]
    nlinarith
  have heq : ∀ t ∈ Set.Ioo ((θc - 2 * Real.pi) / N - ε) ((θc + 2 * Real.pi * j₁) / N + ε),
      K' 0 ((θc - 2 * Real.pi) / N' + N / N' * (t - (θc - 2 * Real.pi) / N)) = K 0 t := by
    intro t ht
    have harg : (θc - 2 * Real.pi) / N' + N / N' * (t - (θc - 2 * Real.pi) / N) = N / N' * t := by
      field_simp
      ring
    have hNt : (N' : ℝ) * (N / N' * t) = N * t := by
      field_simp
    rw [harg, hK, hK', hNt]
    have hmem : (N : ℝ) * t ∈ Set.Ioo (θ₁ - 2 * Real.pi) (2 * Real.pi * (j₁ + 1)) := by
      have h1 : (N : ℝ) * ((θc - 2 * Real.pi) / N - ε) < N * t := mul_lt_mul_of_pos_left ht.1 hNr
      have h2 : (N : ℝ) * t < N * ((θc + 2 * Real.pi * j₁) / N + ε) :=
        mul_lt_mul_of_pos_left ht.2 hNr
      rw [mul_sub, mul_div_cancel₀ _ hNr.ne', hNε] at h1
      rw [mul_add, mul_div_cancel₀ _ hNr.ne', hNε] at h2
      constructor
      · linarith [min_le_left (θc - θ₁) (2 * Real.pi - θc)]
      · linarith [min_le_right (θc - θ₁) (2 * Real.pi - θc)]
    obtain ⟨e1, e2⟩ := hstrand _ hmem
    rw [e1, e2]
  have hcross : ∀ t, K' 0 t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ρ →
      ∃ i : ℤ, t = (θc - 2 * Real.pi) / N' + i * (2 * Real.pi) ∨
        t = (θc - 2 * Real.pi) / N' + N / N' * ((θc + 2 * Real.pi * j₁) / N -
          (θc - 2 * Real.pi) / N) + i * (2 * Real.pi) := by
    intro t ht
    obtain ⟨i, hi | hi⟩ := (h'.mem_sphere_iff hρ hN' hj₁' hK' t).1 ht
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr (by rw [hi, hb])⟩
  obtain ⟨Y₂, hY₂⟩ := hsplit.of_eqOn_affine hS hc hε0 hlen heq hcross
  exact ⟨Y₂, by rwa [hb] at hY₂⟩

/-- The strand that starts where the first crossing strand arrives is the second crossing
strand after `N - (j₁ + 2)` turns. -/
theorem pow_apply_left {N : ℕ} (hN : Function.minimalPeriod π (π a₂) = N) {j₁ : ℕ}
    (hj₁ : (π ^ j₁) (π a₂) = a₁) (hj₁N : j₁ + 1 < N) : (π ^ (N - (j₁ + 2))) (π a₁) = a₂ := by
  apply π.injective
  have h3 := pow_minimalPeriod_apply π (π a₂)
  rw [hN] at h3
  have h4 : N = 1 + (N - (j₁ + 2)) + 1 + j₁ := by omega
  calc π ((π ^ (N - (j₁ + 2))) (π a₁)) = (π ^ (1 + (N - (j₁ + 2)) + 1 + j₁)) (π a₂) := by
        rw [← hj₁]
        simp only [pow_add, pow_one, Equiv.Perm.mul_apply]
    _ = π a₂ := by rw [← h4]; exact h3

/-- **The other arc.**  If the sphere cuts the knot through the strand that starts where the
second crossing strand arrives into the types `X` and `Y`, it cuts the knot through the strand
that starts where the first crossing strand arrives, which is the same knot with the parameter
shifted, into the types `Y` and `X`. -/
theorem splitsAlong_symm (h : IsSumLoop π r z ρ θc a₁ a₂) {N : ℕ}
    (hN : Function.minimalPeriod π (π a₂) = N) {j₁ : ℕ} (hj₁ : (π ^ j₁) (π a₂) = a₁)
    (hj₁N : j₁ < N)
    (hK : ∀ t, K 0 t = cyl (r (π a₂) (N * t), z (π a₂) (N * t)) (N * t))
    (hK' : ∀ t, K' 0 t = cyl (r (π a₁) (N * t), z (π a₁) (N * t)) (N * t))
    {X Y : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hsplit : SplitsAlong (Metric.sphere 0 ρ) K ((θc - 2 * Real.pi) / N)
      ((θc + 2 * Real.pi * j₁) / N) X Y) :
    SplitsAlong (Metric.sphere 0 ρ) K' ((θc - 2 * Real.pi) / N)
      ((θc + 2 * Real.pi * (N - (j₁ + 2) : ℕ)) / N) Y X := by
  have hj := h.succ_lt_of_pow_apply_eq hN hj₁ hj₁N
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * Real.pi * (j₁ + 1) / N := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ t, ψ t = t + s := ⟨_, fun _ => rfl⟩
  have hψc : ContDiff ℝ ∞ ψ := by
    rw [funext hψ]
    exact contDiff_id.add contDiff_const
  have hpos : ∀ t, 0 < deriv ψ t := fun t => by
    rw [funext hψ, deriv_add_const, deriv_id'']
    exact one_pos
  have hper : ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi := fun t => by
    rw [hψ, hψ]
    ring
  have hKK' : K' = K.reparam (fun _ => ψ) (fun _ => hψc) (fun _ => hpos) (fun _ => hper) := by
    refine Knot.Link.ext fun i t => ?_
    rw [Fin.fin_one_eq_zero i, Link.reparam_apply, hK, hK', hψ]
    have e : (N : ℝ) * (t + s) = N * t + ((j₁ + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hs]
      push_cast
      field_simp
    have hcyl := cyl_add_int_mul_two_pi (r (π a₁) (N * t), z (π a₁) (N * t)) (N * t)
      ((j₁ + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast] at hcyl
    rw [e, shift_nat_mul h.loop.shift_r, shift_nat_mul h.loop.shift_z, pow_succ',
      Equiv.Perm.mul_apply, hj₁, hcyl]
  have h1 : SplitsAlong (Metric.sphere 0 ρ) K' ((θc - 2 * Real.pi) / N - s)
      ((θc + 2 * Real.pi * j₁) / N - s) X Y := by
    rw [hKK']
    refine SplitsAlong.reparam hψc hpos hper ?_
    rw [hψ, hψ, sub_add_cancel, sub_add_cancel]
    exact hsplit
  have h2 := h1.swap
  have e1 : (θc + 2 * Real.pi * j₁) / N - s = (θc - 2 * Real.pi) / N := by
    rw [hs]
    field_simp
    ring
  have e2 : (θc - 2 * Real.pi) / N - s + 2 * Real.pi =
      (θc + 2 * Real.pi * (N - (j₁ + 2) : ℕ)) / N := by
    rw [hs, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  rwa [e1, e2] at h2

end IsSumLoop

end Braid

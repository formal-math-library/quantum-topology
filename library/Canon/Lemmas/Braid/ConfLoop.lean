import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Basic

section

/-
Loops of configurations of finitely many points in the open half-plane.
-/

/-!
# Loops of configurations in a half-plane

A closed braid around the vertical axis meets every half-plane bounded by the axis in the same
finite number of points.  Recording, for every angle `θ`, the radius `r a θ > 0` and the height
`z a θ` of the point of the strand `a` in the half-plane of angle `θ` turns the closed braid into
a loop of configurations of points of the open half-plane.  After a full turn the strand `a`
continues as the strand `π a`, for a permutation `π` of the strands.

This file holds the part of the theory that does not mention links.

## Main definitions

* `Braid.IsConfLoop π r z`: the functions `r`, `z` form a smooth loop of configurations with
  monodromy `π`.
* `Braid.ConfHomotopic π r z r' z'`: a smooth homotopy through loops of configurations with
  monodromy `π`.

## Main results

* `Braid.ConfHomotopic.of_pattern`: the segment between two loops is a homotopy as soon as, at
  every angle, any two strands are either in the same radial order or in the same vertical order
  in both loops.
* `Braid.ConfHomotopic.of_close`: a loop that is uniformly closer to a given loop than half its
  separation is a loop of configurations and is homotopic to it.
* `Braid.ConfHomotopic.comp_reparam`: reparametrising the angle gives a homotopic loop.
* `Braid.IsConfLoop.exists_separation`: the strands of a loop with finitely many strands stay
  uniformly apart.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*}

/-- The functions `r` (radius) and `z` (height) form a smooth loop of configurations of points of
the open half-plane, indexed by the strands `a : A`, with monodromy `π`: they are smooth in the
angle, radii are positive, at every angle distinct strands are at distinct points, and after a
full turn the strand `a` is where the strand `π a` started. -/
structure IsConfLoop (π : Equiv.Perm A) (r z : A → ℝ → ℝ) : Prop where
  /-- The radius of every strand is a smooth function of the angle. -/
  contDiff_r : ∀ a, ContDiff ℝ ∞ (r a)
  /-- The height of every strand is a smooth function of the angle. -/
  contDiff_z : ∀ a, ContDiff ℝ ∞ (z a)
  /-- Radii are positive. -/
  pos : ∀ a θ, 0 < r a θ
  /-- At every angle distinct strands are at distinct points. -/
  inj : ∀ θ a b, r a θ = r b θ → z a θ = z b θ → a = b
  /-- After a full turn the radius of the strand `a` is that of `π a`. -/
  shift_r : ∀ a θ, r a (θ + 2 * Real.pi) = r (π a) θ
  /-- After a full turn the height of the strand `a` is that of `π a`. -/
  shift_z : ∀ a θ, z a (θ + 2 * Real.pi) = z (π a) θ

/-- A function of the angle that after a full turn is relabelled by `π` is relabelled by `π ^ k`
after `k` full turns. -/
theorem shift_nat_mul {π : Equiv.Perm A} {f : A → ℝ → ℝ}
    (hf : ∀ a θ, f a (θ + 2 * Real.pi) = f (π a) θ) (k : ℕ) (a : A) (θ : ℝ) :
    f a (θ + k * (2 * Real.pi)) = f ((π ^ k) a) θ := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 : θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + k * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [h1, hf, ih, pow_succ]
    rfl

/-- A function of the angle that after a full turn is relabelled by `π` is relabelled by `π ^ k`
after `k` full turns, for every integer `k`. -/
theorem shift_int_mul {π : Equiv.Perm A} {f : A → ℝ → ℝ}
    (hf : ∀ a θ, f a (θ + 2 * Real.pi) = f (π a) θ) (k : ℤ) (a : A) (θ : ℝ) :
    f a (θ + k * (2 * Real.pi)) = f ((π ^ k) a) θ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using shift_nat_mul hf n a θ
  · have h := shift_nat_mul hf n ((π ^ n)⁻¹ a) (θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
    have h2 : θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + n * (2 * Real.pi) = θ := by
      push_cast; ring
    rw [h2] at h
    simp only [zpow_neg, zpow_natCast]
    rw [h]
    simp

namespace IsConfLoop

variable {π : Equiv.Perm A} {r z : A → ℝ → ℝ}

/-- After `k` full turns the radius of the strand `a` is that of `(π ^ k) a`. -/
theorem shift_r_int (h : IsConfLoop π r z) (k : ℤ) (a : A) (θ : ℝ) :
    r a (θ + k * (2 * Real.pi)) = r ((π ^ k) a) θ :=
  shift_int_mul h.shift_r k a θ

/-- After `k` full turns the height of the strand `a` is that of `(π ^ k) a`. -/
theorem shift_z_int (h : IsConfLoop π r z) (k : ℤ) (a : A) (θ : ℝ) :
    z a (θ + k * (2 * Real.pi)) = z ((π ^ k) a) θ :=
  shift_int_mul h.shift_z k a θ

/-- The radius of every strand is continuous. -/
theorem continuous_r (h : IsConfLoop π r z) (a : A) : Continuous (r a) :=
  (h.contDiff_r a).continuous

/-- The height of every strand is continuous. -/
theorem continuous_z (h : IsConfLoop π r z) (a : A) : Continuous (z a) :=
  (h.contDiff_z a).continuous

/-- Distinct strands are at distinct points. -/
theorem ne_or_ne (h : IsConfLoop π r z) (θ : ℝ) {a b : A} (hab : a ≠ b) :
    r a θ ≠ r b θ ∨ z a θ ≠ z b θ := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact hab (h.inj θ a b hcon.1 hcon.2)

end IsConfLoop

/-- Every real number is a multiple of a full turn away from a point of `[0, 2π)`. -/
theorem exists_int_mul_add_mem_Ico (θ : ℝ) :
    ∃ (k : ℤ) (θ₀ : ℝ), θ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧ θ = θ₀ + k * (2 * Real.pi) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⌊θ / (2 * Real.pi)⌋, θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi), ⟨?_, ?_⟩, by ring⟩
  · have := Int.floor_le (θ / (2 * Real.pi))
    have h2 : (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ := by
      calc (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ / (2 * Real.pi) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right this hpos.le
        _ = θ := by field_simp
    linarith
  · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have h2 : θ < ((⌊θ / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := by
      calc θ = θ / (2 * Real.pi) * (2 * Real.pi) := by field_simp
        _ < ((⌊θ / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
            mul_lt_mul_of_pos_right this hpos
    linarith

/-- A property of pairs of distinct strands and an angle that is compatible with full turns holds
at all angles as soon as it holds for the angles of `[0, 2π)`. -/
theorem forall_of_forall_Ico {π : Equiv.Perm A} {P : A → A → ℝ → Prop}
    (hP : ∀ a b θ, P a b (θ + 2 * Real.pi) ↔ P (π a) (π b) θ)
    (h : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ a b, a ≠ b → P a b θ) (θ : ℝ) (a b : A)
    (hab : a ≠ b) : P a b θ := by
  have hnat : ∀ (k : ℕ) (a b : A) (θ : ℝ),
      P a b (θ + k * (2 * Real.pi)) ↔ P ((π ^ k) a) ((π ^ k) b) θ := by
    intro k
    induction k with
    | zero => intro a b θ; simp
    | succ k ih =>
      intro a b θ
      have h1 : θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + k * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [h1, hP, ih, pow_succ]
      rfl
  obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have := (hnat n a b θ₀).2 (h θ₀ hθ₀ _ _ fun hh => hab ((π ^ n).injective hh))
    simpa using this
  · have h3 := hnat n ((π ^ n)⁻¹ a) ((π ^ n)⁻¹ b) (θ₀ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
    have h2 : θ₀ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + n * (2 * Real.pi) = θ₀ := by
      push_cast; ring
    rw [h2] at h3
    have h4 : P ((π ^ n)⁻¹ a) ((π ^ n)⁻¹ b) θ₀ :=
      h θ₀ hθ₀ _ _ fun hh => hab ((π ^ n)⁻¹.injective hh)
    have h5 := h3.1 h4
    simpa using h5

/-- Two loops of configurations with the same monodromy are homotopic if a jointly smooth family
of loops of configurations with that monodromy, parametrised by the unit interval, joins them.
Nothing is asked of the family outside the unit interval. -/
def ConfHomotopic (π : Equiv.Perm A) (r z r' z' : A → ℝ → ℝ) : Prop :=
  ∃ R Z : ℝ → A → ℝ → ℝ,
    (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2) ∧
    (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, IsConfLoop π (R u) (Z u)) ∧
    R 0 = r ∧ Z 0 = z ∧ R 1 = r' ∧ Z 1 = z'

/-- The last loop of a homotopy is a loop of configurations. -/
theorem ConfHomotopic.isConfLoop_right {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (h : ConfHomotopic π r z r' z') : IsConfLoop π r' z' := by
  obtain ⟨R, Z, -, -, h1, -, -, rfl, rfl⟩ := h
  exact h1 1 ⟨zero_le_one, le_rfl⟩

/-- A loop of configurations is homotopic to itself. -/
theorem ConfHomotopic.refl {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (h : IsConfLoop π r z) :
    ConfHomotopic π r z r z :=
  ⟨fun _ => r, fun _ => z, fun a => (h.contDiff_r a).comp contDiff_snd,
    fun a => (h.contDiff_z a).comp contDiff_snd, fun _ _ => h, rfl, rfl, rfl, rfl⟩

/-- A homotopy can be run backwards. -/
theorem ConfHomotopic.symm {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (h : ConfHomotopic π r z r' z') : ConfHomotopic π r' z' r z := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := h
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 : ℝ) - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun u => R (1 - u), fun u => Z (1 - u), fun a => (hR a).comp hs,
    fun a => (hZ a).comp hs, fun u hu => h1 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    ?_, ?_, ?_, ?_⟩ <;> simp

/-- If the convex combination of two real numbers with a positive product vanishes, the weights
are not both in the unit interval. -/
theorem convex_combination_ne_zero {x y u : ℝ} (hxy : 0 < x * y) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) * x + u * y ≠ 0 := by
  intro h
  have hx : x ≠ 0 := fun h0 => by simp [h0] at hxy
  have hx2 : 0 < x ^ 2 := by positivity
  have h1 : (1 - u) * x ^ 2 + u * (x * y) = 0 := by linear_combination x * h
  have h2 : 0 ≤ (1 - u) * x ^ 2 := mul_nonneg (by linarith) hx2.le
  have h3 : 0 ≤ u * (x * y) := mul_nonneg hu0 hxy.le
  have h4 : (1 - u) * x ^ 2 = 0 := by linarith
  have h5 : u * (x * y) = 0 := by linarith
  have h6 : 1 - u = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · exact absurd h hx2.ne'
  have h7 : u = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact h
    · exact absurd h hxy.ne'
  linarith

/-- The order pattern criterion.  Let `r`, `z` be a loop of configurations, and let `r'`, `z'` be
smooth with positive radii and the same behaviour under full turns.  If at every angle any two
distinct strands either have radii in the same strict order in both families, or heights in the
same strict order in both families, then the segment from the first to the second family consists
of loops of configurations: the second family is a loop of configurations and the two are
homotopic. -/
theorem ConfHomotopic.of_pattern {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (h : IsConfLoop π r z) (hr' : ∀ a, ContDiff ℝ ∞ (r' a)) (hz' : ∀ a, ContDiff ℝ ∞ (z' a))
    (hpos' : ∀ a θ, 0 < r' a θ) (hsr' : ∀ a θ, r' a (θ + 2 * Real.pi) = r' (π a) θ)
    (hsz' : ∀ a θ, z' a (θ + 2 * Real.pi) = z' (π a) θ)
    (hp : ∀ θ a b, a ≠ b → 0 < (r a θ - r b θ) * (r' a θ - r' b θ) ∨
      0 < (z a θ - z b θ) * (z' a θ - z' b θ)) :
    ConfHomotopic π r z r' z' := by
  refine ⟨fun u a θ => (1 - u) * r a θ + u * r' a θ, fun u a θ => (1 - u) * z a θ + u * z' a θ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_r a).comp contDiff_snd)).add
      (contDiff_fst.mul ((hr' a).comp contDiff_snd))
  · intro a
    exact ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_z a).comp contDiff_snd)).add
      (contDiff_fst.mul ((hz' a).comp contDiff_snd))
  · intro u hu
    refine ⟨fun a => (contDiff_const.mul (h.contDiff_r a)).add (contDiff_const.mul (hr' a)),
      fun a => (contDiff_const.mul (h.contDiff_z a)).add (contDiff_const.mul (hz' a)), ?_, ?_, ?_,
      ?_⟩
    · intro a θ
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · simp only [← h0, sub_zero, one_mul, zero_mul, add_zero]
        exact h.pos a θ
      · have h1 : 0 ≤ (1 - u) * r a θ := mul_nonneg (by linarith [hu.2]) (h.pos a θ).le
        have h2 : 0 < u * r' a θ := mul_pos h0 (hpos' a θ)
        linarith
    · intro θ a b hr hz
      by_contra hab
      rcases hp θ a b hab with hpr | hpz
      · exact convex_combination_ne_zero hpr hu.1 hu.2 (by linear_combination hr)
      · exact convex_combination_ne_zero hpz hu.1 hu.2 (by linear_combination hz)
    · intro a θ
      simp only [h.shift_r, hsr']
    · intro a θ
      simp only [h.shift_z, hsz']
  · funext a θ; simp
  · funext a θ; simp
  · funext a θ; simp
  · funext a θ; simp

/-- In the situation of the order pattern criterion the second family is a loop of
configurations. -/
theorem IsConfLoop.of_pattern {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (h : IsConfLoop π r z) (hr' : ∀ a, ContDiff ℝ ∞ (r' a)) (hz' : ∀ a, ContDiff ℝ ∞ (z' a))
    (hpos' : ∀ a θ, 0 < r' a θ) (hsr' : ∀ a θ, r' a (θ + 2 * Real.pi) = r' (π a) θ)
    (hsz' : ∀ a θ, z' a (θ + 2 * Real.pi) = z' (π a) θ)
    (hp : ∀ θ a b, a ≠ b → 0 < (r a θ - r b θ) * (r' a θ - r' b θ) ∨
      0 < (z a θ - z b θ) * (z' a θ - z' b θ)) :
    IsConfLoop π r' z' :=
  (ConfHomotopic.of_pattern h hr' hz' hpos' hsr' hsz' hp).isConfLoop_right

/-- The order pattern criterion needs to be checked only for the angles of `[0, 2π)`. -/
theorem ConfHomotopic.of_pattern_Ico {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (h : IsConfLoop π r z) (hr' : ∀ a, ContDiff ℝ ∞ (r' a)) (hz' : ∀ a, ContDiff ℝ ∞ (z' a))
    (hpos' : ∀ a θ, 0 < r' a θ) (hsr' : ∀ a θ, r' a (θ + 2 * Real.pi) = r' (π a) θ)
    (hsz' : ∀ a θ, z' a (θ + 2 * Real.pi) = z' (π a) θ)
    (hp : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ a b, a ≠ b →
      0 < (r a θ - r b θ) * (r' a θ - r' b θ) ∨ 0 < (z a θ - z b θ) * (z' a θ - z' b θ)) :
    ConfHomotopic π r z r' z' := by
  refine ConfHomotopic.of_pattern h hr' hz' hpos' hsr' hsz' fun θ a b hab => ?_
  refine forall_of_forall_Ico (π := π)
    (P := fun a b θ => 0 < (r a θ - r b θ) * (r' a θ - r' b θ) ∨
      0 < (z a θ - z b θ) * (z' a θ - z' b θ)) ?_ hp θ a b hab
  intro a b θ
  simp only [h.shift_r, h.shift_z, hsr', hsz']

/-- A loop that is uniformly close to a loop of configurations is homotopic to it.  If any two
distinct strands of the loop `r`, `z` are at every angle at least `δ` apart in radius or in
height, and `r'`, `z'` are smooth with positive radii, the same behaviour under full turns, and
everywhere closer than `δ / 2` to `r`, `z`, then `r'`, `z'` is a loop of configurations and the
segment between the two loops is a homotopy. -/
theorem ConfHomotopic.of_close {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ} {δ : ℝ}
    (h : IsConfLoop π r z)
    (hsep : ∀ θ a b, a ≠ b → δ ≤ |r a θ - r b θ| ∨ δ ≤ |z a θ - z b θ|)
    (hr' : ∀ a, ContDiff ℝ ∞ (r' a)) (hz' : ∀ a, ContDiff ℝ ∞ (z' a))
    (hpos' : ∀ a θ, 0 < r' a θ) (hsr' : ∀ a θ, r' a (θ + 2 * Real.pi) = r' (π a) θ)
    (hsz' : ∀ a θ, z' a (θ + 2 * Real.pi) = z' (π a) θ)
    (hcr : ∀ a θ, |r' a θ - r a θ| < δ / 2) (hcz : ∀ a θ, |z' a θ - z a θ| < δ / 2) :
    ConfHomotopic π r z r' z' := by
  have key : ∀ x y ea eb : ℝ, δ ≤ |x| → |ea| < δ / 2 → |eb| < δ / 2 → y = x + ea - eb →
      0 < x * y := by
    intro x y ea eb hx hea heb hy
    have h1 := abs_lt.1 hea
    have h2 := abs_lt.1 heb
    rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hx3 : 0 < x := by linarith
      have hy3 : 0 < y := by linarith
      exact mul_pos hx3 hy3
    · have hy3 : y < 0 := by linarith
      exact mul_pos_of_neg_of_neg hx2 hy3
  refine ConfHomotopic.of_pattern h hr' hz' hpos' hsr' hsz' fun θ a b hab => ?_
  rcases hsep θ a b hab with hs | hs
  · exact Or.inl (key _ _ (r' a θ - r a θ) (r' b θ - r b θ) hs (hcr a θ) (hcr b θ) (by ring))
  · exact Or.inr (key _ _ (z' a θ - z a θ) (z' b θ - z b θ) hs (hcz a θ) (hcz b θ) (by ring))

/-- Reparametrising the angle of a loop of configurations by a smooth map of the line that
commutes with full turns gives a loop of configurations with the same monodromy. -/
theorem IsConfLoop.comp_reparam {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (h : IsConfLoop π r z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) :
    IsConfLoop π (fun a θ => r a (φ θ)) (fun a θ => z a (φ θ)) where
  contDiff_r a := (h.contDiff_r a).comp hφ
  contDiff_z a := (h.contDiff_z a).comp hφ
  pos a θ := h.pos a (φ θ)
  inj θ a b := h.inj (φ θ) a b
  shift_r a θ := by simp only [hφs, h.shift_r]
  shift_z a θ := by simp only [hφs, h.shift_z]

/-- Reparametrising the angle of a loop of configurations by a smooth map of the line that
commutes with full turns gives a homotopic loop: the reparametrisation is joined to the identity
by a segment. -/
theorem ConfHomotopic.comp_reparam {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (h : IsConfLoop π r z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) :
    ConfHomotopic π r z (fun a θ => r a (φ θ)) (fun a θ => z a (φ θ)) := by
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * p.2 + p.1 * φ p.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hφ.comp contDiff_snd))
  refine ⟨fun u a θ => r a ((1 - u) * θ + u * φ θ), fun u a θ => z a ((1 - u) * θ + u * φ θ),
    fun a => (h.contDiff_r a).comp hψ, fun a => (h.contDiff_z a).comp hψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro u _
    have hu : ContDiff ℝ ∞ fun θ : ℝ => (1 - u) * θ + u * φ θ :=
      (contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)
    refine h.comp_reparam hu fun θ => ?_
    rw [hφs]
    ring
  · funext a θ; simp
  · funext a θ; simp
  · funext a θ; simp
  · funext a θ; simp

/-- Relabelling the strands of a loop of configurations along a bijection gives a loop of
configurations whose monodromy is the conjugate permutation. -/
theorem IsConfLoop.relabel {B : Type*} {π : Equiv.Perm A} {r z : A → ℝ → ℝ}
    (h : IsConfLoop π r z) (e : A ≃ B) :
    IsConfLoop ((e.symm.trans π).trans e) (fun b => r (e.symm b)) (fun b => z (e.symm b)) where
  contDiff_r b := h.contDiff_r _
  contDiff_z b := h.contDiff_z _
  pos b θ := h.pos _ θ
  inj θ a b hr hz := e.symm.injective (h.inj θ _ _ hr hz)
  shift_r b θ := by simp [h.shift_r]
  shift_z b θ := by simp [h.shift_z]

/-- Relabelling the strands of two homotopic loops along a bijection gives homotopic loops. -/
theorem ConfHomotopic.relabel {B : Type*} {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (h : ConfHomotopic π r z r' z') (e : A ≃ B) :
    ConfHomotopic ((e.symm.trans π).trans e) (fun b => r (e.symm b)) (fun b => z (e.symm b))
      (fun b => r' (e.symm b)) (fun b => z' (e.symm b)) := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨fun u b => R u (e.symm b), fun u b => Z u (e.symm b), fun b => hR _, fun b => hZ _,
    fun u hu => (h1 u hu).relabel e, rfl, rfl, rfl, rfl⟩

section Separation

variable [Finite A] {π : Equiv.Perm A} {r z : A → ℝ → ℝ}

/-- Finitely many positive numbers have a positive common lower bound. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ m i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min m
    exact ⟨m i₀, hm i₀, hi₀⟩

/-- The strands of a loop of configurations with finitely many strands stay uniformly apart: there
is `δ > 0` such that at every angle any two distinct strands differ by at least `δ` in radius or
in height. -/
theorem IsConfLoop.exists_separation (h : IsConfLoop π r z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ a b, a ≠ b → δ ≤ |r a θ - r b θ| ∨ δ ≤ |z a θ - z b θ| := by
  have hcpt : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_rfl, by positivity⟩
  have hpair : ∀ p : {p : A × A // p.1 ≠ p.2}, ∃ m : ℝ, 0 < m ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        m ≤ max |r p.1.1 θ - r p.1.2 θ| |z p.1.1 θ - z p.1.2 θ| := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hcont : Continuous fun θ => max |r a θ - r b θ| |z a θ - z b θ| :=
      (((h.continuous_r a).sub (h.continuous_r b)).abs).max
        (((h.continuous_z a).sub (h.continuous_z b)).abs)
    obtain ⟨θ₀, hθ₀, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
    refine ⟨_, ?_, fun θ hθ => hmin hθ⟩
    rcases h.ne_or_ne θ₀ hab with h1 | h1
    · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 h1))
    · exact lt_max_of_lt_right (abs_pos.2 (sub_ne_zero.2 h1))
  choose m hm0 hm using hpair
  obtain ⟨δ, hδ, hδm⟩ := exists_pos_le_of_finite m hm0
  refine ⟨δ, hδ, fun θ a b hab => ?_⟩
  refine forall_of_forall_Ico (π := π)
    (P := fun a b θ => δ ≤ |r a θ - r b θ| ∨ δ ≤ |z a θ - z b θ|) ?_ ?_ θ a b hab
  · intro a b θ
    simp only [h.shift_r, h.shift_z]
  · intro θ hθ a b hab
    have h1 := (hδm ⟨(a, b), hab⟩).trans (hm ⟨(a, b), hab⟩ θ ⟨hθ.1, hθ.2.le⟩)
    exact le_max_iff.1 h1

end Separation

end Braid


end

section

/-
Smooth steps on an interval.
-/

/-!
# Smooth steps

`Braid.step α β` is a smooth monotone function on the line that is `0` up to `α`, `1` from `β`
on, and has values in `[0, 1]`.  Loops of configurations that move one strand at a time, and
reparametrisations of the angle, are built from such steps.
-/

open scoped ContDiff

namespace Braid

/-- The smooth step from `0` to `1` over the interval `[α, β]`. -/
noncomputable def step (α β θ : ℝ) : ℝ :=
  Real.smoothTransition ((θ - α) / (β - α))

/-- The step is a smooth function. -/
theorem contDiff_step (α β : ℝ) : ContDiff ℝ ∞ (step α β) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The step is a continuous function. -/
theorem continuous_step (α β : ℝ) : Continuous (step α β) :=
  (contDiff_step α β).continuous

/-- The step takes nonnegative values. -/
theorem step_nonneg (α β θ : ℝ) : 0 ≤ step α β θ :=
  Real.smoothTransition.nonneg _

/-- The step takes values at most `1`. -/
theorem step_le_one (α β θ : ℝ) : step α β θ ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The step is `0` up to the beginning of its interval. -/
theorem step_of_le {α β θ : ℝ} (hαβ : α < β) (h : θ ≤ α) : step α β θ = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The step is `1` from the end of its interval on. -/
theorem step_of_ge {α β θ : ℝ} (hαβ : α < β) (h : β ≤ θ) : step α β θ = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The step is `1` at the end of its interval. -/
theorem step_right {α β : ℝ} (hαβ : α < β) : step α β β = 1 :=
  step_of_ge hαβ le_rfl

/-- The step is positive after the beginning of its interval. -/
theorem step_pos_of_lt {α β θ : ℝ} (hαβ : α < β) (h : α < θ) : 0 < step α β θ :=
  Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

/-- The step is less than `1` before the end of its interval. -/
theorem step_lt_one_of_lt {α β θ : ℝ} (hαβ : α < β) (h : θ < β) : step α β θ < 1 :=
  Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by linarith)).2 (by linarith))

/-- The step is a monotone function. -/
theorem monotone_step {α β : ℝ} (hαβ : α < β) : Monotone (step α β) := by
  intro θ θ' h
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))

end Braid


end

section

/-
Extension of a family of functions on one turn to all angles by a monodromy permutation.
-/

/-!
# Extension by monodromy

A loop of configurations with monodromy `π` is determined by its restriction to the angles of one
turn.  Conversely a family `g a` of smooth functions on the line such that `g a` is constant
before the angle `0`, constant after the angle `2π`, and such that `g a` ends at the value at
which `g (π a)` starts, extends to a smooth family with monodromy `π`.

## Main definitions and results

* `Braid.monodromyExtend π g`: the extension.
* `Braid.monodromyExtend_of_mem_Ico`: it agrees with `g` on `[0, 2π)`.
* `Braid.monodromyExtend_add_two_pi`: its behaviour under a full turn.
* `Braid.contDiff_monodromyExtend`: it is smooth.
* `Braid.exists_reparam_extension`: the same construction for reparametrisations of the line
  that commute with full turns.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*}

/-- The number of full turns below the angle `θ`. -/
noncomputable def turns (θ : ℝ) : ℤ := ⌊θ / (2 * Real.pi)⌋

/-- The angle `θ` lies after exactly `k` full turns when it is in the half-open interval from
`k` full turns to `k + 1` full turns. -/
theorem turns_eq_iff {θ : ℝ} {k : ℤ} :
    turns θ = k ↔ k * (2 * Real.pi) ≤ θ ∧ θ < (k + 1) * (2 * Real.pi) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold turns
  rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos]

/-- An angle of the first turn lies after no full turn. -/
theorem turns_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) : turns θ = 0 := by
  rw [turns_eq_iff]
  simpa using hθ

/-- One more full turn of the angle is one more full turn counted. -/
theorem turns_add_two_pi (θ : ℝ) : turns (θ + 2 * Real.pi) = turns θ + 1 := by
  rw [turns_eq_iff]
  have h := (turns_eq_iff (θ := θ) (k := turns θ)).1 rfl
  push_cast
  constructor <;> nlinarith [h.1, h.2]

/-- The extension by the monodromy `π` of a family `g` of functions given on one turn: at an
angle `θ` that lies `k` full turns after an angle `θ₀` of `[0, 2π)`, the strand `a` is where `g`
puts the strand `(π ^ k) a` at the angle `θ₀`. -/
noncomputable def monodromyExtend (π : Equiv.Perm A) (g : A → ℝ → ℝ) (a : A) (θ : ℝ) : ℝ :=
  g ((π ^ turns θ) a) (θ - turns θ * (2 * Real.pi))

/-- The extension agrees with the given family on the first turn. -/
theorem monodromyExtend_of_mem_Ico (π : Equiv.Perm A) (g : A → ℝ → ℝ) (a : A) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) : monodromyExtend π g a θ = g a θ := by
  simp [monodromyExtend, turns_of_mem_Ico hθ]

/-- After a full turn the extension of the strand `a` is that of the strand `π a`. -/
theorem monodromyExtend_add_two_pi (π : Equiv.Perm A) (g : A → ℝ → ℝ) (a : A) (θ : ℝ) :
    monodromyExtend π g a (θ + 2 * Real.pi) = monodromyExtend π g (π a) θ := by
  unfold monodromyExtend
  rw [turns_add_two_pi, zpow_add_one]
  congr 1
  push_cast
  ring

/-- The extension agrees with the given family on the closed first turn, if every member of
the family ends at the value at which the member of the next strand starts. -/
theorem monodromyExtend_of_mem_Icc {π : Equiv.Perm A} {g : A → ℝ → ℝ}
    (hg : ∀ a, g a (2 * Real.pi) = g (π a) 0) (a : A) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) : monodromyExtend π g a θ = g a θ := by
  rcases eq_or_lt_of_le hθ.2 with h | h
  · have h1 := monodromyExtend_add_two_pi π g a 0
    rw [zero_add] at h1
    rw [h, h1, monodromyExtend_of_mem_Ico π g (π a) ⟨le_rfl, by positivity⟩, hg]
  · exact monodromyExtend_of_mem_Ico π g a ⟨hθ.1, h⟩

/-- Near an angle with `k` full turns below it, the extension is the sum of the contributions of
the turns number `k - 1` and `k`, corrected by the value at their junction. -/
theorem monodromyExtend_eq_of_mem_Ioo {π : Equiv.Perm A} {g : A → ℝ → ℝ} (i : A → ℝ)
    (h0 : ∀ a, ∀ θ ≤ 0, g a θ = i a) (h1 : ∀ a θ, 2 * Real.pi ≤ θ → g a θ = i (π a)) (a : A)
    (k : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo ((k - 1) * (2 * Real.pi)) ((k + 1) * (2 * Real.pi))) :
    monodromyExtend π g a θ =
      g ((π ^ (k - 1)) a) (θ - (k - 1) * (2 * Real.pi)) + g ((π ^ k) a) (θ - k * (2 * Real.pi)) -
        i ((π ^ k) a) := by
  rcases lt_or_ge θ (k * (2 * Real.pi)) with hlt | hge
  · have ht : turns θ = k - 1 := by
      rw [turns_eq_iff]
      push_cast
      exact ⟨hθ.1.le, by linarith⟩
    have h2 : g ((π ^ k) a) (θ - k * (2 * Real.pi)) = i ((π ^ k) a) := h0 _ _ (by linarith)
    simp only [monodromyExtend, ht, h2]
    push_cast
    ring
  · have ht : turns θ = k := by
      rw [turns_eq_iff]
      exact ⟨hge, hθ.2⟩
    have h2 : g ((π ^ (k - 1)) a) (θ - (k - 1) * (2 * Real.pi)) = i ((π ^ k) a) := by
      rw [h1 _ _ (by linarith)]
      congr 1
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2
      ring
    simp only [monodromyExtend, ht, h2]
    ring

/-- The extension by monodromy of a smooth family whose members are constant before the angle
`0` and after the angle `2π`, with the end value of `g a` equal to the start value of `g (π a)`,
is smooth. -/
theorem contDiff_monodromyExtend {π : Equiv.Perm A} {g : A → ℝ → ℝ}
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (i : A → ℝ) (h0 : ∀ a, ∀ θ ≤ 0, g a θ = i a)
    (h1 : ∀ a θ, 2 * Real.pi ≤ θ → g a θ = i (π a)) (a : A) :
    ContDiff ℝ ∞ (monodromyExtend π g a) := by
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨hk1, hk2⟩ := (turns_eq_iff (θ := θ₀) (k := turns θ₀)).1 rfl
  set k := turns θ₀ with hk
  have hmem : Set.Ioo (((k : ℝ) - 1) * (2 * Real.pi)) ((k + 1) * (2 * Real.pi)) ∈ nhds θ₀ :=
    Ioo_mem_nhds (by linarith) hk2
  have hsm : ContDiff ℝ ∞ fun θ : ℝ =>
      g ((π ^ (k - 1)) a) (θ - (k - 1) * (2 * Real.pi)) + g ((π ^ k) a) (θ - k * (2 * Real.pi)) -
        i ((π ^ k) a) :=
    (((hg _).comp (contDiff_id.sub contDiff_const)).add
      ((hg _).comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with θ hθ
  exact monodromyExtend_eq_of_mem_Ioo i h0 h1 a k hθ

/-- A smooth function on the line that is `0` before `0` and `2π` after `2π` extends its
restriction to `[0, 2π)` to a smooth map of the line that commutes with full turns. -/
theorem exists_reparam_extension {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ θ ≤ 0, φ θ = 0)
    (h1 : ∀ θ, 2 * Real.pi ≤ θ → φ θ = 2 * Real.pi) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ θ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * Real.pi) ∧
      ∀ θ ∈ Set.Ico 0 (2 * Real.pi), Φ θ = φ θ := by
  let π : Equiv.Perm ℤ := Equiv.addRight 1
  let g : ℤ → ℝ → ℝ := fun k θ => k * (2 * Real.pi) + φ θ
  have hpow : ∀ (j : ℤ) (m : ℤ), (π ^ j) m = m + j := by
    intro j m
    have hnat : ∀ (n : ℕ) (m : ℤ), (π ^ n) m = m + n := by
      intro n
      induction n with
      | zero => intro m; simp
      | succ n ih =>
        intro m
        rw [pow_succ, Equiv.Perm.mul_apply, ih]
        simp only [π, Equiv.coe_addRight]
        push_cast
        ring
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · simpa using hnat n m
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hnat]
      ring
  refine ⟨monodromyExtend π g 0, ?_, ?_, ?_⟩
  · have hg : ∀ k, ContDiff ℝ ∞ (g k) := fun k => contDiff_const.add hφ
    refine contDiff_monodromyExtend (π := π) (g := g) hg
      (fun k => (k : ℝ) * (2 * Real.pi)) (fun k θ hθ => ?_) (fun k θ hθ => ?_) 0
    · simp only [g, h0 θ hθ, add_zero]
    · simp only [g, h1 θ hθ, π, Equiv.coe_addRight]
      push_cast
      ring
  · intro θ
    rw [monodromyExtend_add_two_pi]
    simp only [monodromyExtend, g, hpow, π, Equiv.coe_addRight]
    push_cast
    ring
  · intro θ hθ
    rw [monodromyExtend_of_mem_Ico _ _ _ hθ]
    simp [g]

end Braid


end

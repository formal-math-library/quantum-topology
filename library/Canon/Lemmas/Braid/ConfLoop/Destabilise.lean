import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.Braid.ConfLoop.Kink
import Canon.Lemmas.Braid.LiftLetter

/-!
# Removing a last crossing with a new innermost strand

A loop of configurations on the strands `Option A` that reads a word in the old slots followed
by one crossing of the last two slots has a kink: the new strand `none` crosses the old strand
in the last old slot once and is otherwise idle next to the axis.  This file brings such a loop
into a normal form (`Braid.exists_kink_normal_form`), pulls the kink straight
(`Braid.exists_dekinked`) and reads the word on the loop that remains.

Route: the kink is made of two pieces of a helix at a small radius joined through the
monodromy (normal form, a homotopy of loops of configurations); the helix is then closed up
directly, which removes the new strand from the monodromy, by
`Braid.kinkRelated_of_isConfLoop_kink`.
-/

open scoped ContDiff Manifold

namespace Braid

variable {A : Type*}

/-- The angle `θ` lies less than a full turn above the full turns below it. -/
theorem sub_turns_mem_Ico (θ : ℝ) : θ - turns θ * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := (turns_eq_iff (θ := θ) (k := turns θ)).1 rfl
  constructor <;> linarith

/-- Near an angle with `k` full turns below it, the extension by monodromy of a family whose
members fit together at the end of the turn is the member of the strand `(π ^ k) a`. -/
theorem monodromyExtend_eq_of_compat {π : Equiv.Perm A} {g : A → ℝ → ℝ} {δ : ℝ}
    (hδ : δ ≤ 2 * Real.pi)
    (hcompat : ∀ a θ, -δ < θ → θ < 0 → g a (θ + 2 * Real.pi) = g (π a) θ) (a : A) (k : ℤ)
    {θ : ℝ} (h1 : k * (2 * Real.pi) - δ < θ) (h2 : θ < (k + 1) * (2 * Real.pi)) :
    monodromyExtend π g a θ = g ((π ^ k) a) (θ - k * (2 * Real.pi)) := by
  rcases lt_or_ge θ (k * (2 * Real.pi)) with hlt | hge
  · have ht : turns θ = k - 1 := by
      rw [turns_eq_iff]
      push_cast
      constructor <;> linarith
    have h3 : θ - ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) = θ - k * (2 * Real.pi) + 2 * Real.pi := by
      push_cast
      ring
    have h4 : π ((π ^ (k - 1)) a) = (π ^ k) a := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2
      ring
    unfold monodromyExtend
    rw [ht, h3, hcompat _ _ (by linarith) (by linarith), h4]
  · have ht : turns θ = k := by
      rw [turns_eq_iff]
      exact ⟨hge, h2⟩
    unfold monodromyExtend
    rw [ht]

/-- The extension by monodromy of a smooth family whose members fit together near the end of the
turn is smooth. -/
theorem contDiff_monodromyExtend_of_compat {π : Equiv.Perm A} {g : A → ℝ → ℝ}
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 2 * Real.pi)
    (hcompat : ∀ a θ, -δ < θ → θ < 0 → g a (θ + 2 * Real.pi) = g (π a) θ) (a : A) :
    ContDiff ℝ ∞ (monodromyExtend π g a) := by
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  obtain ⟨hk1, hk2⟩ := (turns_eq_iff (θ := θ₀) (k := turns θ₀)).1 rfl
  set k := turns θ₀ with hk
  have hmem : Set.Ioo ((k : ℝ) * (2 * Real.pi) - δ) ((k + 1) * (2 * Real.pi)) ∈ nhds θ₀ :=
    Ioo_mem_nhds (by linarith) hk2
  have hsm : ContDiff ℝ ∞ fun θ : ℝ => g ((π ^ k) a) (θ - k * (2 * Real.pi)) :=
    (hg _).comp (contDiff_id.sub contDiff_const)
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with θ hθ
  exact monodromyExtend_eq_of_compat hδ hcompat a k hθ.1 hθ.2

/-- The extensions by monodromy of two smooth families that fit together near the end of the
turn form a loop of configurations, as soon as over one turn the radii are positive and distinct
strands are at distinct points. -/
theorem isConfLoop_monodromyExtend {π : Equiv.Perm A} {gr gz : A → ℝ → ℝ}
    (hgr : ∀ a, ContDiff ℝ ∞ (gr a)) (hgz : ∀ a, ContDiff ℝ ∞ (gz a)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 2 * Real.pi)
    (hcr : ∀ a θ, -δ < θ → θ < 0 → gr a (θ + 2 * Real.pi) = gr (π a) θ)
    (hcz : ∀ a θ, -δ < θ → θ < 0 → gz a (θ + 2 * Real.pi) = gz (π a) θ)
    (hpos : ∀ a, ∀ θ ∈ Set.Ico 0 (2 * Real.pi), 0 < gr a θ)
    (hinj : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ a b, gr a θ = gr b θ → gz a θ = gz b θ → a = b) :
    IsConfLoop π (monodromyExtend π gr) (monodromyExtend π gz) where
  contDiff_r := contDiff_monodromyExtend_of_compat hgr hδ0 hδ hcr
  contDiff_z := contDiff_monodromyExtend_of_compat hgz hδ0 hδ hcz
  pos _ θ := hpos _ _ (sub_turns_mem_Ico θ)
  inj θ _ _ hr hz := (π ^ turns θ).injective (hinj _ (sub_turns_mem_Ico θ) _ _ hr hz)
  shift_r := monodromyExtend_add_two_pi π gr
  shift_z := monodromyExtend_add_two_pi π gz

/-- A convex combination of two numbers above a bound is above the bound. -/
theorem lt_convex_combination {c x y b : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hx : b < x) (hy : b < y) :
    b < (1 - c) * x + c * y := by
  rcases le_total c (1 / 2) with h | h
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hy.le)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx.le)]

/-- A convex combination of two numbers below a bound is below the bound. -/
theorem convex_combination_lt {c x y b : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hx : x < b) (hy : y < b) :
    (1 - c) * x + c * y < b := by
  rcases le_total c (1 / 2) with h | h
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hy.le)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx.le)]

/-- The heights of the two strands of a kink keep their order while they are moved to the
heights of the normal form: the lower one is moved down and the upper one up. -/
theorem kink_heights_aux {ε M u v p q c c' : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : |u| ≤ M)
    (hv : |v| ≤ M) (h5 : 0 < ε * (v - u)) (hp : ε * p ≤ -(M + 1)) (hq : M + 1 ≤ ε * q)
    (hc0 : 0 ≤ c) (hc1' : c' ≤ 1) :
    0 < (u - v) * (((1 - c) * u + c * p) - ((1 - c') * q + c' * v)) := by
  have hu' := abs_le.1 hu
  have hv' := abs_le.1 hv
  rcases hε with rfl | rfl
  · have h6 : 0 ≤ c * (u - p) := mul_nonneg hc0 (by linarith)
    have h7 : 0 ≤ (1 - c') * (q - v) := mul_nonneg (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  · have h6 : 0 ≤ c * (p - u) := mul_nonneg hc0 (by linarith)
    have h7 : 0 ≤ (1 - c') * (v - q) := mul_nonneg (by linarith) (by linarith)
    exact mul_pos (by linarith) (by nlinarith)

/-- **Normal form of a kink.**  Let a loop of configurations have a new strand `none`, which
the strand `a₀` becomes after a full turn.  Assume that up to the angle `s` the new strand is
nearer to the axis than the strands other than `a₀`, and up to the angle `t < s` nearer than
`a₀`; that from `t` on the strand `a₀` is nearer to the axis than the other old strands, and from
`s` on nearer than the new strand; and that between `t` and `s` the new strand is above `a₀`
(below it if `ε = -1`).  Then the loop is homotopic to a loop that is unchanged on the other
strands, on `a₀` up to `t` and on the new strand from `s` on, and in which `a₀` runs from an
angle `θE` on, and the new strand up to an angle `θX`, at a small constant radius `ρ` with a
height that is an affine function of the total angle. -/
theorem exists_kink_normal_form [Finite A] {π' : Equiv.Perm (Option A)}
    {r' z' : Option A → ℝ → ℝ} (hc : IsConfLoop π' r' z') {a₀ : A} (ha₀ : π' (some a₀) = none)
    {t s ε : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 2 * Real.pi) (hε : ε = 1 ∨ ε = -1)
    (h1 : ∀ θ ∈ Set.Icc 0 s, ∀ a, a ≠ a₀ → r' none θ < r' (some a) θ)
    (h2 : ∀ θ ∈ Set.Icc 0 t, r' none θ < r' (some a₀) θ)
    (h3 : ∀ θ ∈ Set.Icc t (2 * Real.pi), ∀ a, a ≠ a₀ → r' (some a₀) θ < r' (some a) θ)
    (h4 : ∀ θ ∈ Set.Icc s (2 * Real.pi), r' (some a₀) θ < r' none θ)
    (h5 : ∀ θ ∈ Set.Icc t s, 0 < ε * (z' none θ - z' (some a₀) θ)) :
    ∃ (r'' z'' : Option A → ℝ → ℝ) (t₂ θE θX s₂ ρ h₁ h₀ : ℝ),
      ConfHomotopic π' r' z' r'' z'' ∧ t < t₂ ∧ t₂ < θE ∧ θE < θX ∧ θX < s₂ ∧ s₂ < s ∧
      0 < ε * h₁ ∧
      (∀ a, a ≠ a₀ → ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        r'' (some a) θ = r' (some a) θ ∧ z'' (some a) θ = z' (some a) θ) ∧
      (∀ θ ∈ Set.Icc 0 t,
        r'' (some a₀) θ = r' (some a₀) θ ∧ z'' (some a₀) θ = z' (some a₀) θ) ∧
      (∀ θ ∈ Set.Icc s (2 * Real.pi), r'' none θ = r' none θ ∧ z'' none θ = z' none θ) ∧
      (∀ θ ∈ Set.Icc θE (2 * Real.pi), r'' (some a₀) θ = ρ) ∧
      (∀ θ ∈ Set.Ico 0 θE, ρ < r'' (some a₀) θ) ∧
      (∀ θ ∈ Set.Icc t₂ (2 * Real.pi), z'' (some a₀) θ = h₁ * θ + h₀) ∧
      (∀ θ ∈ Set.Icc 0 θX, r'' none θ = ρ) ∧
      (∀ θ ∈ Set.Ioc θX (2 * Real.pi), ρ < r'' none θ) ∧
      (∀ θ ∈ Set.Icc 0 s₂, z'' none θ = h₁ * (θ + 2 * Real.pi) + h₀) ∧
      (∀ a, a ≠ a₀ → ∀ θ, ρ < r' (some a) θ) ∧
      ∀ θ ∈ Set.Icc t s, ∀ a, a ≠ a₀ →
        r'' (some a₀) θ < r' (some a) θ ∧ r'' none θ < r' (some a) θ := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the small radius
  obtain ⟨m₀, hm₀, hm₀le⟩ := hc.exists_pos_le
  set ρ := m₀ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρlt : ∀ x θ, ρ < r' x θ := fun x θ => by
    have := hm₀le x θ
    linarith
  -- a bound for the heights of the two strands that cross
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous_z (some a₀)).continuousOn (s := Set.Icc t s)
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous_z none).continuousOn (s := Set.Icc t s)
  set M := |C₁| + |C₂| with hM
  have hM0 : 0 ≤ M := by positivity
  have hMa : ∀ θ ∈ Set.Icc t s, |z' (some a₀) θ| ≤ M := fun θ hθ => by
    have := hC₁ θ hθ
    rw [Real.norm_eq_abs] at this
    have h' := le_abs_self C₁
    have h'' := abs_nonneg C₂
    linarith
  have hMn : ∀ θ ∈ Set.Icc t s, |z' none θ| ≤ M := fun θ hθ => by
    have := hC₂ θ hθ
    rw [Real.norm_eq_abs] at this
    have h' := le_abs_self C₂
    have h'' := abs_nonneg C₁
    linarith
  -- the angles at which the strands change
  set D := (s - t) / 7 with hD
  have hD0 : 0 < D := by
    rw [hD]
    linarith
  have hsD : s = t + 7 * D := by
    rw [hD]
    ring
  set t₁ := t + D with ht₁
  set t₂ := t + 2 * D with ht₂
  set θE := t + 3 * D with hθE
  set θX := t + 4 * D with hθX
  set s₂ := t + 5 * D with hs₂
  set s₁ := t + 6 * D with hs₁
  -- the height of the kink
  have hden : 0 < Real.pi - (s - t) / 2 := by linarith
  set κ := (M + 1) / (Real.pi - (s - t) / 2) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) hden
  have hκden : κ * (Real.pi - (s - t) / 2) = M + 1 := div_mul_cancel₀ _ hden.ne'
  set h₁ := ε * κ with hh₁
  set h₀ := -(ε * κ) * (Real.pi + (s + t) / 2) with hh₀
  have hεsq : ε * ε = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hεh₁ : 0 < ε * h₁ := by
    rw [hh₁, ← mul_assoc, hεsq, one_mul]
    exact hκ0
  have hlow : ∀ θ ∈ Set.Icc t s, ε * (h₁ * θ + h₀) ≤ -(M + 1) := by
    intro θ hθ
    have h6 : ε * (h₁ * θ + h₀) = κ * (θ - Real.pi - (s + t) / 2) := by
      rw [hh₁, hh₀]
      linear_combination (κ * θ - κ * (Real.pi + (s + t) / 2)) * hεsq
    rw [h6]
    nlinarith [hθ.2]
  have hhigh : ∀ θ ∈ Set.Icc t s, M + 1 ≤ ε * (h₁ * (θ + 2 * Real.pi) + h₀) := by
    intro θ hθ
    have h6 : ε * (h₁ * (θ + 2 * Real.pi) + h₀) = κ * (θ + Real.pi - (s + t) / 2) := by
      rw [hh₁, hh₀]
      linear_combination (κ * (θ + 2 * Real.pi) - κ * (Real.pi + (s + t) / 2)) * hεsq
    rw [h6]
    nlinarith [hθ.1]
  -- the weights
  have h1E : t₁ < θE := by linarith
  have h12 : t₁ < t₂ := by linarith
  have hX1 : θX < s₁ := by linarith
  have h21 : s₂ < s₁ := by linarith
  let SA : ℝ → ℝ := step t₁ θE
  let SZ : ℝ → ℝ := step t₁ t₂
  let TB : ℝ → ℝ := step θX s₁
  let TZ : ℝ → ℝ := step s₂ s₁
  let gr : Option A → ℝ → ℝ := fun x θ =>
    match x with
    | none => (1 - TB θ) * ρ + TB θ * r' none θ
    | some a => if a = a₀ then (1 - SA θ) * r' (some a₀) θ + SA θ * ρ else r' (some a) θ
  let gz : Option A → ℝ → ℝ := fun x θ =>
    match x with
    | none => (1 - TZ θ) * (h₁ * (θ + 2 * Real.pi) + h₀) + TZ θ * z' none θ
    | some a => if a = a₀ then (1 - SZ θ) * z' (some a₀) θ + SZ θ * (h₁ * θ + h₀)
        else z' (some a) θ
  have hgrn : ∀ θ, gr none θ = (1 - TB θ) * ρ + TB θ * r' none θ := fun θ => rfl
  have hgzn : ∀ θ, gz none θ =
      (1 - TZ θ) * (h₁ * (θ + 2 * Real.pi) + h₀) + TZ θ * z' none θ := fun θ => rfl
  have hgra : ∀ θ, gr (some a₀) θ = (1 - SA θ) * r' (some a₀) θ + SA θ * ρ :=
    fun θ => if_pos rfl
  have hgza : ∀ θ, gz (some a₀) θ = (1 - SZ θ) * z' (some a₀) θ + SZ θ * (h₁ * θ + h₀) :=
    fun θ => if_pos rfl
  have hgro : ∀ a, a ≠ a₀ → ∀ θ, gr (some a) θ = r' (some a) θ := fun a ha θ => if_neg ha
  have hgzo : ∀ a, a ≠ a₀ → ∀ θ, gz (some a) θ = z' (some a) θ := fun a ha θ => if_neg ha
  -- where the family is the given loop, and where it is in normal position
  have hG0 : ∀ x, x ≠ none → ∀ θ, θ ≤ t₁ → gr x θ = r' x θ ∧ gz x θ = z' x θ := by
    intro x hx θ hθ
    rcases x with _ | a
    · exact absurd rfl hx
    · by_cases ha : a = a₀
      · subst ha
        rw [hgra, hgza, show SA θ = 0 from step_of_le h1E hθ,
          show SZ θ = 0 from step_of_le h12 hθ]
        constructor <;> ring
      · exact ⟨hgro a ha θ, hgzo a ha θ⟩
  have hG1 : ∀ x, x ≠ some a₀ → ∀ θ, s₁ ≤ θ → gr x θ = r' x θ ∧ gz x θ = z' x θ := by
    intro x hx θ hθ
    rcases x with _ | a
    · rw [hgrn, hgzn, show TB θ = 1 from step_of_ge hX1 hθ,
        show TZ θ = 1 from step_of_ge h21 hθ]
      constructor <;> ring
    · have ha : a ≠ a₀ := fun h => hx (by rw [h])
      exact ⟨hgro a ha θ, hgzo a ha θ⟩
  have hG2r : ∀ θ, θE ≤ θ → gr (some a₀) θ = ρ := by
    intro θ hθ
    rw [hgra, show SA θ = 1 from step_of_ge h1E hθ]
    ring
  have hG2z : ∀ θ, t₂ ≤ θ → gz (some a₀) θ = h₁ * θ + h₀ := by
    intro θ hθ
    rw [hgza, show SZ θ = 1 from step_of_ge h12 hθ]
    ring
  have hG3r : ∀ θ, θ ≤ θX → gr none θ = ρ := by
    intro θ hθ
    rw [hgrn, show TB θ = 0 from step_of_le hX1 hθ]
    ring
  have hG3z : ∀ θ, θ ≤ s₂ → gz none θ = h₁ * (θ + 2 * Real.pi) + h₀ := by
    intro θ hθ
    rw [hgzn, show TZ θ = 0 from step_of_le h21 hθ]
    ring
  -- smoothness of the family
  have hgrsm : ∀ x, ContDiff ℝ ∞ (gr x) := by
    intro x
    rcases x with _ | a
    · rw [show gr none = fun θ => (1 - TB θ) * ρ + TB θ * r' none θ from funext hgrn]
      exact ((contDiff_const.sub (contDiff_step _ _)).mul contDiff_const).add
        ((contDiff_step _ _).mul (hc.contDiff_r _))
    · by_cases ha : a = a₀
      · subst ha
        rw [show gr (some a) = fun θ => (1 - SA θ) * r' (some a) θ + SA θ * ρ from funext hgra]
        exact ((contDiff_const.sub (contDiff_step _ _)).mul (hc.contDiff_r _)).add
          ((contDiff_step _ _).mul contDiff_const)
      · rw [show gr (some a) = r' (some a) from funext (hgro a ha)]
        exact hc.contDiff_r _
  have hgzsm : ∀ x, ContDiff ℝ ∞ (gz x) := by
    intro x
    rcases x with _ | a
    · rw [show gz none = fun θ =>
          (1 - TZ θ) * (h₁ * (θ + 2 * Real.pi) + h₀) + TZ θ * z' none θ from funext hgzn]
      exact ((contDiff_const.sub (contDiff_step _ _)).mul
        ((contDiff_const.mul (contDiff_id.add contDiff_const)).add contDiff_const)).add
        ((contDiff_step _ _).mul (hc.contDiff_z _))
    · by_cases ha : a = a₀
      · subst ha
        rw [show gz (some a) = fun θ =>
            (1 - SZ θ) * z' (some a) θ + SZ θ * (h₁ * θ + h₀) from funext hgza]
        exact ((contDiff_const.sub (contDiff_step _ _)).mul (hc.contDiff_z _)).add
          ((contDiff_step _ _).mul ((contDiff_const.mul contDiff_id).add contDiff_const))
      · rw [show gz (some a) = z' (some a) from funext (hgzo a ha)]
        exact hc.contDiff_z _
  -- the members of the family fit together at the end of the turn
  set δ := min t₁ (2 * Real.pi - s₁) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ2 : δ ≤ 2 * Real.pi := (min_le_left _ _).trans (by linarith)
  have hδs : δ ≤ 2 * Real.pi - s₁ := min_le_right _ _
  have hcomp : ∀ x θ, -δ < θ → θ ≤ 0 →
      gr x (θ + 2 * Real.pi) = gr (π' x) θ ∧ gz x (θ + 2 * Real.pi) = gz (π' x) θ := by
    intro x θ hθ1 hθ2
    by_cases hx : x = some a₀
    · subst hx
      rw [ha₀, hG2r _ (by linarith), hG2z _ (by linarith), hG3r _ (by linarith),
        hG3z _ (by linarith)]
      exact ⟨rfl, rfl⟩
    · have hπx : π' x ≠ none := fun h => hx (π'.injective (h.trans ha₀.symm))
      rw [(hG1 x hx _ (by linarith)).1, (hG1 x hx _ (by linarith)).2,
        (hG0 _ hπx θ (by linarith)).1, (hG0 _ hπx θ (by linarith)).2, hc.shift_r, hc.shift_z]
      exact ⟨rfl, rfl⟩
  have hsmr := contDiff_monodromyExtend_of_compat (π := π') hgrsm hδ0 hδ2
    fun x θ h h' => (hcomp x θ h h'.le).1
  have hsmz := contDiff_monodromyExtend_of_compat (π := π') hgzsm hδ0 hδ2
    fun x θ h h' => (hcomp x θ h h'.le).2
  have hSA0 : ∀ θ, 0 ≤ SA θ := step_nonneg _ _
  have hSA1 : ∀ θ, SA θ ≤ 1 := step_le_one _ _
  have hSZ0 : ∀ θ, 0 ≤ SZ θ := step_nonneg _ _
  have hSZ1 : ∀ θ, SZ θ ≤ 1 := step_le_one _ _
  have hTB0 : ∀ θ, 0 ≤ TB θ := step_nonneg _ _
  have hTB1 : ∀ θ, TB θ ≤ 1 := step_le_one _ _
  have hTZ0 : ∀ θ, 0 ≤ TZ θ := step_nonneg _ _
  have hTZ1 : ∀ θ, TZ θ ≤ 1 := step_le_one _ _
  have hposg : ∀ x θ, 0 < gr x θ := by
    intro x θ
    rcases x with _ | a
    · rw [hgrn]
      exact lt_convex_combination (hTB0 θ) (hTB1 θ) hρ0 (hc.pos _ _)
    · by_cases ha : a = a₀
      · subst ha
        rw [hgra]
        exact lt_convex_combination (hSA0 θ) (hSA1 θ) (hc.pos _ _) hρ0
      · rw [hgro a ha]
        exact hc.pos _ _
  have hIr : ∀ x, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), monodromyExtend π' gr x θ = gr x θ :=
    fun x θ hθ => monodromyExtend_of_mem_Icc (fun x => by
      have := (hcomp x 0 (by linarith) le_rfl).1
      rwa [zero_add] at this) x hθ
  have hIz : ∀ x, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), monodromyExtend π' gz x θ = gz x θ :=
    fun x θ hθ => monodromyExtend_of_mem_Icc (fun x => by
      have := (hcomp x 0 (by linarith) le_rfl).2
      rwa [zero_add] at this) x hθ
  -- radii of the two strands in normal position stay below the other strands
  have hbelowa : ∀ θ ∈ Set.Icc t (2 * Real.pi), ∀ a, a ≠ a₀ →
      gr (some a₀) θ < r' (some a) θ := by
    intro θ hθ a ha
    rw [hgra]
    exact convex_combination_lt (hSA0 θ) (hSA1 θ) (h3 θ hθ a ha) (hρlt _ _)
  have hbelown : ∀ θ ∈ Set.Icc 0 s, ∀ a, a ≠ a₀ → gr none θ < r' (some a) θ := by
    intro θ hθ a ha
    rw [hgrn]
    exact convex_combination_lt (hTB0 θ) (hTB1 θ) (hρlt _ _) (h1 θ hθ a ha)
  -- the order pattern
  have hsq : ∀ {x y : Option A} {θ : ℝ}, x ≠ y → gr x θ = r' x θ → gz x θ = z' x θ →
      gr y θ = r' y θ → gz y θ = z' y θ →
      0 < (r' x θ - r' y θ) * (gr x θ - gr y θ) ∨ 0 < (z' x θ - z' y θ) * (gz x θ - gz y θ) := by
    intro x y θ hxy e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    rcases hc.ne_or_ne θ hxy with h | h
    · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h))
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))
  have hpat₁ : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ b, b ≠ a₀ →
      0 < (r' (some a₀) θ - r' (some b) θ) * (gr (some a₀) θ - gr (some b) θ) ∨
        0 < (z' (some a₀) θ - z' (some b) θ) * (gz (some a₀) θ - gz (some b) θ) := by
    intro θ hθ b hb
    rcases le_total θ t₁ with hle | hle
    · exact hsq (fun h => hb (Option.some_injective _ h).symm)
        (hG0 (some a₀) (Option.some_ne_none a₀) θ hle).1
        (hG0 (some a₀) (Option.some_ne_none a₀) θ hle).2 (hgro b hb θ) (hgzo b hb θ)
    · have hθ' : θ ∈ Set.Icc t (2 * Real.pi) := ⟨by linarith, hθ.2.le⟩
      left
      rw [hgro b hb]
      exact mul_pos_of_neg_of_neg (by linarith [h3 θ hθ' b hb]) (by linarith [hbelowa θ hθ' b hb])
  have hpat₂ : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ b, b ≠ a₀ →
      0 < (r' none θ - r' (some b) θ) * (gr none θ - gr (some b) θ) ∨
        0 < (z' none θ - z' (some b) θ) * (gz none θ - gz (some b) θ) := by
    intro θ hθ b hb
    rcases le_total s₁ θ with hle | hle
    · exact hsq (Option.some_ne_none b).symm
        (hG1 none (Option.some_ne_none a₀).symm θ hle).1
        (hG1 none (Option.some_ne_none a₀).symm θ hle).2 (hgro b hb θ) (hgzo b hb θ)
    · have hθ' : θ ∈ Set.Icc 0 s := ⟨hθ.1, by linarith⟩
      left
      rw [hgro b hb]
      exact mul_pos_of_neg_of_neg (by linarith [h1 θ hθ' b hb]) (by linarith [hbelown θ hθ' b hb])
  have hpat₃ : ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
      0 < (r' (some a₀) θ - r' none θ) * (gr (some a₀) θ - gr none θ) ∨
        0 < (z' (some a₀) θ - z' none θ) * (gz (some a₀) θ - gz none θ) := by
    intro θ hθ
    rcases le_total θ t with hle | hle
    · left
      rw [(hG0 (some a₀) (Option.some_ne_none a₀) θ (by linarith)).1, hG3r θ (by linarith)]
      exact mul_pos (by linarith [h2 θ ⟨hθ.1, hle⟩]) (by linarith [hρlt (some a₀) θ])
    · rcases le_total θ s with hle' | hle'
      · right
        have hθ' : θ ∈ Set.Icc t s := ⟨hle, hle'⟩
        rw [hgza, hgzn]
        exact kink_heights_aux hε (hMa θ hθ') (hMn θ hθ') (h5 θ hθ') (hlow θ hθ') (hhigh θ hθ')
          (hSZ0 θ) (hTZ1 θ)
      · left
        rw [hG2r θ (by linarith), (hG1 none (Option.some_ne_none a₀).symm θ (by linarith)).1]
        exact mul_pos_of_neg_of_neg (by linarith [h4 θ ⟨hle', hθ.2.le⟩])
          (by linarith [hρlt none θ])
  have hsymm : ∀ {x y : Option A} {θ : ℝ},
      (0 < (r' x θ - r' y θ) * (gr x θ - gr y θ) ∨
        0 < (z' x θ - z' y θ) * (gz x θ - gz y θ)) →
      (0 < (r' y θ - r' x θ) * (gr y θ - gr x θ) ∨
        0 < (z' y θ - z' x θ) * (gz y θ - gz x θ)) := by
    intro x y θ h
    rcases h with h | h
    · left
      linarith
    · right
      linarith
  have hpat : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), ∀ x y : Option A, x ≠ y →
      0 < (r' x θ - r' y θ) * (monodromyExtend π' gr x θ - monodromyExtend π' gr y θ) ∨
        0 < (z' x θ - z' y θ) * (monodromyExtend π' gz x θ - monodromyExtend π' gz y θ) := by
    intro θ hθ x y hxy
    have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.le⟩
    rw [hIr x θ hθ', hIr y θ hθ', hIz x θ hθ', hIz y θ hθ']
    rcases x with _ | a <;> rcases y with _ | b
    · exact absurd rfl hxy
    · by_cases hb : b = a₀
      · subst hb
        exact hsymm (hpat₃ θ hθ)
      · exact hpat₂ θ hθ b hb
    · by_cases ha : a = a₀
      · subst ha
        exact hpat₃ θ hθ
      · exact hsymm (hpat₂ θ hθ a ha)
    · have hab : a ≠ b := fun h => hxy (by rw [h])
      by_cases ha : a = a₀
      · subst ha
        exact hpat₁ θ hθ b fun h => hab h.symm
      · by_cases hb : b = a₀
        · subst hb
          exact hsymm (hpat₁ θ hθ a ha)
        · exact hsq hxy (hgro a ha θ) (hgzo a ha θ) (hgro b hb θ) (hgzo b hb θ)
  have hhom : ConfHomotopic π' r' z' (monodromyExtend π' gr) (monodromyExtend π' gz) :=
    ConfHomotopic.of_pattern_Ico hc hsmr hsmz (fun x θ => hposg _ _)
      (monodromyExtend_add_two_pi π' gr) (monodromyExtend_add_two_pi π' gz) hpat
  refine ⟨monodromyExtend π' gr, monodromyExtend π' gz, t₂, θE, θX, s₂, ρ, h₁, h₀, hhom,
    by linarith, by linarith, by linarith, by linarith, by linarith, hεh₁, fun a ha θ hθ => ?_,
    fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_,
    fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun a _ θ => hρlt _ θ,
    fun θ hθ a ha => ?_⟩
  · rw [hIr _ θ hθ, hIz _ θ hθ]
    exact ⟨hgro a ha θ, hgzo a ha θ⟩
  · have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    rw [hIr _ θ hθ', hIz _ θ hθ']
    exact hG0 (some a₀) (Option.some_ne_none a₀) θ (by linarith [hθ.2])
  · have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
    rw [hIr _ θ hθ', hIz _ θ hθ']
    exact hG1 none (Option.some_ne_none a₀).symm θ (by linarith [hθ.1])
  · rw [hIr _ θ ⟨by linarith [hθ.1], hθ.2⟩]
    exact hG2r θ hθ.1
  · rw [hIr _ θ ⟨hθ.1, by linarith [hθ.2]⟩, hgra]
    have hlt : SA θ < 1 := step_lt_one_of_lt h1E hθ.2
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 (hρlt (some a₀) θ))]
  · rw [hIz _ θ ⟨by linarith [hθ.1], hθ.2⟩]
    exact hG2z θ hθ.1
  · rw [hIr _ θ ⟨hθ.1, by linarith [hθ.2]⟩]
    exact hG3r θ hθ.2
  · rw [hIr _ θ ⟨by linarith [hθ.1], hθ.2⟩, hgrn]
    have hgt : 0 < TB θ := step_pos_of_lt hX1 hθ.1
    nlinarith [mul_pos hgt (sub_pos.2 (hρlt none θ))]
  · rw [hIz _ θ ⟨hθ.1, by linarith [hθ.2]⟩]
    exact hG3z θ hθ.2
  · have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [hIr _ θ hθ', hIr _ θ hθ']
    exact ⟨hbelowa θ ⟨hθ.1, by linarith [hθ.2]⟩ a ha, hbelown θ ⟨by linarith [hθ.1], hθ.2⟩ a ha⟩

open ClosedBraid in
/-- **Pulling a kink in normal form straight.**  Let a loop of configurations with a new strand
`none` have a kink in normal form: the strand `a₀`, which continues as the new strand, is at the
radius `ρ` from the angle `θE` on, the new strand is at the radius `ρ` up to the angle `θX`,
along both the height is the same affine function of the total angle, and everything else is
farther than `ρ` from the axis.  Then there is a loop of configurations on the old strands, with
the new strand cut out of the monodromy, that agrees with the given loop except that `a₀` passes
between `θE` and `θX` from its own place to the place of the new strand, and the links swept by
the two loops differ by a kink. -/
theorem exists_dekinked [Finite A] {π' : Equiv.Perm (Option A)} {r'' z'' : Option A → ℝ → ℝ}
    (hc : IsConfLoop π' r'' z'') {a₀ : A} (ha₀ : π' (some a₀) = none)
    {t₂ θE θX s₂ ρ h₁ h₀ ε : ℝ} (ht₂ : 0 < t₂) (htE : t₂ < θE) (hEX : θE < θX) (hXs : θX < s₂)
    (hs₂ : s₂ < 2 * Real.pi) (hε : 0 < ε * h₁)
    (hr₁ : ∀ θ ∈ Set.Icc θE (2 * Real.pi), r'' (some a₀) θ = ρ)
    (hr₂ : ∀ θ ∈ Set.Ico 0 θE, ρ < r'' (some a₀) θ)
    (hz₁ : ∀ θ ∈ Set.Icc t₂ (2 * Real.pi), z'' (some a₀) θ = h₁ * θ + h₀)
    (hr₃ : ∀ θ ∈ Set.Icc 0 θX, r'' none θ = ρ)
    (hr₄ : ∀ θ ∈ Set.Ioc θX (2 * Real.pi), ρ < r'' none θ)
    (hz₂ : ∀ θ ∈ Set.Icc 0 s₂, z'' none θ = h₁ * (θ + 2 * Real.pi) + h₀)
    (hout : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ρ < r'' (some a) θ) :
    ∃ r z : A → ℝ → ℝ, IsConfLoop (Equiv.removeNone π') r z ∧
      (∀ a, a ≠ a₀ → ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        r a θ = r'' (some a) θ ∧ z a θ = z'' (some a) θ) ∧
      (∀ θ ∈ Set.Icc 0 θE, r a₀ θ = r'' (some a₀) θ ∧ z a₀ θ = z'' (some a₀) θ) ∧
      (∀ θ ∈ Set.Icc θX (2 * Real.pi), r a₀ θ = r'' none θ ∧ z a₀ θ = z'' none θ) ∧
      (∀ θ ∈ Set.Icc θE θX, r a₀ θ = ρ) ∧
      ∀ {m : ℕ} (L L'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (f : Fin m → A), (∀ a, ∃! c, Equiv.Perm.SameCycle (Equiv.removeNone π') (f c) a) →
        (∀ c t, L c t =
          cyl (r (f c) (Function.minimalPeriod (Equiv.removeNone π') (f c) * t),
            z (f c) (Function.minimalPeriod (Equiv.removeNone π') (f c) * t))
            (Function.minimalPeriod (Equiv.removeNone π') (f c) * t)) →
        (∀ c t, L'' c t =
          cyl (r'' (some (f c)) (Function.minimalPeriod π' (some (f c)) * t),
            z'' (some (f c)) (Function.minimalPeriod π' (some (f c)) * t))
            (Function.minimalPeriod π' (some (f c)) * t)) →
        KinkRelated ε L L'' := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set π := Equiv.removeNone π' with hπ
  -- the strand `a₀` changes from its own place to that of the new strand
  let χ : ℝ → ℝ := step θE θX
  have hχ0 : ∀ θ, 0 ≤ χ θ := step_nonneg θE θX
  have hχ1 : ∀ θ, χ θ ≤ 1 := step_le_one θE θX
  have hχE : ∀ θ, θ ≤ θE → χ θ = 0 := fun θ h => step_of_le hEX h
  have hχX : ∀ θ, θX ≤ θ → χ θ = 1 := fun θ h => step_of_ge hEX h
  have hχsm : ContDiff ℝ ∞ χ := contDiff_step θE θX
  let gr : A → ℝ → ℝ := fun a θ =>
    if a = a₀ then (1 - χ θ) * r'' (some a₀) θ + χ θ * r'' none θ else r'' (some a) θ
  let gz : A → ℝ → ℝ := fun a θ =>
    if a = a₀ then (1 - χ θ) * z'' (some a₀) θ + χ θ * z'' none θ else z'' (some a) θ
  have hgr₀ : ∀ θ, gr a₀ θ = (1 - χ θ) * r'' (some a₀) θ + χ θ * r'' none θ := fun θ => if_pos rfl
  have hgz₀ : ∀ θ, gz a₀ θ = (1 - χ θ) * z'' (some a₀) θ + χ θ * z'' none θ := fun θ => if_pos rfl
  have hgr_ne : ∀ a, a ≠ a₀ → ∀ θ, gr a θ = r'' (some a) θ := fun a ha θ => if_neg ha
  have hgz_ne : ∀ a, a ≠ a₀ → ∀ θ, gz a θ = z'' (some a) θ := fun a ha θ => if_neg ha
  have hgrsm : ∀ a, ContDiff ℝ ∞ (gr a) := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [show gr a = fun θ => (1 - χ θ) * r'' (some a) θ + χ θ * r'' none θ from funext hgr₀]
      exact ((contDiff_const.sub hχsm).mul (hc.contDiff_r _)).add (hχsm.mul (hc.contDiff_r _))
    · rw [show gr a = r'' (some a) from funext (hgr_ne a ha)]
      exact hc.contDiff_r _
  have hgzsm : ∀ a, ContDiff ℝ ∞ (gz a) := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [show gz a = fun θ => (1 - χ θ) * z'' (some a) θ + χ θ * z'' none θ from funext hgz₀]
      exact ((contDiff_const.sub hχsm).mul (hc.contDiff_z _)).add (hχsm.mul (hc.contDiff_z _))
    · rw [show gz a = z'' (some a) from funext (hgz_ne a ha)]
      exact hc.contDiff_z _
  -- before `θE` and after `θX`
  have hG0 : ∀ a θ, θ ≤ θE → gr a θ = r'' (some a) θ ∧ gz a θ = z'' (some a) θ := by
    intro a θ hθ
    by_cases ha : a = a₀
    · subst ha
      rw [hgr₀, hgz₀, hχE θ hθ]
      constructor <;> ring
    · exact ⟨hgr_ne a ha θ, hgz_ne a ha θ⟩
  have hG1 : ∀ θ, θX ≤ θ → gr a₀ θ = r'' none θ ∧ gz a₀ θ = z'' none θ := by
    intro θ hθ
    rw [hgr₀, hgz₀, hχX θ hθ]
    constructor <;> ring
  -- the members of the family fit together at the end of the turn
  set δ := min θE (2 * Real.pi - θX) with hδ
  have hδ0 : 0 < δ := lt_min (ht₂.trans htE) (by linarith)
  have hδ2 : δ ≤ 2 * Real.pi := (min_le_left _ _).trans (by linarith)
  have hδX : δ ≤ 2 * Real.pi - θX := min_le_right _ _
  have hcomp : ∀ a θ, -δ < θ → θ ≤ 0 →
      gr a (θ + 2 * Real.pi) = gr (π a) θ ∧ gz a (θ + 2 * Real.pi) = gz (π a) θ := by
    intro a θ h1 h2
    have hθE : θ ≤ θE := by linarith
    rw [(hG0 (π a) θ hθE).1, (hG0 (π a) θ hθE).2]
    by_cases ha : a = a₀
    · subst ha
      rw [(hG1 _ (by linarith)).1, (hG1 _ (by linarith)).2, hc.shift_r, hc.shift_z,
        Equiv.Perm.apply_none_of_apply_some ha₀]
      exact ⟨rfl, rfl⟩
    · rw [hgr_ne a ha, hgz_ne a ha, hc.shift_r, hc.shift_z, Equiv.Perm.apply_some_of_ne ha₀ ha]
      exact ⟨rfl, rfl⟩
  -- on the arc the strand `a₀` is at the radius `ρ`
  have harcρ : ∀ θ ∈ Set.Icc θE θX, gr a₀ θ = ρ := by
    intro θ hθ
    rw [hgr₀, hr₁ θ ⟨hθ.1, by linarith [hθ.2]⟩, hr₃ θ ⟨by linarith [hθ.1], hθ.2⟩]
    ring
  have hinj₀ : ∀ b, b ≠ a₀ → ∀ θ ∈ Set.Ico 0 (2 * Real.pi), gr a₀ θ = gr b θ →
      gz a₀ θ = gz b θ → False := by
    intro b hb θ hθ hr hz
    rw [hgr_ne b hb] at hr
    rw [hgz_ne b hb] at hz
    rcases le_total θ θE with hle | hle
    · rw [(hG0 a₀ θ hle).1] at hr
      rw [(hG0 a₀ θ hle).2] at hz
      exact hb (Option.some_injective _ (hc.inj θ _ _ hr hz)).symm
    · rcases le_total θX θ with hle' | hle'
      · rw [(hG1 θ hle').1] at hr
        rw [(hG1 θ hle').2] at hz
        exact Option.some_ne_none b (hc.inj θ _ _ hr hz).symm
      · rw [harcρ θ ⟨hle, hle'⟩] at hr
        have := hout b hb θ ⟨hθ.1, hθ.2.le⟩
        linarith
  have hloop : IsConfLoop π (monodromyExtend π gr) (monodromyExtend π gz) := by
    refine isConfLoop_monodromyExtend hgrsm hgzsm hδ0 hδ2
      (fun a θ h1 h2 => (hcomp a θ h1 h2.le).1) (fun a θ h1 h2 => (hcomp a θ h1 h2.le).2)
      (fun a θ hθ => ?_) (fun θ hθ a b hr hz => ?_)
    · by_cases ha : a = a₀
      · subst ha
        rw [hgr₀]
        exact lt_convex_combination (hχ0 θ) (hχ1 θ) (hc.pos _ _) (hc.pos _ _)
      · rw [hgr_ne a ha]
        exact hc.pos _ _
    · by_cases ha : a = a₀
      · by_cases hb : b = a₀
        · rw [ha, hb]
        · subst ha
          exact (hinj₀ b hb θ hθ hr hz).elim
      · by_cases hb : b = a₀
        · subst hb
          exact (hinj₀ a ha θ hθ hr.symm hz.symm).elim
        · rw [hgr_ne a ha, hgr_ne b hb] at hr
          rw [hgz_ne a ha, hgz_ne b hb] at hz
          exact Option.some_injective _ (hc.inj θ _ _ hr hz)
  -- on the closed first turn the loop is the family
  have hIr : ∀ a, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), monodromyExtend π gr a θ = gr a θ :=
    fun a θ hθ => monodromyExtend_of_mem_Icc (fun a => by
      have := (hcomp a 0 (by linarith) le_rfl).1
      rwa [zero_add] at this) a hθ
  have hIz : ∀ a, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), monodromyExtend π gz a θ = gz a θ :=
    fun a θ hθ => monodromyExtend_of_mem_Icc (fun a => by
      have := (hcomp a 0 (by linarith) le_rfl).2
      rwa [zero_add] at this) a hθ
  have hIco : ∀ {θ : ℝ}, θ ∈ Set.Ico 0 (2 * Real.pi) → θ ∈ Set.Icc 0 (2 * Real.pi) :=
    fun h => ⟨h.1, h.2.le⟩
  have hX2 : θX < 2 * Real.pi := hXs.trans hs₂
  have hE0 : 0 < θE := ht₂.trans htE
  -- the height of the kink as a function of the total angle
  have hZ1 : ∀ θ ∈ Set.Ioo t₂ (2 * Real.pi + s₂), z'' (some a₀) θ = h₁ * θ + h₀ := by
    intro θ hθ
    rcases le_or_gt θ (2 * Real.pi) with hle | hgt
    · exact hz₁ θ ⟨hθ.1.le, hle⟩
    · have h := hc.shift_z (some a₀) (θ - 2 * Real.pi)
      rw [sub_add_cancel, ha₀, hz₂ _ ⟨by linarith, by linarith [hθ.2]⟩, sub_add_cancel] at h
      exact h
  have hdZ1 : ∀ θ ∈ Set.Ioo t₂ (2 * Real.pi + s₂), deriv (z'' (some a₀)) θ = h₁ := by
    intro θ hθ
    have hev : z'' (some a₀) =ᶠ[nhds θ] fun θ' => h₁ * θ' + h₀ := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ' hθ'
      exact hZ1 θ' hθ'
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun θ' : ℝ => h₁ * θ' + h₀) (h₁ * 1) θ :=
      ((hasDerivAt_id θ).const_mul h₁).add_const h₀
    rw [hd.deriv, mul_one]
  refine ⟨monodromyExtend π gr, monodromyExtend π gz, hloop, fun a ha θ hθ => ?_,
    fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, fun {m} L L'' f hf hL hL'' => ?_⟩
  · rw [hIr a θ hθ, hIz a θ hθ]
    exact ⟨hgr_ne a ha θ, hgz_ne a ha θ⟩
  · rw [hIr a₀ θ ⟨hθ.1, by linarith [hθ.2]⟩, hIz a₀ θ ⟨hθ.1, by linarith [hθ.2]⟩]
    exact hG0 a₀ θ hθ.2
  · rw [hIr a₀ θ ⟨by linarith [hθ.1], hθ.2⟩, hIz a₀ θ ⟨by linarith [hθ.1], hθ.2⟩]
    exact hG1 θ hθ.1
  · rw [hIr a₀ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    exact harcρ θ hθ
  · refine kinkRelated_of_isConfLoop_kink hc hloop ha₀ (θE := θE) (θX := θX) (ρ := ρ) (ε := ε) hE0
      hEX hX2 (fun a ha θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_)
      (fun θ hθ => ?_) (fun θ hθ => ?_) (fun a ha θ hθ => ?_) (fun θ hθ hnot => ?_) L L'' f hf hL
      hL''
    · rw [hIr a θ (hIco hθ), hIz a θ (hIco hθ)]
      exact ⟨(hgr_ne a ha θ).symm, (hgz_ne a ha θ).symm⟩
    · rw [hIr a₀ θ ⟨hθ.1, by linarith [hθ.2]⟩, hIz a₀ θ ⟨hθ.1, by linarith [hθ.2]⟩]
      exact ⟨(hG0 a₀ θ hθ.2).1.symm, (hG0 a₀ θ hθ.2).2.symm⟩
    · rw [hIr a₀ θ ⟨by linarith [hθ.1], hθ.2.le⟩, hIz a₀ θ ⟨by linarith [hθ.1], hθ.2.le⟩]
      exact ⟨(hG1 θ hθ.1).1.symm, (hG1 θ hθ.1).2.symm⟩
    · refine ⟨(hr₁ θ hθ).le, ?_⟩
      rw [hdZ1 θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
      exact hε
    · refine ⟨(hr₃ θ hθ).le, ?_⟩
      have hfun : z'' none = fun θ' => z'' (some a₀) (θ' + 2 * Real.pi) := by
        funext θ'
        rw [hc.shift_z, ha₀]
      rw [hfun, deriv_comp_add_const (f := z'' (some a₀)),
        hdZ1 _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
      exact hε
    · have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      refine ⟨by rw [hIr a₀ θ hθ']; exact (harcρ θ hθ).le, ?_⟩
      have hev : monodromyExtend π gz a₀ =ᶠ[nhds θ]
          fun θ' => h₁ * θ' + h₀ + 2 * Real.pi * h₁ * χ θ' := by
        filter_upwards [Ioo_mem_nhds (show t₂ < θ by linarith [hθ.1])
          (show θ < s₂ by linarith [hθ.2])] with θ' hθ'
        rw [hIz a₀ θ' ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩, hgz₀,
          hz₁ θ' ⟨hθ'.1.le, by linarith [hθ'.2]⟩, hz₂ θ' ⟨by linarith [hθ'.1], hθ'.2.le⟩]
        ring
      have hχd : HasDerivAt χ (deriv χ θ) θ :=
        ((hχsm.differentiable (by simp)) θ).hasDerivAt
      have hd : HasDerivAt (fun θ' : ℝ => h₁ * θ' + h₀ + 2 * Real.pi * h₁ * χ θ')
          (h₁ * 1 + 2 * Real.pi * h₁ * deriv χ θ) θ :=
        (((hasDerivAt_id θ).const_mul h₁).add_const h₀).add (hχd.const_mul _)
      rw [hev.deriv_eq, hd.deriv]
      have hχm : 0 ≤ deriv χ θ := (monotone_step hEX).deriv_nonneg
      have : ε * (h₁ * 1 + 2 * Real.pi * h₁ * deriv χ θ) =
          ε * h₁ * (1 + 2 * Real.pi * deriv χ θ) := by ring
      rw [this]
      exact mul_pos hε (by positivity)
    · rw [hIr a θ (hIco hθ), hgr_ne a ha]
      exact hout a ha θ (hIco hθ)
    · rw [hIr a₀ θ (hIco hθ)]
      rcases lt_or_ge θ θE with hlt | hge
      · rw [(hG0 a₀ θ hlt.le).1]
        exact hr₂ θ ⟨hθ.1, hlt⟩
      · have hgt : θX < θ := by
          by_contra hcon
          exact hnot ⟨hge, not_lt.1 hcon⟩
        rw [(hG1 θ hgt.le).1]
        exact hr₄ θ ⟨hgt, hθ.2.le⟩

variable {N : ℕ}

namespace ReadsOn

variable {r z : A → ℝ → ℝ}

/-- An interval over which a word is read starts with an idle interval that can be split off. -/
theorem exists_idle_left : ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
    ReadsOn r z w e α β → ∃ γ, α < γ ∧ IdleOn r e α γ ∧ ReadsOn r z w e γ β
  | [], _, α, β, h =>
    ⟨(α + β) / 2, by linarith [h.1], h.2.mono le_rfl (by linarith [h.1]),
      by linarith [h.1], h.2.mono (by linarith [h.1]) le_rfl⟩
  | _ :: _, _, α, _, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨(α + t) / 2, by linarith, h4.mono le_rfl (by linarith),
      t, s, by linarith, h2, h3, h4.mono (by linarith) le_rfl, h5, h6⟩

/-- A concatenated word that is read over an interval is read in two parts: the interval splits
into an interval over which the first word is read and one over which the second word is read,
starting from the slots in which the first word left the strands. -/
theorem of_append : ∀ {w w' : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
    ReadsOn r z (w ++ w') e α β →
      ∃ γ, ReadsOn r z w e α γ ∧ ReadsOn r z w' (slotsAfter w e) γ β
  | [], _, _, _, _, h => by
    obtain ⟨γ, h1, h2, h3⟩ := exists_idle_left h
    exact ⟨γ, ⟨h1, h2⟩, h3⟩
  | _ :: _, _, _, _, _, ⟨t, s, h1, h2, _, h4, h5, h6⟩ => by
    obtain ⟨γ, h7, h8⟩ := of_append h6
    exact ⟨γ, ⟨t, s, h1, h2, h7.lt, h4, h5, h7⟩, h8⟩

end ReadsOn

/-- If the slots of the strands `some a` of a family with a new strand `none` are those of the
strands `a`, and the new strand is in the last slot, this is still so after a crossing of two
of the old slots. -/
theorem slots_liftLetter {e' : Option A ≃ Fin (N + 1)} {e : A ≃ Fin N}
    (hs : ∀ a, ((e' (some a) : Fin (N + 1)) : ℕ) = (e a : ℕ))
    (hn : ((e' none : Fin (N + 1)) : ℕ) = N) (l : Fin (N - 1) × Bool) :
    (∀ a, ((e'.trans (slotSwap (liftLetter l).1) (some a) : Fin (N + 1)) : ℕ) =
        (e.trans (slotSwap l.1) a : Fin N)) ∧
      ((e'.trans (slotSwap (liftLetter l).1) none : Fin (N + 1)) : ℕ) = N := by
  have hl : (((liftLetter l).1 : Fin (N + 1 - 1)) : ℕ) = (l.1 : ℕ) := rfl
  have hlt : (l.1 : ℕ) < N - 1 := l.1.isLt
  constructor
  · intro a
    rw [slotSwap_trans_val, slotSwap_trans_val, hs, hl]
  · rw [slotSwap_trans_val, hn, hl, if_neg (by omega), if_neg (by omega)]

/-- If the slots of the strands `some a` of a family with a new strand `none` are those of the
strands `a`, and the new strand is in the last slot, this is still so after the crossings of a
word in the old slots. -/
theorem slotsAfter_map_liftLetter : ∀ (w : List (Fin (N - 1) × Bool))
    {e' : Option A ≃ Fin (N + 1)} {e : A ≃ Fin N},
    (∀ a, ((e' (some a) : Fin (N + 1)) : ℕ) = (e a : ℕ)) →
    ((e' none : Fin (N + 1)) : ℕ) = N →
    (∀ a, ((slotsAfter (w.map liftLetter) e' (some a) : Fin (N + 1)) : ℕ) =
        (slotsAfter w e a : Fin N)) ∧
      ((slotsAfter (w.map liftLetter) e' none : Fin (N + 1)) : ℕ) = N
  | [], _, _, hs, hn => ⟨hs, hn⟩
  | l :: w, _, _, hs, hn =>
    slotsAfter_map_liftLetter w (slots_liftLetter hs hn l).1 (slots_liftLetter hs hn l).2

/-- **Forgetting an idle innermost strand.**  If a loop with a new strand `none` in the last slot
reads a word in the old slots, then the old strands alone read the word, and the new strand
stays nearer to the axis than all old strands. -/
theorem ReadsOn.forget_none {r' z' : Option A → ℝ → ℝ} :
    ∀ {w : List (Fin (N - 1) × Bool)} {e' : Option A ≃ Fin (N + 1)} {e : A ≃ Fin N} {α β : ℝ},
    (∀ a, ((e' (some a) : Fin (N + 1)) : ℕ) = (e a : ℕ)) →
    ((e' none : Fin (N + 1)) : ℕ) = N →
    ReadsOn r' z' (w.map liftLetter) e' α β →
    ReadsOn (fun a => r' (some a)) (fun a => z' (some a)) w e α β ∧
      ∀ θ ∈ Set.Icc α β, ∀ a, r' none θ < r' (some a) θ
  | [], e', e, _, _, hs, hn, h => by
    have hlt : ∀ a b, e a < e b → e' (some a) < e' (some b) := fun a b hab => by
      rw [Fin.lt_def, hs, hs]
      exact hab
    have hlast : ∀ a, e' (some a) < e' none := fun a => by
      rw [Fin.lt_def, hs, hn]
      exact (e a).isLt
    exact ⟨⟨h.1, fun θ hθ a b hab => h.2 θ hθ _ _ (hlt a b hab)⟩,
      fun θ hθ a => h.2 θ hθ _ _ (hlast a)⟩
  | l :: w, e', e, α, β, hs, hn, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ => by
    have hlt : ∀ a b, e a < e b → e' (some a) < e' (some b) := fun a b hab => by
      rw [Fin.lt_def, hs, hs]
      exact hab
    have hlast : ∀ a, e' (some a) < e' none := fun a => by
      rw [Fin.lt_def, hs, hn]
      exact (e a).isLt
    have hl : (((liftLetter l).1 : Fin (N + 1 - 1)) : ℕ) = (l.1 : ℕ) := rfl
    have hlN : (l.1 : ℕ) < N - 1 := l.1.isLt
    obtain ⟨ih1, ih2⟩ := forget_none (slots_liftLetter hs hn l).1 (slots_liftLetter hs hn l).2 h6
    refine ⟨⟨t, s, h1, h2, h3, fun θ hθ a b hab => h4 θ hθ _ _ (hlt a b hab), fun θ hθ => ⟨?_, ?_⟩,
      ih1⟩, fun θ hθ a => ?_⟩
    · intro a b hab hnot
      refine (h5 θ hθ).1 _ _ (hlt a b hab) fun hc => hnot ?_
      rw [hs, hs, hl] at hc
      exact hc
    · intro a b ha hb
      have := (h5 θ hθ).2 (some a) (some b) (by rw [hs, hl]; exact ha) (by rw [hs, hl]; exact hb)
      exact this
    · rcases le_total θ t with hle | hle
      · exact h4 θ ⟨hθ.1, hle⟩ _ _ (hlast a)
      · rcases le_total θ s with hle' | hle'
        · refine (h5 θ ⟨hle, hle'⟩).1 _ _ (hlast a) fun hc => ?_
          rw [hn, hl] at hc
          omega
        · exact ih2 θ ⟨hle', hθ.2⟩ a

open ClosedBraid in
/-- **Removing a last crossing with a new innermost strand.**  Let a loop of configurations with
a new strand `none` read, over a full turn, a word in the old slots followed by one crossing of
the last two slots, where the slots of the old strands `some a` are those of a numbering `e` of
the old strands and the new strand starts in the last slot.  Then the monodromy sends an old
strand `a₀` to the new strand, and the loop is homotopic to a loop `r''`, `z''` for which there is
a loop `r`, `z` on the old strands, with the new strand cut out of the monodromy, that reads the
word in the old slots, and such that the link swept by `r''`, `z''` is the link swept by `r`, `z`
with a kink, whose height increases exactly if the crossing is positive. -/
theorem exists_destabilised [Finite A] {π' : Equiv.Perm (Option A)} {r' z' : Option A → ℝ → ℝ}
    (hc : IsConfLoop π' r' z') {e' : Option A ≃ Fin (N + 1)} {e : A ≃ Fin N}
    (hs : ∀ a, ((e' (some a) : Fin (N + 1)) : ℕ) = (e a : ℕ))
    (hn : ((e' none : Fin (N + 1)) : ℕ) = N)
    {w : List (Fin (N - 1) × Bool)} {l : Fin (N + 1 - 1) × Bool} (hl : (l.1 : ℕ) + 1 = N)
    (hread : ReadsOn r' z' (w.map liftLetter ++ [l]) e' 0 (2 * Real.pi)) :
    ∃ (a₀ : A) (r'' z'' : Option A → ℝ → ℝ) (r z : A → ℝ → ℝ), π' (some a₀) = none ∧
      ConfHomotopic π' r' z' r'' z'' ∧ IsConfLoop (Equiv.removeNone π') r z ∧
      ReadsOn r z w e 0 (2 * Real.pi) ∧
      ∀ {m : ℕ} (L L'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (f : Fin m → A), (∀ a, ∃! c, Equiv.Perm.SameCycle (Equiv.removeNone π') (f c) a) →
        (∀ c t, L c t =
          cyl (r (f c) (Function.minimalPeriod (Equiv.removeNone π') (f c) * t),
            z (f c) (Function.minimalPeriod (Equiv.removeNone π') (f c) * t))
            (Function.minimalPeriod (Equiv.removeNone π') (f c) * t)) →
        (∀ c t, L'' c t =
          cyl (r'' (some (f c)) (Function.minimalPeriod π' (some (f c)) * t),
            z'' (some (f c)) (Function.minimalPeriod π' (some (f c)) * t))
            (Function.minimalPeriod π' (some (f c)) * t)) →
        KinkRelated (if l.2 then 1 else -1) L L'' := by
  classical
  -- the two parts of the reading
  obtain ⟨γ, hγ1, hγ2⟩ := ReadsOn.of_append hread
  obtain ⟨hs₁, hn₁⟩ := slotsAfter_map_liftLetter w hs hn
  obtain ⟨hread₀, hnone₀⟩ := ReadsOn.forget_none hs hn hγ1
  have hγ0 : 0 < γ := hγ1.lt
  set e₁' := slotsAfter (w.map liftLetter) e' with he₁'
  set e₁ := slotsAfter w e with he₁
  obtain ⟨t, s, hγt, hts, hs2, hidle₁, hcross, -, hidle₂⟩ := hγ2
  have ht0 : 0 < t := hγ0.trans hγt
  -- the old strand in the last slot
  have hN : 0 < N := by omega
  set a₀ : A := e₁.symm ⟨N - 1, by omega⟩ with ha₀def
  have hea₀ : ((e₁ a₀ : Fin N) : ℕ) = l.1 := by
    rw [ha₀def, Equiv.apply_symm_apply]
    simp only
    omega
  have hea₀' : ((e₁' (some a₀) : Fin (N + 1)) : ℕ) = l.1 := by rw [hs₁, hea₀]
  have hen' : ((e₁' none : Fin (N + 1)) : ℕ) = l.1 + 1 := by rw [hn₁, hl]
  have hne : ∀ a, a ≠ a₀ → ((e₁ a : Fin N) : ℕ) < l.1 := by
    intro a ha
    have h1 : ((e₁ a : Fin N) : ℕ) ≠ l.1 := fun h => ha (e₁.injective (Fin.ext (h.trans hea₀.symm)))
    have h2 := (e₁ a).isLt
    omega
  -- the slots after the crossing
  have hswap₀ : ((e₁'.trans (slotSwap l.1) (some a₀) : Fin (N + 1)) : ℕ) = l.1 + 1 := by
    rw [slotSwap_trans_val, if_pos hea₀']
  have hswapn : ((e₁'.trans (slotSwap l.1) none : Fin (N + 1)) : ℕ) = l.1 := by
    rw [slotSwap_trans_val, if_neg (by omega), if_pos hen']
  have hswap : ∀ a, a ≠ a₀ →
      ((e₁'.trans (slotSwap l.1) (some a) : Fin (N + 1)) : ℕ) = (e₁ a : ℕ) := by
    intro a ha
    have := hne a ha
    rw [slotSwap_trans_val, hs₁, if_neg (by omega), if_neg (by omega)]
  -- the monodromy sends the last old strand to the new strand
  have hπa₀ : π' (some a₀) = none := by
    have h := ReadsOn.monodromy_eq hc hread (some a₀)
    rw [slotsAfter_append] at h
    refine e'.injective (Fin.ext ?_)
    rw [h, hn]
    have : slotsAfter [l] (slotsAfter (w.map liftLetter) e') (some a₀) =
        e₁'.trans (slotSwap l.1) (some a₀) := rfl
    rw [this, hswap₀, hl]
  -- the radial order of the given loop
  have hord₁ : ∀ θ ∈ Set.Icc γ t, ∀ a, r' none θ < r' (some a) θ := by
    intro θ hθ a
    refine hidle₁ θ hθ _ _ ?_
    rw [Fin.lt_def, hs₁, hn₁]
    exact (e₁ a).isLt
  have hord₂ : ∀ θ ∈ Set.Icc γ t, ∀ a b, e₁ a < e₁ b → r' (some b) θ < r' (some a) θ := by
    intro θ hθ a b hab
    refine hidle₁ θ hθ _ _ ?_
    rw [Fin.lt_def, hs₁, hs₁]
    exact hab
  have hord₃ : ∀ θ ∈ Set.Icc t s, ∀ a, a ≠ a₀ → r' none θ < r' (some a) θ := by
    intro θ hθ a ha
    have := hne a ha
    refine (hcross θ hθ).1 _ _ ?_ ?_
    · rw [Fin.lt_def, hs₁, hn₁]
      exact (e₁ a).isLt
    · rw [hs₁]
      omega
  have hord₄ : ∀ θ ∈ Set.Icc t s, ∀ a b, e₁ a < e₁ b → r' (some b) θ < r' (some a) θ := by
    intro θ hθ a b hab
    refine (hcross θ hθ).1 _ _ ?_ ?_
    · rw [Fin.lt_def, hs₁, hs₁]
      exact hab
    · rw [hs₁, hs₁]
      have := (e₁ b).isLt
      omega
  have hord₅ : ∀ θ ∈ Set.Icc s (2 * Real.pi), ∀ a, a ≠ a₀ → r' none θ < r' (some a) θ := by
    intro θ hθ a ha
    have := hne a ha
    refine hidle₂ θ hθ _ _ ?_
    rw [Fin.lt_def, hswap a ha, hswapn]
    exact this
  have hord₆ : ∀ θ ∈ Set.Icc s (2 * Real.pi), ∀ a b, a ≠ a₀ → b ≠ a₀ → e₁ a < e₁ b →
      r' (some b) θ < r' (some a) θ := by
    intro θ hθ a b ha hb hab
    refine hidle₂ θ hθ _ _ ?_
    rw [Fin.lt_def, hswap a ha, hswap b hb]
    exact hab
  have hord₇ : ∀ θ ∈ Set.Icc s (2 * Real.pi), r' (some a₀) θ < r' none θ := by
    intro θ hθ
    refine hidle₂ θ hθ _ _ ?_
    rw [Fin.lt_def, hswap₀, hswapn]
    omega
  have hlast : ∀ a, a ≠ a₀ → e₁ a < e₁ a₀ := fun a ha => by
    rw [Fin.lt_def, hea₀]
    exact hne a ha
  -- the hypotheses of the normal form
  have h1 : ∀ θ ∈ Set.Icc 0 s, ∀ a, a ≠ a₀ → r' none θ < r' (some a) θ := by
    intro θ hθ a ha
    rcases le_total θ γ with hle | hle
    · exact hnone₀ θ ⟨hθ.1, hle⟩ a
    · rcases le_total θ t with hle' | hle'
      · exact hord₁ θ ⟨hle, hle'⟩ a
      · exact hord₃ θ ⟨hle', hθ.2⟩ a ha
  have h2 : ∀ θ ∈ Set.Icc 0 t, r' none θ < r' (some a₀) θ := by
    intro θ hθ
    rcases le_total θ γ with hle | hle
    · exact hnone₀ θ ⟨hθ.1, hle⟩ a₀
    · exact hord₁ θ ⟨hle, hθ.2⟩ a₀
  have h3 : ∀ θ ∈ Set.Icc t (2 * Real.pi), ∀ a, a ≠ a₀ → r' (some a₀) θ < r' (some a) θ := by
    intro θ hθ a ha
    rcases le_total θ s with hle | hle
    · exact hord₄ θ ⟨hθ.1, hle⟩ a a₀ (hlast a ha)
    · exact (hord₇ θ ⟨hle, hθ.2⟩).trans (hord₅ θ ⟨hle, hθ.2⟩ a ha)
  set ε : ℝ := if l.2 then 1 else -1 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by
    rw [hεdef]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h5 : ∀ θ ∈ Set.Icc t s, 0 < ε * (z' none θ - z' (some a₀) θ) := by
    intro θ hθ
    have h := (hcross θ hθ).2 (some a₀) none hea₀' hen'
    rw [hεdef]
    split_ifs with hb
    · rw [if_pos hb] at h
      linarith
    · rw [if_neg hb] at h
      linarith
  obtain ⟨r'', z'', t₂, θE, θX, s₂, ρ, h₁, h₀, hhom, htt₂, ht₂E, hEX, hXs₂, hs₂s, hεh₁, hO, hA,
    hB, hr₁, hr₂, hz₁, hr₃, hr₄, hz₂, hρ, hin⟩ :=
    exists_kink_normal_form hc hπa₀ ht0 hts hs2 hε h1 h2 h3 hord₇ h5
  obtain ⟨r, z, hloop, hO', hA', hB', hC', hiso⟩ :=
    exists_dekinked hhom.isConfLoop_right hπa₀ (ht0.trans htt₂) ht₂E hEX hXs₂ (hs₂s.trans hs2)
      hεh₁ hr₁ hr₂ hz₁ hr₃ hr₄ hz₂ fun a ha θ hθ => by
        rw [(hO a ha θ hθ).1]
        exact hρ a ha θ
  refine ⟨a₀, r'', z'', r, z, hπa₀, hhom, hloop, ?_,
    fun L L'' f hf hL hL'' => hiso L L'' f hf hL hL''⟩
  -- the loop without the kink reads the word
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hγ2π : γ < 2 * Real.pi := hγt.trans (hts.trans hs2)
  have hold : ∀ a, a ≠ a₀ → ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      r a θ = r' (some a) θ ∧ z a θ = z' (some a) θ := fun a ha θ hθ =>
    ⟨(hO' a ha θ hθ).1.trans (hO a ha θ hθ).1, (hO' a ha θ hθ).2.trans (hO a ha θ hθ).2⟩
  have hfirst : ∀ θ ∈ Set.Icc 0 γ, ∀ a, r a θ = r' (some a) θ ∧ z a θ = z' (some a) θ := by
    intro θ hθ a
    by_cases ha : a = a₀
    · subst ha
      have h6 := hA' θ ⟨hθ.1, by linarith [hθ.2]⟩
      have h7 := hA θ ⟨hθ.1, by linarith [hθ.2]⟩
      exact ⟨h6.1.trans h7.1, h6.2.trans h7.2⟩
    · exact hold a ha θ ⟨hθ.1, by linarith [hθ.2]⟩
  have hw : ReadsOn r z w e 0 γ :=
    hread₀.congr (fun θ hθ a => (hfirst θ hθ a).1) (fun θ hθ a => (hfirst θ hθ a).2)
  have hidle : ReadsOn r z ([] : List (Fin (N - 1) × Bool)) e₁ γ (2 * Real.pi) := by
    refine ⟨hγ2π, fun θ hθ a b hab => ?_⟩
    have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hγ0.le.trans hθ.1, hθ.2⟩
    have ha : a ≠ a₀ := by
      intro h
      rw [h, Fin.lt_def, hea₀] at hab
      have := (e₁ b).isLt
      omega
    rw [(hold a ha θ hθ').1]
    by_cases hb : b = a₀
    · -- the strand without its kink stays inside the other strands
      rw [hb]
      rcases le_total θ t with h8 | h8
      · rw [(hA' θ ⟨hθ'.1, by linarith⟩).1, (hA θ ⟨hθ'.1, h8⟩).1]
        exact hord₂ θ ⟨hθ.1, h8⟩ a a₀ (hlast a ha)
      · rcases le_total θ θE with h9 | h9
        · rw [(hA' θ ⟨hθ'.1, h9⟩).1]
          exact (hin θ ⟨h8, by linarith⟩ a ha).1
        · rcases le_total θ θX with h10 | h10
          · rw [hC' θ ⟨h9, h10⟩]
            exact hρ a ha θ
          · rw [(hB' θ ⟨h10, hθ.2⟩).1]
            rcases le_total θ s with h11 | h11
            · exact (hin θ ⟨h8, h11⟩ a ha).2
            · rw [(hB θ ⟨h11, hθ.2⟩).1]
              exact hord₅ θ ⟨h11, hθ.2⟩ a ha
    · rw [(hold b hb θ hθ').1]
      rcases le_total θ t with h8 | h8
      · exact hord₂ θ ⟨hθ.1, h8⟩ a b hab
      · rcases le_total θ s with h9 | h9
        · exact hord₄ θ ⟨h8, h9⟩ a b hab
        · exact hord₆ θ ⟨h9, hθ.2⟩ a b ha hb hab
  have := hw.append hidle
  rwa [List.append_nil] at this

end Braid

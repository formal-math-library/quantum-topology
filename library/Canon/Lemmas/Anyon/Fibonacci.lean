/-
The Fibonacci anyons.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Anyon.GoldenRatio

/-!
# The Fibonacci anyons

The Fibonacci theory has two labels, the vacuum `1` and a particle `τ` with `τ × τ = 1 + τ`.
Its only nontrivial associativity relation is the matrix
`[[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` on the two trees of `τ τ τ` with total charge `τ`, where `φ`
is the golden ratio, and two particles are exchanged with `R^{ττ}_1 = e^{-4πi/5}`,
`R^{ττ}_τ = e^{3πi/5}`. These data are unitary and satisfy the pentagon and hexagon equations
and the duality axiom: the amplitude of the process (186) for `τ` is `φ⁻¹`.
-/

namespace Anyon

open Complex Real goldenRatio

/-- The fusion rules of the Fibonacci anyons on the labels `false` (the vacuum `1`) and `true`
(the particle `τ`): `1 × x = x × 1 = x` and `τ × τ = 1 + τ`. -/
def fibN (a b c : Bool) : Prop :=
  a = false ∧ c = b ∨ b = false ∧ c = a ∨ a = true ∧ b = true

instance fibNDecidable (a b c : Bool) : Decidable (fibN a b c) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The F-symbols of the Fibonacci anyons: the two trees of `τ τ τ` with total charge `τ` are
related by the matrix `[[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` in the inner labels `1`, `τ`; every
other admissible entry is `1`, and the inadmissible entries are `0`. -/
noncomputable def fibF (a b c u e f : Bool) : ℂ :=
  if fibN a b e ∧ fibN e c u ∧ fibN b c f ∧ fibN a f u then
    if a = true ∧ b = true ∧ c = true ∧ u = true then
      if e = false ∧ f = false then (φ : ℂ)⁻¹
      else if e = true ∧ f = true then -(φ : ℂ)⁻¹
      else ((√φ : ℝ) : ℂ)⁻¹
    else 1
  else 0

/-- The R-symbols of the Fibonacci anyons: `R^{ττ}_1 = e^{-4πi/5}`, `R^{ττ}_τ = e^{3πi/5}`, the
exchange with the vacuum is `1`, and the inadmissible entries are `0`. -/
noncomputable def fibR (a b c : Bool) : ℂ :=
  if fibN a b c then
    if a = true ∧ b = true then
      if c = false then cexp (-(4 * π * I / 5)) else cexp (3 * π * I / 5)
    else 1
  else 0

/-- The F-symbols of the Fibonacci anyons satisfy the pentagon equation. -/
theorem pentagon_fibF : Pentagon fibN fibF := by
  have key : ∀ A B : ℂ, A ^ 2 + A = 1 → B ^ 2 = A →
      Pentagon fibN (fun a b c u e f =>
        if fibN a b e ∧ fibN e c u ∧ fibN b c f ∧ fibN a f u then
          if a = true ∧ b = true ∧ c = true ∧ u = true then
            if e = false ∧ f = false then A else if e = true ∧ f = true then -A else B
          else 1
        else 0) := by
    intro A B hA hB x y z w u p q s t h1 h2 h3 h4 h5 h6
    cases x <;> cases y <;> cases p <;> simp [fibN] at h1 <;>
    cases z <;> cases q <;> simp [fibN] at h2 <;>
    cases w <;> cases u <;> simp [fibN] at h3 <;>
    cases s <;> simp [fibN] at h4 <;>
    cases t <;> simp [fibN] at h5 h6 <;>
    simp [fibN] <;>
    grind
  exact key _ _ fib_inv_goldenRatio_sq fib_inv_sqrt_sq

/-- The fusion rules of the Fibonacci anyons with trivial associativity relations violate the
pentagon equation: for five particles `τ` with all inner labels `τ` the left side is `1` and the
right side is `2`. -/
theorem not_pentagon_fibN_one :
    ¬ Pentagon fibN (fun a b c u e f =>
      if fibN a b e ∧ fibN e c u ∧ fibN b c f ∧ fibN a f u then (1 : ℂ) else 0) := by
  intro h
  have e := h true true true true true true true true true (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp [fibN] at e

/-- The F- and R-symbols of the Fibonacci anyons satisfy the hexagon equations. -/
theorem hexagon_fibF : Hexagon fibN fibF fibR := by
  have key : ∀ A B ω : ℂ, A ^ 2 + A = 1 → B ^ 2 = A → ω ^ 2 = (A + 1) * ω - 1 → ω ≠ 0 →
      Hexagon fibN (fun a b c u e f =>
        if fibN a b e ∧ fibN e c u ∧ fibN b c f ∧ fibN a f u then
          if a = true ∧ b = true ∧ c = true ∧ u = true then
            if e = false ∧ f = false then A else if e = true ∧ f = true then -A else B
          else 1
        else 0)
        (fun a b c =>
          if fibN a b c then
            if a = true ∧ b = true then if c = false then -ω else ω ^ 3 else 1
          else 0) := by
    intro A B ω hA hB hω hω0
    refine ⟨?_, ?_, ?_⟩
    · intro a b c h
      cases a <;> cases b <;> cases c <;> simp [fibN] at h <;> simp [fibN, hω0]
    all_goals
      intro x y z u p q h1 h2 h3 h4
      cases x <;> cases y <;> cases p <;> simp [fibN] at h1 <;>
      cases z <;> cases u <;> simp [fibN] at h2 <;>
      cases q <;> simp [fibN] at h3 h4 <;>
      simp [fibN] <;>
      grind
  have hR : fibR = fun a b c =>
      if fibN a b c then
        if a = true ∧ b = true then
          if c = false then -cexp (π * I / 5) else cexp (π * I / 5) ^ 3
        else 1
      else 0 := by
    funext a b c
    simp only [fibR, fib_cexp_neg_four, fib_cexp_three]
  have hω := fib_cexp_sq
  rw [fib_goldenRatio_eq] at hω
  rw [hR]
  exact key _ _ _ fib_inv_goldenRatio_sq fib_inv_sqrt_sq hω (Complex.exp_ne_zero _)

/-- The amplitude of Kitaev's process (186) for the particle `τ` is `φ⁻¹`. -/
theorem fibF_amplitude : fibF true true true true false false = (φ : ℂ)⁻¹ := by
  rw [fibF, if_pos (by decide), if_pos (by decide), if_pos (by decide)]

/-- Two particles `τ` fuse to the vacuum and to `τ`. -/
theorem fibN_ττ (c : Bool) : fibN true true c :=
  Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The F-move of `τ τ τ` with total charge `τ` is the matrix
`[[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` in the inner labels `1`, `τ`. -/
theorem fibF_ττττ :
    fibF true true true true false false = (φ : ℂ)⁻¹ ∧
      fibF true true true true false true = ((√φ : ℝ) : ℂ)⁻¹ ∧
      fibF true true true true true false = ((√φ : ℝ) : ℂ)⁻¹ ∧
      fibF true true true true true true = -(φ : ℂ)⁻¹ := by
  refine ⟨fibF_amplitude, ?_, ?_, ?_⟩ <;> simp [fibF, fibN]

/-- The exchange of two particles `τ` is `e^{-4πi/5}` in the vacuum channel and `e^{3πi/5}` in
the channel `τ`. -/
theorem fibR_ττ :
    fibR true true false = cexp (-(4 * π * I / 5)) ∧
      fibR true true true = cexp (3 * π * I / 5) := by
  constructor <;> simp [fibR, fibN]

/-- The triangle equations for the Fibonacci anyons: every F-move on a tree with a vacuum leg is
trivial. -/
theorem fibF_triangle (x w u : Bool) (h : fibN x w u) :
    fibF x false w u x w = 1 ∧ fibF false x w u x u = 1 ∧ fibF x w false u u w = 1 := by
  cases x <;> cases w <;> cases u <;> simp [fibN] at h <;> simp [fibF, fibN]

/-- The duality axiom for the Fibonacci anyons: the vacuum fuses with a label to that label
only, both labels are their own antiparticles, the four vertices of the amplitude are allowed,
and no amplitude vanishes. -/
theorem fibF_duality :
    (∀ x s, fibN false x s → s = x) ∧
      ∀ b, fibN b (id b) false ∧ fibN (id b) b false ∧ fibN b false b ∧ fibN false b b ∧
        fibF b (id b) b b false false ≠ 0 := by
  refine ⟨by decide, fun b => ?_⟩
  cases b
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [id, fibF, if_pos (by decide), if_neg (by decide)]
    exact one_ne_zero
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [id, fibF_amplitude]
    exact inv_ne_zero fib_goldenRatio_ne_zero

/-- The F-symbols of the Fibonacci anyons are unitary: the rows and the columns of every F-move
are orthonormal. -/
theorem unitary_fibF :
    (∀ a b c u e, fibN a b e → fibN e c u →
      (∑ f, if fibN a f u ∧ fibN b c f then fibF a b c u e f * star (fibF a b c u e f) else 0) =
        1) ∧
    (∀ a b c u e e', e ≠ e' → fibN a b e → fibN e c u → fibN a b e' → fibN e' c u →
      (∑ f, if fibN a f u ∧ fibN b c f then fibF a b c u e f * star (fibF a b c u e' f) else 0) =
        0) ∧
    (∀ a b c u f, fibN a f u → fibN b c f →
      (∑ e, if fibN a b e ∧ fibN e c u then star (fibF a b c u e f) * fibF a b c u e f else 0) =
        1) ∧
    (∀ a b c u f f', f ≠ f' → fibN a f u → fibN b c f → fibN a f' u → fibN b c f' →
      (∑ e, if fibN a b e ∧ fibN e c u then star (fibF a b c u e f) * fibF a b c u e f' else 0) =
        0) := by
  have hA := fib_inv_goldenRatio_sq
  have hB := fib_inv_sqrt_sq
  have sA : (starRingEnd ℂ) ((φ : ℂ)⁻¹) = (φ : ℂ)⁻¹ := by rw [map_inv₀, Complex.conj_ofReal]
  have sB : (starRingEnd ℂ) (((√φ : ℝ) : ℂ)⁻¹) = ((√φ : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  unfold fibF
  generalize ((φ : ℝ) : ℂ)⁻¹ = A at hA hB sA ⊢
  generalize ((√φ : ℝ) : ℂ)⁻¹ = B at hB sB ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c u e h1 h2
    cases a <;> cases b <;> cases e <;> simp [fibN] at h1 <;>
    cases c <;> cases u <;> simp [fibN] at h2 <;>
    simp [fibN, sA, sB] <;> grind
  · intro a b c u e e' hne h1 h2 h3 h4
    cases a <;> cases b <;> cases e <;> simp [fibN] at h1 <;>
    cases c <;> cases u <;> simp [fibN] at h2 <;>
    cases e' <;> simp [fibN] at hne h3 h4 <;>
    simp [fibN, sA, sB] <;> grind
  · intro a b c u f h1 h2
    cases a <;> cases f <;> cases u <;> simp [fibN] at h1 <;>
    cases b <;> cases c <;> simp [fibN] at h2 <;>
    simp [fibN, sA, sB] <;> grind
  · intro a b c u f f' hne h1 h2 h3 h4
    cases a <;> cases f <;> cases u <;> simp [fibN] at h1 <;>
    cases b <;> cases c <;> simp [fibN] at h2 <;>
    cases f' <;> simp [fibN] at hne h3 h4 <;>
    simp [fibN, sA, sB] <;> grind

end Anyon

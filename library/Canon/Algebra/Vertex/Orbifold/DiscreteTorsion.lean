import Canon.Algebra.Vertex.Orbifold.TwistedSector
import Mathlib.Analysis.Complex.Circle
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

noncomputable section

open groupCohomology

namespace Orbifold

variable {G A : Type} [Group G] [AddCommGroup A]

/-- The evaluation of a 2-cochain `c : G × G → A` on the bar 2-chain of a word in `G`, read from
the running product `p`. A letter is a pair `(y, ε)`: `(y, true)` stands for `y` and contributes
`c(p, y)`, and `(y, false)` stands for `y⁻¹` and contributes `-c(p y⁻¹, y)`. After each letter `p`
is multiplied by it.
See more: dijkgraaf-witten-topological-gauge-theories, p. 54, prose (§6.7).
Catalogue: qt-def-discrete-torsion-2. -/
def wordPhase (c : G × G → A) : G → List (G × Bool) → A
  | _, [] => 0
  | p, (y, true) :: w => c (p, y) + wordPhase c (p * y) w
  | p, (y, false) :: w => wordPhase c (p * y⁻¹) w - c (p * y⁻¹, y)

/-- The surface relator `∏ᵢ ⁅gᵢ, hᵢ⁆ = ∏ᵢ gᵢ hᵢ gᵢ⁻¹ hᵢ⁻¹` of twist data `t i = (gᵢ, hᵢ)`, as
the word in letters `(y, ε)` of `Orbifold.wordPhase`. It is the image of the relator
`∏ a_i b_i a_i⁻¹ b_i⁻¹` of `SurfaceGroup n` under `a_i ↦ g_i`, `b_i ↦ h_i`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 54, prose (§6.7).
Catalogue: qt-def-discrete-torsion-2. -/
def relatorWord {n : ℕ} (t : Fin n → G × G) : List (G × Bool) :=
  (List.ofFn fun i =>
    [((t i).1, true), ((t i).2, true), ((t i).1, false), ((t i).2, false)]).flatten

/-- The pairing `⟨φ^*c, [Σ_n]⟩` of a 2-cochain `c` of `G` with the fundamental class of the
genus-`n` surface, pushed forward along the twist data `t` (the homomorphism
`φ : π₁Σ_n → G`, `a_i ↦ g_i`, `b_i ↦ h_i`). It is `c` evaluated on the Hopf 2-cycle of the
relator word. For a cocycle `c` and `t ∈ monodromyData G n` it depends only on the class of `c`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 54, prose (§6.7).
Catalogue: qt-def-discrete-torsion-2. -/
def surfacePhase (c : G × G → A) {n : ℕ} (t : Fin n → G × G) : A :=
  wordPhase c 1 (relatorWord t)

/-- The discrete torsion phase for the group `G`. A class
`β ∈ H²(BG, A) = H²(G, A)` (trivial action; `A = U(1)` in the source) assigns to a `G`-bundle
`γ` over the closed oriented genus-`n` surface the phase `W(γ) = ⟨γ^*β, [Σ_n]⟩ ∈ A`. It is
computed from a cocycle of `β` and a representative twist datum of `γ`, and does not depend on
either choice.
See more: Dijkgraaf–Witten, *Topological gauge theories*, p. 54 (§6.7).
Catalogue: qt-def-discrete-torsion-2. -/
def discreteTorsionPhase {n : ℕ} (β : H2 (Rep.trivial ℤ G A)) (γ : FlatBundle G n) : A :=
  surfacePhase (A := A)
    (H2_induction_on (C := fun β => ∃ x, H2π (Rep.trivial ℤ G A) x = β) β
      fun x => ⟨x, rfl⟩).choose (Quotient.out γ).1

/-- The action of discrete torsion on states. A state of the finite gauge theory on the
genus-`n` surface is a function `v : V → ℂ` on the moduli space `V = FlatBundle G n` of
`G`-bundles. A class `β ∈ H²(G, U(1))` (`U(1) = Circle`, written additively) transforms it by
`v(γ) ↦ v(γ) ⟨γ^*β, [Σ]⟩`.
See more: dijkgraaf-witten-topological-gauge-theories, Equation (6.53).
Catalogue: qt-def-discrete-torsion-action-on-hilbert-space-states. -/
def discreteTorsionAction {n : ℕ} (β : H2 (Rep.trivial ℤ G (Additive Circle))) :
    (FlatBundle G n → ℂ) →ₗ[ℂ] (FlatBundle G n → ℂ) where
  toFun v γ :=
    v γ * ((Additive.toMul (discreteTorsionPhase (A := Additive Circle) β γ) : Circle) : ℂ)
  map_add' v w := funext fun γ => add_mul (v γ) (w γ) _
  map_smul' a v := funext fun γ => mul_assoc a (v γ) _

/-- The action multiplies the value of a state at `γ` by the phase `W(γ)`, viewed in `ℂ`.
See more: dijkgraaf-witten-topological-gauge-theories, Equation (6.53).
Catalogue: qt-def-discrete-torsion-action-on-hilbert-space-states. -/
@[simp]
theorem discreteTorsionAction_apply {n : ℕ} (β : H2 (Rep.trivial ℤ G (Additive Circle)))
    (v : FlatBundle G n → ℂ) (γ : FlatBundle G n) :
    discreteTorsionAction β v γ =
      v γ * ((Additive.toMul (discreteTorsionPhase (A := Additive Circle) β γ) : Circle) : ℂ) :=
  rfl

end Orbifold

import Canon.Cluster.Scattering.Theta
import Canon.Cluster.Scattering.BrokenLine.Sanity
import Canon.Lemmas.Cluster.LineDiagram

/-!
# Tests for theta functions

Broken lines follow the classical bending rule, are continuous and proper, and start as rays
in the direction of their exponent. The theta function is the quantum theta function of
`Canon.Cluster.Scattering.BrokenLine` for the quantum parameter `1`. The theta function of the
exponent `0` is `1`; at a point of a wall, where no broken line ends, the theta function of a
non-zero exponent takes its default value. In a diagram without walls the theta function of
`m₀` is the monomial `z ^ m₀`. In every diagram the theta function of `m₀` is `z ^ m₀` times a
series in the monomials `z ^ p*(n)` (Proposition 3.4 of the source), and for an end point in
the interior of the positive chamber and an exponent in the positive chamber it is the monomial
`z ^ m₀` (Proposition 3.8 of the source). In every diagram only finitely many broken lines reach a
given final exponent, so each coefficient is a finite sum.

Type `A₁` with one frozen index, whose diagram is the line `x₁ = 0` with the wall function
`1 + X`, where `X` stands for the monomial `z ^ (0, 1)`. On the positive side of the line the
theta function of an exponent `m₀` with first coordinate `-s < 0` is
`z ^ m₀ (1 + z ^ (0, 1)) ^ s`: its coefficients are the binomial coefficients, so that of
`(-1, 0)` is `z ^ (-1, 0) + z ^ (-1, 1)`, the form `(1 + A₂) / A₁` of the mutated cluster
variable, and that of `(-2, 0)` is its square `z ^ (-2, 0) + 2 z ^ (-2, 1) + z ^ (-2, 2)`. On
the negative side the theta function of `(-1, 0)` is the monomial `z ^ (-1, 0)`, so the theta
function depends on the end point, and that of `(1, 0)` is `z ^ (1, 0) + z ^ (1, 1)`. The theta
functions at two end points on different sides of the line are exchanged by the wall-crossing
automorphism (Theorem 3.5 of the source in type `A₁`). For each exponent at most one broken
line ends at a given point with a given final exponent, so every coefficient is a finite sum.

Type `A₂`, whose diagram is the two coordinate axes and the ray of `(1, -1)`: in the open first
quadrant, off the diagonal, the theta function of `(0, -1)` is
`z ^ (0, -1) + z ^ (-1, -1) + z ^ (-1, 0)`, the form `(1 + A₁ + A₂) / (A₁ A₂)` of a cluster
variable of type `A₂`.
-/

namespace Cluster

namespace ThetaSanity

open Matrix WallSanity DiagramSanity ConsistentSanity

section General

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {m₀ : ι → ℤ} {Q : ι → ℝ}

/-- The bending rule of the source: where the line meets walls, with normal `n` and functions
`f`, the monomial `c z ^ m` becomes a term `c' z ^ m'`, `m' ≠ m`, of
`c z ^ m * ∏ f ^ |⟨n, m⟩|`, the power being an ordinary one. -/
theorem brokenLine_bend_rule (γ : BrokenLine 𝔇 m₀ Q) :
    List.IsChain (fun a b : ℝ × k × (ι → ℤ) => b.2.2 ≠ a.2.2 ∧
      ∃ n : ex →₀ ℕ, (∀ W ∈ 𝔇.walls, γ.path b.1 ∈ W.support → W.normal = n) ∧
        ∃ j : ℕ, 0 < j ∧ b.2.2 = a.2.2 + j • wallExponent B n ∧
          b.2.1 = a.2.1 * PowerSeries.coeff j
            (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ γ.path b.1 ∈ W.support ∧
              W.NontrivialAt (j * n.degree)), W.series ^ (wallHeight n a.2.2).natAbs) ∧
          b.2.1 ≠ 0)
      ((0, 1, m₀) :: γ.bends) :=
  BrokenLineSanity.bend_rule_one γ

/-- A broken line is continuous, ends at `Q` at the time `0`, and starts with the velocity
minus `m₀`: before all bends it is a ray of that direction, so that it leaves every bounded
set. -/
theorem brokenLine_path (γ : BrokenLine 𝔇 m₀ Q) :
    Continuous γ.path ∧ γ.path 0 = Q ∧
      (∀ t t' : ℝ, (∀ b ∈ γ.bends, t ≤ b.1) → (∀ b ∈ γ.bends, t' ≤ b.1) →
        γ.path t = γ.path t' + (t' - t) • fun i => (m₀ i : ℝ)) ∧
      Filter.Tendsto (fun t => ‖γ.path t‖) Filter.atBot Filter.atTop :=
  ⟨BrokenLineSanity.continuous_path γ, BrokenLineSanity.path_zero γ,
    fun _ _ => BrokenLineSanity.path_of_forall_le γ,
    BrokenLineSanity.tendsto_norm_path_atBot γ⟩

/-- On each domain of linearity after a bend, bounded or the last one, a broken line moves
with velocity minus the exponent of the monomial that it carries there: from the bend `b` up to
the next bend it is `γ(b) + (b - t) m`, and after its last bend it is `Q - t F(γ)`. -/
theorem brokenLine_velocity (γ : BrokenLine 𝔇 m₀ Q) :
    (∀ (l₁ l₂ : List (ℝ × k × (ι → ℤ))) (b : ℝ × k × (ι → ℤ)) (t : ℝ),
      γ.bends = l₁ ++ b :: l₂ → b.1 ≤ t → (∀ c ∈ l₂, t ≤ c.1) →
        γ.path t = γ.path b.1 + (b.1 - t) • fun i => (b.2.2 i : ℝ)) ∧
      ∀ t : ℝ, (∀ b ∈ γ.bends, b.1 < t) → γ.path t = Q - t • fun i => (γ.finalExponent i : ℝ) :=
  ⟨fun _ _ _ _ h hb h₂ => BrokenLineSanity.path_of_bends_eq_append γ h hb h₂,
    fun _ => BrokenLineSanity.path_of_forall_lt γ⟩

/-- There is no broken line for the exponent `0`, and none that ends on a wall. -/
theorem isEmpty_brokenLine :
    IsEmpty (BrokenLine 𝔇 0 Q) ∧ (Q ∈ 𝔇.support → IsEmpty (BrokenLine 𝔇 m₀ Q)) :=
  ⟨BrokenLineSanity.isEmpty_brokenLine_zero 𝔇 1 Q,
    BrokenLineSanity.isEmpty_brokenLine_of_mem_support 1 m₀⟩

/-- The sum that defines a coefficient is finite: only finitely many broken lines for `m₀` end
at `Q` with the exponent `a`, in every scattering diagram. This is where the source needs that
`0` is the only unit of its monoid of exponents. -/
theorem finite_setOf_finalExponent_eq (a : ι → ℤ) :
    {γ : QuantumBrokenLine 𝔇 1 m₀ Q | γ.finalExponent = a}.Finite :=
  BrokenLineSanity.finite_setOf_finalExponent_eq a

/-- The coefficient of `z ^ a` is the sum of the final coefficients of the finitely many broken
lines with final exponent `a`: the default value of an infinite sum is never taken. -/
theorem theta_eq_sum (hm : m₀ ≠ 0) (a : ι → ℤ) :
    𝔇.theta Q m₀ a = ∑ γ ∈ (finite_setOf_finalExponent_eq (𝔇 := 𝔇) (m₀ := m₀) (Q := Q) a).toFinset,
      γ.finalCoeff :=
  BrokenLineSanity.quantumTheta_eq_sum hm a

/-- Link. The theta function is the quantum theta function
(`Cluster.ScatteringDiagram.quantumTheta`) for the quantum parameter `1`. -/
theorem theta_eq_quantumTheta_one (𝔇 : ScatteringDiagram B k) (Q : ι → ℝ) (m₀ : ι → ℤ) :
    𝔇.theta Q m₀ = 𝔇.quantumTheta 1 Q m₀ :=
  rfl

/-- The theta function of the exponent `0` is the constant `1`, at every point. -/
theorem theta_zero (𝔇 : ScatteringDiagram B k) (Q : ι → ℝ) (a : ι → ℤ) :
    𝔇.theta Q 0 a = if a = 0 then 1 else 0 :=
  BrokenLineSanity.quantumTheta_zero 𝔇 1 Q a

/-- At a point of a wall, where no broken line ends, the theta function of a non-zero exponent
takes its default value: all its coefficients are `0`. -/
theorem theta_of_mem_support (hm : m₀ ≠ 0) (hQ : Q ∈ 𝔇.support) (a : ι → ℤ) :
    𝔇.theta Q m₀ a = 0 :=
  BrokenLineSanity.quantumTheta_of_mem_support 1 hm hQ a

/-- In a diagram without walls the theta function of every exponent `m₀` is the monomial
`z ^ m₀`, at every point: for `m₀ ≠ 0` the only broken line is the straight line, which carries
`z ^ m₀` with the coefficient `1`, and the theta function of `0` is `1 = z ^ 0`. -/
theorem theta_of_walls_eq_empty (h𝔇 : 𝔇.walls = ∅) (Q : ι → ℝ) (m₀ a : ι → ℤ) :
    𝔇.theta Q m₀ a = if a = m₀ then 1 else 0 := by
  by_cases hm : m₀ = 0
  · rw [hm]
    exact theta_zero 𝔇 Q a
  · exact BrokenLineSanity.quantumTheta_of_walls_eq_empty h𝔇 1 Q hm a

/-- If `γ₀` is the only broken line for `m₀` with end point `Q` that has its final exponent,
then the coefficient of the theta function at this exponent is the final coefficient of
`γ₀`. -/
theorem theta_eq_finalCoeff_of_unique (γ₀ : QuantumBrokenLine 𝔇 1 m₀ Q)
    (h : ∀ γ : QuantumBrokenLine 𝔇 1 m₀ Q, γ.finalExponent = γ₀.finalExponent → γ = γ₀) :
    𝔇.theta Q m₀ γ₀.finalExponent = γ₀.finalCoeff :=
  BrokenLineSanity.quantumTheta_eq_finalCoeff_of_unique γ₀ h

/-- Proposition 3.4 of the source: the theta function of `m₀` is `z ^ m₀` times a series in
the monomials `z ^ p*(n)` of the walls: its coefficient vanishes at every exponent outside
`m₀ + p*(N)`. -/
theorem theta_eq_zero_of_forall_ne_add_wallExponent (hm : m₀ ≠ 0) {a : ι → ℤ}
    (h : ∀ n : ex →₀ ℕ, a ≠ m₀ + wallExponent B n) : 𝔇.theta Q m₀ a = 0 :=
  BrokenLineSanity.quantumTheta_eq_zero_of_forall_ne_add_wallExponent hm h

/-- For a skew-symmetric exchange matrix only one broken line, the straight one, ends at a point
`Q` in the interior of the positive chamber for an exponent of the positive chamber: the lines
come from the direction of their exponent, inside the chamber, and so meet no wall. -/
theorem subsingleton_brokenLine_of_mem_positiveChamber (hB : ∀ i j : ex, B i j = -B j i)
    (𝔇 : ScatteringDiagram B k) (hm₀ : (fun i => (m₀ i : ℝ)) ∈ positiveChamber ex)
    (hQ : ∀ j : ex, 0 < intPairing (wallNormal (Finsupp.single j 1)) Q) :
    Subsingleton (BrokenLine 𝔇 m₀ Q) :=
  ⟨fun γ δ => BrokenLineSanity.eq_of_bends_eq <|
    (BrokenLineSanity.bends_eq_nil_of_mem_positiveChamber hB hm₀ hQ γ).trans
      (BrokenLineSanity.bends_eq_nil_of_mem_positiveChamber hB hm₀ hQ δ).symm⟩

/-- Proposition 3.8 of the source: for a skew-symmetric exchange matrix, an end point `Q` in
the interior of the positive chamber and a non-zero exponent `m₀` in the positive chamber, the
theta function of `m₀` is the monomial `z ^ m₀`, in every scattering diagram: the cluster
monomials of the initial seed are theta functions. -/
theorem theta_of_mem_positiveChamber (hB : ∀ i j : ex, B i j = -B j i)
    (𝔇 : ScatteringDiagram B k) (hm : m₀ ≠ 0)
    (hm₀ : (fun i => (m₀ i : ℝ)) ∈ positiveChamber ex)
    (hQ : ∀ j : ex, 0 < intPairing (wallNormal (Finsupp.single j 1)) Q) (a : ι → ℤ) :
    𝔇.theta Q m₀ a = if a = m₀ then 1 else 0 :=
  BrokenLineSanity.quantumTheta_of_mem_positiveChamber hB 𝔇 1 hm hm₀ hQ a

end General

/-! ### The diagram of type `A₁` -/

section TypeA1

/-- In type `A₁` the theta function of the exponent `0` is `1`. -/
theorem a1_theta_zero (Q : Fin 2 → ℝ) (a : Fin 2 → ℤ) :
    a1Diagram.theta Q 0 a = if a = 0 then 1 else 0 :=
  theta_zero a1Diagram Q a

/-- The theta functions of type `A₁`: at a point `Q` of the positive side of the wall, the
theta function of an exponent `m₀` with first coordinate `-s < 0` is
`z ^ m₀ (1 + z ^ (0, 1)) ^ s`. The coefficient of `z ^ (m₀ + j (0, 1))` is the binomial
coefficient of `s` over `j`, the final coefficient of the line that takes the `j`-th term of
`(1 + X) ^ s` when it crosses the wall. -/
theorem a1_theta_add_nsmul {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (hm : m₀ 0 < 0) (hQ : 0 < Q 0)
    (j : ℕ) : a1Diagram.theta Q m₀ (m₀ + j • ![0, 1]) = (m₀ 0).natAbs.choose j :=
  BrokenLineSanity.a1_theta_one_units hm hQ j

/-- The theta function of type `A₁` has no other terms: the coefficient of `z ^ a` is `0`
unless `a` is `m₀ + j (0, 1)` for some `j`. -/
theorem a1_theta_eq_zero {m₀ : Fin 2 → ℤ} (hm : m₀ ≠ 0) (Q : Fin 2 → ℝ) {a : Fin 2 → ℤ}
    (ha : ∀ j : ℕ, a ≠ m₀ + j • ![0, 1]) : a1Diagram.theta Q m₀ a = 0 :=
  BrokenLineSanity.a1_theta_eq_zero 1 hm Q ha

/-- At a point `Q` of the positive side of the wall, the theta function of the exponent
`(-1, 0)` is `z ^ (-1, 0) + z ^ (-1, 1)`, the sum of the final monomials of the straight line
and of the line that bends on the wall. In the variables `A₁ = z ^ (1, 0)` and
`A₂ = z ^ (0, 1)` it is `(1 + A₂) / A₁`, the form of the cluster variable obtained by mutation
in type `A₁`. -/
theorem a1_theta_neg_one {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) (a : Fin 2 → ℤ) :
    a1Diagram.theta Q ![-1, 0] a = if a = ![-1, 0] ∨ a = ![-1, 1] then 1 else 0 :=
  BrokenLineSanity.a1_theta_neg_one 1 hQ a

/-- At a point `Q` of the positive side of the wall, the theta function of the exponent
`(-2, 0)` is `z ^ (-2, 0) + 2 z ^ (-2, 1) + z ^ (-2, 2)`, the square of the theta function of
`(-1, 0)`: the line that bends takes a term of `(1 + X) ^ 2`, and the middle one has the
coefficient `2`. -/
theorem a1_theta_neg_two {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) :
    a1Diagram.theta Q ![-2, 0] ![-2, 0] = 1 ∧ a1Diagram.theta Q ![-2, 0] ![-2, 1] = 2 ∧
      a1Diagram.theta Q ![-2, 0] ![-2, 2] = 1 :=
  BrokenLineSanity.a1_theta_neg_two hQ

/-- Proposition 3.8 of the source in type `A₁`: at a point `Q` of the positive side of the
wall, the theta function of the exponent `(1, 0)` of the positive chamber is the monomial
`z ^ (1, 0)`, the initial cluster variable `A₁`. -/
theorem a1_theta_one {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) (a : Fin 2 → ℤ) :
    a1Diagram.theta Q ![1, 0] a = if a = ![1, 0] then 1 else 0 := by
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  exact BrokenLineSanity.a1_theta_of_nonneg 1 hne (by simp) hQ a

/-- On the negative side of the wall the roles are exchanged: at a point `Q` of the negative
side, the theta function of `(1, 0)` is `z ^ (1, 0) + z ^ (1, 1)`, and the theta function of
`(-1, 0)` is the monomial `z ^ (-1, 0)`. -/
theorem a1_theta_neg_side {Q : Fin 2 → ℝ} (hQ : Q 0 < 0) (a : Fin 2 → ℤ) :
    a1Diagram.theta Q ![1, 0] a = (if a = ![1, 0] ∨ a = ![1, 1] then 1 else 0) ∧
      a1Diagram.theta Q ![-1, 0] a = if a = ![-1, 0] then 1 else 0 :=
  BrokenLineSanity.a1_theta_neg_side 1 hQ a

/-- The theta function depends on the end point: in type `A₁` the theta functions of the
exponent `(-1, 0)` at two points on different sides of the wall are different. -/
theorem a1_theta_ne_of_sides {Q Q' : Fin 2 → ℝ} (hQ : 0 < Q 0) (hQ' : Q' 0 < 0) :
    a1Diagram.theta Q ![-1, 0] ≠ a1Diagram.theta Q' ![-1, 0] := by
  intro h
  have h1 := a1_theta_neg_one hQ ![-1, 1]
  have h2 := (a1_theta_neg_side hQ' ![-1, 1]).2
  rw [h, h2, if_pos (Or.inr rfl), if_neg] at h1
  · exact zero_ne_one h1
  · intro h3
    have := congrFun h3 1
    simp at this

/-- A theta function need not be a monomial: there are a scattering diagram, an end point and
an exponent `m₀` whose theta function has a term other than its initial monomial `z ^ m₀`, the
final monomial of a broken line that bends. In type `A₁` it is the term `z ^ (-1, 1)` of the
theta function of `(-1, 0)` at the point `(1, 0)`. -/
theorem exists_theta_ne_zero_of_ne :
    ∃ (ι : Type) (_ : Fintype ι) (ex : Finset ι) (B : Matrix ι ex ℤ)
      (𝔇 : ScatteringDiagram B ℚ) (Q : ι → ℝ) (m₀ a : ι → ℤ),
      a ≠ m₀ ∧ 𝔇.theta Q m₀ a ≠ 0 := by
  refine ⟨Fin 2, inferInstance, {0}, a1B, a1Diagram, ![1, 0], ![-1, 0], ![-1, 1], ?_, ?_⟩
  · intro h
    have := congrFun h 1
    simp at this
  · rw [a1_theta_neg_one (by simp), if_pos (Or.inr rfl)]
    exact one_ne_zero

/-- Theorem 3.5 of the source in type `A₁`: the theta functions at two end points `Q` and `Q'`
on different sides of the wall are exchanged by the wall-crossing automorphism. The theta
function of `m₀` at `Q'` is the image of the theta function at `Q` under the crossing of the
wall towards the side of `Q'`: the coefficient of `z ^ (m₀ + n (0, 1))` at `Q'` is the sum over
`i + j = n` of the coefficient of `z ^ (m₀ + i (0, 1))` at `Q` times the coefficient of
`z ^ (m₀ + i (0, 1) + j (0, 1))` in the image of `z ^ (m₀ + i (0, 1))`. -/
theorem a1_theta_crossing {m₀ : Fin 2 → ℤ} (hm : m₀ ≠ 0) {Q Q' : Fin 2 → ℝ}
    (hQ : Q 0 * Q' 0 < 0) (n : ℕ) :
    a1Diagram.theta Q' m₀ (m₀ + n • ![0, 1]) =
      ∑ p ∈ Finset.antidiagonal n, a1Diagram.theta Q m₀ (m₀ + p.1 • ![0, 1]) *
        MvPowerSeries.coeff (p.2 • a1e)
          (a1Wall.crossing 1 (SignType.sign (Q' 0)) (m₀ + p.1 • ![0, 1])) :=
  BrokenLineSanity.a1_theta_crossing 1 hm hQ n

/-- Broken lines of type `A₁` for the exponent `(-1, 0)` at the point `(1, 0)`: the straight
one, with final monomial `z ^ (-1, 0)`, and one that bends on the line `x₁ = 0`, with final
monomial `z ^ (-1, 1)`. -/
theorem a1_exists_brokenLines :
    (∃ γ : BrokenLine a1Diagram ![-1, 0] ![1, 0], γ.bends = [] ∧ γ.finalExponent = ![-1, 0]) ∧
      ∃ γ : BrokenLine a1Diagram ![-1, 0] ![1, 0], γ.bends ≠ [] ∧ γ.finalExponent = ![-1, 1] := by
  have hQ : (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) 0 := by simp
  have hne : (![-1, 0] : Fin 2 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  have hcoeff : ∀ a : Fin 2 → ℤ, a1Diagram.theta ![1, 0] ![-1, 0] a ≠ 0 →
      ∃ γ : BrokenLine a1Diagram ![-1, 0] ![1, 0], γ.finalExponent = a := by
    intro a ha
    by_contra hno
    exact ha (BrokenLineSanity.quantumTheta_eq_zero_of_forall_ne hne fun γ hγ => hno ⟨γ, hγ⟩)
  obtain ⟨γ₀, h₀⟩ := hcoeff ![-1, 0] (by simp [a1_theta_neg_one hQ])
  obtain ⟨γ₁, h₁⟩ := hcoeff ![-1, 1] (by simp [a1_theta_neg_one hQ])
  refine ⟨⟨γ₀, ?_, h₀⟩, γ₁, fun hb => ?_, h₁⟩
  · rcases BrokenLineSanity.a1_final 1 γ₀ with ⟨hb, -⟩ | ⟨i, hi, -, he, -⟩
    · exact hb
    · rw [h₀] at he
      have := congrFun he 1
      simp at this
      omega
  · rw [show γ₁.finalExponent = ![-1, 0] by simp [QuantumBrokenLine.finalExponent, hb]] at h₁
    have := congrFun h₁ 1
    simp at this

/-- Walls make broken lines branch: in some scattering diagram with one exchangeable index two
different broken lines for the same exponent end at the same point. -/
theorem exists_brokenLine_ne :
    ∃ (B : Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ) (𝔇 : ScatteringDiagram B ℚ)
      (m₀ : Fin 2 → ℤ) (Q : Fin 2 → ℝ), ∃ γ δ : BrokenLine 𝔇 m₀ Q, γ ≠ δ := by
  obtain ⟨⟨γ, hγ, -⟩, δ, hδ, -⟩ := a1_exists_brokenLines
  exact ⟨a1B, a1Diagram, ![-1, 0], ![1, 0], γ, δ, fun h => hδ (h ▸ hγ)⟩

/-- The path of the line of type `A₁` for `(-1, 0)` that bends on the wall and ends at `(1, 0)`:
it comes in horizontally through `(-1, 1)`, meets the wall at `(0, 1)` at the time `-1`, and
from there moves with velocity `(1, -1)` through `(1 / 2, 1 / 2)` to `(1, 0)`. -/
theorem a1_brokenLine_path (γ : BrokenLine a1Diagram ![-1, 0] ![1, 0])
    (h : γ.finalExponent = ![-1, 1]) :
    γ.path (-2) = ![-1, 1] ∧ γ.path (-1) = ![0, 1] ∧ γ.path (-1 / 2) = ![1 / 2, 1 / 2] ∧
      γ.path 0 = ![1, 0] := by
  rcases BrokenLineSanity.a1_final 1 γ with ⟨-, he, -⟩ | ⟨j, -, hb, he, -⟩
  · exact absurd (congrFun (he.symm.trans h) 1) (by simp)
  · have hj : j = 1 := by
      have := congrFun (he.symm.trans h) 1
      simp at this
      omega
    subst hj
    unfold QuantumBrokenLine.path
    rw [hb]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      norm_num [brokenPath, Matrix.vecHead, Matrix.vecTail]

/-- In type `A₁` every coefficient of a theta function is a finite sum, of at most one term:
two broken lines for the same exponent with the same end point and the same final exponent are
equal. -/
theorem a1_brokenLine_eq_of_finalExponent_eq {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ}
    (γ γ' : QuantumBrokenLine a1Diagram 1 m₀ Q) (h : γ.finalExponent = γ'.finalExponent) :
    γ = γ' := by
  apply BrokenLineSanity.eq_of_bends_eq
  rcases BrokenLineSanity.a1_final 1 γ with ⟨hb, he, -⟩ | ⟨i, hi, hb, he, -⟩ <;>
    rcases BrokenLineSanity.a1_final 1 γ' with ⟨hb', he', -⟩ | ⟨j, hj, hb', he', -⟩
  · rw [hb, hb']
  · exfalso
    rw [he, he'] at h
    have := BrokenLineSanity.a1_add_nsmul_injective m₀ (i := 0) (j := j) (by simpa using h)
    omega
  · exfalso
    rw [he, he'] at h
    have := BrokenLineSanity.a1_add_nsmul_injective m₀ (i := i) (j := 0) (by simpa using h)
    omega
  · rw [he, he'] at h
    have hij := BrokenLineSanity.a1_add_nsmul_injective m₀ h
    subst hij
    rw [hb, hb']

end TypeA1

/-! ### The diagram of one line -/

section Line

/-- A single bend on the line `x₁ = 0` with the wall function `1 + X`, entry by entry: the bend
is on the line, that is at the time `t` with `Q₁ = t m₁`; the exponent grows by `j (0, 1)` with
`j ≥ 1`; and the new coefficient is the binomial coefficient of `|m₁|` over `j`, that of `X ^ j`
in the `|m₁|`-th power of `1 + X`. -/
theorem line_bend_data {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (γ : BrokenLine lineDiagram m₀ Q)
    (b : ℝ × ℚ × (Fin 2 → ℤ)) (hb : γ.bends = [b]) :
    Q 0 = b.1 * m₀ 0 ∧
      ∃ j : ℕ, 0 < j ∧ b.2.2 = m₀ + j • ![0, 1] ∧ b.2.1 = (m₀ 0).natAbs.choose j := by
  have hr := γ.bend_rule
  rw [hb, List.isChain_pair] at hr
  obtain ⟨W, j, hW, hx, hj, hnt, -, hm, hc⟩ := BrokenLineSanity.exists_wall_of_isBend hr.2
  obtain rfl : W = lineWall := hW
  have he : wallExponent lineB lineWall.normal = ![0, 1] := by
    funext i
    fin_cases i <;> simp [wallExponent, lineB, lineWall, lineNormal, Matrix.mulVec, dotProduct,
      Finsupp.single_apply]
  rw [he] at hm
  refine ⟨?_, j, hj, hm, ?_⟩
  · rw [mem_lineWall_support, List.map_singleton, brokenPath, if_pos le_rfl, brokenPath] at hx
    have h0 : b.2.2 0 = m₀ 0 := by simp [hm]
    simp [h0] at hx
    linarith
  · have hp : ∀ W : Wall lineB ℚ,
        (W ∈ lineDiagram.walls ∧ brokenPath m₀ (List.map (fun b => (b.1, b.2.2)) [b]) Q b.1 ∈
          W.support ∧ W.NontrivialAt (j * lineWall.normal.degree)) =
          (W ∈ ({lineWall} : Set (Wall lineB ℚ))) := fun W =>
      propext ⟨fun h => h.1, fun h => by
        obtain rfl : W = lineWall := h
        exact ⟨rfl, hx, hnt⟩⟩
    have hh : wallHeight lineWall.normal m₀ = m₀ 0 := by
      simp [wallHeight, lineWall, wallNormal_lineNormal, dotProduct, Fin.sum_univ_two]
    rw [hc]
    unfold ScatteringDiagram.bendCoeff
    rw [hh, finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl, finprod_mem_singleton,
      one_zpow, Units.val_one, one_mul, one_mul, wallFactor_one_units]
    exact BrokenLineSanity.coeff_one_add_X_pow _ j

end Line

/-! ### The diagram of type `A₂` -/

section TypeA2

/-- A theta function of type `A₂`: at a point `Q` of the open first quadrant off the diagonal,
the theta function of the exponent `(0, -1)` is `z ^ (0, -1) + z ^ (-1, -1) + z ^ (-1, 0)`,
the sum of the final monomials of the straight line, of the line with one bend and of the line
with two bends. In the variables `A₁ = z ^ (1, 0)` and `A₂ = z ^ (0, 1)` it is
`(1 + A₁ + A₂) / (A₁ A₂)`, the form of a cluster variable of type `A₂`. -/
theorem a2_theta {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) (hne : Q 0 ≠ Q 1)
    (a : Fin 2 → ℤ) :
    a2Diagram.theta Q ![0, -1] a =
      if a = ![0, -1] ∨ a = ![-1, -1] ∨ a = ![-1, 0] then 1 else 0 :=
  BrokenLineSanity.a2_quantumTheta 1 hQ0 hQ1 hne a

/-- A broken line avoids the singular locus, in type `A₂` the origin: the straight line of
`(-1, -1)` with end point `Q` in the open first quadrant is a broken line exactly when `Q` is
off the diagonal, on which it would run through the origin. -/
theorem a2_exists_straight_iff {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) :
    (∃ γ : BrokenLine a2Diagram ![-1, -1] Q, γ.bends = []) ↔ Q 0 ≠ Q 1 :=
  BrokenLineSanity.a2_exists_bends_eq_nil_iff 1 hQ0 hQ1

end TypeA2

end ThetaSanity

end Cluster

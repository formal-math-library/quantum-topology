/-
The space of the torus in refined Chern–Simons theory of type A and its knot operators.
-/
import Canon.DAHA.TypeA.EvaluationPairing
import Canon.DAHA.TypeA.Macdonald
import Canon.FieldTheory.RationalFunctionValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Refined Chern–Simons theory on the torus

At level `k` and for `N = n + 1`, with `q` a primitive root of unity of order `k + β N` and
`t = q^β`, the space of the torus has a basis of Macdonald polynomials `P_μ`.  In this basis
`S` and `T` are the matrices of Kirillov and of Aganagic and Shakirov.

## Main definitions

* `DAHA.TypeA.IsRefinedLevel`: the roots of unity of level `k` and parameter `β`.
* `DAHA.TypeA.macdonaldNormRatio`: the norm of `P_μ` divided by that of `1`.
* `DAHA.TypeA.IsMacdonaldSpecialization`: a generic Macdonald polynomial at given parameters.
* `DAHA.TypeA.IsTorusBasis`: a basis of Macdonald polynomials of the space of the torus.
* `DAHA.TypeA.refinedS`, `DAHA.TypeA.refinedT`: the matrices `S` and `T`.
* `FurtherNotions.RefinedTorusKnots.IsKnotOperator`: the knot operator of a coloured torus knot.
* `DAHA.TypeA.vacuumExpectation`: the invariant `⟨1| S W |1⟩` of a torus knot at one level.
-/

noncomputable section

namespace DAHA.TypeA

/-- The parameters of refined Chern–Simons theory at level `k ≥ 1` with `β ≥ 1`, `N = n + 1`:
`q = r²` is a primitive root of unity of order `k + β N` and `t = q^β`, with the root `v = r^β`.
A root `r` is compatible with the weights of `GL_N` when also `r^((k + β N) (k + β)) = 1`: then the
eigenvalues of `T` agree on partitions with one spectral point.

See more: gorsky-negut-refined-knot-invariants p.9
See more: aganagic-shakirov-knot-homology-refined p.26
Convention: the parameters keep square roots, r of q and v = r^β of t, r either root. Knot values ask r in addition to be compatible, r^((k + βN)(k + β)) = 1; that is not part of the level. Such an r exists unless k + βN is even and k + β odd. -/
structure IsRefinedLevel (n k β : ℕ) (r v : ℂˣ) : Prop where
  /-- The level is positive. -/
  level_pos : 0 < k
  /-- The parameter `β` is positive. -/
  beta_pos : 0 < β
  /-- The order of `q` is `k + β N`. -/
  primitive : IsPrimitiveRoot ((r : ℂ) ^ 2) (k + β * (n + 1))
  /-- The square root of `t` is `r^β`. -/
  root_eq : v = r ^ β

/-- The norm of the Macdonald polynomial of `μ` divided by that of `1`, for `t = q^β`:
the product over `i < j` and `0 ≤ m < β` of
`(1 - x q^m) (1 - x₀ q^(-m)) / ((1 - x q^(-m)) (1 - x₀ q^m))`, where `x = q^(μ_i - μ_j) t^(j - i)`
and `x₀ = t^(j - i)`.

See more: aganagic-shakirov-knot-homology-refined p.46
Convention: the metric scaled to g_∅ = ⟨1,1⟩ = 1: what p.46 multiplies the constant g_∅ by, g_R / g_∅ in the Lie-theoretic form, q^(±m/2) cancelled, for β ≥ 1 and at most N rows. Outside these only the first N rows are read and β = 0 gives 1. Meant where no denominator vanishes. -/
def macdonaldNormRatio {K : Type*} [Field K] (n β : ℕ) (q : Kˣ) (μ : YoungDiagram) : K :=
  ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, ∏ m ∈ Finset.range β,
    let d : ℤ := (μ.rowLen i : ℤ) - μ.rowLen j
    let e : ℤ := (β : ℤ) * ((j : ℤ) - i)
    ((1 - ((q ^ (d + e + m) : Kˣ) : K)) * (1 - ((q ^ (e - m) : Kˣ) : K))) /
      ((1 - ((q ^ (d + e - m) : Kˣ) : K)) * (1 - ((q ^ (e + m) : Kˣ) : K)))

/-- The polynomial `P` is the Macdonald polynomial of `μ` at `q = r²` and `t = v²`, as the
specialisation of the generic one: each coefficient of the Macdonald polynomial over
`ℚ(q^(1/2), t^(1/2))` is regular at `(r, v)` with the coefficient of `P` as its value.

See more: gorsky-negut-refined-knot-invariants p.9
See more: aganagic-shakirov-knot-homology-refined p.46
Convention: r and v are q^(1/2) and t^(1/2), so the parameters are q = r² and t = v²; at values where a coefficient of the generic polynomial has a pole there is no specialisation. -/
def IsMacdonaldSpecialization {n : ℕ} (r v : ℂˣ) (μ : YoungDiagram) (P : Laurent ℂ n) : Prop :=
  ∃ (R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ)
    (G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n),
    (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) ∧
      (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) ∧
      IsMacdonaldPolynomial (R ^ 2) V μ G ∧
      ∀ a, MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] (G.coeff a) (P.coeff a)

/-- A basis of the space of the torus at level `k` by Macdonald polynomials.  Its labels are the
Young diagrams with at most `N` rows, `μ_1 - μ_N ≤ k` and `μ_1 < k + β`; for `β = 1` these are the
diagrams inscribed in the `k × N` rectangle.  The specialised Macdonald polynomials of the labels
are `P μ`, and their classes are the basis `b`.

See more: gorsky-negut-refined-knot-invariants p.9
See more: gorsky-negut-refined-knot-invariants p.8
See more: aganagic-shakirov-knot-homology-refined p.29
Convention: sources differ: as on AS p.29 a label has at most k columns besides its full ones, for every β; of these any number with μ_1 < k + β. The k × N rectangle of GN p.8 is right for β = 1; for β ≥ 2 the quotient of p.9 has no basis indexed by it (`isEmpty_basis_rectangle`): k + β, not k + 1, for N = 1. -/
structure IsTorusBasis {n : ℕ} (k : ℕ) (r v : ℂˣ) (B : Finset YoungDiagram)
    (P : B → Laurent ℂ n) (b : Module.Basis B ℂ (TorusSpace n r v)) : Prop where
  /-- The labels at the level `k`, with the parameter `β` of `r` and `v`. -/
  exists_mem_iff : ∃ β, IsRefinedLevel n k β r v ∧ ∀ μ : YoungDiagram, μ ∈ B ↔
    μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ μ.rowLen n + k ∧ μ.rowLen 0 < k + β
  /-- The polynomials are the specialised Macdonald polynomials. -/
  specialization : ∀ μ : B, IsMacdonaldSpecialization r v μ (P μ)
  /-- Their classes form the basis. -/
  class_eq : ∀ μ : B, ∃ g : symmetricLaurent ℂ n,
    (g : Laurent ℂ n) = P μ ∧ b μ = Submodule.Quotient.mk g

/-- The empty diagram, the label of the vacuum, is among the labels. -/
theorem IsTorusBasis.bot_mem {n k : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram}
    {P : B → Laurent ℂ n} {b : Module.Basis B ℂ (TorusSpace n r v)}
    (hb : IsTorusBasis k r v B P b) : ⊥ ∈ B := by
  obtain ⟨β, hL, hB⟩ := hb.exists_mem_iff
  have h0 : (⊥ : YoungDiagram).rowLen 0 = 0 := by simp [YoungDiagram.rowLen]
  cases hL
  exact (hB ⊥).2 ⟨by simpa [YoungDiagram.colLen] using ⟨0, Nat.zero_le _⟩, by omega, by omega⟩

/-- The entry `P_μ(q^ν t^ρ) P_ν(t^ρ) / g_ν` of `S`, for the polynomials `F` of `μ` and `G` of
`ν`. -/
def refinedEntry {n : ℕ} (β : ℕ) (r v : ℂˣ) (ν : YoungDiagram) (F G : Laurent ℂ n) : ℂ :=
  evalSpectrum n (r ^ 2) (v ^ 2) ν (degreeScale (v ^ n)⁻¹ F) * evalRho v G /
    macdonaldNormRatio n β (r ^ 2) ν

/-- The eigenvalue `q^(∑ μ_i² / 2) t^(∑ ρ_i μ_i) z^(-|μ|²)` of `T` at `μ`. -/
def refinedEigenvalue (n : ℕ) (r v : ℂˣ) (μ : YoungDiagram) (z : ℂˣ := 1) : ℂˣ :=
  r ^ (∑ j : Fin (n + 1), (μ.rowLen j : ℤ) ^ 2) *
    v ^ (∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℤ)) * (μ.rowLen j : ℤ)) /
      z ^ (∑ j : Fin (n + 1), μ.rowLen j) ^ 2

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- The matrix `S` at a refined level, in a basis of Macdonald polynomials:
`S P_μ = ∑_ν P_μ(q^ν t^ρ) P_ν(t^ρ) P_ν / g_ν`, with `g_ν` the norm of `P_ν` over that of `1`.

See more: gorsky-negut-refined-knot-invariants p.9
See more: aganagic-shakirov-knot-homology-refined p.26
See more: aganagic-shakirov-knot-homology-refined p.27
See more: aganagic-shakirov-knot-homology-refined p.29
See more: aganagic-shakirov-knot-homology-refined p.30
Convention: sources differ: as on AS pp.27-30 ρ is centred and the index is raised by the metric g: the printed numbers P_μ(q^ν t^ρ) P_ν(t^ρ) are ⟨P_ν|S|P_μ⟩. GN p.9 has no g, as we read it: it is 1 for t = q; as we formalise it without g, S W S⁻¹ = σ(W) fails for N, β ≥ 2. S is normalised by ⟨1|S|1⟩ = 1. -/
def refinedS (_hL : IsRefinedLevel n k β r v) (_hb : IsTorusBasis k r v B P b) :
    Module.End ℂ (TorusSpace n r v) :=
  b.constr ℂ fun μ => ∑ ν : B, refinedEntry β r v ν (P μ) (P ν) • b ν

/-- The diagonal matrix `T` at a refined level, in a basis of Macdonald polynomials: its
eigenvalue on `P_μ` is `q^((λ, λ) / 2) t^((λ, ρ))` for the highest weight `λ` of `μ`, where
`ρ_i = (N + 1) / 2 - i`.  By default, for `z = 1`, this is the weight `λ = μ` of `GL_N`.  For a root
`z = q^(1/(2N))` it is that of `SU(N)`, `λ_i = μ_i - |μ| / N`; the representations of `SU(N)` at
level `k` are the labels with `μ_1 ≤ k` and `μ_N = 0`.  In general the eigenvalue is
`q^(∑ μ_i² / 2) t^(∑ ρ_i μ_i) z^(-|μ|²)`.

See more: aganagic-shakirov-knot-homology-refined p.29
See more: aganagic-shakirov-knot-homology-refined p.26
See more: aganagic-shakirov-knot-homology-refined p.46
See more: gorsky-negut-refined-knot-invariants p.9
Convention: sources differ: AS p.29's T, without its constant and, by default, SU(N)'s q^(-|μ|²/(2N)). GN p.9 has q^(-|μ|/2) and the t-exponent with opposite sign, ∑ μ_i (i-1), which looks like a misprint: for it, as we formalise it, T⁻¹ W T = τ₋(W) fails in Lean (`not_printed_T`), and S and T give no action (`not_printed_action`). -/
def refinedT (_hL : IsRefinedLevel n k β r v) (_hb : IsTorusBasis k r v B P b) (z : ℂˣ := 1) :
    Module.End ℂ (TorusSpace n r v) :=
  b.constr ℂ fun μ => (refinedEigenvalue n r v μ z : ℂ) • b μ

end DAHA.TypeA

namespace FurtherNotions.RefinedTorusKnots

open DAHA.TypeA

/-- The operator `W` on the space of the torus is the knot operator `W_(m,l)^μ` of the torus knot
`T(m, l)` in the colour `μ`: it is `K⁻¹ A K`, where `A` is multiplication by the specialised
Macdonald polynomial `P_μ` and `K` is an element of `SL(2, ℤ)` that takes `(1, 0)` to `(m, l)`, seen
as an endomorphism of the space.  The action `ρ` of `SL(2, ℤ)` is given by the matrices `S` and `T`,
up to scalar factors: they correspond to `[[0, 1], [-1, 0]]` and `[[1, 1], [0, 1]]`.

See more: gorsky-negut-refined-knot-invariants p.9
Convention: sources differ: S and T are AS's; GN's printed T gives no action. Rows times K: (1,0)K = (m,l), K⁻¹AK as printed. Independence of K is a claim of the source, so W is given by a relation, unique at compatible r; at other r no action has S and T (`exists_representation_iff`), and there is no W. -/
def IsKnotOperator {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
    {b : Module.Basis B ℂ (TorusSpace n r v)} (hL : IsRefinedLevel n k β r v)
    (hb : IsTorusBasis k r v B P b) (μ : YoungDiagram) (m l : ℤ)
    (W : Module.End ℂ (TorusSpace n r v)) : Prop :=
  ∃ (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ) (TorusSpace n r v)) (c d : ℂˣ)
    (K : Matrix.SpecialLinearGroup (Fin 2) ℤ) (Q : Laurent ℂ n)
    (A : Module.End ℂ (TorusSpace n r v)),
    ρ ModularGroup.S⁻¹ = c.val • refinedS hL hb ∧ ρ ModularGroup.T = d.val • refinedT hL hb ∧
      K.1 0 = ![m, l] ∧ IsMacdonaldSpecialization r v μ Q ∧ ActsOnTorusSpace (ofLaurent Q) A ∧
      W = ρ K⁻¹ * A * ρ K

end FurtherNotions.RefinedTorusKnots

namespace DAHA.TypeA

open FurtherNotions.RefinedTorusKnots

/-- The refined Chern–Simons invariant `⟨1| S W |1⟩` of the torus knot `T(m, l)` in the colour `μ`,
at one refined level: the expectation of its knot operator `W = W_(m,l)^μ`, with `S` the matrix
`refinedS`.  The basis of Macdonald polynomials is orthogonal and contains `1`, of norm one, so
`⟨1|` takes the coefficient of `1`.

See more: gorsky-negut-refined-knot-invariants p.10
See more: gorsky-negut-refined-knot-invariants p.9
See more: aganagic-shakirov-knot-homology-refined p.27
Convention: sources differ: S is AS's, ρ centred. Divided by ⟨1|S|1⟩, which is 1 with this normalisation of S (`vacuum_values`). W comes with the proof that it is the knot operator; there is at most one (`isKnotOperator_unique`). -/
def vacuumExpectation {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
    {b : Module.Basis B ℂ (TorusSpace n r v)} {hL : IsRefinedLevel n k β r v}
    {hb : IsTorusBasis k r v B P b} {μ : YoungDiagram} {m l : ℤ}
    {W : Module.End ℂ (TorusSpace n r v)} (_hW : IsKnotOperator hL hb μ m l W) : ℂ :=
  b.coord ⟨⊥, hb.bot_mem⟩ (refinedS hL hb (W (Submodule.Quotient.mk 1))) /
    b.coord ⟨⊥, hb.bot_mem⟩ (refinedS hL hb (Submodule.Quotient.mk 1))

end DAHA.TypeA

end

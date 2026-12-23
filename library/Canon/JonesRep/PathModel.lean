import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Complex.Basic

/-!
# The path model of Aharonov, Jones and Landau

For an integer `r` (the number `k` of Aharonov, Jones and Landau, so that `t = e^{2πi/r}`) the
path model lives on walks on the line graph with vertices `1, …, r - 1`. This file holds the
data of the model and no proofs:

* `JonesRep.Path r n ℓ`: the walks of `n` steps from the vertex `1` to the vertex `ℓ`;
* `JonesRep.tl r n ℓ i`: the matrices of the Temperley–Lieb generators in the basis of walks;
* `JonesRep.kauffmanA r`: the number `A = i e^{-πi/(2r)}`;
* `JonesRep.braidMatrix r n ℓ i`: the matrices `A Φ + A⁻¹` of the braid generators;
* `JonesRep.normFactor r n`: the renormalisation `N`.

The relations between these matrices are proved in `Canon.Lemmas.JonesRep.PathModel`; the
sectors as representations of the braid group are `JonesRep.sectorRep` in
`Canon.Lemmas.JonesRep.Rep`.
-/

namespace JonesRep

/-- A sequence `p 0, …, p n` of vertices is a walk of `n` steps from `1` to `ℓ` on the line graph
with vertices `1, …, r - 1`: it starts at `1`, ends at `ℓ`, never takes the value `0`, and
consecutive entries differ by exactly one. -/
def IsPath (r n ℓ : ℕ) (p : Fin (n + 1) → Fin r) : Prop :=
  (p 0 : ℕ) = 1 ∧ (p (Fin.last n) : ℕ) = ℓ ∧ (∀ j, (p j : ℕ) ≠ 0) ∧
    ∀ j : Fin n, (p j.castSucc : ℕ) + 1 = p j.succ ∨ (p j.succ : ℕ) + 1 = p j.castSucc

instance IsPath.instDecidablePred (r n ℓ : ℕ) : DecidablePred (IsPath r n ℓ) := fun _ => by
  unfold IsPath
  infer_instance

/-- The set `P_{n,r,ℓ}` of walks of `n` steps on the line graph with vertices `1, …, r - 1`
which start at the leftmost vertex `1` and end at the vertex `ℓ`. A walk is given by its
sequence of `n + 1` vertices. These walks index the basis of the sector `H_{n,r,ℓ}` of the path
model; in the language of anyons they are the fusion paths of `n` particles of spin `1/2` of
`SU(2)_{r-2}` with total charge of spin `(ℓ - 1)/2`.

See more: aharonov-jones-landau p.13
Convention: a walk is recorded by its vertices and not by the bits of its steps; the type is empty when no walk exists, in particular when `ℓ` is not one of `1, …, r - 1`. -/
def Path (r n ℓ : ℕ) : Type :=
  {p : Fin (n + 1) → Fin r // IsPath r n ℓ p}

instance Path.instDecidableEq (r n ℓ : ℕ) : DecidableEq (Path r n ℓ) := by
  unfold Path
  infer_instance

instance Path.instFintype (r n ℓ : ℕ) : Fintype (Path r n ℓ) := by
  unfold Path
  infer_instance

/-- The vertex that a walk visits after `j` steps, as a natural number; `0` if `j` exceeds the
number of steps. -/
def Path.vertex {r n ℓ : ℕ} (p : Path r n ℓ) (j : ℕ) : ℕ :=
  if h : j < n + 1 then (p.1 ⟨j, h⟩ : ℕ) else 0

/-- The weight `λ_j = sin(π j / r)` of the vertex `j`; it vanishes at `j = 0` and at `j = r`. -/
noncomputable def weight (r j : ℕ) : ℝ :=
  Real.sin (Real.pi * j / r)

/-- The matrix `Φ_{i+1}` of the Temperley–Lieb generator `E_{i+1}` in the path model, in the
basis of walks, for `i = 0, …, n - 2`. Its entry at two walks `p`, `q` vanishes unless they
agree away from the position `i + 1` and `q` visits the same vertex `z` at the positions `i`
and `i + 2`; in that case the entry is `√(λ_a λ_b) / λ_z`, where `a` and `b` are the vertices
of `p` and `q` at the position `i + 1`.

See more: aharonov-jones-landau p.14
Convention: generators are numbered from 0 as in `Braid.BraidGroup.σ`, so `tl r n ℓ i` is the source's `Φ_{i+1}`; it is restricted to the walks that end at `ℓ`. -/
noncomputable def tl (r n ℓ : ℕ) (i : Fin (n - 1)) : Matrix (Path r n ℓ) (Path r n ℓ) ℝ :=
  fun p q =>
    if (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧ q.vertex i = q.vertex (i + 2) then
      Real.sqrt (weight r (p.vertex (i + 1)) * weight r (q.vertex (i + 1))) / weight r (q.vertex i)
    else 0

/-- The number `A = i e^{-πi/(2r)}`. It satisfies `A⁻⁴ = e^{2πi/r}` and
`-A² - A⁻² = 2 cos(π/r)`.

See more: aharonov-jones-landau p.13
Convention: of the fourth roots of `e^{-2πi/r}` this is the one that the source fixes; then `A⁻² = -e^{πi/r}`. At `r = 0`, outside the source's range `r ≥ 3`, the quotient `π/(2r)` is zero and the value is `A = i`. -/
noncomputable def kauffmanA (r : ℕ) : ℂ :=
  Complex.I * Complex.exp (-(Real.pi / (2 * r) : ℝ) * Complex.I)

/-- The matrix `A Φ_{i+1} + A⁻¹` by which the Artin generator `σ_{i+1}` acts in the path model,
in the basis of walks from `1` to `ℓ`, with `A = kauffmanA r`.

See more: aharonov-jones-landau p.8
Convention: generators are numbered from 0 as in `Braid.BraidGroup.σ`; the source's `ϕ_{i+1} = A τ(E_{i+1}) + A⁻¹ I` with its value of `A`. -/
noncomputable def braidMatrix (r n ℓ : ℕ) (i : Fin (n - 1)) :
    Matrix (Path r n ℓ) (Path r n ℓ) ℂ :=
  kauffmanA r • (tl r n ℓ i).map Complex.ofReal + (kauffmanA r)⁻¹ • (1 : Matrix _ _ ℂ)

/-- The renormalisation `N = ∑_ℓ λ_ℓ dim H_{n,r,ℓ}` of the path model on `n` strands: the sum
over the vertices `ℓ` of the weight `λ_ℓ` times the number of walks of `n` steps from `1` to `ℓ`.

See more: aharonov-jones-landau p.16
Convention: the sum runs over all `ℓ < r`; the vertices that no walk reaches contribute zero. -/
noncomputable def normFactor (r n : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range r, weight r ℓ * (Fintype.card (Path r n ℓ) : ℝ)

end JonesRep

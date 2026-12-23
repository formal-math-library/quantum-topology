/-
The Kashiwara-Vergne problem for a genus zero surface with n + 1 boundary circles.
-/
import Canon.GoldmanTuraev.CyclicSeries
import Canon.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Mathlib.Algebra.Lie.Subalgebra

/-!
# The Kashiwara–Vergne problem of type `(0, n + 1)`

An element `F` of `TAut` is given by a tuple `u` of Lie series with `F = exp u`; the component
`uᵢ` may have a term in `xᵢ`, which acts trivially on series and counts in the Jacobian.  So
`TAut` is an extension of its image among the automorphisms of series: the tuples `c xᵢ` give
elements other than the unit.

## Main definitions

* `GoldmanTuraev.tderLieRing`: the Lie algebra `tder(A)` of tuples of series.
* `GoldmanTuraev.tangentialDerivations K n`: its Lie subalgebra `tder(L)` of tuples `u` of Lie
  series, with `exp u` standing for an element of `TAut`.
* `GoldmanTuraev.jacobian u`: the value `j(exp u)` in `|A|`.
* `GoldmanTuraev.bchList n`: the series `log (e^{x₁} ⋯ e^{xₙ})`.
* `GoldmanTuraev.dufloSeries h z`: the series `|∑ h(xᵢ) - h(z)|`.
* `GoldmanTuraev.HasDufloFunction`, `GoldmanTuraev.IsKVSolution`: the two equations.
* `GoldmanTuraev.iteratedInverse n u`: the inverse of the automorphism `F^{(n)}` in `n` letters
  built from `F = exp u` in two letters.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] {n : ℕ}

/-- The **Lie algebra `tder(A)`**: the tuples `u = (u₁, …, uₙ)` of series, with the bracket
`[u, v]ᵢ = ρ(u)(vᵢ) - ρ(v)(uᵢ) + [uᵢ, vᵢ]`, where `ρ(u) = KV.tupleDer u` is the derivation
`xᵢ ↦ [xᵢ, uᵢ]`.  With this bracket `ρ` takes `[u, v]` to `ρ(u) ρ(v) - ρ(v) ρ(u)`; it is not the
componentwise commutator of tuples.

See more: akkn-goldman-turaev-lie p.6 -/
@[reducible]
def tderLieRing : LieRing (Fin n → Ass K (Fin n)) where
  bracket u v := fun i => tupleDer u (v i) - tupleDer v (u i) + (u i * v i - v i * u i)
  add_lie u v w := funext fun i => by
    simp only [Pi.add_apply, tupleDer_add, LinearMap.add_apply, map_add, add_mul, mul_add]
    abel
  lie_add u v w := funext fun i => by
    simp only [Pi.add_apply, tupleDer_add, LinearMap.add_apply, map_add, add_mul, mul_add]
    abel
  lie_self u := funext fun i => by simp
  leibniz_lie u v w := funext fun i => by
    simp only [Pi.add_apply, ← tupleDer_mul_sub_mul, LinearMap.sub_apply, Module.End.mul_apply,
      map_add, map_sub, tupleDer_mul, add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
    abel

/-- The bracket of `tder(A)` is linear over the scalars in its second argument, so `tder(A)` is a
Lie algebra over `K`. -/
theorem tderLieRing_lie_smul (c : K) (u v : Fin n → Ass K (Fin n)) :
    letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
    ⁅u, c • v⁆ = c • ⁅u, v⁆ := funext fun i => by
  simp only [Bracket.bracket, Pi.smul_apply, map_smul, tupleDer_smul, LinearMap.smul_apply,
    mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]

variable (K n) in
attribute [local instance] LieRing.ofAssociativeRing in
/-- The Lie algebra `tder(L) = L^{⊕ n}` of **tangential derivations**: the Lie subalgebra of
`tder(A)`, `GoldmanTuraev.tderLieRing`, of the tuples `u = (u₁, …, uₙ)` of Lie series. The
derivation of `u` is `xᵢ ↦ [xᵢ, uᵢ]`, `KV.tupleDer u`; it forgets the tuples `c xᵢ`, while the
divergence does not. As a set it is also the group `taut(L)` that integrates it.

See more: akkn-goldman-turaev-lie p.6
See more: akkn-goldman-turaev-lie p.9
Convention: `tder(L)` is all of `L^{⊕ n}`, without the normalisation of `KV.tder`. -/
def tangentialDerivations :
    letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
    letI : LieAlgebra K (Fin n → Ass K (Fin n)) := { lie_smul := tderLieRing_lie_smul }
    LieSubalgebra K (Fin n → Ass K (Fin n)) :=
  letI : LieRing (Fin n → Ass K (Fin n)) := tderLieRing
  letI : LieAlgebra K (Fin n → Ass K (Fin n)) := { lie_smul := tderLieRing_lie_smul }
  { toSubmodule := ⨅ k, (lie K (Fin n)).toSubmodule.comap (LinearMap.proj k)
    lie_mem' := fun {u v} hu hv => by
      simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
        Submodule.mem_toAddSubmonoid, Submodule.mem_iInf, Submodule.mem_comap,
        LinearMap.proj_apply, LieSubalgebra.mem_toSubmodule] at hu hv ⊢
      exact fun k => add_mem (sub_mem (tupleDer_mem_lie hu (hv k)) (tupleDer_mem_lie hv (hu k)))
        (mul_sub_mul_mem_lie (hu k) (hv k)) }

/-- The value `j(exp u)` in `|A|` of the group cocycle `j` that integrates the divergence
`div u = ∑ i, |xᵢ uᵢ^{(i)}|`, where `a = a⁰ + ∑ i, a^{(i)} xᵢ` takes off the last letters: it is
`((e^u - 1) / u) · div u = ∑ m, uᵐ · div u / (m + 1)!`, with `u` acting as the derivation
`xᵢ ↦ [xᵢ, uᵢ]`.  The group `TAut` is that of the Lie algebra of tuples of Lie series: `uᵢ` and
`uᵢ + c xᵢ` give two of its elements with one image among the automorphisms and Jacobians that
differ by `c |xᵢ|`.

See more: akkn-goldman-turaev-lie p.13
See more: akkn-goldman-turaev-lie p.11
See more: akkn-goldman-turaev-lie p.9
Convention: an element of `TAut` is given by the tuple `u` with `F = exp u`, not by the automorphism that it induces, as the source's `TAut` is a group of tuples and its divergence sees the terms `c xᵢ` of `uᵢ`; the formula is used for every tuple of series. -/
def jacobian [CharZero K] (u : Fin n → Ass K (Fin n)) : CyclicSeries K (Fin n) :=
  Ass.cyclicClass (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
    (tupleDer u ^ m) (∑ k, Ass.gen k * Ass.partialDeriv k (u k)))

/-- The series `log (e^{x₁} ⋯ e^{xₙ})`.

See more: akkn-goldman-turaev-lie p.30 -/
def bchList [CharZero K] (n : ℕ) : Ass K (Fin n) :=
  log (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).prod

/-- The cyclic series `|h(x₁) + ⋯ + h(xₙ) - h(z)|` of a power series `h` and a series `z`, the
right side of the second equation of the Kashiwara–Vergne problem for `z = x₁ + ⋯ + xₙ`.

See more: akkn-goldman-turaev-lie p.30
Convention: `h(f)` is `∑ k, hₖ fᵏ`, read for series `z` without constant term. -/
def dufloSeries [CharZero K] (h : PowerSeries K) (z : Ass K (Fin n)) : CyclicSeries K (Fin n) :=
  Ass.cyclicClass ((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h z)

/-- The second equation of the Kashiwara–Vergne problem for `F = exp u`: the Jacobian of `F⁻¹` has
the form `j(F⁻¹) = |h(x₁) + ⋯ + h(xₙ) - h(x₁ + ⋯ + xₙ)|` for a power series `h`, the Duflo
function.

See more: akkn-goldman-turaev-lie p.30
See more: akkn-goldman-turaev-lie p.9
Convention: `F⁻¹ = exp (-u)`, the inverse in the group `TAut` of tuples; the source's `F` are the tuples of Lie series, and the condition is read for every tuple; `h` may have any constant term. -/
def HasDufloFunction [CharZero K] (u : Fin n → Ass K (Fin n)) : Prop :=
  ∃ h : PowerSeries K, jacobian (-u) = dufloSeries h (∑ i, Ass.gen i)

/-- The tangential automorphism `F = exp u`, for a tuple `u` of Lie series, solves the
**Kashiwara–Vergne problem of type `(0, n + 1)`**: `F` sends `x₁ + ⋯ + xₙ` to
`log (e^{x₁} ⋯ e^{xₙ})` and its Jacobian has a Duflo function.

See more: akkn-goldman-turaev-lie p.30
See more: akkn-goldman-turaev-lie p.9
Convention: the group `TAut` is the set of tuples `u`, `exp u` standing for `u`; `uᵢ` may contain `xᵢ`. So a solution is an element of that group, and of the elements with one induced automorphism one at most is a solution. -/
def IsKVSolution [CharZero K] (u : Fin n → Ass K (Fin n)) : Prop :=
  u ∈ tangentialDerivations K n ∧ tanExp u (∑ i, Ass.gen i) = bchList n ∧ HasDufloFunction u

/-- From `F = exp u` in two letters, the inverse of the automorphism
`F^{(n)} = F^{n-1,n} ∘ ⋯ ∘ F^{2,3⋯n} ∘ F^{1,2⋯n}` in `n` letters, that is `G₁ G₂ ⋯ G_{n-1}` with
`Gᵢ = (F^{i,(i+1)⋯n})⁻¹ = exp (-u^{i,(i+1)⋯n})`, where in `u^{i,(i+1)⋯n}` the letter `xᵢ` is put
for the first letter and `x_{i+1} + ⋯ + xₙ` for the second.

See more: akkn-goldman-turaev-lie p.31
Convention: the right factor of a product acts first; for `n ≤ 1` it is the identity. -/
def iteratedInverse [CharZero K] (n : ℕ) (u : Fin 2 → Ass K (Fin 2)) :
    Module.End K (Ass K (Fin n)) :=
  (List.ofFn fun i : Fin (n - 1) => tanExp (-ins
    (fun j : Fin n => if (j : ℕ) < i then none else if (j : ℕ) = i then some 0 else some 1) u)).prod

end GoldmanTuraev

end
